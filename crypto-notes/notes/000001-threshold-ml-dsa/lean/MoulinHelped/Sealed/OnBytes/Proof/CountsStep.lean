import MoulinHelped.Sealed.OnBytes.Proof.CountsPay
import MoulinHelped.Proof.TopCallsState
import MoulinHelped.Proof.Packed.SizeBounds
/-! # The calls of one step of a machine -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β O Q : Type} {R : Q → Type}

/-! ## The inner step -/
/-- Each phase that waits goes on with at most 1024 calls of oracles up to its next message. -/
def Calmed (m : Memory G) : Prop := ∀ k, ∀ a ∈ m.phases k, ∀ κ ∈ a.wait, ∀ r l, MoulinHelped.Tame (κ r l)
def Need.w (o s t c : ℕ) : Need G → ℕ | .ora _ => o | .stream .. => s | .tag .. => t | .check .. => c
variable {o s t c : ℕ}
theorem pay_send (τ late) (a : Run G O O Q R β) (p) : Pay (Need.w o s t c) (send τ late a p) (G.n * t) fun y =>
    y.2.wait = match p with | .send _ k => some k | _ => a.wait := by
  cases p with
  | send s k =>
    unfold send; dsimp only; split_ifs
    exacts [Pay.bind (m := 0) (.each fun j => .ask (Need.tag _ j _ _ _) id le_rfl fun _ => trivial) fun _ _ => .ret rfl, .ret rfl]
  | _ => exact .ret rfl
theorem pay_asked (p : PostCommit G β) : ∀ n, Fine p n (fun _ _ => True) → Pay (fun _ => 1) (asked p) n fun q =>
    match q with | .send _ k => ∀ r l, MoulinHelped.Tame (k r l) | _ => True := by
  induction p with
  | ask x k ih =>
    intro n h
    have e : Law.Calls (fun _ => true) (answered x) x.cost := by
      cases x with
      | matrix | weights => exact Hop.calls_one _
      | spend => exact Chain.calls_digest (fun _ => Hop.calls_one _) ..
      | offsets r A mu wt =>
        refine Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 32) fun τ => ?_) (by simp [Ask.cost]))
        cases wt τ with
        | none => trivial
        | some w => exact Chain.calls_steer (fun _ => Hop.calls_one _) ..
      | _ => trivial
    exact (Pay.bind (p := answered x) (Pay.ofCalls (k := 1) e fun _ => le_rfl) fun y _ => ih y _ (h.2 y)).up (by have := h.1; omega)
  | send m k => exact fun _ h => h
  | _ => exact fun _ _ => trivial
theorem pay_scale {p : X α} {n P} (h : Pay (fun _ => 1) p n P) : Pay (fun _ => o) p (n * o) P := by
  induction p generalizing n with
  | ret => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨by have := h.1; dsimp only at *; nlinarith, fun r => (ih r (h.2 r)).up (by simp [Nat.sub_mul])⟩
/-- The release follows the round of verdicts, on some attempt of ts. -/
def Brief (ts : List ℕ) : Step → PostCommit G β → Prop
  | s, .send f k => (f.step matches .release _ → ∃ v, s = .accept v ∧ ts.filter (v · ≠ none) ≠ []) ∧ ∀ r l, Brief ts f.step (k r l)
  | s, .ask _ k => ∀ y, Brief ts s (k y)
  | _, _ => True
theorem Brief.map {ts s} {p : PostCommit G α} (h : Brief ts s p) (f : α → β) : Brief ts s (f <$> p) := by
  show Brief ts s (p.bind _)
  induction p generalizing s with
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
  | _ => trivial
theorem brief_fast (t : Task G) (i p ts m s) : Brief ts s (fastSigning t i p ts m) := by
  intro mu
  refine ⟨nofun, fun r _ pick => ?_⟩
  show Brief ts _ (PartySteps.bind (require _) _)
  unfold require; split
  swap; · trivial
  rename_i live
  refine ⟨nofun, fun _ _ => ⟨nofun, fun _ _ => ⟨fun _ => ⟨_, rfl, ?_⟩, fun _ _ => trivial⟩⟩⟩
  obtain ⟨τ, m⟩ := List.exists_mem_of_ne_nil _ live
  refine List.ne_nil_of_mem (a := τ) (List.mem_filter.2 ⟨(List.mem_filter.1 m).1, ?_⟩)
  simpa [List.idxOf?_eq_none_iff] using m
theorem brief_asked {ts s} {p : PostCommit G β} (h : Brief ts s p) : Leaves (Brief ts s) (asked p) := by
  induction p with
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun y _ => ih y (h y)
  | _ => exact h
theorem Pay.both {Q : Type} {R : Q → Type} {w : Q → ℕ} {p : Prog Q R α} {n P P'} (h : Pay w p n P) (u : Leaves P' p) : Pay w p n fun a => P a ∧ P' a := by
  induction p generalizing n with
  | ret a => exact ⟨h, u⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) (u b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (u r)⟩
theorem pay_proceed (τ : Task G) (a : Phase G) {p} (h : MoulinHelped.Tame p) (e : a.wait = none) : Pay (Need.w o s t c) (proceed τ a p) (1024 * o + G.n * t)
    fun y => ∀ κ ∈ y.2.wait, ∀ r l, MoulinHelped.Tame (κ r l) := by
  refine Pay.bind ((pay_scale (pay_asked p 1024 h)).via fun z => .ask (Need.ora z) id le_rfl fun _ => trivial) fun q hq => (pay_send ..).mono le_rfl fun y u κ m => ?_
  cases q <;> simp only [u, e] at m <;> first | cases m; exact hq | cases m
theorem pay_hear (τ late) (a : Run G O O Q R β) (r handed tags) : Pay (Need.w o s t c) (hear τ late a r handed tags) (G.n * c) fun y =>
    ∀ p, y = some (.inr p) → ∃ k ∈ a.wait, ∃ l, p = k r l := by
  unfold hear; split
  · rename_i k m b e _
    refine Pay.bind (m := 0) (.each fun j => .ask (Need.check _ j _ _ _ _) id le_rfl fun _ => trivial) fun ok _ => .ret fun p u => ⟨k, e, if m.spread then handed false else r.list, ?_⟩
    replace u := Option.some.inj u
    generalize (if m.spread then handed false else r.list) = l at u ⊢
    split_ifs at u
    generalize Finset.min (α := Party G) _ = z at u
    cases z <;> cases u; rfl
  · exact .ret fun _ u => by cases u
theorem Calmed.set {m : Memory G} (h : Calmed m) (k) {a : Phase G} (u : ∀ κ ∈ a.wait, ∀ r l, MoulinHelped.Tame (κ r l)) (b) :
    Calmed ⟨b, update m.phases k (some a)⟩ := fun j x e => by
  by_cases v : j = k
  · subst v; simp only [update_self] at e; cases e; exact u
  · simp only [update_of_ne v] at e; exact h j x e
/-- The step leaves the other phases alone, and a command leaves each phase that has begun. -/
def Spares (m : Memory G) (k : ℕ) (c : Bool) (m' : Memory G) : Prop := ∀ j ≠ 0, ∀ b ∈ m.phases j, j ≠ k ∨ c → m'.phases j = some b
theorem leaves_step (level) (i : Party G) (l v) (m : Memory G) (k) (x : Command (types G V) ⊕ In G) :
    Leaves (fun y => Spares m k x.isLeft y.2) (Sessions.step level i l v m k x) := by
  have same {c b} : Spares m k c ⟨b, m.phases⟩ := fun _ _ _ e _ => e
  have any {α} (p : Code G α) {f : α → Code G (Out G × Memory G)} (h : ∀ a, Leaves (fun y => Spares m k x.isLeft y.2) (f a)) :
      Leaves (fun y => Spares m k x.isLeft y.2) (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun a _ => h a
  unfold Sessions.step; split
  · unfold begin; split_ifs
    exacts [any _ fun _ => any _ fun _ => same, same]
  · cases e : m.phases 0
    · exact same
    show Leaves _ (Sessions.sign ..); unfold Sessions.sign; split
    · split_ifs with f
      swap; · exact same
      refine any _ fun y j z b e _ => ?_
      have : j ≠ _ := fun u => by rw [u, f.1] at e; cases e
      show update (update m.phases 0 _) _ _ j = _
      rw [update_of_ne this, update_of_ne z]; exact e
    · exact same
  · split
    · exact same
    split
    · refine any _ fun y => ?_
      have put {k a} : Spares m k false ⟨m.batch, update m.phases k a⟩ := fun j _ b e u => (update_of_ne (u.resolve_right nofun) ..).trans e
      rcases y with _ | y | p
      exacts [same, put, any _ fun _ => put]
    split
    swap; · exact same
    refine any _ fun y => ?_
    rcases y with _ | y | p
    · exact same
    · exact same
    cases p with
    | done κ =>
      show Leaves _ (commit ..); unfold commit; dsimp only; split
      exacts [any _ fun _ j z b e _ => (update_of_ne z ..).trans e, same]
    | _ => exact any _ fun _ => same
  · exact same
  · exact same
theorem pay_step (level) (i : Party G) (l v) {m : Memory G} (h : Calmed m) (k) (x : Command (types G V) ⊕ In G) :
    Pay (Need.w o s t c) (Sessions.step level i l v m k x) (1024 * o + G.n * (2 * s + t + c)) fun y => Calmed y.2 := by
  have idle' : Pay (Need.w o s t c) (idle m) (1024 * o + G.n * (2 * s + t + c)) fun y => Calmed y.2 := .ret h
  have nn : G.n * (2 * s + t + c) = G.n * (2 * s) + G.n * t + G.n * c := by ring
  unfold Sessions.step; split
  · unfold begin; split_ifs
    swap; · exact idle'
    refine Pay.up (n := G.n * (2 * s) + (G.n * t + 0)) ?_ (by omega)
    refine Pay.bind (.each fun j => ?_) fun _ _ => Pay.bind (pay_send ..) fun _ _ => .ret h
    refine Pay.up (n := s + (s + 0)) ?_ (by omega)
    exact Pay.bind (P := fun _ => True) (.ask (Need.stream _ j true) id le_rfl fun _ => trivial) fun _ _ => Pay.bind (P := fun _ => True)
      (.ask (Need.stream _ j false) id le_rfl fun _ => trivial) fun _ _ => .ret trivial
  · cases e : m.phases 0
    · exact idle'
    show Pay _ (Sessions.sign ..) _ _; unfold Sessions.sign; split
    · split_ifs
      swap; · exact idle'
      refine Pay.up (n := 1024 * o + G.n * t + 0) ?_ (by omega)
      exact Pay.bind (pay_proceed _ _ (fine_map (calm_signing _ _ _ _ _)) rfl) fun y u =>
        .ret (Calmed.set (Calmed.set h 0 (by have := h 0 _ e; exact this) m.batch) _ u _)
    · exact idle'
  · split
    · exact idle'
    split
    · rename_i b e
      refine Pay.up (n := G.n * c + (1024 * o + G.n * t)) ?_ (by omega)
      refine Pay.bind (pay_hear ..) fun y u => ?_
      rcases y with _ | y | p
      · exact .ret h
      · exact .ret (h.set _ (fun _ u => by cases u) _)
      · obtain ⟨κ, w, l', rfl⟩ := u _ rfl
        exact Pay.bind (m := 0) (pay_proceed _ _ (h _ _ e _ w _ _) rfl) fun y u => .ret (h.set _ u _)
    split
    swap; · exact idle'
    refine Pay.up (n := G.n * c + (1024 * o + G.n * t)) ?_ (by omega)
    refine Pay.bind (pay_hear ..) fun y _ => ?_
    rcases y with _ | y | p
    · exact .ret h
    · exact .ret h
    cases p with
    | done κ =>
      show Pay _ (commit ..) _ _; unfold commit; dsimp only; split
      exacts [Pay.bind (m := 0) (pay_proceed _ _ (fine_map (calm_loading _ _ _ _ _)) rfl) fun y u => .ret (h.set _ u _), .ret h]
    | _ => exact Pay.map _ (((pay_send ..).mono (by omega) fun _ _ => h))
  · exact .ret h
  · exact idle'

/-! ## The step of a process -/
/-- Bounds on the weight of each kind of call. A set of parties has at most 128 members, and a message fits its stream. -/
structure Rates (i : Party G) (w : Want G → ℕ) (o a p d k t c s u e f g : ℕ) : Prop where
  (ora : ∀ z, w (.ora z) ≤ o) (hash : ∀ x, w (.hash x) ≤ a) (streams : ∀ y i j, w (.pub (.streams y i j)) ≤ p)
  (bindKey : ∀ y r q, w (.pub (.bindKey y r q)) ≤ p) (bindSeed : ∀ y n i c, w (.pub (.bindSeed y n i c)) ≤ p)
  (dither : ∀ y r z i c, w (.pub (.dither y r z i c)) ≤ p) (audit : ∀ r y, w (.pub (.audit r y)) ≤ a) (nonce : ∀ x, w (.nonce x) ≤ d) (seeds : ∀ x v, w (.seeds x v) ≤ d)
  (runKey : ∀ j r, w (.runKey j r) ≤ k) (tag : ∀ j v x, w (.tag j v x) ≤ t) (check : ∀ j v x y, w (.check j v x y) ≤ c)
  close : ∀ l v S last m, #S ≤ 128 → 48 + m.length ≤ 2 ^ 25 → w (.close l v S last m) ≤ s
  (due : ∀ v S y, #S ≤ 128 → w (.due v S y) ≤ u) (expects : ∀ v j y, w (.expects v j y) ≤ e)
  deposit : ∀ r v S, #S ≤ 128 → w (.deposit r v S) ≤ f
  padded : ∀ v S n own m, #S ≤ 128 → i ∈ S → n.1 ≤ 2 ^ 21 → n.2 ≤ 2 ^ 21 → w (.padded v S n own m) ≤ f
  verdict : ∀ v S n m y, #S ≤ 128 → i ∈ S → n.2 ≤ 2 ^ 21 → 8 * #S ≤ n.2 → w (.verdict v S n m y) ≤ g
/-- The weight of one step. -/
def rate (G : Setup) (o a p d k t c s u e f g : ℕ) : ℕ :=
  1024 * o + 3 * a + (2 * G.n + 192) * p + 2 * d + (2 * G.n + 128) * k + G.n * t + G.n * c + s + u + 128 * e + f + g
/-- A run of four rounds has at most 32 attempts, and its release follows its round of verdicts. -/
def Brisk (b : Phase G) : Prop := (attemptsOf b).length ≤ 32 ∧ ∀ κ ∈ b.wait, ∀ s ∈ b.log.head?.map (·.1.step), ∀ r l, Brief (attemptsOf b) s (κ r l)
def Quick (i : Party G) (t : Task G) (q : ℕ → Option Vals) (m : Memory G) : Prop :=
  t matches .batch .. ∧ ∀ k, (q k).isSome → i ∈ t.signers ∧ ∃ b, m.phases (k + 1) = some b ∧ Brisk b
def Proc.Fit (a : Proc G) (i : Party G) : Prop := a.t.Ok ∧ Calmed a.memory ∧ Quick i a.t a.quick a.memory
theorem Quick.spared {i : Party G} {t q m m' k c} (h : Quick i t q m) (u : Spares m k c m') (v : ∀ j, k = j + 1 → (q j).isSome → c) : Quick i t q m' :=
  ⟨h.1, fun j z => (h.2 j z).imp_right fun ⟨b, e, y⟩ => ⟨b, u _ (Nat.succ_ne_zero j) b e ((Classical.em (k = j + 1)).elim (fun x => .inr (v j x z)) fun x => .inl (Ne.symm x)), y⟩⟩
theorem Quick.zero {i : Party G} {t q} {m : Memory G} (h : Quick i t q m) (x y) : Quick i t q ⟨x, update m.phases 0 y⟩ :=
  ⟨h.1, fun j z => ⟨(h.2 j z).1, let ⟨b, e, u⟩ := (h.2 j z).2; ⟨b, (update_of_ne (Nat.succ_ne_zero j) y m.phases).trans e, u⟩⟩⟩
theorem Quick.put {i : Party G} {t q q'} {m : Memory G} (h : Quick i t q m) (hi : i ∈ t.signers) (k x) {b} (y : Brisk b) (u : ∀ j ≠ k, q' j = q j) :
    Quick i t q' ⟨x, update m.phases (k + 1) (some b)⟩ := And.intro h.1 fun j z => by
  by_cases e : j = k
  · subst e; exact ⟨hi, b, update_self .., y⟩
  · obtain ⟨hi, b', v, y⟩ := h.2 j (u j e ▸ z)
    exact ⟨hi, b', (update_of_ne (by omega) _ m.phases).trans v, y⟩
variable {w : Want G → ℕ} {a p d k u e f g : ℕ} {i : Party G} (h : Rates i w o a p d k t c s u e f g) (hG : G.Ok) {D : Form G V} {l : Shares G} {b : Proc G}
theorem pay_want (x : Want G) {n} (h : w x ≤ n) : Pay w (want x) n fun _ => True := .ask x id h fun _ => trivial
theorem signers_in (t : Task G) : t.signers ⊆ t.parties := by
  unfold Task.signers; split
  exacts [filter_subset .., empty_subset _]
theorem holders_in (t : Task G) : t.holders ⊆ t.parties := by
  unfold Task.holders; split
  · exact union_subset (signers_in _) fun j m => (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 m)))).1
  · exact Subset.refl _
theorem taggers_sub (t : Task G) (d) : taggers t d ⊆ t.parties := by unfold taggers; split_ifs; exacts [holders_in t, Subset.refl _]
theorem others_card (S : Finset (Party G)) (i) : (others S i).length ≤ #S := by rw [others, length_sort]; exact card_erase_le
theorem places_le (t : Task G) (i) : (places t i).length ≤ 64 := by
  unfold places; split_ifs; exacts [(List.length_filter_le ..).trans (by simp), Nat.zero_le _]
include hG in
theorem parties_le {t : Task G} (ht : t.Ok) : #t.parties ≤ 128 := (card_le_card ht.1).trans (Packed.card_on_le hG _)
include hG in
theorem partners_le {t : Task G} (ht : t.Ok) (i) : (partners t i).length ≤ 128 := (List.length_filter_le ..).trans ((others_card ..).trans (parties_le hG ht))
include hG in
theorem taggers_le {t : Task G} (ht : t.Ok) (d) : #(taggers t d) ≤ 128 := (card_le_card (taggers_sub t d)).trans (parties_le hG ht)
include hG in
theorem holders_le {t : Task G} (ht : t.Ok) : #t.holders ≤ 128 := (card_le_card (holders_in t)).trans (parties_le hG ht)
include hG in
theorem signers_le {t : Task G} (ht : t.Ok) : #t.signers ≤ 128 := (card_le_card (signers_in t)).trans (parties_le hG ht)
theorem sizeOf_le {t : Task G} {ts : List ℕ} (ht : #t.signers ≤ 128) (h : ts.length ≤ 32) (x : Step) : (sizeOf t ts x).1 ≤ 2 ^ 21 ∧ (sizeOf t ts x).2 ≤ 2 ^ 21 := by
  have (p : ℕ → Bool) : (ts.filter p).length ≤ 32 := (List.length_filter_le ..).trans h
  have big (p : ℕ → Bool) (a : ℕ) (u : a ≤ 2 ^ 16) : a * (ts.filter p).length ≤ 2 ^ 21 := (Nat.mul_le_mul u (this p)).trans (by norm_num)
  cases x <;> simp only [sizeOf]
  case w => omega
  case testValue => exact ⟨(this _).trans (by norm_num), big _ _ (by norm_num)⟩
  case accept => exact ⟨big _ _ (by norm_num), big _ _ (by omega)⟩
  case release => exact ⟨big _ _ (by norm_num), Nat.zero_le _⟩
  all_goals exact ⟨Nat.zero_le _, Nat.zero_le _⟩
theorem disclosure_le {x y : List Dig} (hx : x.length ≤ 64) (hy : y.length ≤ 128) : 48 + (disclosure x y).length ≤ 2 ^ 25 := by
  have (l : List Dig) : (l.flatMap List.ofFn).length = l.length * 64 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
  rw [disclosure, this, List.length_append]; omega
include h in
theorem pay_inner (hb : Calmed b.memory) (v old new j x) : Pay w (b.inner i D l v old new j x)
    (1024 * o + G.n * (2 * (k + p) + t + c)) fun y => Calmed y.2 ∧ Spares b.memory j x.isLeft y.2 := by
  refine Pay.up (n := 1024 * o + G.n * (2 * (k + p) + 0 + c) + (G.n * t + 0)) (Pay.bind (((pay_step (s := k + p) (t := 0) D.level i l v hb j x).both (leaves_step ..)).via fun y => ?_)
    fun y hy => ?_) (by ring_nf; omega)
  · rcases y with z | ⟨_, j, _ | _⟩ | _ | _
    exacts [pay_want _ (h.ora z), Pay.bind (pay_want _ (h.runKey ..)) fun _ _ => pay_want _ (h.streams ..),
      Pay.bind (pay_want _ (h.runKey ..)) fun _ _ => pay_want _ (h.streams ..), .ret trivial, pay_want _ (h.check ..)]
  · dsimp only; split
    · split_ifs
      exacts [Pay.bind (.each fun _ => pay_want _ (h.tag ..)) fun _ _ => .ret hy, .ret hy]
    · exact .ret hy
/-- What a step keeps of a process. -/
def Stays (i : Party G) (b : Proc G) (x : Input G V) (y : Option (Word G × Proc G)) : Prop := ∀ z ∈ y, z.2.Fit i ∧ z.2.t = b.t ∧
  ((x matches .first .. ∨ b.memory ≠ {} ∧ ∀ i, z.2.sown i = b.sown i) ∨ z.2.memory = {} ∧ z.1 = .nothing)
include h hG in
theorem pay_padded (hb : b.Fit i) (hi : i ∈ b.t.signers) (j) {r : Phase G} (v x next) (h₁ : (attemptsOf r).length ≤ 32)
    (h₂ : ∀ y z, MoulinHelped.Tame (next y z) ∧ Brief (attemptsOf r) x.step (next y z)) :
    Pay w (b.padded i j r v x next) (f + 0) fun y => ∀ z ∈ y, z.2.Fit i ∧ z.2.t = b.t ∧ ∀ i, z.2.sown i = b.sown i := by
  have hs := sizeOf_le (signers_le hG hb.1) h₁ x.step
  refine Pay.bind (pay_want _ (h.padded _ _ _ _ _ (signers_le hG hb.1) hi hs.1 hs.2)) fun _ _ => .ret fun z m => ?_
  cases m
  exact ⟨⟨hb.1, hb.2.1.set _ (fun κ m y z => by cases m; exact (h₂ y z).1) _, hb.2.2.put hi j _
    ⟨h₁, fun κ m x' m' y z => by cases m; cases m'; exact (h₂ y z).2⟩ fun _ e => update_of_ne e ..⟩, rfl, fun _ => rfl⟩
theorem pool_some {m : Memory G} {r q} (e : pool m = some (r, q)) : m.phases 0 = some r := by
  obtain ⟨x, u, v⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, v⟩ := Option.map_eq_some_iff.1 v
  cases v; exact u
include h hG in
theorem pay_take (hb : b.Fit i) (armed x) : Pay w (b.take i D l armed x) (rate G o a p d k t c s u e f g) (Stays i b x) := by
  have fit {j c m} (hy : Calmed m ∧ Spares b.memory j c m) (v : ∀ n, j = n + 1 → (b.quick n).isSome → c) : Calmed m ∧ Quick i b.t b.quick m :=
    ⟨hy.1, hb.2.2.spared hy.2 v⟩
  have fit₀ {c m} (hy : Calmed m ∧ Spares b.memory 0 c m) : Calmed m ∧ Quick i b.t b.quick m := fit hy nofun
  have no {n} : Pay w (pure none : Steps G _) n (Stays i b x) := .ret fun _ u => by cases u
  have busy (v : b.waits = true) : b.memory ≠ {} := fun e => by simp [Proc.waits, e] at v
  have nn : G.n * (2 * (k + p) + t + c) = 2 * (G.n * k) + 2 * (G.n * p) + G.n * t + G.n * c := by ring
  have rr : rate G o a p d k t c s u e f g = 1024 * o + 3 * a + (2 * (G.n * p) + 192 * p) + 2 * d + (2 * (G.n * k) + 128 * k) + G.n * t + G.n * c + s + u + 128 * e + f + g := by
    unfold rate; ring
  unfold Proc.take; split
  · exact no
  cases x with
  | first nonces list =>
    dsimp only; split_ifs
    swap; · exact no
    refine Pay.up (n := a + (a + (a + (1024 * o + G.n * (2 * (k + p) + t + c) + (d + (64 * p + (128 * (k + p) + 0))))))) ?_ (by omega)
    refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => ?_
    beta_reduce; split
    · exact .ret fun z m => by cases m; exact ⟨hb, rfl, .inl (.inl rfl)⟩
    refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (pay_want _ (h.hash _)) fun _ _ => ?_
    refine Pay.bind (pay_inner h (by exact hb.2.1) ..) fun y hy => Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => ?_
    refine Pay.bind (.mapM' _ (places_le ..) fun _ _ => pay_want _ (h.bindSeed ..)) fun _ _ => ?_
    refine Pay.bind (.mapM' _ (partners_le hG hb.1 _) fun _ _ => Pay.bind (pay_want _ (h.runKey ..)) fun _ _ => pay_want _ (h.bindKey ..)) fun _ _ => ?_
    exact .ret fun z m => by cases m; exact ⟨⟨hb.1, fit₀ hy⟩, rfl, .inl (.inl rfl)⟩
  | reply r handed tags sum list own =>
    dsimp only; split_ifs with v
    swap; · exact no
    have drop {n y} {b' : Proc G} (f : b'.Fit i) (e : b'.t = b.t) (e' : ∀ i, b'.sown i = b.sown i) :
        Pay w (b'.drop y) n (Stays i b (.reply (V := V) r handed tags sum list own)) := .ret fun z m => by cases m; exact ⟨f, e, .inl (.inr ⟨busy v, e'⟩)⟩
    refine Pay.up (n := a + (u + (a + ((d + 64 * p) + (1024 * o + G.n * (2 * (k + p) + t + c) + (d + s + a + f)))))) ?_ (by omega)
    refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => ?_
    beta_reduce; split
    · exact drop hb rfl fun _ => rfl
    have rest (z : Bool) : Pay w (if ¬ z = true ∨ r.request.1 ≠ [] then b.drop Word.nothing else do
        let th ← want (.hash (.view b.th r { list with of := only (taggers b.t b.depth) list }))
        let y ← b.inner i D l (← b.coins i r.sid) b.th th 0 (.inr (.reply r handed tags))
        let a := { b with th := th, past := r :: b.past, memory := y.2 }
        match y.1.1 with
        | .sent x => do
          let last := i ∉ a.t.holders ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D x (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => a.deposit i D)
        (a + ((d + 64 * p) + (1024 * o + G.n * (2 * (k + p) + t + c) + (d + s + a + f)))) (Stays i b (.reply (V := V) r handed tags sum list own)) := by
      split
      · exact drop hb rfl fun _ => rfl
      refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (P := fun _ => True) ?_ fun _ _ => Pay.bind (pay_inner h hb.2.1 ..) fun y hy => ?_
      · unfold Proc.coins; split_ifs
        exacts [Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => .map _ (.each fun _ => .map _ (pay_want _ (h.dither ..))), .ret trivial]
      dsimp only; split
      · refine Pay.up (n := d + (s + 0)) (Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => Pay.bind (pay_want _ (h.close _ _ _ _ _ (taggers_le hG hb.1 _) ?_)) fun _ _ =>
          .ret fun z m => by cases m; exact ⟨⟨hb.1, fit₀ hy⟩, rfl, .inl (.inr ⟨busy v, fun _ => rfl⟩)⟩) (by omega)
        rw [Proc.bytes, List.length_ofFn]; exact D.wire.fits ..
      · exact drop (by exact ⟨hb.1, fit₀ hy⟩) rfl fun _ => rfl
      · unfold Proc.deposit; split
        swap; · exact drop (by exact ⟨hb.1, fit₀ hy⟩) rfl fun _ => rfl
        rename_i q
        refine Pay.up (n := a + (f + (s + 0))) (Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (pay_want _ (h.deposit _ _ _ (holders_le hG hb.1))) fun _ _ =>
          Pay.bind (pay_want _ (h.close _ _ _ _ _ (taggers_le hG hb.1 _) ?_)) fun _ _ => .ret fun z m => ?_) (by omega)
        · rw [Proc.bytes, List.length_ofFn]; exact D.wire.fits ..
        · cases m
          exact ⟨⟨hb.1, hy.1.set 0 (by have := hy.1 0 _ (pool_some q); exact this) _, (fit₀ hy).2.zero _ _⟩, rfl, .inl (.inr ⟨busy v, fun _ => rfl⟩)⟩
    split
    · exact Pay.bind (P := fun _ => True) (.ret trivial) fun z _ => rest z
    · refine Pay.bind (P := fun _ => True) ?_ fun z _ => rest z
      cases sum
      exacts [.ret trivial, pay_want _ (h.due _ _ _ (taggers_le hG hb.1 _))]
  | handed marks =>
    dsimp only; split_ifs with v
    swap; · exact no
    refine Pay.up (n := 128 * e + 0) ?_ (by omega)
    exact Pay.bind (.mapM' _ ((others_card ..).trans (taggers_le hG hb.1 _)) fun _ _ => pay_want _ (h.expects ..)) fun _ _ =>
      .ret fun z m => by cases m; exact ⟨hb, rfl, .inl (.inr ⟨busy v.1, fun _ => rfl⟩)⟩
  | stop =>
    dsimp only; split_ifs with v
    swap; · exact no
    unfold Proc.stop; split_ifs
    · exact no
    refine Pay.up (n := d + (128 * k + (s + 0))) ?_ (by omega)
    exact Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => Pay.bind (.mapM' _ (partners_le hG hb.1 _) fun _ _ => pay_want _ (h.runKey ..)) fun y hy =>
      Pay.bind (pay_want _ (h.close _ _ _ _ _ (parties_le hG hb.1) (disclosure_le (by simpa using places_le ..) hy))) fun _ _ =>
      .ret fun z m => by cases m; exact ⟨hb, rfl, .inl (.inr ⟨busy v, fun _ => rfl⟩)⟩
  | sign j r =>
    dsimp only; split_ifs with v
    swap; · exact no
    have : b.memory ≠ {} := fun e => by simp [ready, e] at v
    unfold Proc.sign; split
    swap; · exact no
    refine Pay.up (n := a + (1024 * o + G.n * (2 * (k + p) + t + c) + 0)) ?_ (by omega)
    refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (pay_inner h hb.2.1 ..) fun y hy => .ret fun z m => ?_
    split_ifs at m <;> cases m
    exact ⟨⟨hb.1, fit hy fun _ _ _ => rfl⟩, rfl, .inl (.inr ⟨this, fun _ => rfl⟩)⟩
  | online j x tags =>
    dsimp only; split_ifs with v
    swap; · exact no
    unfold Proc.online; split
    swap; · exact no
    rename_i q
    have : b.memory ≠ {} := fun e => by simp [e] at q
    split
    swap; · exact no
    refine Pay.up (n := a + (1024 * o + G.n * (2 * (k + p) + t + c) + 0)) ?_ (by omega)
    exact Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (pay_inner h hb.2.1 ..) fun y hy =>
      .ret fun z m => by cases m; exact ⟨⟨hb.1, fit hy fun n e z => by cases e; simp_all⟩, rfl, .inl (.inr ⟨this, fun _ => rfl⟩)⟩
  | drop =>
    dsimp only; split_ifs
    swap; · exact no
    refine .ret fun z m => ?_
    cases m
    by_cases v : b.memory = {}
    exacts [⟨hb, rfl, .inr ⟨v, rfl⟩⟩, ⟨hb, rfl, .inl (.inr ⟨v, fun _ => rfl⟩)⟩]
  | spoil j =>
    refine .ret fun z m => ?_
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 m
    exact ⟨hb, rfl, .inl (.inr ⟨fun e => by simp [e] at q, fun _ => rfl⟩)⟩
  | pass => exact no
  | fast j r =>
    dsimp only; split_ifs with v
    swap; · exact no
    unfold Proc.fast; split
    swap; · exact no
    rename_i ts r₀ q z
    have z₀ := pool_some (Prod.mk.inj z).2
    have : b.memory ≠ {} := fun e => by simp [e] at z₀
    split_ifs with fr
    swap; · exact no
    refine Pay.up (n := a + (1024 * o + (f + 0))) ?_ (by omega)
    refine Pay.bind (pay_want _ (h.hash _)) fun th _ => Pay.bind ((pay_scale ((pay_asked _ 1024 (fine_map (Fast.Top.calm_short ..))).both
      (brief_asked ((brief_fast _ _ _ ts _ .other).map _)))).via fun z => pay_want _ (h.ora z)) fun y hy => ?_
    beta_reduce; split
    swap; · exact no
    have at' {x y z u v w : _} : attemptsOf (G := G) ⟨i, ⟨x, { request := (ts, r.msg), fast := true } :: y⟩, z, u, v, w⟩ = ts := by
      simp [attemptsOf, fr.2.2.2.1]
    refine (pay_padded h hG (by exact ⟨hb.1, hb.2.1.set 0 (by have := hb.2.1 0 _ z₀; exact this) _, hb.2.2.zero _ _⟩) (by exact v.1) j _ _ _
      (by rw [at']; exact fr.2.2.2.2.1) fun y z => ⟨hy.1 y z, by rw [at']; exact hy.2.2 y z⟩).mono le_rfl fun y u z m => ?_
    exact ⟨(u z m).1, (u z m).2.1, .inl (.inr ⟨this, (u z m).2.2⟩)⟩
  | sum j y =>
    dsimp only; unfold Proc.sum; split
    swap; · exact no
    rename_i r m _ q z
    obtain ⟨z₁, z₂, -⟩ : b.memory.phases (j + 1) = some r ∧ b.quick j = some m ∧ pool b.memory = _ := by simpa using z
    have : b.memory ≠ {} := fun e => by simp [e] at z₁
    obtain ⟨hi, r', e', sh⟩ := hb.2.2.2 j (by simp [z₂])
    cases z₁.symm.trans e'
    split
    swap; · exact no
    rename_i next x _ z'
    obtain ⟨w₁, w₂⟩ := Prod.mk.inj z'
    have at' {x z u v w : _} {y : Vals} : attemptsOf (G := G) ⟨x, ⟨z, { sum := y } :: r.transcript.past⟩, u, v, none, w⟩ = attemptsOf r := by simp [attemptsOf]
    have ends {n y₁ y₂} : Pay w (pure (some (y₁, { b with memory.phases := update b.memory.phases (j + 1) (some
        { r with transcript := ⟨r.transcript.task, { sum := y₂ } :: r.transcript.past⟩, wait := none }) })) : Steps G _) n (Stays i b (.sum (V := V) j y)) :=
      .ret fun z m => by
        cases m
        exact ⟨⟨hb.1, hb.2.1.set _ (fun _ u => by cases u) _, hb.2.2.put hi j _ ⟨by rw [at']; exact sh.1, fun _ u => by cases u⟩ fun _ _ => rfl⟩, rfl, .inl (.inr ⟨this, fun _ => rfl⟩)⟩
    refine Pay.up (n := 1024 * o + (g + (a + (f + 0)))) ?_ (by omega)
    refine Pay.bind ((pay_scale ((pay_asked _ 1024 (hb.2.1 _ _ z₁ _ w₁ _ _)).both (brief_asked (sh.2 _ w₁ x.step (by simp [w₂]) _ _)))).via
      fun z => pay_want _ (h.ora z)) fun y' hy => ?_
    beta_reduce; split
    swap; · exact ends
    rename_i x' next'
    have rest (ok : Bool) {th y₁ y₂} : Pay w (if ¬ ok = true then pure (some (y₁, { b with memory.phases := update b.memory.phases (j + 1) (some
          { r with transcript := ⟨r.transcript.task, { sum := y₂ } :: r.transcript.past⟩, wait := none }) })) else do
        b.padded i j { r with transcript := ⟨r.transcript.task, { sum := y₂ } :: r.transcript.past⟩, wait := none } (← want (.hash th)) x' next')
        (a + (f + 0)) (Stays i b (.sum (V := V) j y)) := by
      split
      · exact ends
      exact Pay.bind (pay_want _ (h.hash _)) fun _ _ => (pay_padded h hG hb hi j _ _ _ (by rw [at']; exact sh.1) fun y z => ⟨hy.1 y z, by rw [at']; exact hy.2.2 y z⟩).mono le_rfl
        fun _ u z m => ⟨(u z m).1, (u z m).2.1, .inl (.inr ⟨this, (u z m).2.2⟩)⟩
    dsimp only
    refine (fun {c : Prop} [Decidable c] {x y : Steps G _} {n P} (u : c → Pay w x n P) (v : Pay w y n P) => (by split_ifs; exacts [u ‹_›, v] : Pay w (if c then x else y) n P))
      (fun rel => ?_) (Pay.bind (P := fun _ => True) (.ret trivial) fun ok _ => rest ok)
    obtain ⟨v, e, ne⟩ := hy.2.1 (by revert rel; cases x'.step <;> simp)
    refine Pay.bind (pay_want _ (h.verdict _ _ _ _ _ (signers_le hG hb.1) hi (sizeOf_le (signers_le hG hb.1) sh.1 _).2 ?_)) fun ok _ => rest ok
    rw [e]; exact Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil ne)
include h in
theorem pay_reads (y) : Pay w (b.reads i D l y) a fun _ => True := by
  cases y with
  | reply y =>
    rw [Proc.reads]; dsimp only; split_ifs
    all_goals first | exact Pay.bind (m := 0) (pay_want _ (h.audit ..)) fun _ _ => True.intro | exact True.intro
  | _ => exact .ret trivial
/-- What a step keeps of a desk: each process is fit, and it is new, a copy, unchanged, or the result of this input. -/
def Desk.After (d : Desk G V) (i : Party G) (x : Command (types G V) ⊕ Order G V) (d' : Desk G V) : Prop := ∀ p, ∀ a' ∈ d'.procs p, a'.Fit i ∧
  (a'.memory = {} ∨ (∃ q, d.procs q = some a') ∧ (∀ z, x = .inr (.give p z) → d.procs p = some a') ∨
    ∃ z a, x = .inr (.give p z) ∧ d.procs p = some a ∧ a'.t = a.t ∧ (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i))
include h hG in
theorem pay_desk {q : Desk G V} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit i) (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay w (q.step i D l x) (rate G o a p d k t c s u e f g) fun y => q.After i x y.2 ∧
    ∀ p z, x = .inr (.give p z) → y.1.1 = .nothing ∨ ∃ a a', q.procs p = some a ∧ y.2.procs p = some a' ∧
      (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i) := by
  have same {x : Command (types G V) ⊕ Order G V} : q.After i x q := fun p a m => ⟨hq p a m, .inr (.inl ⟨⟨p, m⟩, fun _ _ => m⟩)⟩
  have put {x : Command (types G V) ⊕ Order G V} {p y} (hy : ∀ a' ∈ y, a'.Fit i ∧ (a'.memory = {} ∨ (∃ r, q.procs r = some a') ∧ (∀ z, x = .inr (.give p z) → q.procs p = some a') ∨
      ∃ z a, x = .inr (.give p z) ∧ q.procs p = some a ∧ a'.t = a.t ∧ (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i))) :
      q.After i x { q with procs := update q.procs p y } := fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hy a m
    · simp only [update_of_ne e] at m; exact same p' a m
  rcases x with x | ⟨p', τ, z, parts⟩ | ⟨p', p''⟩ | ⟨p', z⟩ | ⟨p', y⟩
  · cases x <;> exact .ret ⟨same, nofun⟩
  · rw [Desk.step]; split_ifs with v
    swap; · exact .ret ⟨same, nofun⟩
    exact Pay.map _ ((pay_want _ (h.nonce _)).mono (by unfold rate; omega) fun _ _ => ⟨put fun a m => by cases m; exact ⟨⟨v.2.1.1, nofun, v.2.1.2.1, nofun⟩, .inl rfl⟩, nofun⟩)
  · rw [Desk.step]; refine .ret ⟨?_, nofun⟩; dsimp only; split_ifs
    exacts [put fun a m => ⟨hq _ a m, .inr (.inl ⟨⟨_, m⟩, nofun⟩)⟩, same]
  · rw [Desk.step, Desk.give]; split
    swap; · exact .ret ⟨same, fun _ _ _ => .inl rfl⟩
    rename_i b e
    refine Pay.bind (m := 0) (pay_take h hG (hq _ _ e) ..) fun y hy => ?_
    rcases y with _ | ⟨y, b'⟩
    · exact .ret ⟨same, fun _ _ _ => .inl rfl⟩
    obtain ⟨f, v, v' | v'⟩ := hy _ rfl
    · exact .ret ⟨put fun a m => by cases m; exact ⟨f, .inr (.inr ⟨z, b, rfl, e, v, v'⟩)⟩, fun _ _ m => by cases m; exact .inr ⟨b, _, e, update_self .., v'⟩⟩
    · exact .ret ⟨put fun a m => by cases m; exact ⟨f, .inl v'.1⟩, fun _ _ _ => .inl v'.2⟩
  · exact (nf _ _ rfl).elim
theorem erase_keeps {q : Desk G V} {P : ℕ → Proc G → Prop} (hq : ∀ p, ∀ a ∈ q.procs p, P p a) (u : ∀ p a, P p a → P p { a with live := false }) (p') :
    ∀ p, ∀ a ∈ (q.erase p').procs p, P p a := fun p a m => by
  by_cases e : p = p'
  · subst e; simp only [Desk.erase, update_self] at m
    obtain ⟨a₀, m₀, rfl⟩ := Option.map_eq_some_iff.1 m
    exact u _ _ (hq _ _ m₀)
  · simp only [Desk.erase, update_of_ne e] at m; exact hq p a m
include h hG in
theorem pay_desk_fit {q : Desk G V} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit i) (x) : Pay w (q.step i D l x) (rate G o a p d k t c s u e f g + a)
    fun y => ∀ p, ∀ a ∈ y.2.procs p, a.Fit i := by
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · exact (pay_desk h hG hq x nf).mono (Nat.le_add_right ..) fun y hy p a m => (hy.1 p a m).1
  simp only [not_forall, not_not] at nf
  obtain ⟨p', y, rfl⟩ := nf
  rw [Desk.step]
  refine Pay.up (n := a + (rate G o a p d k t c s u e f g + 0)) (Pay.bind (P := fun _ => True) ?_ fun z _ =>
    Pay.bind (pay_desk (D := D) (l := l) h hG hq (.inr (.give p' z)) nofun) fun y hy => .ret ?_) (by omega)
  · cases q.procs p'
    exacts [.ret trivial, pay_reads h y]
  · dsimp only; split
    exacts [erase_keeps (P := fun _ a => a.Fit i) (fun p a m => (hy.1 p a m).1) (fun _ _ u => u) _, fun p a m => (hy.1 p a m).1]
end MoulinHelped.Sealed.OnBytes
