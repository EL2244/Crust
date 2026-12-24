import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsPay
import MoulinMajority.Adaptive.Static.Proof.TopCallsState
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeBounds
/-! # The calls of one step of a machine -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β O Q : Type} {R : Q → Type}

/-! ## The inner step -/
/-- Each phase that waits goes on with at most 1024 calls of oracles up to its next message. -/
def Calmed (m : Memory G) : Prop := ∀ k, ∀ a ∈ m.phases k, ∀ κ ∈ a.wait, ∀ r l, Adaptive.Tame (κ r l)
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
    match q with | .send _ k => ∀ r l, Adaptive.Tame (k r l) | _ => True := by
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
theorem pay_proceed (τ : Task G) (a : Phase G) {p} (h : Adaptive.Tame p) (e : a.wait = none) : Pay (Need.w o s t c) (proceed τ a p) (1024 * o + G.n * t)
    fun y => ∀ κ ∈ y.2.wait, ∀ r l, Adaptive.Tame (κ r l) := by
  have scale {p : X (PostCommit G (Option ReadyBatch))} {n P} (h : Pay (fun _ => 1) p n P) : Pay (fun _ => o) p (n * o) P := by
    induction p generalizing n with
    | ret => exact h
    | draw q k ih => exact fun b hb => ih b (h b hb)
    | ask x k ih => exact ⟨by have := h.1; dsimp only at *; nlinarith, fun r => (ih r (h.2 r)).up (by simp [Nat.sub_mul])⟩
  refine Pay.bind ((scale (pay_asked p 1024 h)).via fun z => .ask (Need.ora z) id le_rfl fun _ => trivial) fun q hq => (pay_send ..).mono le_rfl fun y u κ m => ?_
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
theorem Calmed.set {m : Memory G} (h : Calmed m) (k) {a : Phase G} (u : ∀ κ ∈ a.wait, ∀ r l, Adaptive.Tame (κ r l)) (b) :
    Calmed ⟨b, update m.phases k (some a)⟩ := fun j x e => by
  by_cases v : j = k
  · subst v; simp only [update_self] at e; cases e; exact u
  · simp only [update_of_ne v] at e; exact h j x e
theorem pay_step (level) (i : Party G) (l v) {m : Memory G} (h : Calmed m) (k) (x : Command (types G V) ⊕ In G) :
    Pay (Need.w o s t c) (Sessions.step level i l v m k x) (1024 * o + G.n * (2 * s + t + c)) fun y => Calmed y.2 := by
  let _ : Bad := ⟨fun _ => False⟩
  have idle' : Pay (Need.w o s t c) (idle m) (1024 * o + G.n * (2 * s + t + c)) fun y => Calmed y.2 := .ret h
  have nn : G.n * (2 * s + t + c) = G.n * (2 * s) + G.n * t + G.n * c := by ring
  unfold Sessions.step; split
  · unfold Sessions.begin; split_ifs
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
structure Rates (w : Want G → ℕ) (o a p d k t c s u e : ℕ) : Prop where
  (ora : ∀ z, w (.ora z) ≤ o) (hash : ∀ x, w (.hash x) ≤ a) (streams : ∀ y i j, w (.pub (.streams y i j)) ≤ p)
  (bindKey : ∀ y r q, w (.pub (.bindKey y r q)) ≤ p) (bindSeed : ∀ y n i c, w (.pub (.bindSeed y n i c)) ≤ p)
  (dither : ∀ y r z i c, w (.pub (.dither y r z i c)) ≤ p) (audit : ∀ r y, w (.pub (.audit r y)) ≤ a) (nonce : ∀ x, w (.nonce x) ≤ d) (seeds : ∀ x v, w (.seeds x v) ≤ d)
  (runKey : ∀ j r, w (.runKey j r) ≤ k) (tag : ∀ j v x, w (.tag j v x) ≤ t) (check : ∀ j v x y, w (.check j v x y) ≤ c)
  close : ∀ l v S last m, #S ≤ 128 → 48 + m.length ≤ 2 ^ 25 → w (.close l v S last m) ≤ s
  (due : ∀ v S y, #S ≤ 128 → w (.due v S y) ≤ u) (expects : ∀ v j y, w (.expects v j y) ≤ e)
/-- The weight of one step. -/
def rate (G : Setup) (o a p d k t c s u e : ℕ) : ℕ :=
  1024 * o + 3 * a + (2 * G.n + 192) * p + 2 * d + (2 * G.n + 128) * k + G.n * t + G.n * c + s + u + 128 * e
def Proc.Fit (a : Proc G) : Prop := a.t.Ok ∧ Calmed a.memory
variable {w : Want G → ℕ} {a p d k u e : ℕ} (h : Rates w o a p d k t c s u e) (hG : G.Fit) {D : Form G V} {i : Party G} {l : Shares G} {b : Proc G}
theorem pay_want (x : Want G) {n} (h : w x ≤ n) : Pay w (want x) n fun _ => True := .ask x id h fun _ => trivial
theorem signers_in (t : Task G) : t.signers ⊆ t.parties := by
  unfold Task.signers; split
  · exact fun j m => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 m))
  · exact Subset.refl _
theorem taggers_sub (t : Task G) (d) : taggers t d ⊆ t.parties := by unfold taggers; split_ifs; exacts [signers_in t, Subset.refl _]
theorem others_card (S : Finset (Party G)) (i) : (others S i).length ≤ #S := by rw [others, length_sort]; exact card_erase_le
theorem places_le (t : Task G) (i) : (places t i).length ≤ 64 := by
  unfold places; split_ifs; exacts [(List.length_filter_le ..).trans (by simp), Nat.zero_le _]
include hG in
theorem parties_le {t : Task G} (ht : t.Ok) : #t.parties ≤ 128 := (card_le_card ht.1).trans (@Packed.card_on_le (Bad.of (G := G) ∅) G hG _)
include hG in
theorem partners_le {t : Task G} (ht : t.Ok) (i) : (partners t i).length ≤ 128 := (List.length_filter_le ..).trans ((others_card ..).trans (parties_le hG ht))
include hG in
theorem taggers_le {t : Task G} (ht : t.Ok) (d) : #(taggers t d) ≤ 128 := (card_le_card (taggers_sub t d)).trans (parties_le hG ht)
theorem disclosure_le {x y : List Dig} (hx : x.length ≤ 64) (hy : y.length ≤ 128) : 48 + (disclosure x y).length ≤ 2 ^ 25 := by
  have (l : List Dig) : (l.flatMap List.ofFn).length = l.length * 64 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
  rw [disclosure, this, List.length_append]; omega
include h in
theorem pay_inner (hb : Calmed b.memory) (v old new j x) : Pay w (b.inner i D l v old new j x)
    (1024 * o + G.n * (2 * (k + p) + t + c)) fun y => Calmed y.2 := by
  refine Pay.up (n := 1024 * o + G.n * (2 * (k + p) + 0 + c) + (G.n * t + 0)) (Pay.bind ((pay_step (s := k + p) (t := 0) D.level i l v hb j x).via fun y => ?_)
    fun y hy => ?_) (by ring_nf; omega)
  · rcases y with z | ⟨_, j, _ | _⟩ | _ | _
    exacts [pay_want _ (h.ora z), Pay.bind (pay_want _ (h.runKey ..)) fun _ _ => pay_want _ (h.streams ..),
      Pay.bind (pay_want _ (h.runKey ..)) fun _ _ => pay_want _ (h.streams ..), .ret trivial, pay_want _ (h.check ..)]
  · dsimp only; split
    · split_ifs
      exacts [Pay.bind (.each fun _ => pay_want _ (h.tag ..)) fun _ _ => .ret hy, .ret hy]
    · exact .ret hy
/-- What a step keeps of a process. -/
def Stays (b : Proc G) (x : Input G V) (y : Option (Word G × Proc G)) : Prop := ∀ z ∈ y, z.2.Fit ∧ z.2.t = b.t ∧
  ((x matches .first .. ∨ b.memory ≠ {} ∧ ∀ i, z.2.sown i = b.sown i) ∨ z.2.memory = {} ∧ z.1 = .nothing)
include h hG in
theorem pay_take (hb : b.Fit) (armed x) : Pay w (b.take i D l armed x) (rate G o a p d k t c s u e) (Stays b x) := by
  have no {n} : Pay w (pure none : Steps G _) n (Stays b x) := .ret fun _ u => by cases u
  have busy (v : b.waits = true) : b.memory ≠ {} := fun e => by simp [Proc.waits, e] at v
  have nn : G.n * (2 * (k + p) + t + c) = 2 * (G.n * k) + 2 * (G.n * p) + G.n * t + G.n * c := by ring
  have rr : rate G o a p d k t c s u e = 1024 * o + 3 * a + (2 * (G.n * p) + 192 * p) + 2 * d + (2 * (G.n * k) + 128 * k) + G.n * t + G.n * c + s + u + 128 * e := by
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
    refine Pay.bind (pay_inner h (by exact hb.2) ..) fun y hy => Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => ?_
    refine Pay.bind (.mapM' _ (places_le ..) fun _ _ => pay_want _ (h.bindSeed ..)) fun _ _ => ?_
    refine Pay.bind (.mapM' _ (partners_le hG hb.1 _) fun _ _ => Pay.bind (pay_want _ (h.runKey ..)) fun _ _ => pay_want _ (h.bindKey ..)) fun _ _ => ?_
    exact .ret fun z m => by cases m; exact ⟨⟨hb.1, hy⟩, rfl, .inl (.inl rfl)⟩
  | reply r handed tags sum list own =>
    dsimp only; split_ifs with v
    swap; · exact no
    have drop {n y} {b' : Proc G} (f : b'.Fit) (e : b'.t = b.t) (e' : ∀ i, b'.sown i = b.sown i) :
        Pay w (b'.drop y) n (Stays b (.reply (V := V) r handed tags sum list own)) := .ret fun z m => by cases m; exact ⟨f, e, .inl (.inr ⟨busy v, e'⟩)⟩
    refine Pay.up (n := a + (u + (a + ((d + 64 * p) + (1024 * o + G.n * (2 * (k + p) + t + c) + (d + (s + 0))))))) ?_ (by omega)
    refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => ?_
    beta_reduce; split
    · exact drop hb rfl fun _ => rfl
    have rest (z : Bool) : Pay w (if ¬ z = true ∨ r.request.1 ≠ [] then b.drop Word.nothing else do
        let th ← want (.hash (.view b.th r { list with of := only (taggers b.t b.depth) list }))
        let y ← b.inner i D l (← b.coins i r.sid) b.th th 0 (.inr (.reply r handed tags))
        let a := { b with th := th, past := r :: b.past, memory := y.2 }
        match y.1.1 with
        | .sent x => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D x (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing)
        (a + ((d + 64 * p) + (1024 * o + G.n * (2 * (k + p) + t + c) + (d + (s + 0))))) (Stays b (.reply (V := V) r handed tags sum list own)) := by
      split
      · exact drop hb rfl fun _ => rfl
      refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (P := fun _ => True) ?_ fun _ _ => Pay.bind (pay_inner h hb.2 ..) fun y hy => ?_
      · unfold Proc.coins; split_ifs
        exacts [Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => .map _ (.each fun _ => .map _ (pay_want _ (h.dither ..))), .ret trivial]
      dsimp only; split
      · refine Pay.bind (pay_want _ (h.seeds ..)) fun _ _ => Pay.bind (pay_want _ (h.close _ _ _ _ _ (taggers_le hG hb.1 _) ?_)) fun _ _ =>
          .ret fun z m => by cases m; exact ⟨⟨hb.1, hy⟩, rfl, .inl (.inr ⟨busy v, fun _ => rfl⟩)⟩
        rw [Proc.bytes, List.length_ofFn]; exact D.wire.fits ..
      · exact drop (by exact ⟨hb.1, hy⟩) rfl fun _ => rfl
      · split_ifs
        exacts [.ret fun z m => by cases m; exact ⟨⟨hb.1, hy⟩, rfl, .inl (.inr ⟨busy v, fun _ => rfl⟩)⟩, drop (by exact ⟨hb.1, hy⟩) rfl fun _ => rfl]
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
    refine Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (pay_inner h hb.2 ..) fun y hy => .ret fun z m => ?_
    split_ifs at m <;> cases m
    exact ⟨⟨hb.1, hy⟩, rfl, .inl (.inr ⟨this, fun _ => rfl⟩)⟩
  | online j x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact no
    rename_i q
    have : b.memory ≠ {} := fun e => by simp [e] at q
    split
    swap; · exact no
    refine Pay.up (n := a + (1024 * o + G.n * (2 * (k + p) + t + c) + 0)) ?_ (by omega)
    exact Pay.bind (pay_want _ (h.hash _)) fun _ _ => Pay.bind (pay_inner h hb.2 ..) fun y hy =>
      .ret fun z m => by cases m; exact ⟨⟨hb.1, hy⟩, rfl, .inl (.inr ⟨this, fun _ => rfl⟩)⟩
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
    exact ⟨⟨hb.1, hb.2.set _ (fun _ u => by cases u) _⟩, rfl, .inl (.inr ⟨fun e => by simp [e] at q, fun _ => rfl⟩)⟩
  | pass => exact no
include h in
theorem pay_reads (y) : Pay w (b.reads i D l y) a fun _ => True := by
  cases y with
  | reply y =>
    rw [Proc.reads]; dsimp only; split_ifs
    all_goals first | exact Pay.bind (m := 0) (pay_want _ (h.audit ..)) fun _ _ => True.intro | exact True.intro
  | _ => exact .ret trivial
/-- What a step keeps of a desk: each process is fit, and it is new, a copy, unchanged, or the result of this input. -/
def Desk.After (d : Desk G V) (x : Command (types G V) ⊕ Order G V) (d' : Desk G V) : Prop := ∀ p, ∀ a' ∈ d'.procs p, a'.Fit ∧
  (a'.memory = {} ∨ (∃ q, d.procs q = some a') ∧ (∀ z, x = .inr (.give p z) → d.procs p = some a') ∨
    ∃ z a, x = .inr (.give p z) ∧ d.procs p = some a ∧ a'.t = a.t ∧ (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i))
include h hG in
theorem pay_desk {q : Desk G V} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit) (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay w (q.step i D l x) (rate G o a p d k t c s u e) fun y => q.After x y.2 ∧
    ∀ p z, x = .inr (.give p z) → y.1.1 = .nothing ∨ ∃ a a', q.procs p = some a ∧ y.2.procs p = some a' ∧
      (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i) := by
  have same {x : Command (types G V) ⊕ Order G V} : q.After x q := fun p a m => ⟨hq p a m, .inr (.inl ⟨⟨p, m⟩, fun _ _ => m⟩)⟩
  have put {x : Command (types G V) ⊕ Order G V} {p y} (hy : ∀ a' ∈ y, a'.Fit ∧ (a'.memory = {} ∨ (∃ r, q.procs r = some a') ∧ (∀ z, x = .inr (.give p z) → q.procs p = some a') ∨
      ∃ z a, x = .inr (.give p z) ∧ q.procs p = some a ∧ a'.t = a.t ∧ (z matches .first .. ∨ a.memory ≠ {} ∧ ∀ i, a'.sown i = a.sown i))) :
      q.After x { q with procs := update q.procs p y } := fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hy a m
    · simp only [update_of_ne e] at m; exact same p' a m
  rcases x with x | ⟨p', τ, z, parts⟩ | ⟨p', p''⟩ | ⟨p', z⟩ | ⟨p', y⟩
  · cases x <;> exact .ret ⟨same, nofun⟩
  · rw [Desk.step]; split_ifs with v
    swap; · exact .ret ⟨same, nofun⟩
    exact Pay.map _ ((pay_want _ (h.nonce _)).mono (by unfold rate; omega) fun _ _ => ⟨put fun a m => by cases m; exact ⟨⟨v.2.1.1, nofun⟩, .inl rfl⟩, nofun⟩)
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
include h hG in
theorem pay_desk_fit {q : Desk G V} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit) (x) : Pay w (q.step i D l x) (rate G o a p d k t c s u e + a)
    fun y => ∀ p, ∀ a ∈ y.2.procs p, a.Fit := by
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · exact (pay_desk h hG hq x nf).mono (Nat.le_add_right ..) fun y hy p a m => (hy.1 p a m).1
  simp only [not_forall, not_not] at nf
  obtain ⟨p', y, rfl⟩ := nf
  rw [Desk.step]
  refine Pay.up (n := a + (rate G o a p d k t c s u e + 0)) (Pay.bind (P := fun _ => True) ?_ fun z _ =>
    Pay.bind (pay_desk (D := D) (i := i) (l := l) h hG hq (.inr (.give p' z)) nofun) fun y hy => .ret fun p a m => (hy.1 p a m).1) (by omega)
  cases q.procs p'
  exacts [.ret trivial, pay_reads h y]
end MoulinMajority.Adaptive.Sealed.OnBytes
