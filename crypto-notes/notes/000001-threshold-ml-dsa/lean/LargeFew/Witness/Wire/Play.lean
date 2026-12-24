import LargeFew.Witness.Wire.Controls
import LargeFew.Witness.Plays.Stock
import LargeFew.Proof.Wire.Sampled.Early
import LargeTables.Proof.Wire.Numbers
import Common.Tools.GaussMass

/-! # Players on messages under fixed functions, up to the hand-off -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh LargeFew.Wire.Ends
open LargeFew.Wire.Sampling LargeFew.Plays
open MoulinTables (Name KeyTest Item)
variable {p : Profile} {R : Rings p} {α β : Type}

def play (x : Move R) : Player R x.Reply := call (R := Ans R) (.inr x)
def hashing (z : Bytes) : Player R Out := call (R := Ans R) (.inl z)
/-- f for each member of S, in order, and d for all others. -/
def all {n : ℕ} (S : Finset (Fin n)) (d : α) (f : Fin n → Player R α) : Player R (Fin n → α) := each n fun i => if i ∈ S then f i else pure d
variable (H : Bytes → Out) (G : Outer R) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (key : Key)
/-- The run of the game on messages, with H for the hash and G for the tables. -/
def played (A : Player R α) (W : Desk R) : PMF (α × Desk R) := fixed G (A.serve (wired H C C' Cs Q key) W)
/-- Some end of the run meets P. -/
def Reach (P : α → Desk R → Prop) (A : Player R α) (W : Desk R) : Prop := ∃ r ∈ (played H G C C' Cs Q key A W).support, P r.1 r.2
abbrev fx (c : Hashed R α) : PMF α := fixed G (hashed H c)
variable {H G C C' Cs Q key} {P : β → Desk R → Prop} {W : Desk R}
theorem Reach.mono {P' : β → Desk R → Prop} {A} (h : Reach H G C C' Cs Q key P A W) (i : ∀ a W, P a W → P' a W) : Reach H G C C' Cs Q key P' A W :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem reach_pure {a : β} (h : P a W) : Reach H G C C' Cs Q key P (pure a) W := ⟨(a, W), (PMF.mem_support_pure_iff ..).2 rfl, h⟩
theorem reach_bind {A : Player R α} {f : α → Player R β} (h : Reach H G C C' Cs Q key (fun a W' => Reach H G C C' Cs Q key P (f a) W') A W) :
    Reach H G C C' Cs Q key P (A >>= f) W := by
  obtain ⟨y, hy, r, hr, h⟩ := h
  exact ⟨r, by rw [played, serve_seq, fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr⟩, h⟩
theorem reach_map {A : Player R α} {f : α → β} (h : Reach H G C C' Cs Q key (fun a W' => P (f a) W') A W) : Reach H G C C' Cs Q key P (f <$> A) W := by
  rw [← bind_pure_comp]; exact reach_bind (h.mono fun _ _ => reach_pure)
theorem reach_play {x : Move R} {P : x.Reply → Desk R → Prop} (h : ∃ r ∈ (fx H G (move C C' Cs Q key x W)).support, P r.1 r.2) : Reach H G C C' Cs Q key P (play x) W := by
  rw [Reach, played, play, serve_call]; exact h
theorem reach_gives {x : Move R} {P : x.Reply → Desk R → Prop} {r} (e : fx H G (move C C' Cs Q key x W) = .pure r) (h : P r.1 r.2) : Reach H G C C' Cs Q key P (play x) W :=
  reach_play ⟨r, e ▸ (PMF.mem_support_pure_iff ..).2 rfl, h⟩
/-- Code that calls the hash alone. -/
theorem reach_hash {c : Common.P β} {a : β} (e : fixed (V := fun _ => Out) H c = .pure a) (h : P a W) : Reach H G C C' Cs Q key P (c.via hashing) W := by
  refine ⟨(a, W), ?_, h⟩
  have : played H G C C' Cs Q key (c.via hashing) W = (fixed (V := fun _ => Out) H c).map (·, W) := by
    clear e h
    induction c with
    | ret a => exact (PMF.pure_map (·, W) a).symm
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
    | ask x k ih => exact ih (H x)
  rw [this, e, PMF.pure_map]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem reach_each {n : ℕ} {f : Fin n → Player R β} (val : Fin n → β) (Inv : ℕ → Desk R → Prop)
    (step : ∀ i : Fin n, ∀ W, Inv i W → Reach H G C C' Cs Q key (fun r W' => r = val i ∧ Inv (i + 1) W') (f i) W) (h : Inv 0 W) :
    Reach H G C C' Cs Q key (fun v W' => v = val ∧ Inv n W') (each n f) W := by
  induction n generalizing W Inv with
  | zero => exact reach_pure ⟨Subsingleton.elim .., h⟩
  | succ n ih =>
    rw [each_succ]
    refine reach_bind ((step 0 W h).mono ?_)
    rintro _ W' ⟨rfl, e⟩
    refine reach_bind ((ih (fun i => val i.succ) (fun k => Inv (k + 1)) (fun i => step i.succ) e).mono ?_)
    rintro _ W'' ⟨rfl, e'⟩
    exact reach_pure ⟨Fin.cons_self_tail val, e'⟩
theorem fx_bind (c : Hashed R α) (f : α → Hashed R β) : fx H G (c >>= f) = (fx H G c).bind fun a => fx H G (f a) := by rw [fx, hashed_bind, fixed_bind]
theorem fx_map (c : Hashed R α) (f : α → β) : fx H G (f <$> c) = (fx H G c).map f := by rw [fx, hashed, via_map, fixed_map]; rfl
theorem fx_pure (a : α) : fx H G (pure a) = .pure a := rfl
theorem fx_lift (q : Bare R α) : fx H G (lift q) = ev G q := by rw [fx, hashed_lift]; rfl
theorem fx_booked (gate) {x : Call p} (hx : ¬ IsList x) : fx H G (booked C Cs Q key gate x W) =
    (lawWith (Plays.beside H key) (W.book.step C Cs Q gate x) W.vault).map fun r => (r.1.1, { W with book := r.1.2, vault := r.2 }) := by
  rw [booked_eq (g := H), fx_map, fx, ((unseeded_step gate hx).served _ 0 _).fixed_eq, fixed_sample, (unseeded_step gate hx).law,
    show truly H key = Plays.beside H key from funext₂ fun x _ => by cases x <;> rfl]
theorem fx_pured {gate} {x : Call p} {r} (e : W.book.step C Cs Q gate x = pure r) (seed : Hashed R Word) :
    fx H G (booked C Cs Q key gate x W seed) = .pure (r.1, { W with book := r.2 }) := by rw [booked_eq (g := H), e]; rfl
/-- Calls that stand as they are. -/
def calls (l : Steps p) : Player R Unit := l.forM fun s => (fun _ => ()) <$> play (.call (s {}))
theorem reach_calls {l : Steps p} (h : ∀ s ∈ l, Wire.Plain (s {}) ∧ ∀ B, s B = s {}) {P : Book p → Vault p → Prop} (e : Leads H key C Cs Q l W.book W.vault P) :
    Reach H G C C' Cs Q key (fun _ W' => W'.named = W.named ∧ P W'.book W'.vault) (calls l) W := by
  induction l generalizing W with
  | nil => obtain ⟨r, hr, e⟩ := e; rw [mem_lawWith_pure.1 hr] at e; exact reach_pure ⟨rfl, e⟩
  | cons s l ih =>
    obtain ⟨c, same⟩ := h s List.mem_cons_self
    refine reach_bind (reach_map (reach_play ?_))
    rw [Leads, after, Plays.one, same] at e
    generalize s {} = x at c e
    obtain ⟨r, hr, e⟩ := e
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [move, if_pos c, fx_booked _ (by cases x <;> first | exact id | exact c.elim)]
    rw [show W.book.Lets C x = True by cases x <;> first | rfl | exact c.elim] at hy
    exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, ih (W := ⟨y.1.2, W.named, y.2⟩) (fun s m => h s (List.mem_cons_of_mem _ m)) ⟨r, hr, e⟩⟩

theorem made' {x : p.Req} {B : Book p} {V : Vault p} (k : B.key = some key.pub) (new : B.made = ∅) : Leads H key C Cs Q ((items x).map making) B V fun B' V' =>
    ∃ M, B' = { B with made := M } ∧ (∀ y ∈ items x, y ∈ M) ∧ Sure x V' ∧ V'.shifts = V.shifts := by
  refine (Leads.loop making (fun rest B' V' => V'.shifts = V.shifts ∧ rest.Nodup ∧ (∀ y ∈ rest, y ∈ items x) ∧ ∃ M, B' = { B with made := M } ∧ (∀ y ∈ rest, y ∉ M) ∧
    (∀ y ∈ items x, y ∈ rest ∨ y ∈ M) ∧ ∀ κ, .kit κ ∈ M → (V'.kits κ).coin.2 = 123) ?_ ⟨rfl, items_nodup, fun _ => id, B.made, rfl, by simp [new], fun _ => .inl,
      by simp [new]⟩).mono ?_
  · rintro y rest _ V' ⟨sh, nd, sub, M, rfl, a, b, c⟩
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨hy, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨ny, a⟩ := List.forall_mem_cons.1 a
    have next (V'' : Vault p) (c' : ∀ κ, .kit κ ∈ insert y M → (V''.kits κ).coin.2 = 123) : rest.Nodup ∧ (∀ y ∈ rest, y ∈ items x) ∧
        ∃ M', ({ B with made := insert y M } : Book p) = { B with made := M' } ∧ (∀ y ∈ rest, y ∉ M') ∧
        (∀ y ∈ items x, y ∈ rest ∨ y ∈ M') ∧ ∀ κ, .kit κ ∈ M' → (V''.kits κ).coin.2 = 123 :=
      ⟨nd, sub, _, rfl, fun z hz e => e.elim (fun e => new' (e ▸ hz)) (a z hz),
        fun z hz => (b z hz).elim (fun e => (List.mem_cons.1 e).elim (.inr ∘ .inl) .inl) (.inr ∘ .inr), c'⟩
    rw [one_act (k := key.pub) (by exact k)]
    obtain ⟨g, -, s, -, rfl | rfl⟩ := mem_items.1 hy
    · simp only [making, Book.act, if_neg ny]
      obtain ⟨r, hr⟩ := (Vault.answer key (.nonce (nameOf x.attempts g s)) V').support_nonempty
      obtain ⟨_, hu, e⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact reaches_vault hr (by subst e; exact ⟨sh, next _ fun κ e => c κ (e.resolve_left nofun)⟩)
    · simp only [making, Book.act, if_neg ny]
      obtain ⟨E, hE, e⟩ := MoulinTables.Witness.top_coin
      refine reaches_vault (r := ((), { V' with kits := update V'.kits (nameOf x.kits g s) ⟨0, 0, E⟩ })) ((PMF.mem_support_map_iff ..).2 ⟨_, ?_, rfl⟩)
        ⟨sh, next _ fun κ h => ?_⟩
      · simp only [LargeTables.Kit.law, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
        exact ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE, rfl⟩
      · by_cases d : κ = nameOf x.kits g s
        · simp [d, e]
        · simpa only [update_of_ne d] using c κ (h.resolve_left fun h => d (Item.kit.inj h))
  · rintro _ V' ⟨sh, -, -, M, rfl, -, b, c⟩
    refine ⟨M, rfl, fun y hy => (b y hy).resolve_left List.not_mem_nil, fun κ hκ => c κ ((b _ (mem_items.2 ?_)).resolve_left List.not_mem_nil), sh⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hκ
    exact ⟨z.1, z.1.2, z.2, mem_range.1 (mem_product.1 hz).2, .inr rfl⟩

theorem held' {x : p.Req} {B : Book p} {V : Vault p} (fits : Fits x) (k : LargeFew.Kind) (b : Name) (hk : B.key = some key.pub) (filed : B.batches k b = some (shape x))
    (all : ∀ g < p.most, ∀ s < x.slots, k.item (nameOf b g s) ∈ B.made) (new : ∀ a, (a, k, b) ∉ B.passed) :
    Leads H key C Cs Q ((x.helpers \ C).toList.map fun a _ => .hold a k b) B V fun B' V' => V' = V ∧ ∃ P S, B' = { B with passed := P, stock := S } ∧
      (∀ z ∈ P, z ∈ B.passed ∨ z.2.1 = k) ∧ (∀ a, B.stock a ⊆ S a) ∧ ∀ a ∈ x.helpers \ C, ∀ g < p.most, (k, b, g) ∈ S a := by
  refine (Leads.loop _ (fun rest B' V' => rest.Nodup ∧ (∀ a ∈ rest, a ∈ x.helpers \ C) ∧ V' = V ∧ ∃ P S, B' = { B with passed := P, stock := S } ∧
    (∀ a ∈ rest, (a, k, b) ∉ P) ∧ (∀ z ∈ P, z ∈ B.passed ∨ z.2.1 = k) ∧ (∀ a, B.stock a ⊆ S a) ∧
    ∀ a ∈ x.helpers \ C, a ∈ rest ∨ ∀ g < p.most, (k, b, g) ∈ S a) ?_ ⟨nodup_toList _, by simp, rfl, _, _, rfl, fun a _ => new a, fun _ => .inl,
      fun _ => subset_rfl, fun a h => .inl (mem_toList.2 h)⟩).mono ?_
  · rintro a rest _ _ ⟨nd, sub, rfl, P, S, rfl, n, c, d, e⟩
    obtain ⟨new', nd⟩ := List.nodup_cons.1 nd
    obtain ⟨ha, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨na, n⟩ := List.forall_mem_cons.1 n
    rw [one_act (k := key.pub) (by exact hk)]
    simp only [Book.act]
    rw [if_pos ⟨(mem_sdiff.1 ha).2, na, shape x, filed, (mem_sdiff.1 ha).1, fits.1.2, le_rfl, all⟩]
    refine reaches_pure ⟨nd, sub, rfl, _, _, rfl, fun i hi h => h.elim (fun h => new' (by cases h; exact hi)) (n i hi),
      fun z hz => hz.elim (fun h => .inr (h ▸ rfl)) (c z), fun i => ?_, fun i hi => ?_⟩
    · by_cases h : i = a
      · subst h; rw [update_self]; exact (d i).trans Set.subset_union_left
      · rw [update_of_ne h]; exact d i
    · by_cases h : i = a
      · subst h; exact .inr fun g hg => by rw [update_self]; exact .inr ⟨rfl, rfl, _, filed, hg⟩
      · rw [update_of_ne h]; exact (e i hi).imp_left fun m => (List.mem_cons.1 m).resolve_left h
  · rintro _ _ ⟨-, -, rfl, P, S, rfl, -, c, d, e⟩
    exact ⟨rfl, P, S, rfl, c, d, fun a ha => (e a ha).resolve_left List.not_mem_nil⟩

variable (C) in
/-- Items, batches and passes. -/
def batches (x : p.Req) : Steps p := (items x).map making ++ ((fun _ => .batch .attempts x.attempts (shape x)) :: (fun _ => .batch .kits x.kits (shape x)) ::
  ((x.helpers \ C).toList.map (fun a _ => .hold a .attempts x.attempts) ++ (x.helpers \ C).toList.map fun a _ => .hold a .kits x.kits))
variable (C key) in
/-- The desk is ready for the hand-off on x. -/
structure Ready (x : p.Req) (W : Desk R) : Prop where
  (key : W.book.key = some key.pub) (m₁ : W.book.Matches .attempts x.attempts x) (m₂ : W.book.Matches .kits x.kits x)
  (full : ∀ a ∈ x.helpers \ C, bundles x ⊆ W.book.stock a) (begun : W.book.begun = ∅) (committed : W.book.committed = ∅) (named : W.named x = none) (sure : Sure x W.vault)
variable (C) in
/-- The key, and then the batches. -/
def prepare (x : p.Req) : Player R (Option Public) := do let k ← play (.call .key); calls (batches C x); pure k
theorem prepared {x : p.Req} (fits : Fits x) (hk : KeyTest key.2) : Reach H G C C' Cs Q key (fun k W => k = some key.pub ∧ Ready C key x W ∧
    W.vault.shifts = (fun _ => none) ∧ W.book.shown = 0 ∧ W.book.signed = [] ∧ ∀ j, own W.book j = own {} j) (prepare C x) {} := by
  refine reach_bind (reach_gives (r := (some key.pub, { book := { key := some key.pub, keyed := True } })) ?_ (reach_bind ((reach_calls
    (P := fun B V => Ready (R := R) C key x ⟨B, fun _ => none, V⟩ ∧ V.shifts = (fun _ => none) ∧ B.shown = 0 ∧ B.signed = [] ∧ ∀ j, own B j = own {} j) ?_ ?_).mono ?_)))
  · rw [move, if_pos (show Wire.Plain (p := p) .key from trivial), fx_booked _ id]
    simp only [Book.step, if_neg id, lawWith_map, vault, lawWith_call, Plays.beside, Vault.answer, if_pos hk, pure, PMF.pure_map]
  · simp only [batches, List.mem_append, List.mem_cons, List.mem_map]
    rintro _ (⟨y, -, rfl⟩ | rfl | rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩)
    · cases y <;> exact ⟨trivial, fun _ => rfl⟩
    all_goals exact ⟨trivial, fun _ => rfl⟩
  · refine .append ((made' rfl rfl).mono ?_)
    rintro _ V ⟨M, rfl, hM, sure, sh⟩
    refine .cons ?_
    rw [one_act (k := key.pub) rfl]; simp only [Book.act, if_true]
    refine reaches_pure (.cons ?_)
    rw [one_act (k := key.pub) rfl]; simp only [Book.act]
    rw [if_pos (by simp)]
    refine reaches_pure (.append ((held' fits .attempts x.attempts rfl (by simp) (fun g hg s hs => hM _ (mem_items.2 ⟨g, hg, s, hs, .inl rfl⟩)) (by simp)).mono ?_))
    rintro _ _ ⟨rfl, P, S, rfl, a, -, b⟩
    refine (held' fits .kits x.kits rfl (by simp) (fun g hg s hs => hM _ (mem_items.2 ⟨g, hg, s, hs, .inr rfl⟩)) fun i h => by simpa using a _ h).mono ?_
    rintro _ _ ⟨rfl, P', S', rfl, -, c, d⟩
    refine ⟨⟨rfl, ⟨shape x, by simp, rfl, rfl⟩, ⟨shape x, by simp, rfl, rfl⟩, ?_, rfl, rfl, rfl, sure⟩, sh, rfl, rfl, fun _ => rfl⟩
    rintro i hi _ (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩)
    exacts [c i (b i hi g g.2), d i hi g g.2]
  · rintro _ ⟨B, M, V⟩ ⟨rfl, h⟩; exact reach_pure ⟨rfl, h⟩

/-! ## The hand-off -/
variable (key) in
/-- The job after the first hand-off, with the noise N. -/
def jobOf (ν : Named R) (x : p.Req) (N : Name → Fin p.T₂ → Pair) (V : Vault p) : Job R := ⟨key, { V with noise := update V.noise x N }, ν⟩
variable (G C C' Cs) in
def handOf (J : Job R) (x : p.Req) (a : p.Helper) : Handed R := ⟨rowsOf C' Cs x J (guardsOf x fun κ => G (.guards κ)) (G (.streams x)) a, termsOf C J G x a,
  fun j => if j ∈ x.signers \ Cs ∧ p.self j ≠ some a then G (.mac x a j) else 0⟩
theorem fixed_message (J : Job R) (x a) : fixed G (message C C' Cs J.key J.vault J.named x a) = .pure (handOf G C C' Cs J x a) := by
  change ev G _ = _
  simp only [ev_bind, ev_hand, PMF.pure_bind, ev_map, macs, ev_each, ev_ite, ev_look, ev_pure, ← apply_ite PMF.pure, each_pure', PMF.pure_map]; rfl
theorem fx_hand (a x y) (c : Goes Q W.book a x) : fx H G (move C C' Cs Q key (.hand a x y) W) =
    ((univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun D z => commits x D z (exact C ((W.named x).getD y) W.vault.nonces x z))
      ⟨W.book.handing a x, update W.named x (some ((W.named x).getD y)), W.vault⟩).bind fun D =>
      (fixed G (message C C' Cs key D.vault ((W.named x).getD y) x a)).map fun r => (some r, D) := by
  simp only [move]
  rw [booked_hand, if_pos c]
  simp only [pure_bind, if_true]
  rw [fx_bind, fx, (fold_commits _ W.vault.nonces x _ ⟨W.book.handing a x, _, W.vault⟩ c.1 ⟨a, Set.mem_insert ..⟩ rfl).fixed_eq, fixed_sample]
  refine congrArg _ (funext fun D => ?_)
  rw [fx]; erw [hashed_message (f := fun m => (some m, D))]; rw [fixed_map]
theorem fold_reach {x : p.Req} (L : Fin p.most × Slot R → PMF (Fin p.T₂ → Pair)) (N : Name → Fin p.T₂ → Pair) (hN : ∀ z, N (nameOf x.attempts z.1 z.2) ∈ (L z).support)
    (l : List (Fin p.most × Slot R)) (D : Desk R) (h : ∀ n, (x, n) ∈ D.book.committed → D.vault.noise x n = N n) :
    ∃ K M, alter K M D.named D ∈ (l.foldlM (fun D z => commits x D z (L z)) D).support ∧ (∀ n, (x, n) ∈ K → M x n = N n) ∧ D.book.committed ⊆ K ∧
      ∀ z ∈ l, nameOf x.attempts z.1 z.2 ∈ x.allAttempts → (x, nameOf x.attempts z.1 z.2) ∈ K := by
  induction l generalizing D with
  | nil => exact ⟨_, _, (PMF.mem_support_pure_iff ..).2 rfl, h, subset_rfl, nofun⟩
  | cons z l ih =>
    by_cases c : nameOf x.attempts z.1 z.2 ∈ x.allAttempts ∧ (x, nameOf x.attempts z.1 z.2) ∉ D.book.committed
    · obtain ⟨K, M, a, b, d, e⟩ := ih (stored x _ D (N (nameOf x.attempts z.1 z.2))) fun n hn => by
        simp only [stored, noised, update_self]
        by_cases q : n = nameOf x.attempts z.1 z.2
        · rw [q, update_self]
        · rw [update_of_ne q]; exact h n (hn.resolve_left fun e => q (Prod.ext_iff.1 e).2)
      refine ⟨K, M, (PMF.mem_support_bind_iff ..).2 ⟨_, ?_, a⟩, b, fun y hy => d (.inr hy), fun z' hz m => (List.mem_cons.1 hz).elim (fun q => q ▸ d (.inl rfl)) (e z' · m)⟩
      simp only [commits, if_pos c]; exact (PMF.mem_support_map_iff ..).2 ⟨_, hN z, rfl⟩
    · obtain ⟨K, M, a, b, d, e⟩ := ih D h
      refine ⟨K, M, (PMF.mem_support_bind_iff ..).2 ⟨D, ?_, a⟩, b, d, fun z' hz m => (List.mem_cons.1 hz).elim (fun q => d (by_contra fun n => c (q ▸ ⟨m, n⟩))) (e z' · m)⟩
      simp only [commits, if_neg c]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem mem_each {γ : Type} {n : ℕ} {f : Fin n → PMF γ} {v : Fin n → γ} (h : ∀ i, v i ∈ (f i).support) : v ∈ (each n f).support := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; exact (PMF.mem_support_pure_iff ..).2 rfl
  | succ n ih =>
    rw [each_cons]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, h 0, (PMF.mem_support_map_iff ..).2 ⟨_, ih fun i => h i.succ, Fin.cons_self_tail v⟩⟩
theorem mem_exact (ok : p.Ok) (y : Named R) (X x z) {v : Fin p.T₂ → Pair}
    (h : ∀ t, (p.maker x (nameOf x.attempts z.1 z.2) t ∈ C → v t = 0) ∧ (p.T₁ ≤ t.val → (v t).1 = 0)) : v ∈ (exact C y X x z).support := by
  have d := LargeTables.Wire.three_le_dev ok.base
  refine mem_each fun t => ?_
  split_ifs with c
  · exact (PMF.mem_support_pure_iff ..).2 ((h t).1 (mem_filter.1 c).2)
  · simp only [LargeTables.Split.noise, indep₂, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨(v t).1, mem_each fun i => ?_, (v t).2, mem_each fun i => ?_, rfl⟩
    · split_ifs with e
      · exact Gauss.mem_support_gauss (by linarith [d.1]) _ _
      · exact (PMF.mem_support_pure_iff ..).2 (by rw [(h t).2 (by simpa using e)]; rfl)
    · rw [if_pos (mem_univ _)]; exact Gauss.mem_support_gauss (by linarith [d.2]) _ _
variable (C) in
/-- All honest helpers hand off. -/
def handing (x : p.Req) (ν : Named R) : Player R (p.Helper → Handed R) := all (x.helpers \ C) ⟨0, 0, 0⟩ fun a => (·.getD ⟨0, 0, 0⟩) <$> play (.hand a x ν)
theorem handed_all (ok : p.Ok) (rings : R.Ok) {x : p.Req} (fits : Fits x) (cap : #x.allAttempts ≤ Q) (ν : Named R) (h : Ready C key x W) (N : Name → Fin p.T₂ → Pair)
    (hN : ∀ n t, (p.maker x n t ∈ C → N n t = 0) ∧ (p.T₁ ≤ t.val → (N n t).1 = 0)) :
    Reach H G C C' Cs Q key (fun v W' => (v = fun a => if a ∈ x.helpers \ C then handOf G C C' Cs (jobOf key ν x N W.vault) x a else ⟨0, 0, 0⟩) ∧
      (∃ S D B K M, W'.book = { W.book with stock := S, handed := D, begun := B, committed := K } ∧ W'.vault = noised M W.vault ∧ ∀ a ∈ x.helpers \ C, (a, x) ∈ D))
      (handing C x ν) W := by
  refine (reach_each (fun a => if a ∈ x.helpers \ C then handOf G C C' Cs (jobOf key ν x N W.vault) x a else ⟨0, 0, 0⟩) (fun k W' => ∃ S D B K M, W'.book = { W.book with stock := S, handed := D, begun := B, committed := K } ∧ W'.vault = noised M W.vault ∧
    (∀ n, (x, n) ∈ K → M x n = N n) ∧ (W'.named x).getD ν = ν ∧ B ⊆ x.allAttempts ∧ ∀ a ∈ x.helpers \ C, if a.val < k then (a, x) ∈ D else bundles x ⊆ S a) ?_
    ⟨_, _, _, _, _, rfl, rfl, by simp [h.committed], by simp [h.named], by simp [h.begun], by simpa using h.full⟩).mono ?_
  · rintro a ⟨_, M', _⟩ ⟨S, D, B, K, M, rfl, rfl, e₁, e₂, e₃, e₄⟩
    split_ifs with c
    swap
    · refine reach_pure ⟨rfl, S, D, B, K, M, rfl, rfl, e₁, e₂, e₃, fun b hb => ?_⟩
      have := e₄ b hb
      have ne : b.val ≠ a.val := fun q => c (Fin.ext q ▸ hb)
      split_ifs at this ⊢ with u u' u'
      exacts [this, by omega, by omega, this]
    have goes : Goes Q ({ W.book with stock := S, handed := D, begun := B, committed := K } : Book p) a x :=
      ⟨by simp [h.key], fits, h.m₁, h.m₂, by simpa using e₄ a c, by rw [union_eq_right.2 e₃]; exact cap⟩
    refine reach_map (reach_play ?_)
    rw [fx_hand _ _ _ goes]
    dsimp only at e₂ ⊢
    rw [e₂]
    obtain ⟨K', M'', m, b, -, e⟩ := fold_reach _ N (fun z => mem_exact ok ν W.vault.nonces x z (hN _)) (univ : Finset (Fin p.most × Slot R)).toList
      ⟨Book.handing { W.book with stock := S, handed := D, begun := B, committed := K } a x, update M' x (some ν), noised M W.vault⟩ e₁
    refine ⟨(some _, _), (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_map_iff ..).2 ⟨handOf G C C' Cs (jobOf key ν x N W.vault) x a, ?_, rfl⟩⟩,
      rfl, _, _, _, K', M'', rfl, rfl, b, by simp [alter], union_subset e₃ subset_rfl, fun b hb => ?_⟩
    · erw [message_congr (V := (jobOf key ν x N W.vault).vault) (V' := noised M'' W.vault) (y := ν) (y' := ν) rfl rfl rfl rfl fun n hn t _ => ?_]
      · exact fixed_message (jobOf key ν x N W.vault) x a ▸ (PMF.mem_support_pure_iff ..).2 rfl
      · obtain ⟨w, q, rfl⟩ := mem_image.1 hn
        have lt := (mem_range.1 (mem_product.1 q).2).trans_le (rings.slots _ _ fits.1.2).2
        simp only [jobOf, update_self]
        exact congrFun (b _ (e (w.1, ⟨w.2, lt⟩) (mem_toList.2 (mem_univ _)) hn)) t
    · have := e₄ b hb
      by_cases q : b = a
      · subst q; rw [if_pos (Nat.lt_succ_self _)]; exact .inl rfl
      · have ne : b.val ≠ a.val := fun e => q (Fin.ext e)
        split_ifs at this ⊢ with u u' u'
        exacts [.inr this, by omega, by omega, by simpa only [Book.handing, update_of_ne q] using this]
  · rintro v W' ⟨rfl, S, D, B, K, M, a, b, -, -, -, e⟩
    exact ⟨rfl, S, D, B, K, M, a, b, fun i hi => by simpa using e i hi⟩

end LargeFew.Witness
