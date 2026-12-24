import OutsideTables.Proof.Wire.Ties.Reads

/-! # The first read of the secrets of an item -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds)
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (keeps_drawn each_held)
open Screens (Done Next)

/-! ## Code that reads new cells -/
section New
variable {Z α β γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- On a table that holds no cell of `A`, the code draws its value from `μ`, changes cells of `A` alone, and leaves a table that meets `P`. -/
def Anew (q : Prog Z V α) (μ : PMF α) (A : Z → Prop) (P : α → Tab V → Prop) : Prop := (∀ a T T', P a T → Grows T T' → P a T') ∧
  ∀ T, (∀ z, A z → T z = none) → ∃ φ : α → Tab V, lawWith (ro ν) q T = μ.map (fun a => (a, φ a)) ∧ ∀ a, P a (φ a) ∧ ∀ z, ¬ A z → φ a z = T z
variable {ν}
/-- The table with one more cell. -/
abbrev setCell (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem grows_of_off {A : Z → Prop} {T T' : Tab V} (h : ∀ z, A z → T z = none) (e : ∀ z, ¬ A z → T' z = T z) : Grows T T' := fun z y k => by
  have : ¬ A z := fun a => by rw [h z a] at k; cases k
  rw [e z this, k]
theorem Anew.call (z : Z) : Anew ν (call z) (ν z) (· = z) fun v T => T z = some v :=
  ⟨fun _ _ _ h g => g _ _ h, fun T h => ⟨fun v => update T z (some v), by rw [lawWith_call, ro_none ν (h z rfl)],
    fun _ => ⟨update_self .., fun _ n => update_of_ne n _ _⟩⟩⟩
theorem Anew.pair {q : Prog Z V α} {q' : Prog Z V β} {μ μ' A A' P P'} (h : Anew ν q μ A P) (h' : Anew ν q' μ' A' P') (d : ∀ z, A z → ¬ A' z)
    (g : α → β → γ) (i : γ → α) (i' : γ → β) (e : ∀ a b, i (g a b) = a) (e' : ∀ a b, i' (g a b) = b) :
    Anew ν (q >>= fun a => q' >>= fun b => pure (g a b)) (μ.bind fun a => μ'.map (g a)) (fun z => A z ∨ A' z) fun c T => P (i c) T ∧ P' (i' c) T := by
  refine ⟨fun _ _ _ k m => ⟨h.1 _ _ _ k.1 m, h'.1 _ _ _ k.2 m⟩, fun T hT => ?_⟩
  obtain ⟨φ, l, s⟩ := h.2 T fun z a => hT z (.inl a)
  have new (a) (z) (k : A' z) : φ a z = none := ((s a).2 z fun n => d z n k).trans (hT z (.inr k))
  choose ψ l' s' using fun a => h'.2 (φ a) (new a)
  refine ⟨fun c => ψ (i c) (i' c), ?_, fun c => ⟨⟨h.1 _ _ _ (s _).1 (grows_of_off (new _) (s' _ _).2), (s' _ _).1⟩, fun z n => ?_⟩⟩
  · rw [lawWith_seq, l, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [comp_def, lawWith_seq, l', PMF.bind_map, PMF.map_comp, e, e']
    rfl
  · exact ((s' _ _).2 z fun k => n (.inr k)).trans ((s _).2 z fun k => n (.inl k))
theorem Anew.mono {q : Prog Z V α} {μ μ' A A' P P'} (h : Anew ν q μ A P) (m : μ = μ') (a : ∀ z, A z ↔ A' z) (k : ∀ x T, P x T ↔ P' x T) :
    Anew ν q μ' A' P' := by
  obtain rfl : A = A' := funext fun z => propext (a z)
  obtain rfl : P = P' := funext fun x => funext fun T => propext (k x T)
  exact m ▸ h
theorem Anew.each {n : ℕ} {f : Fin n → Prog Z V α} {μ : Fin n → PMF α} {A : Fin n → Z → Prop} {P : Fin n → α → Tab V → Prop}
    (h : ∀ i, Anew ν (f i) (μ i) (A i) (P i)) (d : ∀ i j z, A i z → A j z → i = j) :
    Anew ν (each n f) (each n μ) (fun z => ∃ i, A i z) fun v T => ∀ i, P i (v i) T := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ i => i.elim0, fun T _ => ⟨fun _ => T, (PMF.pure_map (fun a => (a, T)) Fin.elim0).symm, fun _ => ⟨fun i => i.elim0, fun _ _ => rfl⟩⟩⟩
  | succ n ih =>
    exact ((h 0).pair (γ := Fin (n + 1) → α) (ih (fun i => h i.succ) fun i j z a b => Fin.succ_injective _ (d _ _ z a b))
      (fun z a ⟨i, b⟩ => Fin.succ_ne_zero i (d _ _ z b a)) (fun a v => Fin.cons a v) (· 0) Fin.tail (fun _ _ => rfl) fun _ _ => rfl).mono rfl
      (fun z => (Fin.exists_fin_succ (P := fun i => A i z)).symm) fun v T => (Fin.forall_fin_succ (P := fun i => P i (v i) T)).symm
theorem Anew.both [Fintype α] [Nonempty α] {f : Bool → Prog Z V α} {A : Bool → Z → Prop} {P : Bool → α → Tab V → Prop}
    (h : ∀ b, Anew ν (f b) (unif α) (A b) (P b)) (d : ∀ z, A false z → ¬ A true z) :
    Anew ν (both f) (unif (Bool → α)) (fun z => ∃ b, A b z) fun v T => ∀ b, P b (v b) T := by
  refine ((h false).pair (γ := Bool → α) (h true) d (fun x y b => if b then y else x) (· false) (· true) (fun _ _ => rfl) fun _ _ => rfl).mono ?_
    (fun z => (Bool.exists_bool (p := fun b => A b z)).symm) fun v T => (Bool.forall_bool (p := fun b => P b (v b) T)).symm
  rw [← unif_map_equiv (Equiv.boolArrowEquivProd α).symm, unif_prod, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => funext fun b => by cases b <;> rfl)
theorem both_held {f : Bool → Prog Z V α} {T : Tab V} {v : Bool → α} (h : ∀ b, lawWith (ro ν) (f b) T = .pure (v b, T)) :
    lawWith (ro ν) (both f) T = .pure (v, T) := by
  rw [Ties.both, lawWith_seq, h, PMF.pure_bind, lawWith_seq, h, PMF.pure_bind]
  exact congrArg PMF.pure (Prod.ext (funext fun b => by cases b <;> rfl) rfl)
theorem call_held {z : Z} {T : Tab V} {v} (h : T z = some v) : lawWith (ro ν) (Common.call z) T = .pure (v, T) := by rw [lawWith_call, ro_some ν h]
end New

variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}
  {B B' : Board R} {K K₁ : Coarse R} {S : Side R} {F F₁ : Cells R}
theorem Real.key {z : Oracle R} (h : Real F z) : F (.inl (guess z).1) = some (guess z).2 := by
  cases z
  exacts [h, h, h, h.2]
theorem Real.grows {z : Oracle R} (h : Real F z) (g : Grows F F₁) : Real F₁ z := by
  cases z
  exacts [g _ _ h, g _ _ h, g _ _ h, ⟨g _ _ h.1, g _ _ h.2⟩]
theorem Touched.grows {y} (h : Touched B K F y) (g : Grows K K₁) (g' : Grows F F₁) : Touched B K₁ F₁ y := by
  cases y with
  | attempt n =>
    obtain ⟨y, y', κ, a, b, c, d, e⟩ := h
    exact ⟨y, y', κ, a, g _ _ b, g _ _ c, g' _ _ d, fun x => ⟨(e x).1, (e x).2.1, g' _ _ (e x).2.2.1, fun b => ⟨g' _ _ ((e x).2.2.2 b).1, g _ _ ((e x).2.2.2 b).2⟩⟩⟩
  | coin n => obtain ⟨e, c, a, b, d, k⟩ := h; exact ⟨e, c, a, g _ _ b, g' _ _ d, fun x => ⟨g' _ _ (k x).1, g _ _ (k x).2⟩⟩
  | kit => trivial
/-- A point whose key is new has not been called, unless the guess turns out true. -/
theorem Rel.unasked (h : Rel C Cs cap B K B' S F) {z : Oracle R} (new : ¬ Real F z) (shut : (guess z).1 ∉ S.opened) (r : Real F₁ z)
    (n : ¬ Bad S.log F₁) : K (gc z) = none := by
  have s : B'.set z = none := by_contra fun k => new (h.set z k).1
  rw [h.agree z (.inl new), view, s, Option.none_or]
  exact by_contra fun k => n ⟨_, (h.asked z k).resolve_right shut, r.key⟩
/-- New keys, with the commitments at their points. -/
theorem Rel.grow (h : Rel C Cs cap B K B' S F) (g : Grows K K₁) (g' : Grows F F₁) (n : ¬ Bad S.log F₁)
    (rows : ∀ z, K₁ (.inr (.rows z)) = K (.inr (.rows z))) (macs : ∀ b a j s, K₁ (.inr (.mac b a j s)) = K (.inr (.mac b a j s)))
    (own : ∀ z : Own R, (∀ m, z ≠ .gifts m ∧ z ≠ .seals m) → F₁ (.inr (.inr z)) = F (.inr (.inr z)))
    (points : ∀ z, K₁ (gc z) = K (gc z) ∨ Real F₁ z ∧ F (.inl (guess z).1) = none ∧ match z with | .wrap .. | .cover .. => False | _ => True)
    (attempt : ∀ n, Touched B K₁ F₁ (.attempt n) ∨ K₁ (.inr (.gifts n)) = none ∧ K₁ (.inl (.inl (.tokens n))) = none ∧ F₁ (.inr (.inr (.gifts n))) = none ∧
      ∀ a, F₁ (.inl (.tok n a)) = none ∧ ∀ b, F₁ (.inl (.two n a b)) = none)
    (coin : ∀ n, Touched B K₁ F₁ (.coin n) ∨ K₁ (.inl (.inl (.seeds n))) = none ∧ F₁ (.inr (.inr (.seals n))) = none ∧ ∀ a, F₁ (.inl (.seed n a)) = none) :
    Rel C Cs cap B K₁ B' S F₁ := by
  have o (z : Oracle R) : F₁ (.inr (gc z)) = F (.inr (gc z)) := own _ fun _ => ⟨nofun, nofun⟩
  refine ⟨h.board, h.tidy, fun z => ?_, fun b a j s => ?_, attempt, coin, fun z k => ?_, fun z k => (h.set z k).imp_left (·.grows g'),
    fun z k => h.asked z (o z ▸ k), fun c k => ⟨?_, (h.opened c k).2⟩, fun z a b c => ?_, fun m k => h.ahead m ?_, fun m a k => ?_⟩
  · rw [rows, h.rows, own (.rows z) fun _ => ⟨nofun, nofun⟩]
  · rw [macs, h.macs, own (.mac b a j s) fun _ => ⟨nofun, nofun⟩]
  · rw [view, o]
    rcases points z with e | ⟨r, e, -⟩
    · exact e.trans (h.agree z (k.imp_left fun k r => k (r.grows g')))
    · exact (k.elim (· r) fun k => (h.opened _ k).1 e).elim
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (h.opened c k).1
    rw [g' _ _ e]; nofun
  · rcases points z with e | ⟨-, -, e⟩
    · rw [e] at c
      by_cases r : Real F z
      exacts [h.hidden z r b c, (c (h.unasked r b a n)).elim]
    · cases z <;> first | trivial | exact e.elim
  · rwa [own (.ahead m) fun _ => ⟨nofun, nofun⟩] at k
  · obtain ⟨l, i, π, v, e, T, a, b, c, d⟩ := h.released m a k
    exact ⟨l, i, π, v, e, T, a, b, g' _ _ c, fun B₂ K₂ x y => d B₂ K₂ x fun z w u => y z w (g z w u)⟩

/-! ## The four families of cells -/
abbrev shows (n : Name) (k : p.Helper → R.Tok × (Bool → R.K)) : Work R (p.Helper → Bool → Word) :=
  each p.M fun a => both fun b => (mine (.oracle (.show n a b ((k a).2 b))) : Work R Word)
abbrev tokens (n : Name) : Code R (p.Helper → R.Tok × (Bool → R.K)) :=
  each p.M fun a => do pure (← key (.tok n a), ← both fun b => (key (.two n a b) : Code R R.K))
abbrev commits (n : Name) (k : p.Helper → Word) : Work R (p.Helper → Long) := each p.M fun a => (mine (.oracle (.commit n a (k a))) : Work R Long)
abbrev seeds (n : Name) : Code R (p.Helper → Word) := each p.M fun a => (key (.seed n a) : Code R Word)
theorem anew_shows (n : Name) (k) : Anew (Cell.law R) (shows n k) (unif _) (fun c => ∃ a b, c = gc (.show n a b ((k a).2 b)))
    fun c T => ∀ a b, T (gc (.show n a b ((k a).2 b))) = some (c a b) :=
  (Anew.each (fun a => Anew.both (A := fun b c => c = gc (.show n a b ((k a).2 b))) (P := fun b v T => T (gc (.show n a b ((k a).2 b))) = some v)
    (fun b => Anew.call (ν := Cell.law R) (gc (.show n a b ((k a).2 b)))) fun z x y => by cases x; cases y)
    fun i j z ⟨_, x⟩ ⟨_, y⟩ => by cases x; cases y; rfl).mono unif_pi.symm (fun _ => Iff.rfl) fun _ _ => Iff.rfl
theorem anew_tokens (n : Name) : Anew (Fine.law R) (tokens n) (unif _) (fun c => ∃ a, c = .inl (.tok n a) ∨ ∃ b, c = .inl (.two n a b))
    fun k T => ∀ a, T (.inl (.tok n a)) = some (k a).1 ∧ ∀ b, T (.inl (.two n a b)) = some ((k a).2 b) :=
  (Anew.each (fun a => ((Anew.call (ν := Fine.law R) (.inl (.tok n a))).pair
      (Anew.both (A := fun b c => c = .inl (.two n a b)) (P := fun b v T => T (.inl (.two n a b)) = some v)
        (fun b => Anew.call (ν := Fine.law R) (.inl (.two n a b))) fun z x y => by cases x; cases y)
      (fun z x ⟨_, y⟩ => by cases x; cases y) Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) fun _ _ => rfl).mono unif_prod.symm (fun _ => Iff.rfl)
      fun _ _ => Iff.rfl)
    fun i j z x y => by rcases x with rfl | ⟨_, rfl⟩ <;> rcases y with y | ⟨_, y⟩ <;> cases y <;> rfl).mono unif_pi.symm (fun _ => Iff.rfl) fun _ _ => Iff.rfl
theorem anew_commits (n : Name) (k) : Anew (Cell.law R) (commits n k) (unif _) (fun c => ∃ a, c = gc (.commit n a (k a)))
    fun c T => ∀ a, T (gc (.commit n a (k a))) = some (c a) :=
  (Anew.each (fun a => Anew.call (ν := Cell.law R) (gc (.commit n a (k a)))) fun i j z x y => by cases x; cases y; rfl).mono unif_pi.symm
    (fun _ => Iff.rfl) fun _ _ => Iff.rfl
theorem anew_seeds (n : Name) : Anew (Fine.law R) (seeds n) (unif _) (fun c => ∃ a, c = .inl (.seed n a)) fun k T => ∀ a, T (.inl (.seed n a)) = some (k a) :=
  (Anew.each (fun a => Anew.call (ν := Fine.law R) (.inl (.seed n a))) fun i j z x y => by cases x; cases y; rfl).mono unif_pi.symm
    (fun _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ## The claim -/
/-- The commitments `c` in place of the last parts of `y`. -/
def patch (y : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)) (c : p.Helper → Bool → Word) : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word) :=
  fun a => ((y a).1, (y a).2.1, c a)
theorem unif_patch : ((unif (p.Helper → Vec 5 Fq × Wrap R × (Bool → Word))).bind fun y => (unif (p.Helper → Bool → Word)).map (patch y)) = unif _ := by
  let e : (p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)) × (p.Helper → Bool → Word) ≃ (p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)) × (p.Helper → Bool → Word) :=
    Involutive.toPerm (fun x => (patch x.1 x.2, fun a => (x.1 a).2.2)) fun _ => rfl
  have a := congrArg (PMF.map Prod.fst) (unif_map_equiv e)
  rw [PMF.map_comp, unif_prod, PMF.map_bind, PMF.map_bind] at a
  simp only [PMF.map_comp, comp_def] at a
  exact a.trans ((congrArg _ (funext fun y => PMF.map_const _ y)).trans (PMF.bind_pure _))
theorem left_attempt (n : Name) : left (touch B (.attempt n)) K = (ro (Cell.law R) (.inr (.gifts n)) K).bind fun r =>
    (ro (Cell.law R) (.inl (.inl (.tokens n))) r.2).bind fun s =>
      (left (shows n (s.1 + (B.desk.naming n.unpair.1).token n)) s.2).map fun t => ((), t.2) := by
  simp only [touch, left, Board.tokens, lawWith_seq, lawWith_map, mine, hidden, lawWith_call, PMF.bind_map, comp_def, lawWith_pure]
  rfl
theorem right_attempt (n : Name) : right (touch' (.attempt n)) F = (ro (Fine.law R) (.inr (.inr (.gifts n))) F).bind fun r =>
    (right (tokens n) r.2).map fun t => ((), t.2) := by
  rw [touch', right, lawWith_seq, up_own (.gifts n), lawWith_call]
  simp only [lawWith_seq, lawWith_pure]
  rfl
theorem left_coin (n : Name) : left (touch B (.coin n)) K = (ro (Cell.law R) (.inl (.inl (.seeds n))) K).bind fun r =>
    (left (commits n (r.1 + (B.desk.naming n.unpair.1).seed n)) r.2).map fun t => ((), t.2) := by
  simp only [touch, left, lawWith_seq, hidden, lawWith_call, lawWith_pure]
  rfl
theorem right_coin (n : Name) : right (touch' (.coin n)) F = (right (seeds n) F).bind fun r =>
    (ro (Fine.law R) (.inr (.inr (.seals n))) r.2).map fun t => ((), t.2) := by
  rw [touch', right, lawWith_seq, up_own (.seals n)]
  simp only [lawWith_seq, lawWith_call, lawWith_pure]
  rfl
/-- A second touch draws nothing. -/
theorem touched_left {y} (h : Touched B K F y) : left (touch B y) K = .pure ((), K) := by
  cases y with
  | attempt n =>
    obtain ⟨y, y', κ, -, b, c, -, e⟩ := h
    have s : left (shows n (κ + (B.desk.naming n.unpair.1).token n)) K = .pure (fun a => (y' a).2.2, K) :=
      each_held fun a => both_held fun b => call_held ((e a).2.2.2 b).2
    rw [left_attempt, ro_some _ b, PMF.pure_bind, ro_some _ c, PMF.pure_bind]
    exact (congrArg (PMF.map _) s).trans (PMF.pure_map ..)
  | coin n =>
    obtain ⟨e, c, -, b, -, k⟩ := h
    have s : left (commits n (e + (B.desk.naming n.unpair.1).seed n)) K = .pure (c, K) := each_held fun a => call_held (k a).2
    rw [left_coin, ro_some _ b, PMF.pure_bind]
    exact (congrArg (PMF.map _) s).trans (PMF.pure_map ..)
  | kit => rfl
theorem touched_right {y} (h : Touched B K F y) : right (touch' y) F = .pure ((), F) := by
  cases y with
  | attempt n =>
    obtain ⟨y, y', κ, -, -, -, d, e⟩ := h
    have s : right (tokens n) F = .pure (κ + (B.desk.naming n.unpair.1).token n, F) := each_held fun a => by
      have u : right (both fun b => (key (.two n a b) : Code R R.K)) F = .pure (_, F) := both_held fun b => call_held ((e a).2.2.2 b).1
      rw [lawWith_seq, key, call_held (e a).2.2.1, PMF.pure_bind, lawWith_seq]
      exact (congrArg (PMF.bind · _) u).trans (PMF.pure_bind ..)
    rw [right_attempt, ro_some _ d, PMF.pure_bind]
    exact (congrArg (PMF.map _) s).trans (PMF.pure_map ..)
  | coin n =>
    obtain ⟨e, c, -, -, d, k⟩ := h
    have s : right (seeds n) F = .pure (e + (B.desk.naming n.unpair.1).seed n, F) := each_held fun a => call_held (k a).1
    rw [right_coin, s, PMF.pure_bind, ro_some _ d, PMF.pure_map]
  | kit => rfl
theorem coupled_shift {G : Type} [Fintype G] [AddCommGroup G] (c : G) : Coupled (fun a b => a + c = b) 1 0 (unif G) (unif G) :=
  MoulinCores.coupled_unif (Equiv.addRight c)

theorem touch_coin (h : Rel C Cs cap B K B' S F) {n : Name} (job : B.jobs n.unpair.1 ≠ none) (a : K (.inl (.inl (.seeds n))) = none)
    (b : F (.inr (.inr (.seals n))) = none) (c : ∀ a, F (.inl (.seed n a)) = none) : Until S.log (touch B (.coin n)) K (touch' (.coin n)) F
      fun _ K₁ _ F₁ => Rel C Cs cap B K₁ B' S F₁ ∧ Touched B K₁ F₁ (.coin n) ∧ ∀ y', Touched B K F y' → Touched B K₁ F₁ y' := by
  obtain ⟨ψ, l', s'⟩ := (anew_seeds (R := R) n).2 F fun z ⟨a, e⟩ => e ▸ c a
  unfold Until
  rw [left_coin, right_coin, ro_none _ a, right, l', PMF.bind_map, PMF.bind_map]
  refine coupled_seq (coupled_shift ((B.desk.naming n.unpair.1).seed n)) ?_
  rintro e k hk
  have b' : ψ k (.inr (.inr (.seals n))) = none := ((s' k).2 _ (by simp)).trans b
  have g₁ : Grows F (ψ k) := grows_of_off (fun z ⟨a, e⟩ => e ▸ c a) (s' k).2
  dsimp only [comp_def]
  rw [ro_none _ b', PMF.map_comp, hk]
  by_cases bad : Bad S.log (ψ k)
  · refine Coupled.of_forall _ fun r hr _ => .inl ?_
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact bad.imp fun _ g => ⟨g.1, grows_update b' _ _ _ g.2⟩
  have new (z) (hz : ∃ a, z = gc (.commit n a (k a))) : setCell K (.inl (.inl (.seeds n))) e z = none := by
    obtain ⟨x, rfl⟩ := hz
    refine (update_off (by simp) _).trans ?_
    exact h.unasked (z := .commit n x (k x)) (fun r => by have := c x; rw [r] at this; cases this) (fun o => (h.opened _ o).1 (c x)) ((s' k).1 x) bad
  obtain ⟨φ, l, s⟩ := (anew_commits n k).2 _ new
  rw [left, l, PMF.map_comp]
  refine coupled_maps _ fun x _ => ?_
  by_cases bad' : Bad S.log (setCell (ψ k) (.inr (.inr (.seals n))) x)
  · exact .inl bad'
  have g : Grows K (φ x) := fun z w u => grows_of_off new (s x).2 z w (grows_update a _ z w u)
  have g' : Grows F (setCell (ψ k) (.inr (.inr (.seals n))) x) := fun z w u => grows_update b' _ z w (g₁ z w u)
  have offK (z) (n₁ : z ≠ .inl (.inl (.seeds n))) (n₂ : ¬ ∃ a, z = gc (.commit n a (k a))) : φ x z = K z := ((s x).2 z n₂).trans (update_off n₁ _)
  have offF (z) (n₁ : z ≠ .inr (.inr (.seals n))) (n₂ : ¬ ∃ a, z = .inl (.seed n a)) : setCell (ψ k) (.inr (.inr (.seals n))) x z = F z :=
    (update_off n₁ _).trans ((s' k).2 z n₂)
  have here : Touched B (φ x) (setCell (ψ k) (.inr (.inr (.seals n))) x) (.coin n) :=
    ⟨e, x, job, ((s x).2 _ (by simp)).trans (update_here ..), update_here .., fun y => by
      subst hk; exact ⟨grows_update b' _ _ _ ((s' _).1 y), (s x).1 y⟩⟩
  refine .inr ⟨h.grow g g' bad' (fun z => offK _ (by simp) (by simp)) (fun _ _ _ _ => offK _ (by simp) (by simp))
    (fun z hz => offF _ (by simpa using (hz n).2) (by simp)) (fun z => ?_) (fun m => ?_) fun m => ?_, here, fun _ t => t.grows g g'⟩
  · by_cases q : ∃ a, gc z = gc (.commit n a (k a))
    · obtain ⟨y, q⟩ := q
      cases q
      exact .inr ⟨grows_update b' _ _ _ ((s' k).1 y), c y, trivial⟩
    · exact .inl (offK _ (by simp) q)
  · refine (h.attempt m).imp (·.grows g g') fun t => ⟨(offK _ (by simp) (by simp)).trans t.1, (offK _ (by simp) (by simp)).trans t.2.1,
      (offF _ (by simp) (by simp)).trans t.2.2.1, fun y => ⟨(offF _ (by simp) (by simp)).trans (t.2.2.2 y).1, fun b =>
      (offF _ (by simp) (by simp)).trans ((t.2.2.2 y).2 b)⟩⟩
  · by_cases q : m = n
    · exact .inl (q ▸ here)
    · exact (h.coin m).imp (·.grows g g') fun t => ⟨(offK _ (by simp [q]) (by simp)).trans t.1, (offF _ (by simp [q]) (by simp)).trans t.2.1,
        fun y => (offF _ (by simp) (by simp [q])).trans (t.2.2 y)⟩

theorem touch_attempt (h : Rel C Cs cap B K B' S F) {n : Name} (job : B.jobs n.unpair.1 ≠ none) (a : K (.inr (.gifts n)) = none)
    (a' : K (.inl (.inl (.tokens n))) = none) (b : F (.inr (.inr (.gifts n))) = none) (c : ∀ a, F (.inl (.tok n a)) = none ∧ ∀ b, F (.inl (.two n a b)) = none) :
    Until S.log (touch B (.attempt n)) K (touch' (.attempt n)) F
      fun _ K₁ _ F₁ => Rel C Cs cap B K₁ B' S F₁ ∧ Touched B K₁ F₁ (.attempt n) ∧ ∀ y', Touched B K F y' → Touched B K₁ F₁ y' := by
  have c' (y) (z) (hz : ∃ a, z = .inl (.tok n a) ∨ ∃ b, z = .inl (.two n a b)) : setCell F (.inr (.inr (.gifts n))) y z = none := by
    obtain ⟨x, rfl | ⟨_, rfl⟩⟩ := hz <;> refine (update_off (by simp) _).trans ?_
    exacts [(c x).1, (c x).2 _]
  choose ψ l' s' using fun y => (anew_tokens (R := R) n).2 _ (c' y)
  have a₂ (y) : setCell K (.inr (.gifts n)) y (.inl (.inl (.tokens n))) = none := (update_off (by simp) _).trans a'
  unfold Until
  have eL : left (touch B (.attempt n)) K = (unif (p.Helper → R.Tok × (Bool → R.K))).bind fun κ => (unif _).bind fun y =>
      (left (shows n (κ + (B.desk.naming n.unpair.1).token n)) (setCell (setCell K (.inr (.gifts n)) y) (.inl (.inl (.tokens n))) κ)).map
        fun t => ((), t.2) := by
    rw [left_attempt, ro_none _ a, PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_comm ..)
    dsimp only [comp_def]
    rw [ro_none _ (a₂ y), PMF.bind_map]; rfl
  have eR : right (touch' (.attempt n)) F = (unif (p.Helper → R.Tok × (Bool → R.K))).bind fun k => (unif _).map fun y => ((), ψ y k) := by
    rw [right_attempt, ro_none _ b, PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_comm ..)
    exact (congrArg (PMF.map fun t => ((), t.2)) (l' y)).trans (PMF.map_comp ..)
  rw [eL, eR]
  refine coupled_seq (coupled_shift ((B.desk.naming n.unpair.1).token n)) ?_
  rintro κ k hk
  rw [hk]
  have g' (y) : Grows F (ψ y k) := fun z w u => grows_of_off (c' y) (s' y k).2 z w (grows_update b _ z w u)
  by_cases bad : ∀ y, Bad S.log (ψ y k)
  · refine Coupled.of_forall _ fun r hr _ => .inl ?_
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact bad x
  obtain ⟨y₀, bad⟩ := not_forall.1 bad
  have new (y) (z) (hz : ∃ a b, z = gc (.show n a b ((k a).2 b))) :
      setCell (setCell K (.inr (.gifts n)) y) (.inl (.inl (.tokens n))) κ z = none := by
    obtain ⟨x, u, rfl⟩ := hz
    refine (update_off (by simp) _).trans ((update_off (by simp) _).trans ?_)
    exact h.unasked (z := .show n x u ((k x).2 u)) (fun r => by have := (c x).2 u; rw [r] at this; cases this)
      (fun o => (h.opened _ o).1 ((c x).2 u)) (((s' y₀ k).1 x).2 u) bad
  choose φ l s using fun y => (anew_shows n k).2 _ (new y)
  simp only [left, l, PMF.map_comp]
  nth_rw 2 [← unif_patch]
  rw [PMF.map_bind]
  refine coupled_binds _ fun y _ => ?_
  rw [PMF.map_comp]
  refine coupled_maps _ fun x _ => ?_
  by_cases bad' : Bad S.log (ψ (patch y x) k)
  · exact .inl bad'
  have g : Grows K (φ y x) := fun z w u => grows_of_off (new y) (s y x).2 z w (grows_update (a₂ y) _ z w (grows_update a _ z w u))
  have offK (z) (n₁ : z ≠ .inr (.gifts n)) (n₂ : z ≠ .inl (.inl (.tokens n))) (n₃ : ¬ ∃ a b, z = gc (.show n a b ((k a).2 b))) : φ y x z = K z :=
    ((s y x).2 z n₃).trans ((update_off n₂ _).trans (update_off n₁ _))
  have offF (z) (n₁ : z ≠ .inr (.inr (.gifts n))) (n₂ : ¬ ∃ a, z = .inl (.tok n a) ∨ ∃ b, z = .inl (.two n a b)) : ψ (patch y x) k z = F z :=
    ((s' _ k).2 z n₂).trans (update_off n₁ _)
  have here : Touched B (φ y x) (ψ (patch y x) k) (.attempt n) :=
    ⟨y, patch y x, κ, job, ((s y x).2 _ (by simp)).trans ((update_off (by simp) _).trans (update_here ..)),
      ((s y x).2 _ (by simp)).trans (update_here ..), ((s' _ k).2 _ (by simp)).trans (update_here ..),
      fun u => by subst hk; exact ⟨rfl, rfl, ((s' _ _).1 u).1, fun b => ⟨((s' _ _).1 u).2 b, (s y x).1 u b⟩⟩⟩
  refine .inr ⟨h.grow g (g' _) bad' (fun z => offK _ (by simp) (by simp) (by simp)) (fun _ _ _ _ => offK _ (by simp) (by simp) (by simp))
    (fun z hz => offF _ (by simpa using (hz n).1) (by simp)) (fun z => ?_) (fun m => ?_) fun m => ?_, here, fun _ t => t.grows g (g' _)⟩
  · by_cases q : ∃ a b, gc z = gc (.show n a b ((k a).2 b))
    · obtain ⟨u, b, q⟩ := q
      cases q
      exact .inr ⟨((s' _ k).1 u).2 b, (c u).2 b, trivial⟩
    · exact .inl (offK _ (by simp) (by simp) q)
  · by_cases q : m = n
    · exact .inl (q ▸ here)
    · exact (h.attempt m).imp (·.grows g (g' _)) fun t => ⟨(offK _ (by simp [q]) (by simp) (by simp)).trans t.1,
        (offK _ (by simp) (by simp [q]) (by simp)).trans t.2.1, (offF _ (by simp [q]) (by simp)).trans t.2.2.1,
        fun y => ⟨(offF _ (by simp) (by simp [q])).trans (t.2.2.2 y).1, fun b => (offF _ (by simp) (by simp [q])).trans ((t.2.2.2 y).2 b)⟩⟩
  · exact (h.coin m).imp (·.grows g (g' _)) fun t => ⟨(offK _ (by simp) (by simp) (by simp)).trans t.1, (offF _ (by simp) (by simp)).trans t.2.1,
      fun y => (offF _ (by simp) (by simp)).trans (t.2.2 y)⟩

theorem touching : Touch := fun p R C Cs cap B K B' S F y h job => by
  by_cases t : Touched B K F y
  · unfold Until
    rw [touched_left t, touched_right t]; exact Coupled.pure (.inr ⟨h, t, fun _ => id⟩)
  cases y with
  | attempt n => obtain ⟨a, b, c, d⟩ := (h.attempt n).resolve_left t; exact touch_attempt h job a b c d
  | coin n => obtain ⟨a, b, c⟩ := (h.coin n).resolve_left t; exact touch_coin h job a b c
  | kit => exact (t trivial).elim
/-- The ignored reads of a list of items. -/
theorem touch_list (t : Touch) (ys : List Item) (h : Rel C Cs cap B K B' S F) (job : ∀ y ∈ ys, B.jobs (batch y) ≠ none) :
    Until S.log (ys.forM (touch B)) K (ys.forM touch') F
      fun _ K₁ _ F₁ => Rel C Cs cap B K₁ B' S F₁ ∧ (∀ y ∈ ys, Touched B K₁ F₁ y) ∧ ∀ y', Touched B K F y' → Touched B K₁ F₁ y' := by
  induction ys generalizing K F with
  | nil => exact Until.pure ⟨h, nofun, fun _ => id⟩
  | cons y ys ih =>
    show Until S.log (touch B y >>= fun _ => ys.forM (touch B)) K (touch' y >>= fun _ => ys.forM touch') F _
    refine (t p R C Cs cap B K B' S F y h (job y List.mem_cons_self)).bind fun _ K₁ _ F₁ _ k => ?_
    exact (ih k.1 fun y hy => job y (List.mem_cons_of_mem _ hy)).mono fun _ _ _ _ _ k' =>
      ⟨k'.1, List.forall_mem_cons.2 ⟨k'.2.2 _ k.2.1, k'.2.1⟩, fun y' u => k'.2.2 _ (k.2.2 _ u)⟩

end OutsideTables.Wire.Ties
