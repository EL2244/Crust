import OutsideTables.Proof.Wire.Ties.Rel

/-! # Fresh cells, code with no draw, and code that a later board keeps -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (keeps_drawn)
open Screens (Next Stands restOf vectors_key rest_eq)

section General
variable {Z α β W : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem Grows.refl (T : Tab V) : Grows T T := fun _ _ => id
theorem Grows.trans {T T' T'' : Tab V} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun z y h => b z y (a z y h)
theorem grows_of_run {q : Prog Z V α} {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q T).support) : Grows T r.2 := fun _ _ => keeps_drawn hr
theorem Grows.fresh {T : Tab V} {z : Z} (h : T z = none) (y) : Grows T (update T z y) := fun x v e => by
  rwa [update_of_ne fun c => by subst c; rw [h] at e; cases e]

/-! ## Fresh cells -/
/-- At a fresh cell `z` the code draws from `μ` and stores the value. -/
def Fills (ν : (z : Z) → PMF (V z)) (f : Prog Z V W) (z : Z) (μ : PMF W) (put : W → V z) : Prop :=
  ∀ T, T z = none → lawWith (ro ν) f T = μ.map fun w => (w, update T z (some (put w)))
theorem fills_call (z : Z) : Fills ν (call z) z (ν z) id := fun _ h => by rw [lawWith_call, ro_none ν h]; rfl
theorem Fills.map {f : Prog Z V W} {z μ put} (h : Fills ν f z μ put) (e : W ≃ β) : Fills ν (e <$> f) z (μ.map e) (put ∘ e.symm) := fun T t => by
  rw [lawWith_map, h T t, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · μ) (funext fun w => by simp)
/-- **Distinct fresh cells are independent draws.** The table at the end holds their values, and is the same elsewhere. -/
theorem each_fresh {n : ℕ} {S : Fin n → Prop} {z : Fin n → Z} {put : (i : Fin n) → W → V (z i)} {μ : Fin n → PMF W} {f : Fin n → Prog Z V W} {d : W}
    (yes : ∀ i, S i → Fills ν (f i) (z i) (μ i) (put i)) (off : ∀ i, ¬ S i → f i = pure d) (inj : ∀ i j, S i → S j → z i = z j → i = j)
    {T : Tab V} (h : ∀ i, S i → T (z i) = none) : ∃ fin : (Fin n → W) → Tab V,
    lawWith (ro ν) (each n f) T = (each n fun i => if S i then μ i else pure d).map (fun v => (v, fin v)) ∧
      ∀ v, (∀ i, S i → fin v (z i) = some (put i (v i))) ∧ ∀ y, (∀ i, S i → z i ≠ y) → fin v y = T y := by
  induction n generalizing T with
  | zero => exact ⟨fun _ => T, (PMF.pure_map (fun v => (v, T)) _).symm, fun _ => ⟨fun i => i.elim0, fun _ _ => rfl⟩⟩
  | succ n ih =>
    let T' (a : W) : Tab V := if S 0 then update T (z 0) (some (put 0 a)) else T
    have stay (a y) (hy : S 0 → z 0 ≠ y) : T' a y = T y := by
      simp only [T']; split_ifs with s
      exacts [update_of_ne (hy s).symm _ _, rfl]
    choose fin law ends using fun a => ih (S := fun i => S i.succ) (put := fun i => put i.succ) (fun i => yes i.succ) (fun i => off i.succ)
      (fun i j a b e => Fin.succ_injective _ (inj _ _ a b e)) (T := T' a)
      fun i s => (stay a _ fun s0 e => Fin.succ_ne_zero i (inj _ _ s0 s e).symm).trans (h _ s)
    have head : lawWith (ro ν) (f 0) T = (if S 0 then μ 0 else pure d).map fun a => (a, T' a) := by
      simp only [T']; split_ifs with s
      · exact yes 0 s T (h 0 s)
      · rw [off 0 s]; exact (PMF.pure_map (fun a => (a, T)) d).symm
    refine ⟨fun v => fin (v 0) (Fin.tail v), ?_, fun v => ⟨fun i s => ?_, fun y hy => ((ends _ _).2 y fun i => hy i.succ).trans (stay _ y (hy 0))⟩⟩
    · rw [each, each, lawWith_seq, head, PMF.bind_map]
      refine Eq.trans (congrArg _ (funext fun a => ?_)) (PMF.map_bind ..).symm
      rw [comp_apply, lawWith_seq, law a, PMF.bind_map]
      exact Eq.trans (congrArg _ (funext fun v => (PMF.pure_map (fun v : Fin (n + 1) → W => (v, fin (v 0) (Fin.tail v))) (Fin.cons a v)).symm)) (PMF.map_bind ..).symm
    · cases i using Fin.cases with
      | zero =>
        refine ((ends _ _).2 _ fun i s' e => Fin.succ_ne_zero i (inj _ _ s' s e)).trans ?_
        simp only [T', if_pos s, update_self]
      | succ i => exact (ends _ _).1 i s
/-- **A constant less a sum with one uniform term is uniform.** -/
theorem sub_sum_unif {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} {μ : Fin n → PMF G} (h : ∃ i, μ i = unif G) (c : G) :
    (each n μ).map (fun v => c - ∑ i, v i) = unif G := by
  induction n generalizing c with
  | zero => exact h.elim (·.elim0)
  | succ n ih =>
    have e : (each (n + 1) μ).map (fun v => c - ∑ i, v i) = (μ 0).bind fun a => (each n fun i => μ i.succ).map fun v => c - a - ∑ i, v i := by
      refine (PMF.map_bind ..).trans (congrArg _ (funext fun a => (PMF.map_bind ..).trans (congrArg _ (funext fun v => ?_))))
      refine (PMF.pure_map ..).trans (congrArg _ ?_)
      simp [Fin.sum_univ_succ, sub_sub]
    rw [e]
    obtain ⟨i, h⟩ := h
    cases i using Fin.cases with
    | zero =>
      rw [h]
      refine (PMF.bind_comm ..).trans (Eq.trans (congrArg _ (funext fun v => ?_)) (PMF.bind_const _ _))
      refine Eq.trans (congrArg (PMF.map · _) (funext fun a => ?_)) (unif_map_equiv (Equiv.subLeft (c - ∑ i, v i)))
      exact sub_right_comm ..
    | succ i => exact Eq.trans (congrArg _ (funext fun a => ih ⟨i, h⟩ _)) (PMF.bind_const _ _)

/-! ## Code with no draw -/
theorem noDraw_bind {q : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw q) (h' : ∀ a, NoDraw (f a)) : NoDraw (q >>= f) := by
  induction q with
  | ret a => exact h' a
  | draw l k ih => exact h
  | ask z k ih => exact fun v => ih v (h v)
theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_call (z : Z) : NoDraw (call z : Prog Z V _) := fun _ => trivial
theorem noDraw_map {q : Prog Z V α} (f : α → β) (h : NoDraw q) : NoDraw (f <$> q) := noDraw_bind h fun _ => trivial
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_ite {c : Prop} {_ : Decidable c} {q q' : Prog Z V α} (h : NoDraw q) (h' : NoDraw q') : NoDraw (if c then q else q') := by
  split <;> assumption
/-- **Code with no draw that has run gives the same value on each later table.** -/
theorem pure_of_run {q : Prog Z V α} (h : NoDraw q) {T T' : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q T).support) (g : Grows r.2 T') :
    lawWith (ro ν) q T' = .pure (r.1, T') := by
  induction q generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw l k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have : T' z = some y.1 := g _ _ (keeps_drawn hr (by rw [(mem_ro ν hy).1, update_self]))
    rw [lawWith, ro_some ν this, PMF.pure_bind]; exact ih _ (h _) hr
theorem pure_later {q : Prog Z V α} (h : NoDraw q) {T T' : Tab V} {a} (e : lawWith (ro ν) q T = .pure (a, T)) (g : Grows T T') :
    lawWith (ro ν) q T' = .pure (a, T') := pure_of_run h (r := (a, T)) (by rw [e]; simp) g
/-- A drawn cell. -/
theorem call_drawn {z : Z} {T : Tab V} {y} (h : T z = some y) : lawWith (ro ν) (call z) T = .pure (y, T) := (lawWith_call ..).trans (ro_some ν h)
end General

/-! ## Code of the boards -/
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {B B' : Board R} {l : Listing p} {i : ℕ}
theorem noDraw_rest {Q : Type} {A : Q → Type} (W : Desk R) (L : Label R) : NoDraw (rest C W L : Making R Q A _) :=
  noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => trivial
theorem noDraw_tokens (n : Name) : NoDraw (B.tokens n) := noDraw_map _ (noDraw_call _)
theorem noDraw_responded (π v) : NoDraw (B.responded C l i π v) :=
  noDraw_bind (noDraw_tokens _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_rest _ _) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_call _)) fun _ => trivial
theorem rest_next (n : Next B B') (k : B.key ≠ none) (h : Stands C B l i) {Q : Type} {A : Q → Type} (L : Label R) (e : L.listing = l ∧ L.position = l.at i) :
    (rest C B'.desk L : Making R Q A _) = rest C B.desk L := by
  obtain ⟨J, a, -⟩ := h.1; obtain ⟨J', a', -⟩ := h.2
  have a : B.jobs (l.at i).attempt.unpair.1 = some J := a
  have a' : B.jobs (l.at i).kit.unpair.1 = some J' := a'
  have key : B'.desk.key = B.desk.key := by simp only [Board.desk, n.key k]
  have at' {b J} (h : B.jobs b = some J) (z : Home p) (e : z.batch = b) (x) : Screens.part B'.desk z x = Screens.part B.desk z x := by
    have o : B'.desk.book.orders b = B.desk.book.orders b := by simp only [Board.desk, h, n.jobs _ _ h]
    have : B'.desk.named b = B.desk.named b := by simp only [Board.desk, h, n.jobs _ _ h]
    funext c; simp only [Screens.part, e, o, Desk.naming, this, key]
  have all (x : Kind) : Screens.part B'.desk (homes (R := R) l.signers (l.at i) x.group) x = Screens.part B.desk (homes (R := R) l.signers (l.at i) x.group) x := by
    have zero (x : Kind) (g : x.group = 0) : Screens.part B'.desk (.enrol l.signers) x = Screens.part B.desk (.enrol l.signers) x := by
      funext c
      exact congrArg ((x.grid R).pack _ c) (vectors_key (congrFun key c) g)
    cases x
    all_goals first | exact zero _ rfl | exact at' a _ rfl _ | exact at' a' _ rfl _
  rw [rest_eq, rest_eq]
  refine congrArg (· <$> _) (funext fun r => ?_)
  simp only [restOf, e.1, e.2, all]
theorem tokens_next (n : Next B B') {m : Name} (h : B.jobs m.unpair.1 ≠ none) : B'.tokens m = B.tokens m := by
  simp only [Board.tokens, (naming_next n h).1]
theorem stands_job (h : Stands C B l i) : B.jobs (l.at i).attempt.unpair.1 ≠ none := by
  obtain ⟨J, a, -⟩ := h.1
  have a : B.jobs (l.at i).attempt.unpair.1 = some J := a
  rw [a]; nofun
theorem response_next (n : Next B B') (k : B.key ≠ none) {m : Name} (h : B.jobs m.unpair.1 ≠ none) (c) : B'.response m c = B.response m c := by
  obtain ⟨J, h⟩ := Option.ne_none_iff_exists'.1 h
  simp only [Board.response, Board.noise, Board.values, h, n.jobs _ _ h, n.key k]
/-- **A later board computes the same sum of Respond.** -/
theorem responded_next (n : Next B B') (k : B.key ≠ none) (h : Stands C B l i) (π v) : B'.responded C l i π v = B.responded C l i π v := by
  simp only [Board.responded, tokens_next n (stands_job h), rest_next n k h (.respond l i π v) ⟨rfl, rfl⟩, response_next n k (stands_job h)]

end OutsideTables.Wire.Ties
