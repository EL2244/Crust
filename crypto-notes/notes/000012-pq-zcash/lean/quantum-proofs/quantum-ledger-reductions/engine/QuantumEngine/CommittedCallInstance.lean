import QuantumEngine.ZidChainSeals
/-! An instance of Sys with a list of shapes: a committed call, read at the step that the shape names and checked by the
coin of the last step. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
/-- Calls are rounds (step, state, root), shapes, and committed data. -/
abbrev Call1 (R : ℕ) (Y S M : Type) := (Fin (R + 1) × Y × Y) ⊕ S ⊕ M
variable {A Y Val S M : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Val] [DecidableEq Val] [Fintype S] [Fintype M]
  {R n : ℕ} [DecidableEq (Call1 R Y S M)] [LinearOrder (Call1 R Y S M)] (rt : S → Fin (R + 1))
/-- A round has the place of its step.  All shapes share one place, and so do all committed data. -/
def place1 : Call1 R Y S M → ℕ ⊕ Bool := Sum.elim (fun z => .inl z.1) (Sum.elim (fun _ => .inr false) fun _ => .inr true)
/-- At the step rt s of the shape s, look up the root. -/
def under (o : Option S) (z : Fin (R + 1) × Y × Y) : Tr (ℕ ⊕ Bool) (Call1 R Y S M) Y (Option S × Option M) :=
  if o.map rt = some z.1 then .ask (.inr true) z.2.2 fun a => .ret (o, (Option.bind a Sum.getRight?).bind Sum.getRight?)
  else .ret (o, none)
theorem under_spec (f) (o : Option S) (z : Fin (R + 1) × Y × Y) : ((under (M := M) rt o z).eval f).1 = o ∧
    ∀ π, (under (M := M) rt o z).count f π = if o.map rt = some z.1 ∧ .inr true = π then 1 else 0 := by
  unfold under; split_ifs with c <;> simp [Tr.eval, Tr.count, c]
/-- The first state is the digest of the shape. -/
def blk1 : Blk (place1 : Call1 R Y S M → _) Y (Fin (R + 1) × Y × Y) (Option S × Option M) R 1 where
  st z := z.1
  sd z := z.2.1
  call := .inl
  rnd := Sum.getLeft?
  rnd_call _ := rfl
  sp := .inl
  sp_inj := Sum.inl_injective
  pl_call _ := rfl
  tb0 z := .ask (.inr false) z.2.1 fun a => under rt ((Option.bind a Sum.getRight?).bind Sum.getLeft?) z
  tb T := under rt T.1
  owner T := Sum.elim (fun _ => none) fun b => if b then T.1.map fun s => rt s else some 0
  owner_sp _ _ := rfl
  few0 z D π e := by
    simp only [Tr.count, Tr.eval, under_spec]
    generalize Option.bind _ Sum.getLeft? = o
    rcases π with k | _ | _ <;> rcases o with _ | s <;> simp [show z.1 = 0 from Fin.ext e]
  few T z D π _ := by
    rw [(under_spec rt _ _ _).2]
    rcases π with k | _ | _ <;> rcases T with ⟨_ | s, _⟩ <;> simp [Fin.ext_iff]
  one := le_rfl
theorem tab1 {log D : DB (Call1 R Y S M) Y} (c : Cons place1 log D) {zs : ℕ → Fin (R + 1) × Y × Y} {s : S} (e : log (.inr (.inl s)) = some (zs 0).2.1)
    (i : ℕ) : (blk1 (M := M) rt).tab (lk place1 D) zs i = (under rt (some s) (zs i)).eval (lk place1 D) := by
  have k : ((blk1 (M := M) rt).tb0 (zs 0)).eval (lk place1 D) = (under rt (some s) (zs 0)).eval (lk place1 D) := by
    have := c _ _ e
    simp only [blk1, Tr.eval]; rw [show lk place1 D (.inr false) (zs 0).2.1 = _ from this]; rfl
  cases i with
  | zero => exact k
  | succ i => rw [Blk.tab, k]; simp only [blk1, under_spec]
/-- The shape in the table of step 0, and the data in the table of the step that it names. -/
def read1 (v : View (Fin (R + 1) × Y × Y) (Option S × Option M) Val R) : Option (S × M) :=
  v.bind fun f => ((f 0).1.bind (·.2.1)).bind fun s => ((f (rt s)).1.bind (·.2.2)).map fun m => (s, m)
variable (tru : S × M → Prop) (tst : S × M → Finset Val) (ok0 : Finset Val)
  (list : A → Fin n → Option ((ℕ → Fin (R + 1) × Y × Y) × Fin (R + 1) × S × M))
/-- The committed data are accepted if the last coin lies in tst; Good says that they are true. -/
def sys1 : Sys (place1 : Call1 R Y S M → _) A Y (Fin (R + 1) × Y × Y) Val (Option S × Option M) R 1 n where
  B := blk1 rt
  Op := S × M
  𝒵 := univ
  ok0 := ok0
  Bad v := (read1 rt v).elim ∅ fun x => if tru x then ∅ else ok0 ∩ tst x
  Acc _ ρ r x := (rt x.1 : ℕ) ≤ r ∧ ρ r ∈ ok0 ∩ tst x
  In x i T := (i = 0 → T.1 = some x.1) ∧ (i = rt x.1 → T.2 = some x.2)
  Good v _ := ∃ x, read1 rt v = some x ∧ tru x
  RB zs T ρ r x a i b := by
    have e : read1 rt (view R zs T ρ r) = some x := by
      simp [read1, view, (i 0 (Nat.zero_le _)).1 rfl, a.1, (i _ a.1).2 rfl]
    exact ⟨x, e, by_contra fun c => b r le_rfl (by simpa [e, c] using a.2)⟩
  Opened log zs x := log (.inr (.inl x.1)) = some (zs 0).2.1 ∧ (zs (rt x.1)).1 = rt x.1 ∧
    log (.inr (.inr x.2)) = some (zs (rt x.1)).2.2
  opened log D zs x i c o := by
    rw [tab1 rt c o.1]
    refine ⟨fun _ => (under_spec rt _ _ _).1, fun e => ?_⟩
    have := c _ _ o.2.2
    rw [e, under, if_pos (by simp [o.2.1]), Tr.eval, show lk place1 D (.inr true) _ = _ from this]; rfl
  list := list
theorem sys1_ok {ϵ : ℝ} (ϵ0 : 0 ≤ ϵ) (h : ∀ x, ¬ tru x → ((ok0 ∩ tst x).card : ℝ) ≤ ϵ * Fintype.card Val) (l) :
    (sys1 rt tru tst ok0 list).Bad l ⊆ ok0 ∧ (((sys1 rt tru tst ok0 list).Bad l).card : ℝ) ≤ ϵ * Fintype.card Val := by
  have z : ((∅ : Finset Val).card : ℝ) ≤ ϵ * Fintype.card Val := by rw [card_empty, Nat.cast_zero]; positivity
  simp only [sys1]
  rcases read1 rt l with _ | x
  · exact ⟨empty_subset _, z⟩
  · simp only [Option.elim]; split_ifs with c
    exacts [⟨empty_subset _, z⟩, ⟨inter_subset_left, h x c⟩]
/-- Every shape s has a logged proof that opens any data m.  Its reading finds them at step rt s and at no other step,
and that step owns the place that all data share.  If they are false, the coins that accept them are bad. -/
theorem sys1_shapes (s : S) (m : M) : ∃ (log : DB (Call1 R Y S M) Y) (zs : ℕ → _), Cons place1 log log ∧ (sys1 rt tru tst ok0 list).B.Logged log zs R ∧
    (sys1 rt tru tst ok0 list).Opened log zs (s, m) ∧
    let T := (sys1 rt tru tst ok0 list).B.tab (lk place1 log) zs
    (∀ i ≤ R, T i = (some s, if i = rt s then some m else none)) ∧
      (sys1 rt tru tst ok0 list).B.owner (T 0) (place1 (.inr (.inr m) : Call1 R Y S M)) = some (rt s : ℕ) ∧
      (¬ tru (s, m) → ∀ ρ, (sys1 rt tru tst ok0 list).Bad (view R zs T ρ R) = ok0 ∩ tst (s, m)) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let zs : ℕ → Fin (R + 1) × Y × Y := fun i => (Fin.ofNat _ i, y, y)
  let one : ℕ ⊕ Bool → Call1 R Y S M := Sum.elim (fun i => .inl (zs i)) fun b => if b then .inr (.inr m) else .inr (.inl s)
  let log : DB (Call1 R Y S M) Y := fun x => if x = one (place1 x) then some y else none
  have st : ∀ i ≤ R, ((zs i).1 : ℕ) = i := fun i hi => Nat.mod_eq_of_lt (by omega)
  have c : Cons place1 log log := fun x y' e => by
    have k : ∀ x', log x' = some y' → x' = one (place1 x') := fun x' h => by_contra fun d => by simp [log, d] at h
    refine (congrArg Finset.min (eq_singleton_iff_unique_mem.2 ⟨by simp [e], fun x' h => ?_⟩)).trans min_singleton
    simp only [mem_filter] at h
    rw [k x' h.2.2, h.2.1, ← k x e]
  have es : log (.inr (.inl s)) = some y := if_pos rfl
  have em : log (.inr (.inr m)) = some y := if_pos rfl
  suffices t : ∀ i ≤ R, (blk1 rt).tab (lk place1 log) zs i = (some s, if i = rt s then some m else none) from
    ⟨log, zs, c, ⟨st, fun i hi => if_pos (congrArg (fun j => Sum.inl (zs j)) (st i hi.le).symm)⟩,
      ⟨es, Fin.ext (st _ (rt s).is_le), em⟩, t, (congrArg ((blk1 rt).owner · _) (t 0 R.zero_le)).trans rfl,
      fun f ρ => by simp [sys1, read1, view, t 0 R.zero_le, t _ (rt s).is_le, (rt s).is_le, f]⟩
  intro i hi
  rw [tab1 rt c es i, under]
  by_cases e : i = rt s
  · rw [if_pos e, if_pos (by exact congrArg some (Fin.ext (e.symm.trans (st i hi).symm))), Tr.eval, show lk place1 log (.inr true) _ = _ from c _ _ em]; rfl
  · rw [if_neg e, if_neg (by simpa [Fin.ext_iff, st i hi, eq_comm] using e)]; rfl

end QueryEngine
