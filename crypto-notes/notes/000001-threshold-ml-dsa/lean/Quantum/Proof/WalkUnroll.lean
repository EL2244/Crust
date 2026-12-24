import Quantum.Proof.WalkShift
import Common.Prog
import Common.Oracle
/-! # Routines of depth j as moves -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

/-- The matrix that sends the basis state b to e b. -/
def placing (e : B → B') : Matrix B' B ℂ := fun b' b => if b' = e b then 1 else 0
omit [Fintype B] in
theorem placing_iso [DecidableEq B] {e : B → B'} (he : Function.Injective e) : (placing e).conjTranspose * placing e = 1 := by
  ext b c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, placing, Matrix.one_apply]
  rw [sum_eq_single (e b) (fun x _ hx => by simp [hx]) (by simp)]
  simp [he.eq_iff]
omit [Fintype C] [Fintype V] [Nonempty V] [Fintype B'] in
theorem app_placing {e : B → B'} (he : Function.Injective e) (Ψ : St B C V) (b : B) (h : C → V) :
    app (placing e) Ψ (e b) h = Ψ b h := by
  simp [app, placing, Matrix.mulVec, dotProduct, he.eq_iff]
theorem moves_placing {e : B → B'} (he : Function.Injective e) : Moves op 0 k (app (placing e) : St B C V → St B' C V) :=
  moves_iso _ (placing_iso he)
theorem Moves.unplace {e : B' → B''} (he : Function.Injective e) {f : St B C V → St B' C V}
    (h : Moves op r k (app (placing e) ∘ f)) : Moves op r k f := h.undo _ (placing_iso he)
/-- A renaming of basis states is free. -/
theorem moves_equiv (e : B' ≃ B) : Moves op 0 k fun (Ψ : St B C V) (b : B') h => Ψ (e b) h := by
  convert moves_placing (op := op) (k := k) (C := C) (V := V) e.symm.injective using 1
  funext Ψ b h
  simpa using (app_placing e.symm.injective Ψ (e b) h).symm

variable {A ι : Type} [Fintype A] [AddCommGroup A] [Fintype ι]
/-- A shift by a value that the sector fixes is free. -/
theorem moves_const {S : Type} [Fintype S] (a : S → A) :
    Moves op 0 k fun (Ψ : St (S × A) C V) (z : S × A) h => Ψ (z.1, z.2 - a z.1) h :=
  moves_equiv ⟨fun z => (z.1, z.2 - a z.1), fun z => (z.1, z.2 + a z.1), fun _ => by simp, fun _ => by simp⟩
/-- A shift by maps of the values at one open cell for each index. -/
theorem moves_heads {S : Type} [Fintype S] (x : S → ι → Option C) (hx : ∀ s i c, x s i = some c → op c)
    (e : S → ι → V → A) : Moves op 1 (Fintype.card ι) fun (Ψ : St (S × A) C V) (z : S × A) h =>
      Ψ (z.1, z.2 - ∑ i, (x z.1 i).elim 0 fun c => e z.1 i (h c)) h := by
  have key := moves_shift (op := op) (k := Fintype.card ι) (C := C) (V := V)
    (fun s c u => ∑ i, if x s i = some c then e s i u else 0)
    (fun s c hc u => sum_eq_zero fun i _ => if_neg fun h => hc (hx s i c h)) fun s => by
      refine le_trans (card_le_card (t := univ.biUnion fun i => (x s i).toFinset) fun c hc => ?_) ?_
      · by_contra hn
        refine (mem_filter.1 hc).2 fun u => sum_eq_zero fun i _ => if_neg fun h => hn ?_
        exact mem_biUnion.2 ⟨i, mem_univ _, by simp [h]⟩
      · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
        cases x s i <;> simp
  convert key using 1
  funext Ψ z h
  congr 3
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases x z.1 i <;> simp

/-- The first call of a routine, if it makes one. -/
def headOf : Prog C (fun _ => V) A → Option C
  | .ask c _ => some c
  | _ => none
/-- The routine after its first call has returned v. -/
def tailOf : Prog C (fun _ => V) A → V → Prog C (fun _ => V) A
  | .ask _ f, v => f v
  | p, _ => p
variable {o : C → Bool}
omit [Fintype C] [Fintype V] [Nonempty V] [Fintype A] [AddCommGroup A] in
theorem head_open {p : Prog C (fun _ => V) A} {j c} (hp : Law.Plain o p j) (hc : headOf p = some c) : o c := by
  cases p with
  | ask x f => cases hc; exact hp.1
  | _ => cases hc
omit [Fintype C] [Fintype V] [Nonempty V] [Fintype A] [AddCommGroup A] in
theorem tail_plain {p : Prog C (fun _ => V) A} {j} (hp : Law.Plain o p (j + 1)) (v : V) :
    Law.Plain o (tailOf p v) j := by
  cases p with
  | ret a => trivial
  | draw p f => exact hp.elim
  | ask x f => exact hp.2.2 v
omit [Fintype C] [Fintype V] [Nonempty V] [Fintype A] in
theorem value_tail (h : C → V) (p : Prog C (fun _ => V) A) (v : V) :
    value h (tailOf p ((headOf p).elim v h)) = value h p := by
  cases p <;> rfl
omit [Fintype C] [Fintype V] [Nonempty V] [Fintype A] in
theorem value_zero {p : Prog C (fun _ => V) A} (hp : Law.Plain o p 0) (h h' : C → V) : value h p = value h' p := by
  cases p with
  | ask x f => exact absurd hp.2.1 (lt_irrefl 0)
  | _ => rfl

/-- The map of a layer whose routines are f. -/
abbrev adding {S : Type} (f : S → ι → Prog C (fun _ => V) A) (Ψ : St (S × A) C V) : St (S × A) C V :=
  fun z h => Ψ (z.1, z.2 - ∑ i, value h (f z.1 i)) h
theorem unroll_zero {S : Type} [Fintype S] (f : S → ι → Prog C (fun _ => V) A) (hf : ∀ s i, Law.Plain o (f s i) 0) :
    Moves op 0 k (adding f) := by
  convert moves_const (op := op) (k := k) (C := C) (V := V)
    fun s => ∑ i, value (fun _ => Classical.arbitrary V) (f s i) using 1
  funext Ψ z h
  simp only [adding]
  congr 3
  exact sum_congr rfl fun i _ => value_zero (hf _ i) _ _
theorem unroll_one {S : Type} [Fintype S] (f : S → ι → Prog C (fun _ => V) A) (hf : ∀ s i, Law.Plain o (f s i) 1) :
    Moves (o ·) 1 (Fintype.card ι) (adding f) := by
  let h0 : C → V := fun _ => Classical.arbitrary V
  have key := (moves_heads (op := (o ·)) (fun s i => headOf (f s i)) (fun s i c => head_open (hf s i))
    fun s i u => value h0 (tailOf (f s i) u)).comp (moves_const (op := (o ·)) (k := Fintype.card ι) (C := C) (V := V)
      fun s => ∑ i, if headOf (f s i) = none then value h0 (f s i) else 0)
  convert key using 1
  funext Ψ z h
  simp only [adding, Function.comp, sub_sub, ← sum_add_distrib]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  have := hf z.1 i
  generalize f z.1 i = p at this
  cases p with
  | ret a => simp [headOf, value]
  | draw p f => exact this.elim
  | ask x f => simpa [headOf, tailOf, value] using value_zero (this.2.2 (h x)) h h0
/-- A further call costs two layers: one writes the first values into a new register, and one erases them. -/
theorem unroll_step [AddCommGroup V] {j : ℕ} (ih : ∀ {S : Type} [Fintype S] (f : S → ι → Prog C (fun _ => V) A),
      (∀ s i, Law.Plain o (f s i) j) → Moves (o ·) r (Fintype.card ι) (adding f))
    {S : Type} [Fintype S] (f : S → ι → Prog C (fun _ => V) A) (hf : ∀ s i, Law.Plain o (f s i) (j + 1)) :
    Moves (o ·) (r + 2) (Fintype.card ι) (adding f) := by
  let e : S × A → (S × A) × (ι → V) := fun z => (z, 0)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  let sw : (S × (ι → V)) × A ≃ (S × A) × (ι → V) :=
    ⟨fun z => ((z.1.1, z.2), z.1.2), fun z => ((z.1.1, z.2), z.1.2), fun _ => rfl, fun _ => rfl⟩
  have heads := fun g : S × A → ι → V → ι → V => moves_heads (op := (o ·)) (fun (z : S × A) i => headOf (f z.1 i))
    (fun z i c => head_open (hf z.1 i)) g
  have key := (((((moves_placing (op := (o ·)) (k := Fintype.card ι) (C := C) (V := V) he).comp
    (heads fun _ i u => Pi.single i u)).comp (moves_equiv sw)).comp
    (ih (fun (z : S × (ι → V)) i => tailOf (f z.1 i) (z.2 i)) fun z i => tail_plain (hf z.1 i) _)).comp
    (moves_equiv sw.symm)).comp (heads fun _ i u => -Pi.single i u)
  refine Moves.unplace he ?_
  convert key using 1
  · omega
  funext Ψ ⟨⟨s, a⟩, w⟩ h
  have first : ∑ i, ((headOf (f s i)).elim 0 fun c => Pi.single i (h c) : ι → V) = fun i => (headOf (f s i)).elim 0 h := by
    rw [← univ_sum_single fun i => (headOf (f s i)).elim 0 h]
    refine sum_congr rfl fun i _ => ?_
    cases headOf (f s i) <;> simp
  have back : ∑ i, ((headOf (f s i)).elim 0 fun c => -Pi.single i (h c) : ι → V) =
      -fun i => (headOf (f s i)).elim 0 h := by
    rw [← first, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases headOf (f s i) <;> simp
  simp only [Function.comp, adding, sw, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, first, back, sub_neg_eq_add,
    add_sub_cancel_right]
  by_cases hw : w = 0
  · subst hw
    refine (app_placing he _ (s, a) h).trans (Eq.trans ?_ (app_placing he Ψ (s, _) h).symm)
    simp only [adding, zero_add, value_tail]
  · simp [app, placing, Matrix.mulVec, dotProduct, e, hw]

theorem moves_unroll {S A ι : Type} [Fintype S] [Fintype A] [AddCommGroup A] [Fintype ι] (o : C → Bool) (j : ℕ)
    (f : S → ι → Prog C (fun _ => V) A) (hf : ∀ s i, Law.Plain o (f s i) j) :
    Moves (o ·) (2 * j - 1) (Fintype.card ι) fun (Ψ : St (S × A) C V) (z : S × A) h =>
      Ψ (z.1, z.2 - ∑ i, value h (f z.1 i)) h := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  let _ : AddCommGroup V := (Fintype.equivFinOfCardEq hn).addCommGroup
  have key : ∀ (j : ℕ) {S : Type} [Fintype S] (f : S → ι → Prog C (fun _ => V) A),
      (∀ s i, Law.Plain o (f s i) (j + 1)) → Moves (o ·) (2 * j + 1) (Fintype.card ι) (adding f) := by
    intro j
    induction j with
    | zero => exact fun f hf => unroll_one f hf
    | succ j ih => exact fun f hf => unroll_step ih f hf
  cases j with
  | zero => exact unroll_zero f hf
  | succ j => exact key j f hf
end Common.Walk
