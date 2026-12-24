import Gyre.Async.Proof.Digests.Plan
import Gyre.Async.Proof.Keys.Field
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical

section Fibres
variable {α β : Type}
def Fib (f : α → β) : Prop := ∀ b, {a | f a = b}.Finite
theorem Fib.list {f : α → β} (hf : Fib f) : Fib (List.map f)
  | [] => (Set.finite_singleton []).subset fun k hk => List.map_eq_nil_iff.1 hk
  | b :: l => ((hf b).image2 List.cons (hf.list l)).subset fun k hk => by
    obtain ⟨a, k', rfl, h1, h2⟩ := List.map_eq_cons_iff.1 hk
    exact ⟨a, h1, k', h2, rfl⟩
theorem Fib.option {f : α → β} (hf : Fib f) : Fib (Option.map f)
  | none => (Set.finite_singleton none).subset fun k hk => Option.map_eq_none_iff.1 hk
  | some b => ((hf b).image some).subset fun k hk => by
    obtain ⟨a, rfl, h⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨a, h, rfl⟩
theorem Fib.field {γ : Type} {f : γ → γ} (hf : Fib f) {F : α → α} (get : α → γ) (set : α → γ → α)
    (h1 : ∀ a, get (F a) = f (get a)) (h2 : ∀ a, set (F a) (get a) = a) : Fib F := fun b =>
  ((hf (get b)).image (set b)).subset fun a ha => ⟨get a, by rw [← ha]; exact (h1 a).symm, by rw [← ha]; exact h2 a⟩
end Fibres

section Maps
variable {A : Type} {g g' : Leaf ℕ A → Leaf ℕ A}
theorem fib_hd (h : Fib g) : Fib (onHd g) :=
  h.list.list.field (·.roots) (fun H r => { H with roots := r }) (fun _ => rfl) fun _ => rfl
theorem fib_sts (h : Fib g) : Fib (onSts g) := by
  have say : Fib (onSay g) := (fib_hd h).field (·.hd) (fun y H => { y with hd := H }) (fun _ => rfl) fun _ => rfl
  have st : Fib (onStmt g) := say.option.list.field (·.about) (fun y r => { y with about := r }) (fun _ => rfl) fun _ => rfl
  exact Fib.list (st.field (F := fun y : ℕ × Stmt ℕ A => (y.1, onStmt g y.2)) (·.2) (fun y z => (y.1, z)) (fun _ => rfl) fun _ => rfl)
theorem fib_digest (h : Fib g) : Fib (onDigest g) :=
  (fib_sts h).field (·.deal) (fun y r => { y with deal := r }) (fun _ => rfl) fun _ => rfl
theorem fib_proof (h : Fib g) : Fib (onProof g) :=
  (fib_digest h).option.field (·.dg) (fun y r => { y with dg := r }) (fun _ => rfl) fun _ => rfl
theorem hd_comp (H : Header ℕ A) : onHd g (onHd g' H) = onHd (g ∘ g') H := by simp [onHd, Function.comp_def]
theorem sts_comp (D : Stmts ℕ A) : onSts g (onSts g' D) = onSts (g ∘ g') D := by
  have : onSay g ∘ onSay g' = onSay (g ∘ g') := funext fun y => by simp [onSay, hd_comp]
  have st (y : Stmt ℕ A) : onStmt g (onStmt g' y) = onStmt (g ∘ g') y := by
    simp only [onStmt, List.map_map, Option.map_comp_map, this]
  simp only [onSts, List.map_map, Function.comp_def, st]
theorem digest_comp (y : Digest ℕ A) : onDigest g (onDigest g' y) = onDigest (g ∘ g') y := by simp [onDigest, sts_comp]
theorem proof_comp (y : Proof ℕ A) : onProof g (onProof g' y) = onProof (g ∘ g') y := by
  simp [onProof, digest_comp, Function.comp_def]
theorem hd_id (H : Header ℕ A) : onHd id H = H := by simp [onHd]
theorem sts_id (D : Stmts ℕ A) : onSts id D = D := by
  have : onSay (id : Leaf ℕ A → _) = id := funext fun y => by simp [onSay, hd_id]
  simp [onSts, onStmt, this]
theorem digest_id (y : Digest ℕ A) : onDigest id y = y := by simp [onDigest, sts_id]
theorem proof_id (y : Proof ℕ A) : onProof id y = y := by
  have : onDigest (id : Leaf ℕ A → _) = id := funext digest_id
  simp [onProof, this]
end Maps

variable {L : Type} [Field L] [Algebra Fq L] {g g' : Leaf ℕ (V L) → Leaf ℕ (V L)}
theorem place_comp (x : Place (V L)) : onPlace g (onPlace g' x) = onPlace (g ∘ g') x := by
  cases x <;> simp only [onPlace, hd_comp, digest_comp, proof_comp]
theorem place_id (x : Place (V L)) : onPlace id x = x := by
  cases x <;> simp only [onPlace, hd_id, digest_id, proof_id]
theorem mul_comp (x : MulCall (V L)) : onMul g (onMul g' x) = onMul (g ∘ g') x := by
  simp [onMul, proof_comp, sts_comp, Function.comp_def]
theorem mul_id (x : MulCall (V L)) : onMul id x = x := by
  have : onSts (id : Leaf ℕ (V L) → _) = id := funext sts_id
  simp [onMul, proof_id, this]
theorem fib_mul (h : Fib g) : Fib (onMul g) := fun b =>
  (((fib_sts h).list b.ds).image2 (fun ds pf => ({ b with ds := ds, pf := pf } : MulCall (V L))) (fib_proof h b.pf)).subset
    fun a ha => ⟨a.ds, by rw [← ha]; rfl, a.pf, by rw [← ha]; rfl, by rw [← ha]; rfl⟩
theorem fib_place (h : Fib g) : Fib (onPlace g) := by
  intro b
  cases b with
  | deal s i n H =>
    refine ((fib_hd h H).image (Place.deal s i n)).subset fun a ha => ?_
    cases a <;> cases ha
    exact ⟨_, rfl, rfl⟩
  | kings dg =>
    refine ((fib_digest h dg).image Place.kings).subset fun a ha => ?_
    cases a <;> cases ha
    exact ⟨_, rfl, rfl⟩
  | check s st j last pf =>
    refine ((fib_proof h pf).image (Place.check s st j last)).subset fun a ha => ?_
    cases a <;> cases ha
    exact ⟨_, rfl, rfl⟩
  | stream s b i l k u =>
    refine (Set.finite_singleton (Place.stream s b i l k u)).subset fun a ha => ?_
    cases a <;> cases ha
    rfl
  | key s b i l =>
    refine (Set.finite_singleton (Place.key s b i l)).subset fun a ha => ?_
    cases a <;> cases ha
    rfl
  | offset s b i l =>
    refine (Set.finite_singleton (Place.offset s b i l)).subset fun a ha => ?_
    cases a <;> cases ha
    rfl

def zero (lf : Leaf ℕ (V L)) : Leaf ℕ (V L) := { lf with part := 0 }
variable (p : Game.Setup L) (τ : Place (V L) → V L)
theorem zero_back : zero ∘ back p τ = zero := funext fun lf => by
  simp only [Function.comp, back]; split <;> rfl
theorem back_back : back p τ ∘ back p (-τ) = id := funext fun lf => by
  simp only [Function.comp, back, id]
  by_cases h : Moves p lf.sid ∧ p.pair lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ lf.h ∈ lf.sid.positions)
  · simp [h, diag]
  · simp [h]
theorem back_congr {τ' : Place (V L) → V L} (h : ∀ s b i l, τ (.offset s b i l) = τ' (.offset s b i l)) :
    back p τ = back p τ' := funext fun lf => by simp only [back, h]
theorem retable_congr {τ' : Place (V L) → V L} (h : ∀ s b i l, τ (.offset s b i l) = τ' (.offset s b i l)) :
    retable p τ = retable p τ' := funext fun ρ => funext fun x => by
  cases x <;> simp only [retable, back_congr p τ h, h]
theorem retable_inj : Function.Injective (retable p τ) := fun ρ ρ' e => funext fun x => by
  have other (y) (hy : retable p τ ρ (onPlace (back p (-τ)) y) = ρ (onPlace (back p τ) (onPlace (back p (-τ)) y)))
      (hy' : retable p τ ρ' (onPlace (back p (-τ)) y) = ρ' (onPlace (back p τ) (onPlace (back p (-τ)) y))) : ρ y = ρ' y := by
    rw [place_comp, back_back, place_id] at hy hy'
    rw [← hy, ← hy', e]
  cases x with
  | key s b i l => exact funext fun c => sub_left_injective (congrFun (congrFun e (.key s b i l)) c)
  | _ => exact other _ rfl rfl
theorem reMul_inj : Function.Injective (reMul p τ) := fun υ υ' e => funext fun x => by
  have := congrFun e (onMul (back p (-τ)) x)
  simpa only [reMul, mul_comp, back_back, mul_id] using this
theorem field_retable (hτ : Lies sidOf τ) (ρ) : inField sidOf (retable p τ ρ) = retable p τ (inField sidOf ρ) :=
  funext fun x => funext fun c => by
    cases x with
    | key s b i l =>
      have e : (onto L (degree s.committee) (τ (.offset s b i l) 0) : L) = τ (.offset s b i l) 0 :=
        onto_of_mem (hτ (.offset s b i l) 0)
      show (onto L (degree s.committee) (ρ (.key s b i l) c - if Moves p s ∧ p.pair s i l then
        p.lag s c • τ (.offset s b i l) 0 else 0) : L) = onto L (degree s.committee) (ρ (.key s b i l) c) -
          if Moves p s ∧ p.pair s i l then p.lag s c • τ (.offset s b i l) 0 else 0
      split <;> simp [e]
    | _ => rfl
theorem field_reMul (υ) : inField (·.s) (reMul p τ υ) = reMul p τ (inField (·.s) υ) := rfl

structure Closed (S : Finset (Place (V L))) (M : Finset (MulCall (V L))) : Prop where
  place : ∀ x ∈ S, ∀ y, onPlace zero y = onPlace zero x → y ∈ S
  key : ∀ s b i l, .offset s b i l ∈ S → .key s b i l ∈ S
  mul : ∀ x ∈ M, ∀ y, onMul zero y = onMul zero x → y ∈ M
theorem exists_saturated {X : Type} {f : X → X} (hf : Fib f) (S : Finset X) : ∃ S' : Finset X, S ⊆ S' ∧
    (∀ x ∈ S', ∀ y, f y = f x → y ∈ S') ∧ ∀ y ∈ S', ∃ x ∈ S, f y = f x := by
  refine ⟨S.biUnion fun x => (hf (f x)).toFinset, fun x hx => ?_, fun x hx y e => ?_, fun y hy => ?_⟩
  · exact Finset.mem_biUnion.2 ⟨x, hx, (Set.Finite.mem_toFinset _).2 rfl⟩
  · obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_biUnion.2 ⟨z, hz, (hf _).mem_toFinset.2 (e.trans ((hf _).mem_toFinset.1 h))⟩
  · obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.1 hy
    exact ⟨z, hz, (hf _).mem_toFinset.1 h⟩
variable [Fintype L]
theorem fib_zero : Fib (zero (L := L)) := fun b =>
  (Set.finite_range fun v : V L => ({ b with part := v } : Leaf ℕ (V L))).subset fun a ha => ⟨a.part, by cases ha; rfl⟩
theorem exists_closed (S : Finset (Place (V L))) (M : Finset (MulCall (V L))) : ∃ S' M', S ⊆ S' ∧ M ⊆ M' ∧ Closed S' M' := by
  let k : Place (V L) → Place (V L) := fun | .offset s b i l => .key s b i l | x => x
  obtain ⟨S', h1, h2, h3⟩ := exists_saturated (fib_place fib_zero) (S ∪ S.image k)
  obtain ⟨M', m1, m2, -⟩ := exists_saturated (fib_mul fib_zero) M
  refine ⟨S', M', Finset.subset_union_left.trans h1, m1, h2, fun s b i l h => h1 ?_, m2⟩
  obtain ⟨x, hx, e⟩ := h3 _ h
  have : x = .offset s b i l := by cases x <;> cases e; rfl
  subst this
  rcases Finset.mem_union.1 hx with hx | hx
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem k hx)
  · obtain ⟨y, -, e⟩ := Finset.mem_image.1 hx
    cases y <;> cases e

variable {S : Finset (Place (V L))} {M : Finset (MulCall (V L))}
def turn (a : S → V L) : S → V L := fun x => retable p (inField sidOf (table S a)) (table S a) x
def turnMul (b : M → V L) : M → V L := fun x => reMul p τ (table M b) x
theorem table_turn (h : Closed S M) (a : S → V L) :
    table S (turn p a) = retable p (inField sidOf (table S a)) (table S a) := funext fun x => by
  by_cases hx : x ∈ S
  · simp only [table, dif_pos hx, turn]
  have out (y) (hy : y ∉ S) : table S a y = 0 := dif_neg hy
  have other : table S a (onPlace (back p (inField sidOf (table S a))) x) = 0 :=
    out _ fun hy => hx (h.place _ hy x (by rw [place_comp, zero_back]))
  rw [show table S (turn p a) x = 0 from dif_neg hx]
  cases x with
  | key s b i l =>
    funext c
    simp [retable, out _ hx, inField, out _ fun ho => hx (h.key s b i l ho)]
  | _ => exact other.symm
theorem table_turnMul (h : Closed S M) (b : M → V L) : table M (turnMul p τ b) = reMul p τ (table M b) := funext fun x => by
  by_cases hx : x ∈ M
  · simp only [table, dif_pos hx, turnMul]
  rw [show table M (turnMul p τ b) x = 0 from dif_neg hx]
  have : onMul (back p τ) x ∉ M := fun hy => hx (h.mul _ hy x (by rw [mul_comp, zero_back]))
  simp only [reMul, table, dif_neg this]
theorem table_inj {X Y : Type} [Zero Y] (S : Finset X) : Function.Injective (table S : (S → Y) → X → Y) :=
  fun a a' e => funext fun x => by simpa only [table, dif_pos x.2] using congrFun e x.1
theorem turn_bij (h : Closed S M) : Function.Bijective (turn p (S := S)) := Finite.injective_iff_bijective.1 fun a a' e => by
  have e1 := congrArg (table S) e
  rw [table_turn p h, table_turn p h] at e1
  have off (s b i l) : table S a (.offset s b i l) = table S a' (.offset s b i l) := congrFun e1 (.offset s b i l)
  rw [retable_congr p _ fun s b i l => inField_congr sidOf (off s b i l)] at e1
  exact table_inj S (retable_inj p _ e1)
theorem turnMul_bij (h : Closed S M) : Function.Bijective (turnMul p τ (M := M)) :=
  Finite.injective_iff_bijective.1 fun b b' e => by
    have e1 := congrArg (table M) e
    rw [table_turnMul p τ h, table_turnMul p τ h] at e1
    exact table_inj M (reMul_inj p τ e1)
end Gyre.Async.Digests
