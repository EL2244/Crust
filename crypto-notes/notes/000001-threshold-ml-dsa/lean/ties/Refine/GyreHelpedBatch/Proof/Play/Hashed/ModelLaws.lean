import Refine.GyreHelpedBatch.Proof.Play.Hashed.Plan
/-! # Values read from uniform streams are uniform -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene}

theorem unif_onto {X Y : Type} [AddCommGroup X] {_ : Fintype X} {_ : Nonempty X} [AddCommGroup Y] [Fintype Y] [Nonempty Y] (f : X → Y)
    (add : ∀ a b, f (a + b) = f a + f b) (onto : Surjective f) : (unif X).map f = unif Y :=
  Handoff.map_unif_eq_unif f fun t => let ⟨x, e⟩ := onto t; ⟨Equiv.addRight x, fun a => by rw [← e]; exact add a x⟩
theorem flat_add (a b : Stream) (i) : flat (a + b) i = flat a i + flat b i := by unfold flat; split <;> simp
theorem flat_fun (f : ℕ → Fq) {i} (h : i < 2 ^ 30) : flat (fun j => f j) i = f i := dif_pos h
theorem holders_le (i : Fin c.N) : i.val < 1024 := i.2.trans_le c.valid.1.2.2
theorem lockPlace_lt (S : List (Fin c.N)) (i) : lockPlace S i < 2048 := by
  have := holders_le i
  unfold lockPlace; split_ifs with h <;> omega
theorem lockPlace_inj (S : List (Fin c.N)) : Injective (lockPlace S) := fun i j e => by
  unfold lockPlace at e
  split_ifs at e with h1 h2 h2
  · exact (List.idxOf_inj h1.1).1 e
  · omega
  · omega
  · exact Fin.ext (by omega)
/-- A stream that holds given values up to `n`, and given locks after them. -/
theorem exists_stream (S : List (Fin c.N)) (n : ℕ) (hn : n ≤ 4000) (v : ℕ → Fq) (x : Fin c.N → F11) : ∃ s : Stream,
    (∀ k < n, flat s k = v k) ∧ ∀ i, (elem fun b => flat s (n + 11 * lockPlace S i + b)) = x i := by
  let f (k : ℕ) : Fq := if k < n then v k else
    if h : ∃ i, lockPlace S i = (k - n) / 11 then coords (x h.choose) ⟨(k - n) % 11, Nat.mod_lt _ (by omega)⟩ else 0
  refine ⟨fun j => f j, fun k hk => (flat_fun f (by omega)).trans (if_pos hk), fun i => (congrArg elem (funext fun b => ?_)).trans (elem_coords _)⟩
  have := lockPlace_lt S i
  have hb := b.2
  have e : (n + 11 * lockPlace S i + b - n) / 11 = lockPlace S i := by omega
  have h : ∃ j, lockPlace S j = (n + 11 * lockPlace S i + b - n) / 11 := ⟨i, e.symm⟩
  rw [flat_fun f (by omega)]
  simp only [f]
  rw [if_neg (by omega), dif_pos h, lockPlace_inj S (h.choose_spec.trans e)]
  congr 1
  exact Fin.ext (by simp only; omega)
theorem elem_flat (a b : Stream) (g : Fin 11 → ℕ) : (elem fun i => flat (a + b) (g i)) = (elem fun i => flat a (g i)) + elem fun i => flat b (g i) := by
  rw [← elem_add]; exact congrArg elem (funext fun i => flat_add ..)
attribute [local irreducible] flat elem lockPlace in
theorem shareIn_law (S : List (Fin c.N)) : (unif Stream).map (shareIn S) = unif (Layer.Share lock c.N) := by
  refine unif_onto (Y := Layer.Share lock c.N) _ (fun a b => ?_) fun y => ?_
  · exact Prod.ext (funext fun _ => flat_add ..) (Prod.ext (funext fun _ => flat_add ..) (Prod.ext (funext fun _ => flat_add ..)
      (Prod.ext (funext fun _ => flat_add ..) (funext fun i => elem_flat a b fun k => 3764 + 11 * lockPlace S i + k))))
  · obtain ⟨s, h1, h2⟩ := exists_stream S 3764 (by omega) (fun k => if h : k < 1280 then y.1 ⟨k, h⟩ else if h : k - 1280 < 1536 then y.2.1 ⟨_, h⟩
      else if h : k - 2816 < 308 then y.2.2.1 ⟨_, h⟩ else if h : k - 3124 < 640 then y.2.2.2.1 ⟨_, h⟩ else 0) y.2.2.2.2
    refine ⟨s, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext h2))))⟩ <;> funext i <;> have := i.2 <;>
      refine (h1 _ (by omega)).trans ?_
    · exact dif_pos _
    · rw [dif_neg (by omega), dif_pos (by omega)]; simp
    · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; simp
    · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; simp
attribute [local irreducible] flat elem lockPlace in
theorem thirdIn_law (S : List (Fin c.N)) : (unif Stream).map (thirdIn S) = unif (Third c.N) := by
  refine unif_onto _ (fun a b => ?_) fun y => ?_
  · exact Prod.ext (funext fun _ => flat_add ..) (funext fun i => elem_flat a b fun k => 640 + 11 * lockPlace S i + k)
  · obtain ⟨s, h1, h2⟩ := exists_stream S 640 (by omega) (fun k => if h : k < 640 then y.1 ⟨k, h⟩ else 0) y.2
    exact ⟨s, Prod.ext (funext fun i => (h1 _ i.2).trans (dif_pos i.2)) (funext h2)⟩
theorem first_law {n : ℕ} (hn : n ≤ 4000) : (unif Stream).map (fun s (k : Fin n) => flat s k) = unif (Fin n → Fq) :=
  unif_onto _ (fun a b => funext fun _ => flat_add ..) fun y =>
    ⟨fun j => if h : j.val < n then y ⟨j, h⟩ else 0, funext fun i => by
      have := i.2; exact (flat_fun (fun k => if h : k < n then y ⟨k, h⟩ else 0) (by omega)).trans (dif_pos i.2)⟩
theorem second_law : (unif Stream).map (fun s => ((fun k => flat s k, fun k => flat s (1280 + k)) : Vec 5 Fq × Vec 6 Fq)) = unif _ := by
  refine unif_onto _ (fun a b => Prod.ext (funext fun _ => flat_add ..) (funext fun _ => flat_add ..)) fun y => ?_
  let f (k : ℕ) : Fq := if h : k < 1280 then y.1 ⟨k, h⟩ else if h : k - 1280 < 1536 then y.2 ⟨_, h⟩ else 0
  refine ⟨fun j => f j, Prod.ext ?_ ?_⟩ <;> funext i <;> have := i.2 <;> refine (flat_fun f (by omega)).trans ?_
  · exact dif_pos _
  · simp only [f]; rw [dif_neg (by omega), dif_pos (by omega)]; simp
theorem seed_law : (unif Stream).map (fun s => elem fun b => flat s b) = unif F11 :=
  unif_onto _ (fun a b => elem_flat ..) fun y => ⟨fun j => if h : j.val < 11 then coords y ⟨j, h⟩ else 0, (congrArg elem (funext fun i => by
    have := i.2; exact (flat_fun (fun k => if h : k < 11 then coords y ⟨k, h⟩ else 0) (by omega)).trans (dif_pos i.2))).trans (elem_coords y)⟩
theorem lead_law (n : ℕ) : (unif ((Fin n → Fq) × Stream)).map (fun x => lead x.1 x.2) = unif Stream :=
  unif_onto _ (fun a b => funext fun i => by simp only [lead, Pi.add_apply]; split <;> rfl) fun y =>
    ⟨(fun i => flat y i, y), funext fun i => by simp only [lead]; split <;> simp [flat, i.2]⟩
theorem lead_lead {n m : ℕ} (h : m ≤ n) (v : Fin n → Fq) (f : Fin m → Fq) (s : Stream) : lead v (lead f s) = lead v s := by
  funext i; simp only [lead]; split_ifs <;> first | rfl | omega

/-! ## The table -/
instance : AddCommGroup (Table c.p lock) := inferInstanceAs (AddCommGroup (_ × _))
instance tableFin : Fintype (Table c.p lock) := Engine.instFintypeTable
theorem tables_eq : tables c.p lock = unif (Table c.p lock) := rfl
/-- Key generation's part of one table with the batches' part of another. -/
def mix (ω β : Table c.p lock) : Table c.p lock := (fun s => if s.2.1.isRight then ω.1 s else β.1 s, ω.2)
theorem tables_onto {X : Type} [AddCommGroup X] [Fintype X] [Nonempty X] (f : X → Table c.p lock)
    (add : ∀ a b, f (a + b) = f a + f b) (onto : Surjective f) : (unif X).map f = tables c.p lock :=
  unif_onto f add onto
theorem mix_law : ((tables c.p lock).bind fun ω => (tables c.p lock).map (mix ω)) = tables c.p lock := by
  have := tables_onto (X := Table c.p lock × Table c.p lock) (fun x => mix x.1 x.2)
    (fun a b => Prod.ext (funext fun s => by simp only [mix, Prod.fst_add, Pi.add_apply]; split <;> rfl) rfl)
    fun y => ⟨(y, y), Prod.ext (funext fun s => by simp [mix]) rfl⟩
  refine Eq.trans ?_ this
  rw [Common.unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]; rfl
/-- One more cell. -/
def Cells.place (C : Cells c) (ρ : Rid c.p) (x : Fin 2 × Fin 3 × Fin c.M × Fin c.M) (v : Stream) : Cells c :=
  fun ρ' t u a b => if (ρ', t, u, a, b) = (ρ, x) then some v else C ρ' t u a b
def Cells.none : Cells c := fun _ _ _ _ _ => .none
theorem tableOf_none (ω : Table c.p lock) : tableOf ω .none = ω := by
  refine Prod.ext (funext fun ⟨r, d, k, a, b, x⟩ => ?_) rfl
  rcases d with d | _ <;> rcases a with a | _ <;> rcases b with b | _ <;> simp [tableOf, Cells.none]
theorem put_eq (ω β : Table c.p lock) (C : Cells c) (ρ x v) (h : C ρ x.1 x.2.1 x.2.2.1 x.2.2.2 = none) :
    tableOf (mix ω β) (C.place ρ x v) = tableOf (mix ω (tableOf β (Cells.none.place ρ x v))) C := by
  refine Prod.ext (funext fun ⟨r, d, k, a, b, y⟩ => ?_) rfl
  rcases d with d | _ <;> rcases a with a | _ <;> rcases b with b | _ <;> simp only [tableOf, mix, Sum.isRight_inl, Sum.isRight_inr,
    Bool.false_eq_true, if_false, if_true]
  split_ifs with t
  · simp only [Cells.place, Cells.none]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [h]; rfl
    · rfl
  · rfl
theorem put_law (ρ : Rid c.p) (x) :
    ((tables c.p lock).bind fun β => (unif Stream).map fun v => tableOf β (Cells.none.place ρ x v)) = tables c.p lock := by
  have := tables_onto (X := Table c.p lock × Stream) (fun z => tableOf z.1 (Cells.none.place ρ x z.2)) (fun a b => ?_) fun y => ?_
  · refine Eq.trans ?_ this
    rw [Common.unif_prod, PMF.map_bind]
    simp only [PMF.map_comp]; rfl
  · refine Prod.ext (funext fun ⟨r, d, k, p, q, z⟩ => ?_) rfl
    rcases d with d | _ <;> rcases p with p | _ <;> rcases q with q | _ <;> simp only [tableOf, Prod.fst_add, Pi.add_apply]
    split_ifs
    · simp only [Cells.place, Cells.none]
      split_ifs
      · exact flat_add ..
      · rfl
    · rfl
  · refine ⟨(y, fun i => y.streams ρ.run (.inl (ρ.task, ρ.nonces)) x.1 (.inl x.2.2.1) (.inl x.2.2.2) (Nat.pair x.2.1 i)),
      Prod.ext (funext fun ⟨r, d, k, p, q, z⟩ => ?_) rfl⟩
    rcases d with d | _ <;> rcases p with p | _ <;> rcases q with q | _ <;> simp only [tableOf]
    split_ifs with t
    · simp only [Cells.place, Cells.none]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have big : z.val.unpair.2 < 2 ^ 30 := by
          by_contra n
          have e1 := Nat.pair_unpair z.val
          have e2 : z.val < 2 ^ 60 := z.2
          rw [Nat.pair, if_pos (by omega)] at e1
          nlinarith [not_lt.1 n]
        rw [Option.map_some, Option.getD_some, flat_fun (fun i => y.streams r (.inl (d.1, d.2)) k (.inl p) (.inl q) (Nat.pair z.val.unpair.1 i)) big,
          Nat.pair_unpair, Table.streams, dif_pos ⟨k.2, z.2⟩]
      · rfl
    · rfl
end Refine.GyreHelpedBatch.Play.Hashed
