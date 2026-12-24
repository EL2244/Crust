import Glaze.Game.Quantum.At228.Proof.Honest.WholeFlag
import Glaze.Game.Quantum.At228.Proof.Honest.Stuck
import Glaze.Game.Proof.Honest.WholeSteps
/-! # The honest run over the argument: the steps of one member at a table -/
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Cpl Hall Low Tabled Table₂ desk direct lawWith_serve' move step stepBy stepBy_still turn turnAt)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (map_left)
end Glaze.Game.At228.Run.Cpl
namespace Glaze.Game.At228.Run.Tabled
export Glaze.Game.Run.Tabled (hash)
end Glaze.Game.At228.Run.Tabled
noncomputable section
namespace Glaze.Game.At228.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {α β γ σ τ : Type}

/-! ## The host of a member -/
def Table₄.two (G : Table₄ Γ) : Table₂ Γ := middle G
def Table₄.three (G : Table₄ Γ) (z : Ora₃ Γ) : z.Ans := G (.inr (.inr z))
/-- What a member keeps for the argument, and its last opening. -/
abbrev Own := Kept × Option Opening
variable (G : Table₄ Γ) (bad : Party Γ.ρ → Prop)
def desk₃ (i : Party Γ.ρ) (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ) (z : Ideal Γ) :
    PMF (Two (Hashes₃ Γ) (fun x : Ask₃ Γ => x.1.Ans) y × Ideal Γ) := desk (𝒮 := scheme₃ Γ) G bad i y z
def low₃ (os : Openings Γ) (i : Party Γ.ρ) : Low Γ (Own × Ideal Γ) := under (desk₃ G bad i) (argue i os)
theorem desk_ora (i y z) : desk₃ G bad i (.inl y) z = .pure (G y, z) := (fixed_map ..).trans (PMF.pure_map ..)
instance (os i) : Tabled G.two (low₃ G bad os i) :=
  ⟨by rintro (y | y) z <;> simp only [low₃, under, argue, lawWith_map, lawWith_call, desk_ora, PMF.pure_map] <;> rfl⟩
variable {G bad} {os os' : Openings Γ} {i : Party Γ.ρ} {kp : Kept} {o o' : Option Opening} {z : Ideal Γ}
theorem desk_proving (p : Code₃ Γ α) : lawWith (desk₃ G bad i) (proving p) z = (fixed G.three p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (congrArg (PMF.bind · _) (desk_ora ..)).trans ((PMF.pure_bind ..).trans (ih _))
theorem low₃_take (id S B) : low₃ G bad os i (.inr (.take id S B)) ((kp, o), z) = (ideal₂ bad (some i) (.take id S B) z).map
    fun r => (r.1, ((if r.1 = none then kp.1 else update kp.1 id B, kp.2), o), r.2) := by
  simp only [low₃, under, argue, lawWith_map, lawWith_call, PMF.map_comp]
  exact congrArg _ (PMF.bind_pure _)
theorem low₃_commit (id e) : low₃ G bad os i (.inr (.commit id e)) ((kp, o), z) =
    (fixed G.three (commitPool id i (kp.1 id) fun n => (e n).getD (⟨0, 0, 0, 0⟩, 0))).map
      fun m => (m.tree.top, ((kp.1, update kp.2 id (some m)), o), z) := by
  simp only [low₃, under, argue, lawWith_map, desk_proving, PMF.map_comp]; rfl
theorem low₃_prove (r c x) : low₃ G bad os i (.inr (.prove r c x)) ((kp, o), z) =
    ((kp.2 r.1).elim (.pure none) fun m => fixed G.three (m.prove r.1 i c x)).map fun y => (y.isSome, (kp, y), z) := by
  simp only [low₃, under, argue, lawWith_map]
  cases kp.2 r.1 <;> simp only [Option.elim, desk_proving, lawWith_pure, PMF.map_comp, PMF.pure_map]
  rfl
theorem low₃_verify (r c u) : low₃ G bad os i (.inr (.verify r c)) u =
    ((os r.2.1).elim (.pure False) fun y => fixed G.three (y.check r (u.1.1.1 r.1) c.shown)).map fun ok => (decide ok, u) := by
  simp only [low₃, under, argue]
  cases os r.2.1 <;> simp only [Option.elim, lawWith_map, desk_proving, lawWith_pure, PMF.map_comp, PMF.pure_map, decide_false]
  rfl
/-- The last opening is not read, and only Prove writes it. -/
theorem low₃_cpl {y} (ok : os = os' ∨ ∀ r c, y ≠ .inr (.verify r c)) (h : o = none ∨ o = o') :
    Cpl (fun r r' => r.1 = r'.1 ∧ r.2.1.1 = r'.2.1.1 ∧ (r.2.1.2 = none ∨ r.2.1.2 = r'.2.1.2) ∧ r.2.2 = r'.2.2)
      (low₃ G bad os i y ((kp, o), z)) (low₃ G bad os' i y ((kp, o'), z)) := by
  rcases y with y | y
  · rw [Tabled.hash (L := low₃ G bad os i), Tabled.hash (L := low₃ G bad os' i)]
    exact Coupled.pure ⟨rfl, rfl, h, rfl⟩
  cases y with
  | take => rw [low₃_take, low₃_take]; exact .same _ fun _ => ⟨rfl, rfl, h, rfl⟩
  | commit => rw [low₃_commit, low₃_commit]; exact .same _ fun _ => ⟨rfl, rfl, h, rfl⟩
  | prove => rw [low₃_prove, low₃_prove]; exact .same _ fun _ => ⟨rfl, rfl, .inr rfl, rfl⟩
  | verify =>
    cases ok.resolve_right fun ok => ok _ _ rfl
    rw [low₃_verify, low₃_verify]; exact .same _ fun _ => ⟨rfl, rfl, h, rfl⟩
  | _ => exact Coupled.map (Coupled.pure ⟨rfl, rfl, h, rfl⟩)

/-! ## Rounds -/
variable (G bad)
/-- The openings that a step reads. -/
def heard (os : Openings Γ) (x : Command (types Γ) ⊕ In₂ Γ) : Openings Γ := x.elim (fun _ _ => none) fun _ => os
def move₃ (os : Openings Γ) (x : Command (types Γ) ⊕ In₂ Γ) (i : Party Γ.ρ) (s : State₂ Γ × Kept) (z : Ideal Γ) :
    PMF (((Said₂ Γ × Option Opening) × State₂ Γ × Kept) × Ideal Γ) :=
  (move (low₃ G bad os) step₂ x i s.1 ((s.2, none), z)).map fun r => (((r.1.1, r.2.1.2), r.1.2, r.2.1.1), r.2.2)
/-- The direct run, as a host for the coordinator over the board. -/
abbrev upper (S : Finset (Party Γ.ρ)) := under (direct G bad ((scheme₃ Γ).step · 0) S) marked
theorem upper_round (S x) (m : Openings Γ × Prop) (W) : upper G bad S (.round x) (m, W) =
    (direct G bad ((scheme₃ Γ).step · 0) S (.round (x.map id (·, m.1))) W).map fun r => (fun i => (r.1 i).map (·.1),
      (fun i => (r.1 i).bind (·.2), m.2 ∨ ∃ i, ∃ o ∈ (r.1 i).bind (·.2), Bare o), r.2) := by
  change PMF.map _ (lawWith _ (_ <$> _ <$> call (Q := Act (scheme₃ Γ)) (.round _)) _) = _
  rw [lawWith_map, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
theorem direct_round₃ (S x os W) (full : ∀ id S, x ≠ .inr (.pool1 id S 0)) :
    direct G bad ((scheme₃ Γ).step · 0) S (.round (x.map id (·, os))) W = each _ (stepBy (move₃ G bad (heard os x) x) S) W := by
  refine congrArg (fun m : _ → StateT _ PMF _ => each _ m W) (funext₂ fun i w => ?_)
  unfold turnAt stepBy
  split_ifs
  · have : ¬ Empty₃ (x.map id (·, os)) := by
      rcases x with _ | x
      · exact Bool.false_ne_true
      cases x with
      | pool1 id S B => cases B; exacts [(full _ _ rfl).elim, Bool.false_ne_true]
      | _ => exact Bool.false_ne_true
    have e : turn G bad ((scheme₃ Γ).step · 0) (x.map id (·, os)) i (w.1 i) w.2 = lawWith (desk₃ G bad i)
        ((fun r => (((r.1.1, r.2.2), []), r.1.2, r.2.1)) <$> (step₂ i 0 x (w.1 i).1).serve (argue i (heard os x)) ((w.1 i).2, none)) w.2 :=
      (PMF.pure_bind ..).trans (congrArg (lawWith (desk₃ G bad i) · w.2) ((if_neg this).trans (by cases x <;> rfl)))
    rw [e, lawWith_map, lawWith_serve', move₃, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rfl
variable {G bad}
/-- The rounds that leave what the members keep for the argument. -/
def hall₃ (J : Job Γ) (kept : Party Γ.ρ → Kept) (z : Ideal Γ) : Hall (step := step₂) G.two J (upper G bad J.S) (Own × Ideal Γ) where
  st s i := (s.2.1 i).1
  I s := s.2.2 = z ∧ (∀ i ∈ J.S, (s.2.1 i).2 = kept i) ∧ ∀ i, ∀ o ∈ s.1.1 i, Bare o → s.1.2
  L s x := low₃ G bad (heard s.1.1 x)
  z i := ((kept i, none), z)
  tabled _ _ _ := inferInstance
  still x := by
    rintro ⟨m, W⟩ Post hx ⟨rfl, own, -⟩ one
    rw [upper_round, direct_round₃ _ _ _ _ _ _ fun _ _ => hx _ _ _]
    refine Cpl.map_left ((stepBy_still (Post := fun i y s => Post i y.1 s.1 ∧ s.2 = kept i) fun i => ?_).imp fun r _ h =>
      ⟨⟨h.2, fun i hi => let ⟨_, _, e⟩ := h.1 ⟨i, hi⟩; e.2, fun i o m b => .inr ⟨i, o, m, b⟩⟩,
        fun i hi => let ⟨y, e, e'⟩ := h.1 ⟨i, hi⟩; ⟨y.1, congrArg (Option.map (·.1)) e, e'.1⟩⟩)
    rw [move₃, own i i.2]
    exact Cpl.map_left ((one i i.2).imp fun r _ e => ⟨⟨e.1, congrArg (·.1.1) e.2⟩, congrArg (·.2) e.2⟩)

end Glaze.Game.At228.Run
