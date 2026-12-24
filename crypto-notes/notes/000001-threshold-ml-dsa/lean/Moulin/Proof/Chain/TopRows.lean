import Moulin.Model.ReductionCalls
import Moulin.Proof.Chain.TopBuilt
import Moulin.Proof.Gauss.Top.RowBase
open Common.Hop
noncomputable section
namespace Moulin.Proof.Chain
open Classical Function Shared.Games Common Moulin.Proof.Box
open Common.Hop (Tools Lasts Coded lower)
open Shared.Gauss.Top (added_of)
variable {j : ℕ} (hj : 2 ≤ j) (adds : Prop)
theorem leads_one (C κ) : ShapedAbove (toOne C κ) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 34 1 j adds := by
  obtain ⟨-, a, b⟩ := (profiles C).1 κ
  refine ⟨_, _, reads_one C κ, a, b, fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun z => z.elim, fun _ z => z.elim,
    fun t x hx => ?_⟩, fun y hy => ⟨y, hy, rfl⟩⟩⟩
  cases x with
  | ora z => exact .inl ⟨.ora z, id, rfl, rfl, fun _ => rfl⟩
  | _ => cases hx
include hj
theorem ends_side {Q Z G : Type} {R : Q → Type} {V : Z → Type} [AddCommGroup G] (enc : (y : Q ⊕ Z) → Two R V y → G) (z : Z)
    (f : V z → G) : Ends (onSide fun _ => true) enc (.ask (.inr z) fun r => .ret (f r)) j :=
  ⟨rfl, by rw [if_neg (by omega)]; exact ⟨by omega, fun _ => trivial⟩⟩
theorem leads_core (C) : ShapedAbove (toCore C) Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) (fun _ => True) (max · 1) 0 1 j adds := by
  obtain ⟨-, -, a, b, -⟩ := profiles C
  refine ⟨_, _, reads_core C, a, b, fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun z => code z.Ans, fun _ _ h => h,
    fun t x hx => ?_⟩, fun y hy => ?_⟩⟩
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x
    · exact .inl ⟨.f y, id, rfl, rfl, fun _ => rfl⟩
    · refine .inr ?_
      by_cases e : rho = rhoOf t.2
      · simp only [ansCore, if_pos e]; trivial
      · simp only [ansCore, if_neg e]; exact ends_side hj ..
    · exact .inr (ends_side hj ..)
    all_goals cases hx
  · cases y with
    | f y => exact ⟨.ora (.h y), rfl, rfl⟩
    | _ => cases hy
omit hj in
theorem written {C s} (h : Small C s) : Written C s.set := h.1.trans (by exact_mod_cast Nat.mul_le_mul_left 16 h.2)
theorem made_key (ls : Lasts) (C) : Shaped (toKey C) Ask.isOra (fun _ => false) (·.set) (Written C) (fun _ => 1) 18 j adds := by
  obtain ⟨-, -, -, -, a, b, -⟩ := profiles C
  refine ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [y.elim, rfl], fun _ => written,
    fun _ => Shared.Gauss.Top.added_of ls (by omega) fun G _ code => ⟨fun _ => code Out, fun _ _ h => h, fun t x hx => .inr ?_⟩⟩
  cases x with
  | f y => simp only [reading, read]; cases t y; exacts [ends_side hj .., trivial]
  | _ => cases hx
theorem made_sis (ls : Lasts) (C) : Shaped (toSis C) Ask.isOra (fun _ => true) (·.set) (Written C) id 18 j adds := by
  obtain ⟨-, -, -, -, -, -, a, b⟩ := profiles C
  refine ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [rfl, rfl], fun _ => written,
    fun _ => Shared.Gauss.Top.added_of ls (by omega) fun G _ code => ⟨fun z => z.elim, fun _ z => z.elim, fun t x hx => ?_⟩⟩
  cases x with
  | f y => simp only [reading, read]; cases t y; exacts [.inl ⟨y, id, trivial, rfl, fun _ => rfl⟩, .inr trivial]
  | _ => cases hx
omit hj in
theorem widen {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o'}
    {data : L.σ → T} {fits c c' w j adds} (h : Shaped L o o' data fits c w j adds) (l : ∀ k, c k ≤ c' k) :
    Shaped L o o' data fits c' w j adds :=
  let ⟨ans, Inv, r, s⟩ := h
  ⟨ans, Inv, ⟨r.host, fun t x k hx => weigh_mono (r.weigh t x k hx) (l k)⟩, s⟩
end Moulin.Proof.Chain
