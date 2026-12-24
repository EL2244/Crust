import ExactSeeds.Robust.Main
import ExactSeeds.Robust.Witness.IdealGames
import ExactSeeds.Witness.RunsGames
/-! # The robust form over the ideal engine: an audit at the design's test slots, and a released signature -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Robust.Completes
open Common hiding law
open ExactSeeds.Proof ExactSeeds.Proof.Loop
open ExactSeeds.Witness (law_seq mem_seq mem_pure mem_map pr_zero heavy heavy_fails)
open LowerBounds.Exact (law fixedHash)

theorem const_mem (n : ℕ) : ((fun _ => 523800) : Vec n ℤ) ∈ (nonce n).support := by
  rw [PMF.mem_support_iff, nonce_apply, if_pos fun _ => by simp]
  simp
theorem none_in_sign (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (F : Fits C cap s x 1 1) (hσ : Γ.σ = design) :
    ∃ o ∈ (outcome H C cap a s (sign H C · x 1 1)).support, o.1 = none := by
  rw [signs H Γ ρ C cap a s x _ _ F, expected_eq, law_draws]
  obtain ⟨kept, hkept⟩ := exists_many (const_mem 3) 0 0
  obtain ⟨fresh, hfresh⟩ := exists_many (const_mem 2) 0 0
  obtain ⟨m, hm⟩ := (many 1 (unif Gate) 0).support_nonempty
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨none, ?_, rfl⟩, rfl⟩
  simp only [PMF.mem_support_bind_iff]
  refine ⟨_, hkept, _, hfresh, m, hm, ?_⟩
  have e : x.gateSlot 0 = x.slot 0 := by simpa using F.slots.symm
  have j : join (fun _ => (523800 : ℤ)) (fun _ => 523800) = fun _ => 523800 := by funext i; simp [join]
  erw [Robust.Proof.Turns.inTurn_one e]
  simp only [ExactSeeds.Proof.Loop.cons, j]
  rw [honest_capped F.short.1 F.short.2 (fun _ => by omega) (Robust.Proof.Turns.gate_range (F.named 0) (m 0)), ExactSeeds.Proof.Loop.capped, if_pos, law_pure]
  · exact (PMF.mem_support_pure_iff _ _).2 rfl
  · refine .inr (.inr ?_)
    have u : near (freshOf (leakY (fun _ => 523800) 0)) = univ := eq_univ_of_forall fun k =>
      (mem_near _ k).2 (mt (kindY_far (y := 523800) (by omega) (by omega)).1 (by omega))
    rw [u, hσ]
    exact design.fresh.full _ (by rw [card_univ, Fintype.card_fin]; decide)
/-- At the design's slots an honest run on one attempt can be refused, and then its audit is accepted and tells True. The nonce of this
run overflows its test slots. -/
theorem design_audit_true (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (F : Fits C cap s x 1 1) (hσ : Γ.σ = design) :
    ∃ r ∈ (play H C cap a s (signAudited H C · x)).support, r.1 = (none, .done, .truth True) := by
  obtain ⟨o, ho, e⟩ := none_in_sign H Γ ρ C cap a s x F hσ
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  unfold play sign at hr
  erw [serve_map] at hr
  obtain ⟨⟨⟨o, v⟩, st⟩, hq, rfl⟩ := mem_map.1 hr
  obtain rfl : o = none := e
  suffices h : ∃ r ∈ (play H C cap a s (signAudited H C · x)).support, r.1.1 = none by
    obtain ⟨r, hr, e⟩ := h
    have := audited H Γ ρ C cap a s x F r hr
    rw [if_pos e] at this
    exact ⟨r, hr, Prod.ext e this⟩
  unfold play signAudited
  erw [serve_seq, law_seq]
  simp only [PMF.mem_support_bind_iff]
  obtain ⟨r, hr⟩ := PMF.support_nonempty (law _)
  refine ⟨r, ⟨_, hq, hr⟩, ?_⟩
  erw [serve_seq] at hr
  obtain ⟨b, -, hr⟩ := mem_seq hr
  erw [serve_seq] at hr
  obtain ⟨c, -, hr⟩ := mem_seq hr
  obtain rfl := mem_pure hr
  rfl
/-- A signature from an honest run loses both games. -/
theorem replay_lost (H : Bytes → Out) (e : Rho → Mat) {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap k g : ℕ} {x : Session Γ ρ}
    (hx : Fits C cap 0 x k g) (strong : Bool) :
    (World.plain H e).Pr (Robust.game _ Γ ρ C cap strong fun pk => (fun o => (x.msg, o.getD heavy)) <$> sign H C pk x k g) = 0 := by
  refine pr_zero fun y hy => ?_
  obtain ⟨a, s, hs, r, hr, q⟩ := Play.mem_game hy
  erw [serve_map] at hr
  obtain ⟨⟨o, st⟩, hr', rfl⟩ := mem_map.1 hr
  have m : (o, {y | y ∈ st.given}, {m | m ∈ st.signed}) ∈ (outcome H C cap a s (sign H C · x k g)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨(o, st), hr', rfl⟩
  rw [signs H Γ ρ C cap a s x k g { hx with short := hs }] at m
  obtain ⟨o', -, c⟩ := mem_map.1 m
  obtain ⟨rfl, e1, e2⟩ := Prod.ext_iff.1 c |>.imp_right Prod.ext_iff.1
  rw [q]
  rintro ⟨v, n⟩
  cases strong
  · exact n ((Set.ext_iff.1 e2 _).1 rfl)
  · cases o' with
    | none => exact heavy_fails _ _ _ v
    | some σ => exact n ((Set.ext_iff.1 e1 _).1 ⟨σ, rfl, rfl⟩)
end ExactSeeds.Robust.Witness
