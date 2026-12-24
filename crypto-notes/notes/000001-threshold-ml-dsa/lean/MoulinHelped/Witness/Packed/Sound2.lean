import MoulinHelped.Witness.Packed.LatePlan
import MoulinHelped.Witness.Packed.Sound
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair} {y₀ y z' : Play five}
  {x : Move five}

theorem sound_y (h5 : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) :
    y.1.Sound Task.plan (DK (tk key) (vK key z.1.runs.length T δ) 18) := by
  have ht : Ok (tk key) := tp_pack h5.2.1
  have hb : HubOk (hubK (tk key) z.1.runs.length) := hubK_ok _ _
  have hon : ∀ j ∈ (tk key).parties, j ∉ five.corrupt → j ∈ Witness.hon (tk key) := fun j h1 h2 => mem_sdiff.2 ⟨h1, h2⟩
  refine ⟨fun hk0 => absurd hk0 ht.packed, fun _ => ⟨fun b => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := trueFit five (tk key) ht _ _ 17 (by omega) ha.true b
    refine ⟨fun k => MoulinMajority.cut (place (tk key) b 11, (count (tk key) b).2 - 16) (c k), fun j hj hjC => ?_⟩
    have hjo : j ∈ (tk key).parties := by
      have := (mem_sort _).1 hj; cases b
      · exact this
      · exact (tk key).holders_subset this
    rw [show (DK (tk key) (vK key z.1.runs.length T δ) 18).task = tk key from rfl]
    have hc' := hc j hj
    simp only [show min 17 10 + 1 = 11 from rfl] at hc'
    rw [points_y h5 ha (hon j hjo hjC), ← cut_cut (Nat.sub_le _ 16), hc', cut_curve]
  · have hv : values (tk key) (y.1.pointsK (DK (tk key) (vK key z.1.runs.length T δ) 18)) =
        values (tk key) (pointsOf (tk key) (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ))) :=
      values_congr' fun b j hj => points_y h5 ha (Find.core_mem hj).2 b
    have hr : ∀ e ≤ 18, (DK (tk key) (vK key z.1.runs.length T δ) 18).reply e =
        γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ) e := fun e he => DK_reply hb (by omega) he
    rw [show (DK (tk key) (vK key z.1.runs.length T δ) 18).task = tk key from rfl, hv, checked_congr (hr 3 (by omega)) (hr 11 (by omega)), spent_congr (hr 3 (by omega)) (hr 7 (by omega))]
    exact (trueRun five (tk key) ht _ _ 17 (by omega) ha.true ha.lucky).2.2 (by omega)

theorem soundK : SoundK g := by
  intro z key T δ y₀ y z' x h5 ha
  have hhome : key.committee = 0 := h5.2.1
  have hpassed : ∀ p ∈ z.1.committed, p.1.1 = .keygen 0 := h5.2.2.2.2.2.2.2.2.2
  have ht : Ok (tk key) := tp_pack hhome
  have hr := ha.half₁.runs s0 ((hon_five hhome).2 (by decide))
  rw [if_pos (mem_singleton_self _)] at hr
  obtain ⟨κ, hκ⟩ : ∃ κ, Witness.after (tk key) s0 (LK (vK key z.1.runs.length T δ) 18) = .done κ :=
    ⟨_, by rw [after_lock ht (hubK_ok _ _) ha.goes s0, tk_holders hhome, if_pos (by decide)]⟩
  refine ⟨_, List.mem_of_getElem? hr, ridK (tk key) (vK key z.1.runs.length T δ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [runK_dg, DK_rid]; rfl
  · rw [runK_dg]; rfl
  · simp only [runK, hκ]; rfl
  · rw [ha.passed₀]
    exact lookup_none' _ _ fun p hp he => by
      have := hpassed p hp; rw [he] at this; simp [ridK, tk, tp] at this
  · rw [ha.passed₁]; exact passedAfter_lookup _ _
  · rw [runK_dg]; exact sound_y h5 ha
end MoulinHelped.Packed.Wit
