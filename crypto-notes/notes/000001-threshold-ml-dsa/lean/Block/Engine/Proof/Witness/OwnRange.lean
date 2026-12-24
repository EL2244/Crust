import Block.Engine.Proof.BaseEach
import Block.Engine.Proof.Witness.Plan
import MoulinUnaided.Proof.EngineWitness.OwnRange
open Moulin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Dist.small_size Dist.wide_size In.add In_intCast In_poly In_zero Part.stride Relation.stride
  co_add co_intCast co_poly co_zero lawOf_elt_family lawOf_pure mem_support_family q size_le_iff)
export MoulinUnaided.Engine (Witness.abs_moved Witness.reach_3 Witness.sum_moved)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
variable {G : Setup}

theorem elt_size {d B : ℕ} (hd : d ∣ 16384) {p : PartyProg G ℤ} (hp : ∀ z ∈ (lawOf (portLaw false) p).support, z.natAbs ≤ B)
    {y : O} (hy : y ∈ (lawOf (portLaw false) (elt d p)).support) : In d y ∧ size y ≤ B := by
  rw [lawOf_elt_family, PMF.mem_support_map_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨In_poly hd _, size_le_iff.2 fun i => ?_⟩
  rw [co_poly]
  split_ifs with hi
  · rw [nth, dif_pos hi.2]
    exact hp _ ((mem_support_family _).1 hv ⟨i / d, hi.2⟩)
  · simp
theorem small_draw : ∀ z ∈ (lawOf (portLaw false) (draw (G := G) .small)).support, z.natAbs ≤ 48 := fun z hz => by
  rw [draw, lawOf_call] at hz
  exact Dist.small_size hz
theorem wide_draw (i last : ℕ) :
    ∀ z ∈ (lawOf (portLaw false) (draw (G := G) (.wide i last))).support, z.natAbs ≤ reach i last :=
  fun z hz => by
    rw [draw, lawOf_call] at hz
    exact Dist.wide_size hz
theorem product_draw (b : Bool) : ∀ z ∈ (lawOf (portLaw false) (draw (G := G) (productMask b))).support,
    z.natAbs ≤ reach 45 10561089071334944582554298238593092402 := fun z hz => by
  cases b
  exacts [(wide_draw 45 0 z hz).trans (by decide +kernel), wide_draw 45 _ z hz]
theorem claim_draw (b : Bool) : ∀ z ∈ (lawOf (portLaw false) (draw (G := G) (claimMask b))).support,
    z.natAbs ≤ 353944576738889383825373870419096242198932745 := fun z hz => by
  cases b
  exacts [(wide_draw 51 0 z hz).trans (by decide +kernel), (wide_draw 51 _ z hz).trans (by decide +kernel)]
theorem cube_draw {Λ : ℕ} (hΛ : 0 < Λ) : ∀ z ∈ (lawOf (portLaw false) (interval (G := G) Λ)).support, z.natAbs ≤ Λ :=
  fun z hz => by
    rw [PMF.mem_support_iff, lawOf_cube _ hΛ] at hz
    split_ifs at hz with h
    · omega
    · exact (hz rfl).elim
theorem some_elt {d B : ℕ} (hd : d ∣ 16384) {p : PartyProg G ℤ} (hp : ∀ z ∈ (lawOf (portLaw false) p).support, z.natAbs ≤ B)
    (c : Prop) {y : O} (hy : y ∈ (lawOf (portLaw false) (if c then elt d p else pure 0)).support) :
    (In d y ∧ size y ≤ B) ∧ (¬ c → y = 0) := by
  split_ifs at hy with hc
  · exact ⟨elt_size hd hp hy, fun h => (h hc).elim⟩
  · obtain rfl : y = 0 := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨⟨In_zero hd, size_le_iff.2 fun i => by simp [co_zero]⟩, fun _ => rfl⟩
theorem secrets_size {B : ℕ} {l : Engine.Dist} (hp : ∀ z ∈ (lawOf (portLaw false) (draw (G := G) l)).support, z.natAbs ≤ B)
    {j : Party G} {r : (Engine.Part G → O) × (Relation G → O)} (hr : r ∈ (lawOf (portLaw false) (secrets j l)).support) :
    (∀ p, In p.stride (r.1 p) ∧ size (r.1 p) ≤ B) ∧ (∀ x, In x.stride (r.2 x) ∧ size (r.2 x) ≤ B) ∧
      (∀ i ≠ j, ∀ n, r.1 (.rk i n) = 0 ∧ r.2 (.ua i n) = 0) ∧ ∀ c, r.2 (.cl c) = 0 := by
  simp only [secrets, lawOf_bind, lawOf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨w, hw, e, he, rfl⟩ := hr
  have hw := (mem_support_family _).1 hw
  have he := (mem_support_family _).1 he
  exact ⟨fun p => (some_elt (by cases p <;> simp [Part.stride]) hp _ (hw p)).1,
    fun x => (some_elt (by cases x <;> simp [Relation.stride]) hp _ (he x)).1,
    fun i hi n => ⟨(some_elt (by simp [Part.stride]) hp _ (hw (.rk i n))).2 hi,
      (some_elt (by simp [Relation.stride]) hp _ (he (.ua i n))).2 hi⟩,
    fun c => (some_elt (by simp [Relation.stride]) hp _ (he (.cl c))).2 id⟩
theorem rangedOf : RangedOf := by
  intro G j b τ hτ
  simp only [lawD_eq, taped, drawn, lawOf_bind, lawOf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hτ
  obtain ⟨_, ⟨⟨w, e⟩, hwe, nz, hnz, e0, he0, e1, he1, ym, -, cu, hcu, gl, hgl, u, hu, lo, -, rfl⟩, ga, hga, uu, -, pm, hpm,
    ⟨mw, me⟩, hm, cu3, -, gb, hgb, rfl⟩ := hτ
  have hwe := secrets_size small_draw hwe
  have hm := secrets_size (wide_draw 3 0) hm
  rw [reach_3] at hm
  simp only [mem_support_family] at hnz he0 he1 hcu hgl hu hga hpm hgb
  have hco (c : Fin 36) (a : ℤ) : co (u c + ((a - co (u c) 0 : ℤ) : O)) 0 = a := by
    rw [co_add, co_intCast]; simp
  have hn (l : Fin 3) (d : ℕ) (hd : d < 8) : co (nth (fun c : Fin 36 => u c + (((if c.val < 12 then 0 else
      nth (nth (fun l => moved (cu l + gl l) 0) ((c.val - 12) / 8)) ((c.val - 12) % 8)) - co (u c) 0 : ℤ) : O))
      (12 + 8 * l + d)) 0 = nth (moved (cu l + gl l) 0) d := by
    rw [nth, dif_pos (by omega), hco, if_neg (by dsimp only; omega)]
    have h1 : (12 + 8 * l.val + d - 12) / 8 = l := by omega
    have h2 : (12 + 8 * l.val + d - 12) % 8 = d := by omega
    simp only [h1, h2]
    rw [show nth (fun l => moved (cu l + gl l) 0) l.val = moved (cu l + gl l) 0 from dif_pos l.isLt]
  refine ⟨⟨hwe.1, hwe.2.1, hm.1, hm.2.1, fun i hi n => ⟨(hwe.2.2.1 i hi n).1, (hwe.2.2.1 i hi n).2, (hm.2.2.1 i hi n).1,
    (hm.2.2.1 i hi n).2⟩, hm.2.2.2, fun k => (elt_size (one_dvd _) (wide_draw 16 _) (hnz k)).2,
    fun r => ⟨(elt_size (one_dvd _) small_draw (he0 r)).2, (elt_size (one_dvd _) small_draw (he1 r)).2⟩,
    fun c => ⟨In.add (by norm_num) (elt_size (B := Q) (by norm_num) (fun z hz => ?_) (hu c)).1 (In_intCast (by norm_num) _),
      fun hc => ?_⟩, fun l => ⟨fun d hd => ?_, ?_⟩,
    fun i r => (elt_size (one_dvd _) (wide_draw 13 _) (hga i r)).2, fun p => (elt_size (one_dvd _) (product_draw b) (hpm p)).2,
    fun i r => (elt_size (one_dvd _) (wide_draw 15 _) (hgb i r)).2⟩, rfl⟩
  · rw [PMF.mem_support_iff, lawOf_below _ (by norm_num)] at hz
    split_ifs at hz with h
    · omega
    · exact (hz rfl).elim
  · show co (u c + _) 0 = 0
    rw [hco, if_pos hc]
  · refine (congrArg abs (hn l d hd)).trans_le ?_
    rw [nth, dif_pos hd]
    refine (abs_moved (B := 9 * 2 ^ 152 + 353944576738889383825373870419096242198932745) (fun d => (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (cube_draw (by norm_num) _ (hcu l d)) (claim_draw b _ (hgl l d)))) _ _).trans ?_
    norm_num [q, P]
  · refine Eq.trans ?_ (sum_moved (cu l + gl l) 0)
    congr 1
    exact sum_congr rfl fun d hd => by rw [← hn l d (mem_range.1 hd)]
end MoulinBlock.Engine.Witness
