import Aggregate.Flat.Proof.Hashed.LiveDigest
import Aggregate.Half.Witness.Live
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # Survival run by run for the fronts of category 3 and of the half form -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat Aggregate.Hashed
open Aggregate.Bottom (leafQ leafQ_mdeg wSum_leaf)
open Aggregate.Flat.Link (card4)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

/-- The chance given to each run with no nonce. -/
abbrev dQ : ℚ := 1 - 1 / 2 ^ 64
theorem dQ0 : (0 : ℚ) ≤ dQ := by norm_num [dQ]
theorem dQ1 : dQ < 1 := by norm_num [dQ]

namespace Live3
section Link
open Aggregate.Iop.Inner.Trees

theorem leaves_live3 {w : ℕ} {H₁ H₂ : ℕ → E4} {C : Type} [Fintype C] [Nonempty C] {o : BotOut E4}
    (h : o.TableHolds w fun l => H₁ l * H₂ l) (hp : ∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0) :
    ¬ Doomed (ENNReal.ofReal dQ) (fun _ => True) (leaves w H₁ H₂ C o) := by
  refine nd_check hp (nd_bind (fun s hs => ?_) (over_live' (eq_live 4) (leafQ_mdeg w (fun l => H₁ l * H₂ l) o.rb)
    dQ0 dQ1 List.nodup_range _ (by rw [wSum_leaf _ _ hp]; exact congrArg (· / _) (Eq.symm h))))
  refine nd_send (fun b => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * (H₁ (4 * x + b) * H₂ (4 * x + b)))
    (nd_check ?_ (nd_all dQ0 dQ1 fun y hd => ?_))
  · rw [hs, leafQ, ← Fin.prod_univ_eq_prod_range
      (fun b => 1 + o.rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * (H₁ (4 * x + b) * H₂ (4 * x + b)))]
  refine over_live' (eq_live 2) (prod_mdeg (w + 6) H₁ H₂) dQ0 dQ1 (List.nodup_range (n := w + 6))
    (_, cat 2 (point y) s.2) (by rw [wSum_prod, ext_cat]) ?_
  rw [List.range_succ, over_append]
  refine Doomed.bind (fun t ht c => ?_) (doomed_of_bind hd)
  let good : Set E4 := {x | t.1 + t.2 (w + 5) * ∑ i, c i + ∑ i, c i * x ^ ((i : ℕ) + 1) =
    ext (w + 6) H₁ (Function.update t.2 (w + 5) x) * ext (w + 6) H₂ (Function.update t.2 (w + 5) x)}
  refine doomed_draw_of good (not_lt.1 fun lt => ?_) fun x hx e => hx e
  refine nd_draw {d : E4 × C | d.1 ∈ good} dQ0 (by rwa [chance_fst]) (fun d hd => ?_) (not_not.1 ht c)
  exact nd_check hd fun e => e trivial

theorem link_sv3 {S : Digested} (h : S.Ok) {o : Sums F9 G5} {z : ℕ → ℕ → W} (hs : S.Summed nine five o z)
    (hm : ∀ cs cw : ℕ → E4, OnBlock S.n (onMu S.toPub cs cw) z) :
    SurvBy (fun l => OnBlock S.n l.1 z ∧ OnBlock S.n l.2 z)
      (Iop.pass 12 :: List.replicate (WordReading.rounds (linkSteps nine five S) - 1) dQ) (link nine five S o) := by
  have hR := follows_rounds (follows_link nine five h o)
  replace hs : ∀ y < 2 ^ S.r, ∀ t < nine.d + five.d, o.V y t = sums S (S.power nine five o) z y t := hs
  unfold link at hR ⊢
  generalize S.power nine five o = e at *
  refine sv_ground (by norm_num) fun d => sv_of_nd (by norm_num [dQ]) ?_ (Aggregate.Hashed.rounds_ground (by norm_num) hR d)
  simp only [zero_add]
  refine Flat3.trees_pass h dQ0 (by rw [Flat.Link.card4]; norm_num [dQ]) (sum_congr rfl fun i hi => congrArg _
    (prod_congr rfl fun t ht => by rw [hs i (mem_range.1 hi) t (mem_range.1 ht)])) fun b hb => ?_
  refine nd_bind (R := fun _ => True) (fun x _ e => doomed_ret.1 e ⟨(onBlock_bits h z b).2 hb.1, hm _ _⟩)
    (leaves_live3 ?_ hb.2.2)
  simpa only [← prod_range_add] using hb.2.1
end Link

variable (P : Pub) (Z : ℕ → ℕ → W)
/-- The claim is made from points at which its value is that of the bits. -/
def Made (lo : ℕ) (c : PointClaim E4) : Prop := ∃ zo q, c = ⟨drop lo zo, drop 13 q, cat lo zo q, zh P.n Z zo q⟩

theorem closing_passes3 (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : P.s ≤ 2 ^ P.n) (lo : ℕ) (c : Carried) (z : E4)
    (rt zo zt zy : ℕ → E4) : ¬ Doomed (ENNReal.ofReal dQ) (Made P Z lo) (closing P lo c z rt zo zt zy
      (fun k => fT (bool8 P) P.n Z ((bool8 P).lag z) zo zt zy k.castSucc) (cbT (bool8 P) P.n Z ((bool8 P).lag z) rt zo)
      ![mT P.n Z (Bool8.linkWeight 10 c.planes) zo, mT P.n Z (Bool8.linkWeight 10 c.mu) zo,
        mT P.n Z ((bool8 P).sampleWeight (drop P.n c.point)) zo]) := by
  have hB := bool8_ok P
  set B := (bool8 P)
  set n := P.n
  refine nd_all dQ0 dQ1 fun a => ?_
  let D : Drawn E4 := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E4) → E4 := fun p => a 6 * Bool8.linkWeight 10 c.planes p + a 7 * Bool8.linkWeight 10 c.mu p +
    a 5 * B.sampleWeight (drop n c.point) p
  have hk : AffOn (Set.Iio 19) kn :=
    (((aff_link (by norm_num) c.planes).const_mul _).add ((aff_link (by norm_num) c.mu).const_mul _)).add
      ((aff_sample B _).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) (a 7) (a 5)
    (Bool8.linkWeight 10 c.planes) (Bool8.linkWeight 10 c.mu) (B.sampleWeight (drop n c.point))
  exact Zero.ending_passes hk (Zero.no_msg rfl _) dQ0 dQ1 (fun _ => ⟨_, _, rfl⟩) tot

theorem second_passes3 (hs : P.s ≤ 2 ^ P.n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (lo : ℕ) (c : Carried)
    (c₀ : OnBlock P.n c.planes Z) (c₁ : OnBlock P.n c.mu Z) (c₂ : Sampled P.n c.point c.value Z)
    (hc : ∀ j < 2 ^ P.n, ((bool8 P).inSlot j).check (Z j)) :
    ¬ Doomed (ENNReal.ofReal dQ) (Made P Z lo) (second P lo c) := by
  have close := closing_passes3 P Z hZ hs lo c
  rw [onBlock_iff] at c₀ c₁
  rw [sampled_iff P] at c₂
  unfold second
  set B := bool8 P
  set n := P.n
  refine nd_all dQ0 dQ1 fun r => ?_
  obtain ⟨gs, hgs⟩ := Zero.skip_true (bool8_ok P) hc (point r)
  exact nd_send gs (nd_all dQ0 dQ1 fun zu => Zero.middle_passes dQ0 dQ1 (qh_ok n Z zu.2 c.planes.pl c.mu.pl c.point
    (Bool8.linkWeight 10 c.planes) (Bool8.linkWeight 10 c.mu) (B.sampleWeight (drop n c.point))) (hgs _)
    (by rw [qh_total, c₀, c₁, c₂]) (fun zo => ![mT n Z (Bool8.linkWeight 10 c.planes) zo, mT n Z (Bool8.linkWeight 10 c.mu) zo,
      mT n Z (B.sampleWeight (drop n c.point)) zo]) (fun _ => rfl) fun _ _ _ => close _ _ _ _ _)

end Live3

theorem f2_rep {x y : ℚ} (h : x ≤ y) : ∀ m, List.Forall₂ (· ≤ ·) (List.replicate m x) (List.replicate m y)
  | 0 => .nil
  | m + 1 => .cons h (f2_rep h m)
theorem f2_append {a b c d : List ℚ} (h : List.Forall₂ (· ≤ ·) a b) (h' : List.Forall₂ (· ≤ ·) c d) :
    List.Forall₂ (· ≤ ·) (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx ih
theorem f2_refl : ∀ l : List ℚ, List.Forall₂ (· ≤ ·) l l
  | [] => .nil
  | _ :: l => .cons le_rfl (f2_refl l)

open Aggregate.Flat3.Live3 in
/-- **The front of category 3, run by run.** As `FrontLive`, where each run passes with at least its chance `oddsQ`, and
the two parts stand apart, since the check absorbs the words of the links between them. -/
def FrontRuns : Prop := ∀ (S : Digested) (y : Sys) (a : Tab K), Fits S y → Witness S (y.slot a) →
  (∀ j < S.s, ∀ i < 8, y.slot a j (8184 + i) = 0) → (∀ j, S.s ≤ j → Spare (y.slot a j)) →
  SurvBy (fun c : Carried => OnBlock S.n c.planes (y.slot a) ∧ OnBlock S.n c.mu (y.slot a) ∧
      Sampled S.n c.point c.value (y.slot a)) ((firstGrinds nine five S).map oddsQ) (first nine five S) ∧
    ∀ c : Carried, OnBlock S.n c.planes (y.slot a) → OnBlock S.n c.mu (y.slot a) →
      Sampled S.n c.point c.value (y.slot a) →
      SurvBy (fun c' => c'.Holds Fields.β y.group a) ((secondGrinds S.toPub).map oddsQ) (second S.toPub y.lo c)

open Aggregate.Flat3.Live3 in
theorem frontRuns : FrontRuns := by
  intro S y a ⟨hS, hn, hl, _⟩ hw pad spare
  have ring := (SealRing.ring_sv nine_ok five_ok nine_onto five_onto hS (g₁ := 11) (g₂ := 0) (g := none) (by norm_num) (by norm_num)
    (fun _ e => nomatch e) (fun j hj => (hw.1 j hj).2.2) spare hw.2).2
  have hc : ∀ j < 2 ^ S.n, ((bool8 S.toPub).inSlot j).check (y.slot a j) := fun j _ => by
    by_cases hj : j < S.s
    · rw [inSlot_eq S.toPub hj]; exact (hw.1 j hj).1
    · rw [show (bool8 S.toPub).inSlot j = Slot.Each.remap circuit (fun _ _ => 0) fun _ => 0 by simp [Bool8.inSlot, bool8, hj]]
      exact Live.spare_ok (spare j (not_lt.1 hj))
  have hm : ∀ cs cw : ℕ → E4, OnBlock S.n (onMu S.toPub cs cw) (y.slot a) := fun cs cw => by
    refine (onMu_iff S.toPub (sizes hS).2.2.2.2.2 _ cs cw).2 (sum_eq_zero fun i hi => mul_eq_zero_of_right _
      (sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_))
    have hi : i < 16 := mem_range.1 hi
    unfold gap
    by_cases hj : j < S.s
    · rw [if_pos hj]
      by_cases h8 : i < 8
      · rw [(hw.1 j hj).2.1 ⟨i, h8⟩, point, dif_pos h8, CharTwo.add_self_eq_zero]
      · rw [show 8176 + i = 8184 + (i - 8) by omega, pad j hj _ (by omega), point, dif_neg h8]
        exact CharTwo.add_self_eq_zero _
    · rw [if_neg hj, spare j (not_lt.1 hj) _ (by omega)]
      simp [Fields.word]
  refine ⟨?_, fun c h₀ h₁ h₂ => ?_⟩
  · have e : (firstGrinds nine five S).map oddsQ = [oddsQ 0, oddsQ 11] ++ List.replicate (S.n + 12) dQ ++
        Iop.pass 12 :: List.replicate (WordReading.rounds (linkSteps nine five S) - 1) dQ := by
      simp [firstGrinds, oddsQ, dQ, List.map_replicate]
    rw [e]
    refine sv_mono (ks' := 1 :: Iop.pass 11 :: (List.replicate S.n 1 ++ (List.replicate 8 1 ++ (List.replicate 4 1 ++ []))) ++
      (Iop.pass 12 :: List.replicate (WordReading.rounds (linkSteps nine five S) - 1) dQ)) (fun _ h => h) ?_ ?_
    · refine .cons (by norm_num [oddsQ, dQ]) (.cons (by norm_num [oddsQ]) (f2_append ?_ (f2_refl _)))
      have e : List.replicate (S.n + 12) dQ = List.replicate S.n dQ ++ (List.replicate 8 dQ ++ (List.replicate 4 dQ ++ [])) := by
        rw [List.append_nil, ← List.replicate_add, ← List.replicate_add]
      show List.Forall₂ _ (List.replicate (S.n + 12) dQ) _
      rw [e]
      exact f2_append (f2_rep (by norm_num [dQ]) _) (f2_append (f2_rep (by norm_num [dQ]) _)
        (f2_append (f2_rep (by norm_num [dQ]) _) (f2_refl _)))
    · unfold first
      apply sv_draw le_rfl
      intro d
      apply sv_send (valueAt S.n y a d)
      refine sv_bind (ks := Iop.pass 11 :: (List.replicate S.n 1 ++ (List.replicate 8 1 ++ (List.replicate 4 1 ++ []))))
        (ks' := Iop.pass 12 :: List.replicate (WordReading.rounds (linkSteps nine five S) - 1) dQ) (fun o ho => ?_) ring
      refine sv_map (fun l h => ?_) (link_sv3 hS ho hm)
      dsimp only
      exact ⟨h.1, h.2, sampled_value _ _ _ _⟩
  · have hr := follows_rounds (follows_second S.toPub y.lo c)
    rw [secondGrinds, List.map_replicate, show oddsQ 0 = dQ by rfl]
    refine sv_of_nd dQ0 (fun hd => second_passes3 S.toPub (y.slot a) (sizes hS).2.2.2.2.2 (fun _ _ h => if_neg (not_lt.2 h))
      y.lo c h₀ h₁ h₂ hc (hd.mono le_rfl ?_)) hr
    rintro _ ⟨zo, q, rfl⟩
    exact (holds_iff hl a zo q _).2 (by rw [hn])

end Aggregate.Flat3

namespace Aggregate.Half
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Open Aggregate.Flat Aggregate.Flat.DigestRing Aggregate.Hashed
open Aggregate.Flat3 (Sys nine five F9 G5 sums nine_ok five_ok)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

variable {H : Data} {z : ℕ → ℕ → W}
section
variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
theorem rounds_svH (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (rA : Function.Surjective A.read)
    (rB : Function.Surjective B.read) (hS : H.Ok) (hw : H.Witness z) (hsp : ∀ j, H.s ≤ j → Spare (z j)) (t r : ℕ → F) (ρ : G) :
    SurvBy (Summed H z A B) (List.replicate H.n 1 ++ (List.replicate 8 1 ++ (List.replicate 4 1 ++ [])))
      (H.rounds A B t r ρ) := by
  obtain ⟨-, h4, hn, hs⟩ := sizes hS
  have hΦ : Deg 2 fun xs => cube (last H z A r xs) 8 0 := Deg.sum _ fun u _ => deg_xs r _
  have s₂ := start_eq B H.toDigested (fun j => low (z j)) hS.2.2 ρ
  rw [sum_eq_zero (s := range 4096) (f := fun v => (_ + _) * ρ ^ v) fun v hv => by
    rw [sub_eq_zero.2 (show _ + (err H.toDigested (fun j => low (z j)) 0 v : ZMod p) = conv H.toDigested (fun j => low (z j)) 0 v from hw.2 0 v (mem_range.1 hv)),
      sub_eq_zero.2 (show _ + (err H.toDigested (fun j => low (z j)) 1 v : ZMod p) = conv H.toDigested (fun j => low (z j)) 1 v from hw.2 1 v (mem_range.1 hv))]
    simp, sub_eq_zero] at s₂
  have right := fun o => summed_right (H := H) (z := z) (A := A) (o := o) hB h4 hn
  generalize (digits G H.toDigested fun j => low (z j)) = D at s₂ right
  have first := Hashed.SealRing.both_sv (g := none) rA rB (by simp) (keeps_slots hΦ t)
    (keeps_plain (deg_onPlaces (n := H.n) (T := H.factor B ρ) (T' := D))) H.n 0 0
  have s₁ : cube (fun q => both H.n t q * cube (last H z A r q) 8 0) H.n 0 = 0 := sum_eq_zero fun j hj => by
    beta_reduce
    rw [last_bool hs r (mem_range.1 hj)]
    simp [rows_zero hw hsp]
  beta_reduce at first
  rw [s₁, ← s₂] at first
  refine sv_bind (fun a ha => ?_) first
  rw [cube_zero, cube_zero, both, prod_range_zero, one_mul] at ha
  rw [ha.1, ha.2]
  refine sv_bind (fun b hb => ?_) (Hashed.SealRing.both_sv (g := none) rA rB (by simp) (keeps_plain (deg_xu (H := H) (z := z) (A := A) r a.1.2))
    (keeps_plain (deg_onDigits (n := H.n) (T := H.factor B ρ) (T' := D) a.2.2)) 8 0 0)
  rw [cube_zero, cube_zero] at hb
  rw [hb.2]
  refine sv_bind (ks' := []) (fun c hc => ?_) (Hashed.SealRing.digits_sv rB (keeps_plain ((deg_yg (n := H.n) (T := H.factor B ρ) a.2.2 b.2.2).mul
    (deg_yg (n := H.n) (T := D) a.2.2 b.2.2))) 4 0)
  let w (m : ℕ) := if m < 5 then H.weight A r a.1.2 b.1.2 m else 32 * H.weight A r a.1.2 b.1.2 (m + 1)
  let o : Sums F G := ⟨0, w, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩
  let v : Fin (2 ^ H.r) → Fin (A.d + B.d) → Word := fun y t =>
    ⟨_, (sums_le A B hS hA hB o z y t).trans_lt (by norm_num)⟩
  have hv : Summed H z A B ⟨fun y t => (point (point v y) t).val, w, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩ :=
    fun y hy t ht => by
      simp only [point, dif_pos hy, dif_pos ht, v]
      rfl
  have l := summed_left hA h4 hn hv
  have l' := right _ hv
  dsimp only at l l'
  refine sv_send v (sv_check ?_ (sv_check ?_ (sv_ret hv)))
  · rw [l, hb.1, last_eq hs]; ring
  · rw [l', hc, cube_zero]; rfl

end

theorem link_svH (h : H.Ok) {o : Sums F9 G5} (hs : Summed H z nine five o) : SurvBy
    (fun l : Link E4 × (ℕ → E4) × (ℕ → E4) × E4 => ∃ sp, l.1 = onPlanes sp l.2.1 l.2.2.1 l.1.val ∧ Flat3.OnBlock H.n l.1 z) (Iop.pass 12 :: List.replicate (WordReading.rounds ((Flat3.linkSteps nine five H.toDigested).dropLast ++ [.draw Flat3.two4]) - 1) Flat3.dQ)
      (H.link nine five o) := by
  have hR := WordReading.follows_rounds (follows_link (A := nine) (B := five) h o)
  replace hs : ∀ y < 2 ^ H.r, ∀ t < nine.d + five.d, o.V y t = sums H.toDigested (H.power nine five o) z y t := hs
  unfold Data.link at hR ⊢
  generalize H.power nine five o = e at *
  refine sv_ground (by norm_num) fun d => sv_of_nd (by norm_num [Flat3.dQ]) ?_ (Aggregate.Hashed.rounds_ground (by norm_num) hR d)
  simp only [zero_add]
  refine Flat3.trees_pass h Flat3.dQ0 (by rw [Flat.Link.card4]; norm_num [Flat3.dQ]) (sum_congr rfl fun i hi => congrArg _
    (prod_congr rfl fun t ht => by rw [hs i (mem_range.1 hi) t (mem_range.1 ht)])) fun b hb => ?_
  refine nd_bind (R := fun _ => True) (fun x _ e => doomed_ret.1 e ⟨_, rfl, (Flat3.onBlock_bits h z b).2 hb.1⟩)
    (Flat3.Live3.leaves_live3 ?_ hb.2.2)
  simpa only [← prod_range_add] using hb.2.1

set_option maxHeartbeats 800000 in
theorem rounds_link : WordReading.rounds ((Flat3.linkSteps nine five H.toDigested).dropLast ++ [.draw Flat3.two4]) =
    WordReading.rounds (Flat3.linkSteps nine five H.toDigested) := by
  have hne : Flat3.linkSteps nine five H.toDigested ≠ [] := by simp [Flat3.linkSteps]
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [rounds_append, rounds_append]
  congr 1
  have : (Flat3.linkSteps nine five H.toDigested).getLast hne =
      .draw (Flat3.el.pair ((Flat3.els H.toDigested.n).pair (Flat3.els 4))) := by
    simp [Flat3.linkSteps]
  rw [this]
  rfl

/-- **The half form's front, run by run.** For an honest table the two claims are true, and each run passes with at least
its chance `oddsQ`. -/
theorem front_svH {x} (hx : x ∈ systems) {H : Data} {a : Tab K} (hon : Honest x.2 H a) :
    SurvBy (fun c : (Fin 2 → Inner.Claim E4) × E4 => ∀ t, claimVal Fields.β (group x.2) (c.1 t) a = (c.1 t).val)
      ((H.grinds nine five).map oddsQ) (H.front nine five x.2) := by
  obtain ⟨hS, hn, hsl, on, h0, hw, hsp⟩ := hon
  have hl := (lines x hx).2.2.2.2.2
  have e : (H.grinds nine five).map oddsQ = [oddsQ 0, oddsQ 11] ++ List.replicate (H.n + 12) Flat3.dQ ++
      Iop.pass 12 :: List.replicate (WordReading.rounds (Flat3.linkSteps nine five H.toDigested) - 1) Flat3.dQ := by
    simp [Data.grinds, Flat3.firstGrinds, oddsQ, Flat3.dQ, List.map_replicate]
  rw [e, ← rounds_link]
  refine sv_mono (ks' := 1 :: Iop.pass 11 :: (List.replicate H.n 1 ++ (List.replicate 8 1 ++ (List.replicate 4 1 ++ []))) ++
    (Iop.pass 12 :: List.replicate (WordReading.rounds ((Flat3.linkSteps nine five H.toDigested).dropLast ++ [.draw Flat3.two4]) - 1) Flat3.dQ))
    (fun _ h => h) ?_ ?_
  · refine .cons (by norm_num [oddsQ, Flat3.dQ]) (.cons (by norm_num [oddsQ]) (Flat3.f2_append ?_ (Flat3.f2_refl _)))
    have e : List.replicate (H.n + 12) Flat3.dQ =
        List.replicate H.n Flat3.dQ ++ (List.replicate 8 Flat3.dQ ++ (List.replicate 4 Flat3.dQ ++ [])) := by
      rw [List.append_nil, ← List.replicate_add, ← List.replicate_add]
    show List.Forall₂ _ (List.replicate (H.n + 12) Flat3.dQ) _
    rw [e]
    exact Flat3.f2_append (Flat3.f2_rep (by norm_num [Flat3.dQ]) _) (Flat3.f2_append (Flat3.f2_rep (by norm_num [Flat3.dQ]) _)
      (Flat3.f2_append (Flat3.f2_rep (by norm_num [Flat3.dQ]) _) (Flat3.f2_refl _)))
  · unfold Data.front
    apply sv_draw le_rfl
    intro d
    apply sv_send (valueAt H.n x.2 a d)
    refine sv_ground (by norm_num) fun e' => ?_
    refine sv_bind (ks := List.replicate H.n 1 ++ (List.replicate 8 1 ++ (List.replicate 4 1 ++ [])))
      (fun o ho => ?_) (rounds_svH nine_ok five_ok Flat3.nine_onto Flat3.five_onto hS hw hsp _ _ _)
    refine sv_map (fun l ⟨sp, e1, e2⟩ => ?_) (link_svH hS ho)
    intro t
    fin_cases t
    · exact (val_zero _ _ _ _ _ _).symm
    · show claimVal _ _ (claim x.2 l.1.pl l.2.1 (eqv 6 l.2.2.1) l.1.val) a = l.1.val
      rw [claim_val hl, ← hn]
      rw [e1] at e2 ⊢
      exact e2

end Aggregate.Half
