import Aggregate.Flat.Proof.Digest.Spare
import Aggregate.Flat3.Proof.Front
open Aggregate.Iop.Fields

/-! # Control: true claims pass the rounds before the opening -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat
open Aggregate.Flat.Boolean (lucky0 lucky1)
open Aggregate.Bottom (leafQ leafQ_mdeg wSum_leaf)
open Aggregate.Flat.Link (card4)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

/-- Let the slots be a witness with zero words after each message representative, and let the other slots hold digits
alone. Then some prover passes each round with a chance above 2^-22 and ends on a true claim. `Complete` shows that
such tables exist. -/
def FrontLive : Prop := ∀ (S : Digested) (y : Sys) (a : Tab K), Fits S y → Witness S (y.slot a) →
  (∀ j < S.s, ∀ i < 8, y.slot a j (8184 + i) = 0) → (∀ j, S.s ≤ j → Spare (y.slot a j)) →
  ¬ Doomed lucky (fun c => c.Holds Fields.β y.group a) ((first nine five S).bind (second S.toPub y.lo))

section Link
open Aggregate.Iop.Inner.Trees

theorem leaves_live {w : ℕ} {H₁ H₂ : ℕ → E4} {C : Type} [Fintype C] [Nonempty C] {o : BotOut E4}
    (h : o.TableHolds w fun l => H₁ l * H₂ l) (hp : ∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0) :
    ¬ Doomed lucky (fun _ => True) (leaves w H₁ H₂ C o) := by
  refine nd_check hp (nd_bind (fun s hs => ?_) (over_live' (eq_live 4) (leafQ_mdeg w (fun l => H₁ l * H₂ l) o.rb)
    lucky0 lucky1 List.nodup_range _ (by rw [wSum_leaf _ _ hp]; exact congrArg (· / _) (Eq.symm h))))
  refine nd_send (fun b => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * (H₁ (4 * x + b) * H₂ (4 * x + b)))
    (nd_check ?_ (nd_all lucky0 lucky1 fun y hd => ?_))
  · rw [hs, leafQ, ← Fin.prod_univ_eq_prod_range
      (fun b => 1 + o.rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * (H₁ (4 * x + b) * H₂ (4 * x + b)))]
  refine over_live' (eq_live 2) (prod_mdeg (w + 6) H₁ H₂) lucky0 lucky1 (List.nodup_range (n := w + 6))
    (_, cat 2 (point y) s.2) (by rw [wSum_prod, ext_cat]) ?_
  rw [List.range_succ, over_append]
  refine Doomed.bind (fun t ht c => ?_) (doomed_of_bind hd)
  let good : Set E4 := {x | t.1 + t.2 (w + 5) * ∑ i, c i + ∑ i, c i * x ^ ((i : ℕ) + 1) =
    ext (w + 6) H₁ (Function.update t.2 (w + 5) x) * ext (w + 6) H₂ (Function.update t.2 (w + 5) x)}
  refine doomed_draw_of good (not_lt.1 fun lt => ?_) fun x hx e => hx e
  refine nd_draw {d : E4 × C | d.1 ∈ good} lucky0 (by rwa [chance_fst]) (fun d hd => ?_) (not_not.1 ht c)
  exact nd_check hd fun e => e trivial

theorem link_live {S : Digested} (h : S.Ok) {o : Sums F9 G5} {z : ℕ → ℕ → W} (hs : S.Summed nine five o z)
    (hm : ∀ cs cw : ℕ → E4, OnBlock S.n (onMu S.toPub cs cw) z) :
    ¬ Doomed lucky (fun l => OnBlock S.n l.1 z ∧ OnBlock S.n l.2 z) (link nine five S o) := by
  replace hs : ∀ y < 2 ^ S.r, ∀ t < nine.d + five.d, o.V y t = sums S (S.power nine five o) z y t := hs
  unfold link
  generalize S.power nine five o = e at *
  refine Boolean.nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun d => ?_
  simp only [zero_add]
  refine trees_pass h lucky0 (by rw [card4]; norm_num) (sum_congr rfl fun i hi => congrArg _
    (prod_congr rfl fun t ht => by rw [hs i (mem_range.1 hi) t (mem_range.1 ht)])) fun b hb => ?_
  refine nd_bind (R := fun _ => True) (fun x _ e => doomed_ret.1 e ⟨(onBlock_bits h z b).2 hb.1, hm _ _⟩)
    (leaves_live ?_ hb.2.2)
  simpa only [← prod_range_add] using hb.2.1
end Link

variable (P : Pub) (Z : ℕ → ℕ → W)
/-- The claim is made from points at which its value is that of the bits. -/
def Made (lo : ℕ) (c : PointClaim E4) : Prop := ∃ zo q, c = ⟨drop lo zo, drop 13 q, cat lo zo q, zh P.n Z zo q⟩

theorem closing_passes (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : P.s ≤ 2 ^ P.n) (lo : ℕ) (c : Carried) (z : E4)
    (rt zo zt zy : ℕ → E4) : ¬ Doomed lucky (Made P Z lo) (closing P lo c z rt zo zt zy
      (fun k => fT (bool8 P) P.n Z ((bool8 P).lag z) zo zt zy k.castSucc) (cbT (bool8 P) P.n Z ((bool8 P).lag z) rt zo)
      ![mT P.n Z (Bool8.linkWeight 10 c.planes) zo, mT P.n Z (Bool8.linkWeight 10 c.mu) zo,
        mT P.n Z ((bool8 P).sampleWeight (drop P.n c.point)) zo]) := by
  have hB := bool8_ok P
  set B := (bool8 P)
  set n := P.n
  refine nd_all lucky0 lucky1 fun a => ?_
  let D : Drawn E4 := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E4) → E4 := fun p => a 6 * Bool8.linkWeight 10 c.planes p + a 7 * Bool8.linkWeight 10 c.mu p +
    a 5 * B.sampleWeight (drop n c.point) p
  have hk : AffOn (Set.Iio 19) kn :=
    (((aff_link (by norm_num) c.planes).const_mul _).add ((aff_link (by norm_num) c.mu).const_mul _)).add
      ((aff_sample B _).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) (a 7) (a 5)
    (Bool8.linkWeight 10 c.planes) (Bool8.linkWeight 10 c.mu) (B.sampleWeight (drop n c.point))
  exact Zero.ending_passes hk (Zero.no_msg rfl _) lucky0 lucky1 (fun _ => ⟨_, _, rfl⟩) tot

theorem second_passes (hs : P.s ≤ 2 ^ P.n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (lo : ℕ) (c : Carried)
    (c₀ : OnBlock P.n c.planes Z) (c₁ : OnBlock P.n c.mu Z) (c₂ : Sampled P.n c.point c.value Z)
    (hc : ∀ j < 2 ^ P.n, ((bool8 P).inSlot j).check (Z j)) :
    ¬ Doomed lucky (Made P Z lo) (second P lo c) := by
  have close := closing_passes P Z hZ hs lo c
  rw [onBlock_iff] at c₀ c₁
  rw [sampled_iff P] at c₂
  unfold second
  set B := bool8 P
  set n := P.n
  refine nd_all lucky0 lucky1 fun r => ?_
  obtain ⟨gs, hgs⟩ := Zero.skip_true (bool8_ok P) hc (point r)
  exact nd_send gs (nd_all lucky0 lucky1 fun zu => Zero.middle_passes lucky0 lucky1 (qh_ok n Z zu.2 c.planes.pl c.mu.pl c.point
    (Bool8.linkWeight 10 c.planes) (Bool8.linkWeight 10 c.mu) (B.sampleWeight (drop n c.point))) (hgs _)
    (by rw [qh_total, c₀, c₁, c₂]) (fun zo => ![mT n Z (Bool8.linkWeight 10 c.planes) zo, mT n Z (Bool8.linkWeight 10 c.mu) zo,
      mT n Z (B.sampleWeight (drop n c.point)) zo]) (fun _ => rfl) fun _ _ _ => close _ _ _ _ _)

theorem sampled_value (n : ℕ) (y : Sys) (a : Tab K) (d) : Sampled n (point d) (valueAt n y a d) (y.slot a) := by
  unfold Sampled valueAt
  rfl

theorem frontLive : FrontLive := by
  intro S y a ⟨hS, hn, hl, _⟩ hw pad spare
  have ring := (digestRingLive nine five S _ 11 0 none nine_ok five_ok nine_onto five_onto hS (by norm_num) (by norm_num)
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
  refine nd_bind (R := fun c : Carried => OnBlock S.n c.planes (y.slot a) ∧ OnBlock S.n c.mu (y.slot a) ∧
    Sampled S.n c.point c.value (y.slot a)) (fun c h hd => ?_) ?_
  · refine second_passes S.toPub (y.slot a) (sizes hS).2.2.2.2.2 (fun _ _ h => if_neg (not_lt.2 h)) y.lo c h.1 h.2.1 h.2.2 hc
      (hd.mono le_rfl ?_)
    rintro _ ⟨zo, q, rfl⟩
    exact (holds_iff hl a zo q _).2 (by rw [hn])
  · unfold first
    refine nd_all lucky0 lucky1 fun d => nd_send (valueAt S.n y a d) (nd_bind (fun o ho => ?_) ring)
    refine nd_bind (fun l h e => doomed_ret.1 e ?_) (link_live hS ho hm)
    dsimp only
    exact ⟨h.1, h.2, sampled_value _ _ _ _⟩

end Aggregate.Flat3
