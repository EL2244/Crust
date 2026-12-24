import MoulinHelped.Witness.Fast.KeyTag
import MoulinHelped.Witness.Runs.KeyAlgFit
import MoulinHelped.Witness.Runs.KeyAlgFit2
import MoulinHelped.Witness.Runs.KeyAlgLin
import MoulinHelped.Witness.Runs.KeyAlgTz
open Moulin.Engine MoulinMajority MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem t26_zero (gw : Weights) (M B : Vals) (hM : ∀ k < 1280, (M k).1 = 0) (l : Fin 21) :
    ((((cat (2, 0) B (rowsOn gw M) (2 + l)).1 - (MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • M) (1280 + l)).1).valMinAbs -
      weigh gw (fun x => (MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • M) x).1.valMinAbs) l : ℤ) : Fq) =
      (cat (2, 0) B (rowsOn gw M) l).2 + (rowsOn gw (MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • M)) l).2 := by
  have hl := l.2
  have h1 : (cat (2, 0) B (rowsOn gw M) (2 + l)).1 = (M (1280 + l)).1 := by
    simp only [cat, rowsOn, MoulinMajority.cut, show ¬ 2 + l.val < 2 by omega, if_false, Nat.add_sub_cancel_left, if_pos hl, Prod.fst_add,
      Prod.fst_sum, Prod.smul_fst]
    rw [Finset.sum_eq_zero fun k _ => by rw [hM k k.2, smul_zero], zero_add]
  have h2 : ∀ x < 1301, MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • M) x = ((M x).1, -(M x).2) := fun x hx => by
    simp [MoulinMajority.cut, hx]
  have h3 : weigh gw (fun x => (MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • M) x).1.valMinAbs) l = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hk : k.val < 1280 := k.2
      beta_reduce
      rw [h2 k (by omega), hM k hk, ZMod.valMinAbs_zero, mul_zero]
  rw [h1, h3, h2 _ (by omega), sub_self, ZMod.valMinAbs_zero]
  simp only [cat, rowsOn, Nat.not_lt_zero, if_false, Nat.sub_zero]
  simp only [MoulinMajority.cut, if_pos hl, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, show 1280 + l.val < 1301 by omega, if_true]
  rw [Finset.sum_congr rfl fun (k : Fin (5 * 256)) _ => show _ • (if k.val < 1301 then ((((1, -1) : Twin) • M) k).2 else 0) =
    -((((gw (.ofNat 21 l) k).val : ℤ) - 128) • (M k).2) by rw [if_pos (by have := k.2; omega)]; simp]
  simp
  ring

variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem heard_two_of (hS : S.Nonempty) {c1 : ℕ → Vals}
    (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1) (j i : Party G) :
    (heardAt g t S own (keyQ t D₀) 2 j).2 i =
      codeword t.f (MoulinMajority.cut (1536, 0) (publicVectorShares (g (Ora.a (rhoOf fun l => (c1 0 l).1))) (own i))) (G.point j) := by
  have hw : ∀ i, ∃ m k, lq g t S own (keyQ t D₀) 2 i = .send m k ∧ m.spread = true ∧
      ∀ o, (m.body o).toCoordinator = MoulinMajority.cut (1536, 0) (publicVectorShares (g (Ora.a (rhoOf fun l => (c1 0 l).1))) o) := fun i => by
    have e : lq g t S own (keyQ t D₀) 2 i =
        (walkLog g (keyQ t D₀ i) [heardAt g t S own (keyQ t D₀) 0 i, heardAt g t S own (keyQ t D₀) 1 i]).2 := by
      show (lateAt g t S own (keyQ t D₀) 2 i).2 = _
      rw [lateAt_walk]; rfl
    rw [e]; exact walk_two_spread g t D₀ i _ _ (h1 i)
  obtain ⟨s, hs⟩ := hS
  obtain ⟨ms, ks, hms, hsp, -⟩ := hw s
  have hspread : lateSpread S (lq g t S own (keyQ t D₀) 2) := ⟨s, hs, ms, ks, hms, hsp⟩
  obtain ⟨m, k, hm, -, htold⟩ := hw i
  simp only [heardAt, lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, hm, htold]

theorem tz_curve_zero (A : Mat) (hA : ∀ c j k, A c j k = 0) {K Qc : ℕ → Vals}
    (hK : ∀ i ∈ t.parties, own i .key = curve t.f K (G.point i)) (hQ : ∀ i ∈ t.parties, own i .quotient = curve t.f Qc (G.point i))
    (hK0 : ∀ k, (K 0 k).1 = 0) (hQ0 : ∀ k, (Qc 0 k).1 = 0) :
    ∃ X : ℕ → Vals, (∀ i ∈ t.parties, publicVectorShares A (own i) = curve t.f X (G.point i)) ∧ ∀ k, (X 0 k).1 = 0 := by
  refine ⟨fun m => ofP (nth fun c : Fin (6 * 256) => (K m (1280 + c)).1 + q * (Qc m c).1), fun i hi => ?_,
    fun k => by simp [ofP, nth, hK0, hQ0]⟩
  rw [tz_zero A hA, hK i hi, hQ i hi]
  funext n
  by_cases hn : n < 6 * 256
  · apply Prod.ext
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.fst_sum, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
        mul_left_comm]
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.snd_sum]
  · apply Prod.ext
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.fst_sum]
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.snd_sum]

theorem sum_moved (hG : G.Ok) (ht : t.Ok) {M : ℕ → Vals} (hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f M (G.point i))
    (hpad : ∑ j ∈ t.dealers.toFinset, own j .pad = 0) (hwide : ∀ j ∈ t.parties, own j .wideMask = 0) (j : Party G)
    (hk : t.slots = 0 := by first | rfl | assumption) :
    MoulinMajority.cut (1301, 1301) (heardAt g t S own (keyQ t D₀) 0 j).1.sum = MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • M 0) := by
  have hsub := dealers_subset t
  have hinj : Set.InjOn G.point (t.dealers.toFinset : Set (Party G)) :=
    ((hG.2 t.committee).1.injOn).mono fun a ha => ht.1 (hsub ha)
  have hcard : t.f + 1 ≤ #t.dealers.toFinset := by
    rw [List.toFinset_card_of_nodup (dealers_nodup t)]; have := dealers_gt hG ht; omega
  have hw : ∑ i ∈ t.dealers.toFinset, weightIn t.dealers.toFinset i • movedValues (own i) = M 0 := by
    rw [← Find.curve_zero t.f M, ← through_curve hinj (fun a _ => (hG.1 a).2) hcard M 0]
    exact Finset.sum_congr rfl fun i hi => by rw [weightIn, if_pos hi, hM i (hsub hi)]
  have hc (A B P : Vals) : MoulinMajority.cut (1301, 1301) (MoulinMajority.cut (4269, 2629) (cat (1301, 1301) A B + P)) = MoulinMajority.cut (1301, 1301) (A + P) := by
    funext k; simp only [MoulinMajority.cut, cat, Pi.add_apply]; ext <;> dsimp only <;> split_ifs <;> first | omega | rfl
  rw [heard_zero_tag g t S own D₀ j hk, ← cutL_apply, map_sum]
  simp only [cutL_apply]
  simp only [hc]
  simp only [← cutL_apply]
  rw [← map_sum, Finset.sum_add_distrib, hpad, add_zero, ← Finset.smul_sum, ← hw]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [hwide i (hsub hi), sub_zero]

theorem keyReq_congr {c1 c3 : ℕ → Vals} {r0 r0' : Broadcast G} (h : MoulinMajority.cut (1301, 1301) r0.sum = MoulinMajority.cut (1301, 1301) r0'.sum) :
    KeyReq g t D₀ c1 c3 r0 ↔ KeyReq g t D₀ c1 c3 r0' := by
  have e (k : ℕ) (hk : k < 1301) : r0.sum k = r0'.sum k := by
    have := congrFun h k; simpa [MoulinMajority.cut, hk] using this
  have e1 : (fun x : Fin 1280 => (r0.sum (x : ℕ)).1.valMinAbs) = fun x : Fin 1280 => (r0'.sum (x : ℕ)).1.valMinAbs :=
    funext fun x => by rw [e x.val (by have := x.2; omega)]
  have e2 (gw : Weights) : rowsOn gw r0.sum = rowsOn gw r0'.sum := by
    funext l; simp only [rowsOn, MoulinMajority.cut]
    split_ifs with hl
    · rw [e (1280 + l) (by omega), Finset.sum_congr rfl fun k _ => by rw [e k (by omega)]]
    · rfl
  have e3 (l : Fin 21) : r0.sum (1280 + l) = r0'.sum (1280 + l) := e _ (by omega)
  simp only [KeyReq, e1, e2, e3]

theorem late_goes : LateGoes := by
  intro G g t S own D₀ hG ht hn hk hS hA hz
  obtain ⟨K, hK, hK0⟩ := hz.key
  obtain ⟨Qc, hQ, hQ0⟩ := hz.qm
  obtain ⟨Bc, hB, hB0⟩ := hz.bits
  obtain ⟨Om, hOm, -⟩ := hz.om
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  beta_reduce at hK hQ hB hOm hMb
  obtain ⟨i₀, -⟩ := ht.2.1
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := ((hG.2 t.committee).1.injOn).mono fun a ha => ht.1 ha
  have h128 : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hcard : t.f + 1 ≤ #t.parties := by
    have := card_le_card (dealers_subset t)
    rw [List.toFinset_card_of_nodup (dealers_nodup t)] at this; have := dealers_gt hG ht; omega
  obtain ⟨c1, hc1⟩ := fit_one_curve g t S own D₀ ⟨Om, hOm⟩ i₀
  have h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1 := fun i => by
    rw [heard_same g t S own _ 1 (not_spread_key g t S own D₀ 1 rfl) i i₀]; exact hc1
  obtain ⟨X, hX, hX0⟩ := tz_curve_zero t own _ (hA (rhoOf fun l => (c1 0 l).1)) hK hQ hK0 hQ0
  have h2 : ∀ j, ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 2 j).2 i =
      curve t.f (fun m => codeword t.f (MoulinMajority.cut (1536, 0) (X m)) (G.point j)) (G.point i) := fun j i hi => by
    rw [heard_two_of g t S own D₀ hS h1 j i, hX i hi, symbols_curve]
  choose oa hoa using fun j => fit_of_curve (h2 j)
  have hY : ∀ i, oa i 0 = codeword t.f (MoulinMajority.cut (1536, 0) (X 0)) (G.point i) := fun i =>
    fit_unique hinj h128 hcard (hoa i) (h2 i) 0 (Nat.zero_le _)
  have hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f (fun m => movedL (K m, Mb m)) (G.point i) := fun i hi => by
    rw [moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL]
  obtain ⟨c3, hc3⟩ := fit_three_curve g t D₀ S own h1 hoa (fun i _ => (hY i).trans (symbols_eq _ _ _)) hB hK hMb i₀
  have h3 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3 := fun i => by
    rw [heard_same g t S own _ 3 (not_spread_key g t S own D₀ 3 rfl) i i₀]; exact hc3
  obtain ⟨hTz, hy⟩ := spread_list hinj h128 hc3 subset_rfl hcard (1536, 0) (MoulinMajority.cut (1536, 0) (X 0))
    (fun m => cat (2, 0) (Bc m) (rowsOn (g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)) (movedL (K m, Mb m))))
    fun i hi => by
      rw [heard_three g t D₀ S own h1 hoa i₀ i hi, hY i, hB i hi, hM i hi, rowsOn_eq, map_curve (rowsRawL _),
        map_curve (cutL _), cat_curve]
      rfl
  have hreq : ∀ j, KeyReq g t D₀ c1 c3 (heardAt g t S own (keyQ t D₀) 0 j).1 := fun j => by
    rw [keyReq_congr g t D₀ (r0' := { (heardAt g t S own (keyQ t D₀) 0 j).1 with
      sum := MoulinMajority.cut (1301, 1301) (((1, -1) : Twin) • movedL (K 0, Mb 0)) }) (by
        rw [sum_moved g t S own D₀ hG ht hM hz.pad hz.wide j]
        show _ = MoulinMajority.cut (1301, 1301) (MoulinMajority.cut (1301, 1301) _); rw [cut_cut]; rfl)]
    have hTz' : (MoulinMajority.cut (1536, 0) fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))) = MoulinMajority.cut (1536, 0) (MoulinMajority.cut (1536, 0) (X 0)) := hTz
    simp only [KeyReq, hTz']
    dsimp only at hy
    rw [hy]
    refine ⟨⟨hB0.1, hB0.2, fun c hc => ?_⟩, t26_zero _ _ _ fun k hk => ?_⟩
    · simp [MoulinMajority.cut, hc, hX0, q]
    · simp [movedL, cat, hk, hK0]
  obtain ⟨c4, c5, c6, c7, htag⟩ := tag_goes g t S own D₀ hG ht hn hk hz h1 hoa h3 hreq
  exact ⟨c1, c3, c4, c5, c6, c7, fun j => ⟨h1 j, ⟨oa j, hoa j⟩, h3 j, hreq j, htag j⟩⟩
end MoulinHelped.Witness
