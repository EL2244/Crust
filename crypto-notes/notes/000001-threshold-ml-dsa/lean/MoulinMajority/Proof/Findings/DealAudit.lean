import MoulinMajority.Proof.AlgVals
import MoulinMajority.Proof.Findings.DealSum
open Common Moulin
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

theorem rounders_facts {t : Task G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) :
    t.rounders ⊆ t.dealers.toFinset ∧ #t.rounders = 2 * t.f + 1 ∧ Nodes t.rounders := by
  obtain ⟨h3, -, -, -, -⟩ := seats_facts hG ht hn
  have hf : t.f = (G.threshold t.committee - 1) / 2 := rfl
  have h2 : G.threshold t.committee ≤ #t.parties := ht.2.2.1
  have form : t.dealers = (t.parties.sort (· ≤ ·)).take (2 * t.f + 1) := by
    cases t with
    | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
    | _ => rfl
  refine ⟨fun x hx => ?_, ?_, ⟨((hG.2 t.committee).1.injOn).mono fun x hx => ?_, fun i _ => hG.1 i⟩⟩
  · rw [form]
    exact hx
  · unfold Task.rounders
    rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take,
      Finset.length_sort]
    omega
  · exact ht.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 (by exact_mod_cast hx))))

theorem rounders_keepers {t : Task G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : t.rounders ⊆ t.signers := by
  intro j hj
  have hj' := List.mem_toFinset.1 hj
  by_cases hk : t.slots = 0
  · rw [Task.keepers_plain hk]; exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj')
  have h3 := (seats_facts hG ht hn).1
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  obtain ⟨-, -, hw, -⟩ := ht.2.2.2.2.2.2.resolve_left fun e => Nat.succ_ne_zero _ e.1
  have hf : (Task.batch S key ⟨K, k + 1, w⟩ : Task G).f = (G.threshold (Task.batch S key ⟨K, k + 1, w⟩ : Task G).committee - 1) / 2 := rfl
  have h2 : G.threshold key.committee = G.threshold (Task.batch S key ⟨K, k + 1, w⟩ : Task G).committee := rfl
  exact List.mem_toFinset.2 (List.take_subset_take_left _ (by omega) hj')

section
variable {t : Task G} {o : Party G → PartyState G} {c : ℕ → Vals} {M : ℕ} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅)
  (hc : ∀ j ∈ t.signers, cut (M, M) (t.plan.nonceMask t j (o j)) = curve t.f c (G.point j))
include hG ht hn hc
theorem sum_rounding {m : ℕ} (hm : m < M) : ∑ i ∈ t.rounders, t.plan.weightedMask t i (o i) m = c 0 m := by
  obtain ⟨-, hRc, hRn⟩ := rounders_facts hG ht hn
  have e : ∑ i ∈ t.rounders, t.plan.weightedMask t i (o i) m =
      through G.point t.rounders (fun i => curve t.f c (G.point i)) 0 m := by
    rw [through, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Plan.weightedMask, weightIn, if_pos hi, ← hc i (rounders_keepers hG ht hn hi)]
    simp [cut, hm]
  rw [e, through_curve hRn (by omega) c 0]
  simp [curve, Finset.sum_range_succ']

variable (hA : ∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (o i).streams j = ((o j).streams i).swap)
include hA
theorem sum_share {m : ℕ} (hm : m < M) : ∑ i ∈ t.rounders, t.plan.additiveShare t i (o i) m = (c 0 m).1 := by
  have hpad := pads_cancel_of hA .rounding
  have e : ∑ i ∈ t.rounders, (t.plan.weightedMask t i (o i) m + padOver i t.rounders (o i).streams .rounding m) = c 0 m := by
    rw [Finset.sum_add_distrib, sum_rounding hG ht hn hc hm, ← Finset.sum_apply, hpad]
    simp
  simp only [Plan.additiveShare]
  rw [← Prod.fst_sum, e]

theorem sum_field {m : ℕ} (hm : m < M) (hm' : m < 2816 * t.candidates) :
    ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (o i) m).2 =
      ∑ i ∈ t.rounders, ((flat (t.plan.roundedShare t i (o i) (m / 2816)) (m % 2816) : ℤ) : Fq) - (c 0 m).2 := by
  have hpad := pads_cancel_of hA .rounding
  have e : ∀ i ∈ t.rounders, (t.plan.roundingMessage t i (o i) m).2 =
      ((flat (t.plan.roundedShare t i (o i) (m / 2816)) (m % 2816) : ℤ) : Fq) - (t.plan.weightedMask t i (o i) m).2 +
        (padOver i t.rounders (o i).streams .rounding m).2 := by
    intro i hi
    simp [Plan.roundingMessage, hi, cut, ofQ, hm']
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Prod.snd_sum, ← Prod.snd_sum,
    sum_rounding hG ht hn hc hm, ← Finset.sum_apply, hpad]
  simp
end

theorem residue_flat (row : Row) (x : ℕ → Fp) (d : Pair) {k : ℕ} (hk : k < 2816) :
    ((flat (residue row (both x) d) k : ℤ) : Fp) =
      -((q : Fp) * (if k < 1280 then (row.lift1 : Fp) else row.lift2)) * x k - ((flat d k : ℤ) : Fp) ∧
    (flat (residue row (both x) d) k).natAbs ≤ Moulin.P / 2 := by
  unfold flat
  by_cases h1 : k < 1280
  · simp only [h1, if_true, nth, dif_pos, residue, both]
    exact ⟨by rw [ZMod.coe_valMinAbs], ZMod.natAbs_valMinAbs_le _⟩
  · have h2 : k - 1280 < 6 * 256 := by omega
    simp only [h1, if_false, nth, h2, dif_pos, residue, both]
    rw [show 1280 + (k - 1280) = k by omega]
    exact ⟨by rw [ZMod.coe_valMinAbs], ZMod.natAbs_valMinAbs_le _⟩

def audL (t : Task G) (r : Broadcast G) : Vals →ₗ[Twin] Vals where
  toFun v := cut (40, 40) fun g => ∑ n ∈ range (2816 * t.audits) with r.rows g n,
    ((if n % 2816 < 1280 then (t.row.lift1 : Fp) else t.row.lift2, 1) : Twin) *
      v (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816)
  map_add' x y := by
    funext g
    simp only [cut, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    refine Prod.ext ?_ ?_ <;> split_ifs <;> simp
  map_smul' a x := by
    funext g
    simp only [cut, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine Prod.ext ?_ ?_ <;> split_ifs <;>
      simp only [mul_left_comm _ a, ← Finset.mul_sum, Prod.fst_mul, Prod.snd_mul, mul_zero]

theorem audit_told (t : Task G) (i : Party G) (o : PartyState G) (r : Broadcast G) :
    (t.plan.audit t i o r).toCoordinator = audL t r (t.plan.nonceMask t i o) := rfl

theorem audited_at {t : Task G} {r : Broadcast G} (hcard : #r.audited = t.audits) (hsub : r.audited ⊆ range t.candidates) {x : ℕ}
    (hx : x < 2816 * t.audits) :
    (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 ∈ r.audited ∧ (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 < t.candidates := by
  have hx' : x / 2816 < (r.audited.sort (· ≤ ·)).length := by rw [Finset.length_sort, hcard]; omega
  have m : (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 ∈ r.audited := by
    rw [List.getD_eq_getElem _ _ hx']
    exact (Finset.mem_sort _).1 (List.getElem_mem _)
  exact ⟨m, Finset.mem_range.1 (hsub m)⟩

theorem audL_cut {t : Task G} {r : Broadcast G} (hcard : #r.audited = t.audits) (hsub : r.audited ⊆ range t.candidates) (v : Vals) :
    audL t r (cut (2816 * t.candidates, 2816 * t.candidates) v) = audL t r v := by
  show cut _ _ = cut _ _
  congr 1
  funext g
  refine Finset.sum_congr rfl fun x hx => ?_
  have := (audited_at hcard hsub (Finset.mem_range.1 (Finset.mem_filter.1 hx).1)).2
  have lt : 2816 * (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 + x % 2816 < 2816 * t.candidates := by omega
  simp only [cut, if_pos lt]

theorem told_fit {t : Task G} {o : Party G → PartyState G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) {c : ℕ → Vals}
    (hc : ∀ j ∈ t.signers, cut (2816 * t.candidates, 2816 * t.candidates) (t.plan.nonceMask t j (o j)) = curve t.f c (G.point j))
    (r : Broadcast G) (hcard : #r.audited = t.audits) (hsub : r.audited ⊆ range t.candidates) (b : Party G → Message G)
    (hb : ∀ i ∈ t.signers, (b i).toCoordinator = (t.plan.audit t i (o i) r).toCoordinator) :
    (fit G.point t.signers t.f fun i => (b i).toCoordinator).isSome ∧
      ∀ c' ∈ fit G.point t.signers t.f (fun i => (b i).toCoordinator), c' 0 = audL t r (c 0) := by
  obtain ⟨-, hRc, hRn⟩ := rounders_facts hG ht hn
  have lin : ∀ e, audL t r (curve t.f c e) = curve t.f (fun k => audL t r (c k)) e := by
    intro e; simp [curve, map_sum, map_smul]
  have hall : ∀ j ∈ t.signers, (b j).toCoordinator = curve t.f (fun k => audL t r (c k)) (G.point j) := by
    intro j hj; rw [hb j hj, audit_told, ← audL_cut hcard hsub, hc j hj, lin]
  have ex : ∃ c', ∀ j ∈ t.signers, (b j).toCoordinator = curve t.f c' (G.point j) := ⟨_, hall⟩
  refine ⟨by simp [fit, ex], fun c' hc' => ?_⟩
  have hc'' : ∀ j ∈ t.signers, (b j).toCoordinator = curve t.f c' (G.point j) := by
    simp only [fit, dif_pos ex, Option.mem_def, Option.some.injEq] at hc'
    rw [← hc']; exact ex.choose_spec
  have R_old : ∀ j ∈ t.rounders, j ∈ t.signers := fun j hj => rounders_keepers hG ht hn hj
  have z1 : ∀ c₀ : ℕ → Vals, curve t.f c₀ 0 = c₀ 0 := fun c₀ => by simp [curve, Finset.sum_range_succ']
  calc c' 0 = curve t.f c' 0 := (z1 c').symm
    _ = through G.point t.rounders (fun j => curve t.f c' (G.point j)) 0 := (through_curve hRn (by omega) c' 0).symm
    _ = through G.point t.rounders (fun j => curve t.f (fun k => audL t r (c k)) (G.point j)) 0 :=
        Finset.sum_congr rfl fun j hj => by beta_reduce; rw [← hc'' j (R_old j hj), hall j (R_old j hj)]
    _ = curve t.f (fun k => audL t r (c k)) 0 := through_curve hRn (by omega) _ 0
    _ = audL t r (c 0) := z1 _

theorem audits_le {t : Task G} (ht : t.Ok) (hK : 0 < t.attempts) : t.audits ≤ 32 := by
  have hK32 : t.attempts ≤ 32 := by
    cases t with
    | batch S k K => exact ht.2.2.2.2.1
    | _ => simp [Task.attempts] at hK
  unfold Task.audits; split <;> omega

theorem valMinAbs_crt {X S : ℤ} (h1 : ((X : ℤ) : ZMod Moulin.P) = (S : ZMod Moulin.P)) (h2 : ((X : ℤ) : ZMod q) = (S : ZMod q))
    (hS : 2 * |S| < (Moulin.P : ℤ) * q) : ((X : ℤ) : ZMod (Moulin.P * q)).valMinAbs = S := by
  have cop : IsCoprime (Moulin.P : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; decide
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
  · rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have d1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    have d2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    push_cast
    exact cop.mul_dvd d1 d2
  · obtain ⟨l1, l2⟩ := abs_lt.1 (show |S * 2| < (Moulin.P : ℤ) * q by rw [abs_mul, abs_two]; linarith)
    have e : ((Moulin.P * q : ℕ) : ℤ) = (Moulin.P : ℤ) * q := by push_cast
    rw [Set.mem_Ioc, e]
    exact ⟨l1, l2.le⟩

theorem auditAny : AuditAny := by
  intro G t o h r b hG ht hK hA hc hcard hsub hy hb hfail
  obtain ⟨y, hy, hfield⟩ := hy
  have hn : t.receivers = ∅ := by cases t <;> first | rfl | simp [Task.attempts] at hK
  obtain ⟨c, hc⟩ := hc
  obtain ⟨hfit, hc0⟩ := told_fit hG ht hn hc r hcard hsub b fun i hi => (hb i hi).1
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hfit
  by_contra hall
  push Not at hall
  apply hfail
  simp only [RoundLog.audit]
  refine ⟨c', hc', fun g hg => ?_⟩
  obtain ⟨hRD, hRc, hRn⟩ := rounders_facts hG ht hn
  have R_old : ∀ i ∈ t.rounders, i ∈ t.signers := fun i hi => rounders_keepers hG ht hn hi
  have hF : ∀ x ∈ (range (2816 * t.audits)).filter (fun x => r.rows g x = true),
      (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 ∈ r.audited ∧ (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 < t.candidates :=
    fun x hx => audited_at hcard hsub (Finset.mem_range.1 (Finset.mem_filter.1 hx).1)
  have hseeds : ∀ i ∈ t.rounders, ∀ a ∈ r.audited, ((b i).seeds a).getD 0 = (o i).dither a := by
    intro i hi a ha
    rw [(hb i (R_old i hi)).2]
    simp [Plan.audit, hi, ha]
  have hc'0 := hc0 c' hc'
  have dv : ∀ a x : ℕ, (2816 * a + x % 2816) / 2816 = a := fun a x => by omega
  have md : ∀ a x : ℕ, (2816 * a + x % 2816) % 2816 = x % 2816 := fun a x => by omega
  have flat_add : ∀ (u v : Pair) (k : ℕ), flat (u + v) k = flat u k + flat v k := by
    intro u v k; unfold flat nth; split_ifs <;> simp
  have hy' : h.rounds[2]? = some y := hy
  have hPq : ((Moulin.P : ℕ) : Fq) = 1 := by decide
  rw [valMinAbs_crt (S := rowSum t r (residues t o) g) ?_ ?_ ?_]
  · exact_mod_cast hall g hg
  · simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub,
      Int.cast_sum, ZMod.natCast_zmod_val]
    simp only [dv, md]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i hi => by rw [hseeds i hi _ (hF x hx).1]]
    rw [hc'0]
    simp only [audL, LinearMap.coe_mk, AddHom.coe_mk, cut, if_pos hg, Prod.fst_sum, Prod.fst_mul, rowSum, Int.cast_sum]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hk : x % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    set a := (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 with ha
    have e : ∀ i ∈ t.rounders, ((flat (residues t o i a) (x % 2816) : ℤ) : Fp) =
        -((q : Fp) * (if x % 2816 < 1280 then (t.row.lift1 : Fp) else t.row.lift2)) *
          t.plan.additiveShare t i (o i) (2816 * a + x % 2816) - ((flat ((o i).dither a) (x % 2816) : ℤ) : Fp) :=
      fun i _ => (residue_flat _ _ _ hk).1
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_share hG ht hn hc hA (by have := (hF x hx).2; omega)]
    ring
  · simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero,
      Int.cast_sum, ZMod.natCast_zmod_val, hPq, one_mul]
    simp only [dv, md]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i hi => by rw [hseeds i hi _ (hF x hx).1]]
    rw [hc'0]
    simp only [audL, LinearMap.coe_mk, AddHom.coe_mk, cut, if_pos hg, Prod.snd_sum, Prod.snd_mul, rowSum, Int.cast_sum,
      one_mul]
    have hdy : ∀ x ∈ (range (2816 * t.audits)).filter (fun x => r.rows g x = true),
        RoundLog.roundingSum t h (2816 * (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 + x % 2816) =
          ∑ i ∈ t.rounders, ((flat ((o i).dither ((r.audited.sort (· ≤ ·)).getD (x / 2816) 0)) (x % 2816) : ℤ) : Fq) +
          ∑ i ∈ t.rounders, ((flat (residues t o i ((r.audited.sort (· ≤ ·)).getD (x / 2816) 0)) (x % 2816) : ℤ) : Fq) -
          (c 0 (2816 * (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 + x % 2816)).2 := by
      intro x hx
      have hm : 2816 * (r.audited.sort (· ≤ ·)).getD (x / 2816) 0 + x % 2816 < 2816 * t.candidates := by
        have := (hF x hx).2; have : x % 2816 < 2816 := Nat.mod_lt _ (by norm_num); omega
      simp only [RoundLog.roundingSum, hy', Option.elim]
      rw [Finset.sum_congr rfl fun i hi => by rw [hfield i hi], sum_field hG ht hn hc hA hm hm, dv, md,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Plan.roundedShare, rounded, residues, flat_add, Int.cast_add]
    rw [Finset.sum_congr rfl hdy]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · have hK32 : (t.audits : ℤ) ≤ 32 := by exact_mod_cast audits_le ht hK
    have hR : (#t.rounders : ℤ) ≤ 128 := by have := (Round.f_range hG ht).2; omega
    have ok : 500 * rowSum t r (residues t o) g ^ 2 ≤ 8027 * (2816 * t.audits * #t.rounders) * (Moulin.P : ℤ) ^ 2 := hall g hg
    have most : (8027 * (2816 * t.audits * #t.rounders) * (Moulin.P : ℤ) ^ 2 : ℤ) ≤ 8027 * (2816 * 32 * 128) * (Moulin.P : ℤ) ^ 2 := by gcongr
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, sq_abs]
    have : (4 : ℤ) * (8027 * (2816 * 32 * 128) * (Moulin.P : ℤ) ^ 2) < 500 * ((Moulin.P : ℤ) * q) ^ 2 := by norm_num
    linarith

theorem auditTrue : AuditTrue := by
  intro G t o h r b hG ht hK hk hA hcard hsub hy hb hfail
  have hn : t.receivers = ∅ := by cases t <;> first | rfl | simp [Task.attempts] at hK
  obtain ⟨c, hc⟩ := points_curve hG ht hn hA true
  obtain ⟨hRD, -, -⟩ := rounders_facts hG ht hn
  obtain ⟨-, -, -, dold, -⟩ := seats_facts hG ht hn
  refine auditAny G t o h r b hG ht hK (fun i hi j hj e => hA.keys i (dold i (List.mem_toFinset.1 (hRD hi))) j
    ⟨Finset.mem_erase.2 ⟨e.symm, dold j (List.mem_toFinset.1 (hRD hj))⟩, .inl (List.mem_toFinset.1 (hRD hi))⟩)
    ⟨fun e => cut (2816 * t.candidates, 2816 * t.candidates) (c e), fun j hj => ?_⟩ (by rwa [Task.audits_plain hk])
    (by rwa [Task.cands_plain hk]) hy (fun i hi => hb i (Task.keepers_subset t hi)) hfail
  rw [Plan.cx_plain hk, hc j (by simpa [Task.holders, hn] using Task.keepers_subset t hj), ← cutL_apply]
  simp only [curve, map_sum, map_smul, cutL_apply]

end MoulinMajority.Find
