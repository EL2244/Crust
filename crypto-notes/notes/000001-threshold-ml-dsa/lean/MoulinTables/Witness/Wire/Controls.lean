import MoulinTables.Witness.Wire.Cut
import MoulinCores.Witness.Wire.Rings

/-! # Controls: keys in the chain that must not be dropped

Each claim drops one kind of key from the chain, in the code of a Release (`sendBy`), and shows what a coordinator opens from the messages of the honest
signers, the named points and calls of `Hash`. The oracles are fixed functions, and each claim is on the first Release of a list. None is played in a whole
game. Each claim also says what the true rule asks instead. -/
noncomputable section
namespace MoulinTables.Wire.Witness.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p}

/-- The first Release of a list, on `n` masked positions with the reported numbers `D`. -/
def release (l : Listing p) (toss : Toss) (n : ℕ) (D : List Fp) (more : ℕ) : View p := ⟨l, toss, [([], n), (D, more)]⟩
def noGate (k : Chain R) : Chain R := (0, k.2)
def noGuard (k : Chain R) : Chain R := (k.1, [], k.2.2)
def noReject (k : Chain R) : Chain R := (k.1, k.2.1, [])
/-- The keys that the sums in the clear name. -/
def named (S : Finset p.Party) (c : Terms R) (j : p.Party) : Chain R := (c.1 j, if j ∈ keepers S then [c.2.2.1 j] else [], [])
/-- The response of a position opens at all places. -/
def Opens (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R) (v : View p) (m : p.Party → Sent R) (ch : p.Party → Chain R) (i : Fin 16) : Prop :=
  ∀ (x t : Fin (5 * 256)) (s : Fin (p.T - p.f)), x.val / (p.T - p.f) = t.val → x.val % (p.T - p.f) = s.val →
    responseAt g C C' v J.setting m ch i s t = (J.values.μ (position v i).attempt + scale (J.setting.chals.getD i 0) J.values.s₁) x

variable {cut : Chain R → Chain R} {g : (z : Table R) → z.Val} {C C' : Finset p.Party} {J : Job R} {ε : ℝ} {l : Listing p} {toss : Toss} {n more : ℕ}
  {D : List Fp}
theorem released_iff (i : ℕ) : Released (release l toss n D more) i ↔ i < n := by simp [Released, sent, done, release]
theorem clear_gate (h : Fits C C' J (release l toss n D more) ε) (hn : 0 < n) {j : p.Party} (hj : j ∈ l.signers) :
    let v := release l toss n D more; let e := R.enc J.coin - R.enc toss; let s := (drawn g v).1
    (clear C C' v J.setting (sentBy cut g C C' J v)).1 j = (J.setting.coin v).gateKey C' s j + (s j).2.1 * e.1 + (s j).2.2 * e.2 := by
  intro v e s
  rw [clear_eq h]
  simp [Sums.keep, v, e, s, sent, done, release, hn, hj, Job.total, Notes.total, Job.notes]
theorem clear_guard (h : Fits C C' J (release l toss n D more) ε) (hn : 0 < n) {j : p.Party} (hj : j ∈ keepers l.signers) :
    let v := release l toss n D more; let s := (drawn g v).2
    (clear C C' v J.setting (sentBy cut g C C' J v)).2.2.1 j = (J.setting.kit v 0).guardKey C' (s 0) j +
      ∑ i ∈ univ.filter fun i : Fin 16 => i.val < n, (s i j).2.2 * R.up (J.number v i - reported v i) := by
  intro v s
  have len : n + more ≤ l.positions.length := by simpa [release] using h.ready.2.2.2
  have z : sent v = 0 := by simp [v, sent, release]
  have d : done v = n := by simp [v, done, release]
  rw [clear_eq h]
  simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, Job.total, Notes.total]
  have lt : sent v < done v := by omega
  rw [if_pos ⟨lt, hj⟩, if_pos ⟨lt, hj⟩, Pi.zero_apply, add_zero, z]
  refine congrArg₂ _ rfl (sum_congr (filter_congr fun i _ => released_iff _) fun i hi => ?_)
  rw [Sums.notes_mask J {} h.ready.2.2.1 (by have := (mem_filter.1 hi).2; change _ < l.positions.length; omega)]
theorem chain_eq (hn : 0 < n) (s : Secrets R) (i : Fin 16) (j : p.Party) : let v := release l toss n D more
    J.setting.chain C' v s i j = ((J.setting.coin v).gateKey C' s.1 j, if j ∈ keepers l.signers then [(J.setting.kit v 0).guardKey C' (s.2 0) j] else [],
      (List.range i).map fun k => ((J.setting.kit v k).seeds C' (s.2 (.ofNat 16 k)) j).1) := by
  simp [Setting.chain, release, starts, hn.ne']
theorem rare {K : Type} [Field K] [Fintype K] (h : 1 / (Fintype.card K : ℝ) ≤ ε) {w : K} (hw : w ≠ 0) (y : K) :
    mean (unif K) (fun b => ind (b * w = y)) ≤ .ofReal ε := by
  refine (MoulinCores.Wire.Witness.large_of_red (.id K) surjective_id (fun _ hb => IsUnit.mk0 _ hb) w y hw).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ← one_div]
  exact ENNReal.ofReal_le_ofReal h

/-- **With no key `ξ` in the chain, a false coin opens the first body.** If the reported numbers are true for the challenge of this coin and the bit is 1, the
response under this challenge shows. Under the true rule the sum toward `ξ` is this key only if the blind meets the error of the coin, which is rare. -/
theorem gate_needed (h : Fits C C' J (release l toss n D more) ε) (hn : 0 < n) (false : toss ≠ J.coin)
    (true : ∀ i < n, reported (release l toss n D more) i = J.number (release l toss n D more) i) :
    let v := release l toss n D more; let m := sentBy noGate g C C' J v; let e := R.enc J.coin - R.enc toss; let s := (drawn g v).1
    (J.Passes v 0 → Opens g C C' J v m (fun j => noGate (named l.signers (clear C C' v J.setting m) j)) 0) ∧
    (∀ j ∈ l.signers, (clear C C' v J.setting (sentBy id g C C' J v)).1 j = (J.setting.coin v).gateKey C' s j ↔ (s j).2.1 * e.1 + (s j).2.2 * e.2 = 0) ∧
    mean (unif (R.K × R.K)) (fun b => ind (b.1 * e.1 + b.2 * e.2 = 0)) ≤ .ofReal ε := by
  intro v m e s
  refine ⟨fun hb x t u ht hu => response_opens h ((released_iff _).2 hn) (fun j _ => ?_) hb ht hu, fun j hj => ?_, ?_⟩
  · rw [chain_eq hn]
    simp only [noGate, named]
    split_ifs with k
    · rw [clear_guard h hn k, sum_eq_zero fun i hi => by rw [true i (mem_filter.1 hi).2, sub_self, map_zero, mul_zero], add_zero]; rfl
    · rfl
  · rw [clear_gate h hn hj, add_assoc, add_eq_left]
  · have ne : e ≠ 0 := sub_ne_zero.2 fun x => false (h.rings.enc x).symm
    by_cases a : e.2 = 0
    · have b : e.1 ≠ 0 := fun b => ne (Prod.ext b a)
      rw [mean_unif_prod]
      simpa only [a, mul_zero, add_zero, mean_const] using rare h.rings.large.1 b 0
    · rw [mean_unif_prod]
      exact mean_le _ fun b _ => (mean_mono _ fun c _ => ind_mono eq_neg_of_add_eq_zero_right).trans (rare h.rings.large.1 a (-(b * e.1)))

/-- **With no key `ξ'` in the chain, each reported number shows its verdict bit,** also a false one. A corrupt signer whose two seeds differ reads the bit,
and at a 1 the response shows. Under the true rule the sum toward `ξ'` is this key only if the blind meets the error of the number, which is rare. -/
theorem guard_needed {d : Fp} (h : Fits C C' J (release l J.coin 1 [d] more) ε) (false : d ≠ J.number (release l J.coin 1 [d] more) 0) :
    let v := release l J.coin 1 [d] more; let m := sentBy noGuard g C C' J v; let ch := fun j => noGuard (named l.signers (clear C C' v J.setting m) j)
    let k := (J.setting.kit v 0).seed; let s := (drawn g v).2 0; let e := R.up (J.number v 0 - d)
    (∀ j ∈ l.signers ∩ C, (k j).1.2 ≠ 0 → (seedsAt g C C' v J.setting m ch 0 j = (k j).1.1 + (k j).1.2 ↔ J.Passes v 0)) ∧
    (J.Passes v 0 → Opens g C C' J v m ch 0) ∧
    (∀ j ∈ keepers l.signers, (clear C C' v J.setting (sentBy id g C C' J v)).2.2.1 j = (J.setting.kit v 0).guardKey C' s j ↔ (s j).2.2 * e = 0) ∧
    mean (unif R.L) (fun b => ind (b * e = 0)) ≤ .ofReal ε := by
  intro v m ch k s e
  have hc : ∀ j ∈ v.list.signers \ C, ch j = noGuard (J.setting.chain C' v (drawn g v) 0 j) := fun j hj => by
    rw [chain_eq one_pos]
    simp only [ch, noGuard, named]
    rw [clear_gate h one_pos (mem_sdiff.1 hj).1]; simp [v]
  have r : Released v (0 : Fin 16) := (released_iff _).2 one_pos
  refine ⟨fun j hj ne => ?_, fun hb x t u ht hu => response_opens h r hc hb ht hu, fun j hj => ?_, rare h.rings.large.2 (fun z => false ?_) 0⟩
  · rw [seeds_open h r hc (mem_inter.1 hj).1]
    simp only [Named.accept, Named.seeds, if_pos (h.within (mem_inter.1 hj).2)]
    split_ifs with b
    · exact iff_of_true rfl b
    · exact iff_of_false (fun x => ne (left_eq_add.1 x)) b
  · rw [clear_guard h one_pos hj, add_eq_left, sum_eq_single_of_mem 0 (by simp) fun i hi ne => absurd (Fin.ext (by simpa using hi)) ne]
    rfl
  · exact (sub_eq_zero.1 ((h.rings.back _).symm.trans ((congrArg R.pr z).trans (map_zero _)))).symm

/-- On true values the sums in the clear name all keys of a chain but the reject seeds. -/
theorem named_true (h : Fits C C' J (release l J.coin n D more) ε) (hn : 0 < n)
    (true : ∀ i < n, reported (release l J.coin n D more) i = J.number (release l J.coin n D more) i) (i : Fin 16) : let v := release l J.coin n D more
    ∀ j ∈ v.list.signers \ C, named l.signers (clear C C' v J.setting (sentBy cut g C C' J v)) j = noReject (J.setting.chain C' v (drawn g v) i j) := by
  intro v j hj
  rw [chain_eq hn]
  simp only [noReject, named]
  rw [clear_gate h hn (mem_sdiff.1 hj).1]
  split_ifs with k
  · rw [clear_guard h hn k, sum_eq_zero fun i hi => by rw [true i (mem_filter.1 hi).2, sub_self, map_zero, mul_zero]]; simp [v]
  · simp [v]
/-- **With no reject seed in the chain, a position after a pass opens.** On true values each position of the group whose bit is 1 shows its response. Under
the true rule the chain at position 1 holds the reject seed of position 0, and a pass there opens the accept seed, which differs by `δ`. -/
theorem reject_needed (h : Fits C C' J (release l J.coin n D more) ε) (hn : 1 < n)
    (true : ∀ i < n, reported (release l J.coin n D more) i = J.number (release l J.coin n D more) i) (first : J.Passes (release l J.coin n D more) 0) :
    let v := release l J.coin n D more; let m := sentBy noReject g C C' J v; let m' := sentBy id g C C' J v; let s := drawn g v
    (∀ i : Fin 16, i.val < n → J.Passes v i → Opens g C C' J v m (named l.signers (clear C C' v J.setting m)) i) ∧
    ∀ j ∈ l.signers, let σ := (J.setting.kit v 0).seeds C' (s.2 0) j
      (J.setting.chain C' v s 1 j).2.2 = [σ.1] ∧ seedsAt g C C' v J.setting m' (named l.signers (clear C C' v J.setting m')) 0 j = σ.1 + σ.2 := by
  intro v m m' s
  have keys (cut) (i : Fin 16) := named_true (cut := cut) (g := g) h (by omega) true i
  refine ⟨fun i hi hb x t u ht hu => response_opens h ((released_iff _).2 hi) (keys _ i) hb ht hu, fun j hj => ⟨by rw [chain_eq (by omega)]; rfl, ?_⟩⟩
  rw [seeds_open (cut := id) h ((released_iff _).2 (by simp; omega)) (fun j hj => (keys _ 0 j hj).trans (by rw [chain_eq (by omega)]; rfl)) hj]
  exact if_pos first

end MoulinTables.Wire.Witness.Controls
