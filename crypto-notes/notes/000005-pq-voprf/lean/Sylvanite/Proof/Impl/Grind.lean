import Sylvanite.Proof.Impl.Challenge
import Sylvanite.Proof.Impl.Xof
import Sylvanite.Proof.Impl.Par
/-! Grinding and the query positions. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Sampler Hash

namespace Challenge

theorem bv_ofNat (n : U64) : BitVec.ofNat 64 n.val = n.bv := by
  exact (BitVec.ofNat_toNat 64 n.bv).trans (BitVec.setWidth_eq _)

theorem grindOk_iff (tag n : U64) (h : Array U64 num(digestWords)#usize) (g : U32) (hg : g.val < 64) (i m w v : U64)
    (hi : i.val = 1 <<< g.val % U64.size) (hm : m.val = i.val - 1) (hv : v.val = (w &&& m).val)
    (hw : w.bv = hashFn (streamIn tag.bv (digestV h) n.bv 0) 0) :
    v = 0#u64 ↔ grindOk hashFn tag.bv (digestV h) g.val n.val := by
  have := mask_spec g hg i m w v hi hm hv
  rw [grindOk, bv_ofNat, show stream hashFn tag.bv (digestV h) n.bv 0 = w.bv from hw.symm, ← this]
  exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩

/-- `P n`: nonce `n` passes the test. -/
theorem grind_range_spec (tag : U64) (h : Array U64 num(digestWords)#usize) (m lo : U64) (P : ℕ → Prop)
    (hP : ∀ n w v : U64, v.val = (w &&& m).val → w.bv = hashFn (streamIn tag.bv (digestV h) n.bv 0) 0 →
      (v = 0#u64 ↔ P n.val)) (hlo : lo.val % 4 = 0) (hb : lo.val ≤ 2 ^ 32) :
    transcript.grind_range tag h m lo ⦃ r => r.elim (∀ k < lo.val + 512, lo.val ≤ k → ¬ P k) fun n =>
      lo.val ≤ n.val ∧ n.val < lo.val + 512 ∧ P n.val ∧ ∀ k < n.val, lo.val ≤ k → ¬ P k ⦄ := by
  unfold transcript.grind_range transcript.GRIND_STEP
  step as ⟨t, ht⟩
  unfold transcript.grind_range_loop
  apply loop.spec_decr_nat (fun (p : Option U64 × U64) => t.val - p.2.val)
    (fun p => lo.val ≤ p.2.val ∧ p.2.val ≤ t.val ∧ p.2.val % 4 = 0 ∧ match p.1 with
      | some n => t.val ≤ p.2.val ∧ lo.val ≤ n.val ∧ n.val < lo.val + 512 ∧ P n.val ∧ ∀ k < n.val, lo.val ≤ k → ¬ P k
      | none => ∀ k < p.2.val, lo.val ≤ k → ¬ P k)
  · rintro ⟨r, n⟩ ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3 ⊢
    unfold transcript.grind_range_loop.body
    simp only [sylvanite_ct.public_bool, bind_tc_ok, decide_eq_true_eq]
    split
    · rename_i hlt
      have hlt : n.val < t.val := hlt
      obtain rfl : r = none := by
        cases r with
        | none => rfl
        | some _ => have := h3.1; omega
      dsimp only at h3
      step as ⟨n1, hn1⟩
      step as ⟨n2, hn2⟩
      step as ⟨n3, hn3⟩
      step with Xof.block4_spec as ⟨a, ha⟩
      step as ⟨w, hw⟩
      have hl := w.property
      have key : ∀ l (hl : l < 4), (w.val[l]'(by simpa using hl)).bv = hashFn (streamIn tag.bv (digestV h)
          ([n, n1, n2, n3][l]!).bv 0) 0 := by
        intro l hl
        have := ha l hl 0
        rw [getElem!_pos a.val _ (by simp), getElem!_pos _ l (by simpa using hl)] at this
        subst hw
        refine this.trans ?_
        interval_cases l <;> rfl
      step as ⟨w0, hw0⟩
      step as ⟨v0, hv0, _⟩
      have e0 := hP n w0 v0 hv0 (hw0 ▸ key 0 (by decide))
      split
      · simp only [WP.spec_ok]
        exact ⟨by omega, by omega, by omega, ⟨le_rfl, by omega, by omega, e0.1 ‹_›, h3⟩, by omega⟩
      have f0 := mt e0.2 ‹_›
      step as ⟨w1, hw1⟩
      step as ⟨v1, hv1, _⟩
      have e1 := hP n1 w1 v1 hv1 (hw1 ▸ key 1 (by decide))
      have g1 : ∀ k < n1.val, lo.val ≤ k → ¬ P k := fun k hk hk' =>
        if e : k = n.val then e ▸ f0 else h3 k (by omega) hk'
      split
      · simp only [WP.spec_ok]
        exact ⟨by omega, by omega, by omega, ⟨le_rfl, by omega, by omega, e1.1 ‹_›, g1⟩, by omega⟩
      have f1 := mt e1.2 ‹_›
      step as ⟨w2, hw2⟩
      step as ⟨v2, hv2, _⟩
      have e2 := hP n2 w2 v2 hv2 (hw2 ▸ key 2 (by decide))
      have g2 : ∀ k < n2.val, lo.val ≤ k → ¬ P k := fun k hk hk' =>
        if e : k = n1.val then e ▸ f1 else g1 k (by omega) hk'
      split
      · simp only [WP.spec_ok]
        exact ⟨by omega, by omega, by omega, ⟨le_rfl, by omega, by omega, e2.1 ‹_›, g2⟩, by omega⟩
      have f2 := mt e2.2 ‹_›
      step as ⟨w3, hw3⟩
      step as ⟨v3, hv3, _⟩
      have e3 := hP n3 w3 v3 hv3 (hw3 ▸ key 3 (by decide))
      have g3 : ∀ k < n3.val, lo.val ≤ k → ¬ P k := fun k hk hk' =>
        if e : k = n2.val then e ▸ f2 else g2 k (by omega) hk'
      split
      · simp only [WP.spec_ok]
        exact ⟨by omega, by omega, by omega, ⟨le_rfl, by omega, by omega, e3.1 ‹_›, g3⟩, by omega⟩
      have f3 := mt e3.2 ‹_›
      step as ⟨n4, hn4⟩
      refine ⟨by omega, by omega, by omega, fun k hk hk' => ?_, by omega⟩
      exact if e : k = n3.val then e ▸ f3 else g3 k (by omega) hk'
    · rename_i hlt
      have hlt : ¬ n.val < t.val := hlt
      simp only [WP.spec_ok]
      cases r with
      | none => exact fun k hk => h3 k (by omega)
      | some _ => exact h3.2
  · exact ⟨le_rfl, by simp only; omega, hlo, fun k hk hk' => by simp only at hk; omega⟩

theorem find_spec (job : transcript.Grind) (P : ℕ → Prop)
    (hP : ∀ n w v : U64, v.val = (w &&& job.mask).val →
      w.bv = hashFn (streamIn job.tag.bv (digestV job.h) n.bv 0) 0 → (v = 0#u64 ↔ P n.val))
    (i : Usize) (hi : i.val < 2 ^ 23) :
    transcript.Grind.Insts.Sylvanite_coreParSearchU64.find job i ⦃ r =>
      r.elim (∀ k < i.val * 512 + 512, i.val * 512 ≤ k → ¬ P k) fun n =>
        i.val * 512 ≤ n.val ∧ n.val < i.val * 512 + 512 ∧ P n.val ∧ ∀ k < n.val, i.val * 512 ≤ k → ¬ P k ⦄ := by
  unfold transcript.Grind.Insts.Sylvanite_coreParSearchU64.find
  have hc : (UScalar.cast .U64 i).val = i.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by cases System.Platform.numBits_eq <;> simp [*])
  have hs : transcript.GRIND_STEP.val = 512 := by unfold transcript.GRIND_STEP; rfl
  simp only [lift, bind_tc_ok]
  step as ⟨lo, hlo⟩
  rw [hc, hs] at hlo
  exact hlo ▸ grind_range_spec job.tag job.h job.mask lo P hP (by omega) (by omega)

theorem jobs_spec : (1#usize <<< 23#i32 : Result Usize) ⦃ n => n.val = 2 ^ 23 ⦄ := by
  step as ⟨n, hn, _⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  · rw [hn]; cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]

theorem grind_spec (tag : U64) (h : Array U64 num(digestWords)#usize) (g : U32) (hg : g.val < 64) :
    transcript.grind tag h g ⦃ r => match r with
      | some n => n.val < 2 ^ 32 ∧ grindOk hashFn tag.bv (digestV h) g.val n.val ∧
          ∀ k < n.val, ¬ grindOk hashFn tag.bv (digestV h) g.val k
      | none => ∀ k < 2 ^ 32, ¬ grindOk hashFn tag.bv (digestV h) g.val k ⦄ := by
  unfold transcript.grind
  step as ⟨i, hi, _⟩
  have := one_le_shift g hg
  step as ⟨m, hm⟩
  step with jobs_spec as ⟨n, hn⟩
  apply WP.spec_mono (Par.first_spec _ _ n
    (fun j => ∀ k < j * 512 + 512, j * 512 ≤ k → ¬ grindOk hashFn tag.bv (digestV h) g.val k)
    (fun j (n : U64) => j * 512 ≤ n.val ∧ n.val < j * 512 + 512 ∧ grindOk hashFn tag.bv (digestV h) g.val n.val ∧
      ∀ k < n.val, j * 512 ≤ k → ¬ grindOk hashFn tag.bv (digestV h) g.val k) fun j hj => find_spec ⟨tag, h, m⟩ _
    (fun n w v => grindOk_iff tag n h g hg i m w v hi hm) j (hn ▸ hj))
  rintro (_ | x) hr
  · exact fun k hk => hr (k / 512) (by omega) k (by omega) (by omega)
  · obtain ⟨j, h1, ⟨h2, h3, h4, h5⟩, h6⟩ := hr
    refine ⟨by omega, h4, fun k hk => ?_⟩
    by_cases c : j * 512 ≤ k
    · exact h5 k hk c
    · have d : k / 512 < j ∧ k < k / 512 * 512 + 512 ∧ k / 512 * 512 ≤ k := by clear h5 h6; omega
      exact h6 _ d.1 k d.2.1 d.2.2

theorem queries_spec (tag : U64) (h : Array U64 num(digestWords)#usize) (nonce : U64) (g logn : U32) (l : Usize)
    (hg : g.val < 64) (hn : logn.val ≤ 32) :
    transcript.queries tag h nonce g logn l ⦃ r => (r.map fun v => v.val.map (·.val)) =
      if nonce.val < 2 ^ 32 then
        ((queries g.val logn.val l.val).run (stream hashFn tag.bv (digestV h) nonce.bv)).1
      else none ⦄ := by
  unfold transcript.queries
  simp only [sylvanite_ct.public_bool, bind_tc_ok, decide_eq_true_eq]
  step with Xof.new_spec as ⟨x, hx, hv⟩
  have hw := Xof.streamSpec.word x hx
  step with hw as ⟨w, x1, hx1, hw0, hv1⟩
  step as ⟨t, ht, _⟩
  have ht : t.val = 2 ^ 32 := by rw [ht]; simp [U64.size, U64.numBits]
  split
  · rename_i hlt
    have hlt : nonce.val < 2 ^ 32 := ht ▸ hlt
    step as ⟨i, hi, _⟩
    have := one_le_shift g hg
    step as ⟨m, hm⟩
    step as ⟨v, hv2, _⟩
    have hl := mask_spec g hg i m w v hi hm hv2
    rw [if_pos hlt, ← hv, queries, run, ← hw0, ← hl, ← hv1]
    split
    · rename_i h0
      have hp := positions_spec Xof.streamSpec x1 logn l hn hx1
      step with hp as ⟨o, x2, _, ho⟩
      rw [if_pos (by rw [h0]; rfl), ho]
    · rename_i h0
      simp only [WP.spec_ok]
      rw [if_neg (show ¬ v.val = 0 from fun e => h0 (UScalar.eq_of_val_eq e))]; rfl
  · rename_i hlt
    have hlt : ¬ nonce.val < 2 ^ 32 := ht ▸ hlt
    simp only [WP.spec_ok]
    rw [if_neg hlt]; rfl

end Challenge
end Sylvanite.Impl
