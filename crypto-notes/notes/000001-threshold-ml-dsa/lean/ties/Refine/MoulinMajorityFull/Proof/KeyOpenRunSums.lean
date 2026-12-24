import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.KeyOpenRun
import Refine.MoulinMajorityFull.Proof.KeyOpenRunBridge
import Refine.MoulinMajorityFull.Proof.KeyOpenRunLands
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open MoulinMajority.Byte (pack_length)
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem sums_of_lands {R S : Type} {I : prep.Running R} {line : R → Line} {p : Role G S} {x : R} {σ : S}
    (keep : OutputShares) (s : Outgoing G OutputShares) (a b : Usize) (entry : alloc.vec.Vec U8)
    {Q : link.received.Received → R → Broadcast G → (Party G → Vals) → S → Prop}
    (hL : ∀ fs, moved.summed (Array.make 2#usize [a, b]) = ok fs →
      LandsLate p keep line X.toTables (I.carry x fs (vecOne entry)) s σ (line x) Q)
    (hO : ∀ fs d x' r l σ', moved.summed (Array.make 2#usize [a, b]) = ok fs → Q d x' r l σ' →
      d.common 0#usize ⦃ c => bytes c.val = pack [(false, a.val), (true, b.val)] r.sum ⦄)
    (ha' : a.val ≤ 2 ^ 20) (hb' : b.val ≤ 2 ^ 20) :
    Meets X.toTables line endKind (moved.sums I x (Array.make 2#usize [a, b]) entry) ((lateRound p keep s).run σ) (line x)
      (fun r x' v => ∃ d dp dq y, r = .Ok (dp, dq) ∧ v.1 = .done y ∧ Q d x' y.1 y.2 v.2 ∧
        Check.Tab Check.IsP dp.val a.val (fun k => (y.1.sum k).1) ∧ Check.Tab Check.IsQ dq.val b.val (fun k => (y.1.sum k).2)) := by
  unfold moved.sums
  refine Check.meets_step (ok_self (summed_total a b)) fun fs hfs => ?_
  have hL := hL fs hfs
  simp only [Aeneas.Std.lift, bind_tc_ok]
  rw [← bind_pure ((lateRound p keep s).run σ)]
  refine meets_bind_pair hL ?_ ?_
  · rintro t x' ⟨lf, σ'⟩ ⟨d, y, rfl, rfl, hQ⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine Check.meets_step (hO fs d x' y.1 y.2 σ' hfs hQ) fun c hc => ?_
    refine Check.meets_step (Q := fun w => a = w) (by step*) ?_
    rintro _ rfl
    refine Check.meets_step (vector_values_spec a) fun v hv => ?_
    have hcl : c.val.length = Form.size [(false, a.val)] + Form.size [(true, b.val)] := by
      rw [← bytes_length, hc, Check.pack_pq, List.length_append, pack_length, pack_length]
    refine Check.meets_step (Bits.form_len_spec (show FormIs v (false, a.val) from hv) (by rw [Bits.size_one]; simp only [width, Bool.false_eq_true, if_false]; scalar_tac)) fun n hn => ?_
    have hp := Check.pack_pq a.val b.val y.1.sum
    have l2 : (pack [(true, b.val)] y.1.sum).length = Form.size [(true, b.val)] := pack_length _ _
    have l1 : (pack [(false, a.val)] y.1.sum).length = n.val := by rw [pack_length, hn]
    refine Check.meets_step (Q := fun s => bytes s.val = pack [(false, a.val)] y.1.sum ∧ s.val.length = n.val) (by
      step*
      refine ⟨?_, by simp [s_post1]⟩
      rw [s_post]
      simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes, List.map_take]
      rw [show c.val.map byte = bytes c.val from rfl, hc, hp, List.take_left' l1]) fun s1 ⟨hs1, ls1⟩ => ?_
    have fits1 : 8 * s1.val.length + 64 ≤ Usize.max := by
      rw [ls1, hn, Bits.size_one]; simp only [width, Bool.false_eq_true, if_false]; scalar_tac
    refine Check.meets_step (Bits.read_values_spec fpLaws fp_bits (by decide) (by decide) s1 fits1) fun v3 ⟨g3, e3⟩ => ?_
    have t3 : Check.Tab Check.IsP v3.val a.val (fun k => (y.1.sum k).1) := by
      refine tab_p_of_read (by simpa using g3) ?_
      rw [← Bits.taken_pack false a.val y.1.sum, ← hs1]
      have e := Bits.count_of_size false a.val
      simp only [width, Bool.false_eq_true, if_false] at e
      simpa [width, ls1, hn, e] using e3
    refine Check.meets_step (Q := fun s => bytes s.val = pack [(true, b.val)] y.1.sum ∧ s.val.length = Form.size [(true, b.val)]) (by
      step*
      rw [s_post]
      refine ⟨?_, by rw [List.length_drop, hcl, hn]; omega⟩
      simp only [bytes, List.map_drop]
      rw [show c.val.map byte = bytes c.val from rfl, hc, hp, List.drop_left' l1]) fun s2 ⟨hs2, ls2⟩ => ?_
    have fits2 : 8 * s2.val.length + 64 ≤ Usize.max := by
      rw [ls2, Bits.size_one]; simp only [width, if_true]; scalar_tac
    refine Check.meets_step (Bits.read_values_spec fqLaws fq_bits' (by decide) (by decide) s2 fits2) fun v4 ⟨g4, e4⟩ => ?_
    have t4 : Check.Tab Check.IsQ v4.val b.val (fun k => (y.1.sum k).2) := by
      refine tab_q_of_read (by simpa using g4) ?_
      rw [← Bits.taken_pack true b.val y.1.sum, ← hs2]
      have e := Bits.count_of_size true b.val
      simp only [width, if_true] at e
      simpa [width, ls2, e] using e4
    exact meets_pure rfl rfl ⟨d, v3, v4, y, rfl, rfl, hQ, t3, t4⟩
  · intro t L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk

omit X in
theorem make_round24 (ρ : ℕ) : (Task.keygen ρ : MoulinMajority.Task G).rounds.getD 23 [] =
    [.sum (Task.keygen ρ : MoulinMajority.Task G).partyList [(false, 1301), (true, 1301)]] := by
  simp [Task.rounds, checkRounds]

theorem sums_party (hok : G.Ok) {ρ : ℕ} (keep : OutputShares) {x : link.Link} {H : Here G} (hx : LinkRel .committed x H)
    (hK : KeygenAt H ρ 23) (entry : alloc.vec.Vec U8)
    (hentry : ∀ fs, moved.summed (Array.make 2#usize [1301#usize, 1301#usize]) = ok fs →
      LinkRoundK .committed fs (vecOne entry) H ((sent24 H.l.task H.l.party).body keep) ∅ false false .other) :
    Meets X.toTables (·.line) endKind
      (moved.sums link.Link.Insts.Moulin_majority_fullPrepRunning x (Array.make 2#usize [1301#usize, 1301#usize]) entry)
      ((lateRound (partyRole X.K) keep (sent24 H.l.task H.l.party)).run H) x.line
      (fun r x' v => ∃ dp dq y, r = .Ok (dp, dq) ∧ v.1 = .done y ∧ LinkRel .committed x' v.2 ∧ KeygenAt v.2 ρ 24 ∧
        v.2.l.party = H.l.party ∧ v.2.l.task = H.l.task ∧ v.2.l.sid = H.l.sid ∧ (∃ c, v.2.past = c :: H.past) ∧ x'.passed = x.passed ∧
        x'.keys = x.keys ∧
        Check.Tab Check.IsP dp.val 1301 (fun k => (y.1.sum k).1) ∧ Check.Tab Check.IsQ dq.val 1301 (fun k => (y.1.sum k).2)) := by
  refine meets_weaken (sums_of_lands keep (sent24 H.l.task H.l.party) 1301#usize 1301#usize entry
    (Q := fun ld x' r l H' => LinkRel .committed x' H' ∧ KeygenAt H' ρ 24 ∧ H'.l.party = H.l.party ∧ H'.l.task = H.l.task ∧
      H'.l.sid = H.l.sid ∧ (∃ c, H'.past = c :: H.past) ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ ∃ fs yy H'', SendOut fs ld H'' yy ∧ HeadFrame H H'' false yy ∧ r = yy.r ∧ l = yy.lst)
    (fun fs hfs => meets_weaken (landsLate_party hok hx hK (by norm_num) (by norm_num) _ (hentry fs hfs))
      (fun _ _ h => h) (by
        rintro t x' v ⟨d, w, rfl, hv, hR, hK', hse, hte, hri, hpa, hps, hke, -, yy, H'', hO, hf, hla, hr, hl⟩
        exact ⟨d, w, rfl, hv, hR, hK', hse, hte, hri, hpa, hps, hke, fs, yy, H'', hO, hf, hr, hl⟩)) ?_ (by norm_num) (by norm_num))
    (fun _ _ h => h) ?_
  · rintro fs d x' r l σ' - ⟨-, -, -, -, -, -, -, -, fs', yy, H'', hO, hf, hr, -⟩
    rw [hr]
    refine summed_common (s := (Task.keygen ρ : MoulinMajority.Task G).partyList) hO ?_ hf.common
    rw [Coordinator.Again.fields_of (by simp only; rw [hf.attempts]; exact hK.attempts)]
    simp only
    rw [hf.t, hf.n, hK.count, hK.task]
    simpa using make_round24 (G := G) ρ
  · rintro t x' v ⟨d, dp, dq, y, rfl, hv, ⟨hR, hK', hse, hte, hri, hpa, hps, hke, -⟩, h1, h2⟩
    exact ⟨dp, dq, y, rfl, hv, hR, hK', hse, hte, hri, hpa, hps, hke, h1, h2⟩
end Refine.MoulinMajorityFull
