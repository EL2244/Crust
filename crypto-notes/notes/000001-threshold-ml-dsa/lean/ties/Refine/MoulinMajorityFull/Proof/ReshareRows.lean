import Refine.MoulinMajorityFull.Proof.ReshareOpen
import Refine.MoulinMajorityFull.Proof.ReshareTests
open MoulinMajority MoulinMajority.ResharingField
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ IsLp IsLq)
variable {G : Setup} [X : MoulinMajority.Rust.Ext] (t : MoulinMajority.Task G) (i : Party G)

def rowsSent (r : KP × ResharingField.Kq) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.parties ∪ t.receivers then ResharingField.fitSum (2944, 1280) r (reshareHeld t i o) else 0 },
    echo := t.parties ∪ t.receivers, lists := i ∈ t.parties ∪ t.receivers }
def reshareRows (ρ : ℕ) (d : Broadcast G) (r : KP × ResharingField.Kq) : PostCommit G Unit := do
  let l ← listing i (t.parties ∪ t.receivers) (t.parties ∪ t.receivers) fun o => ResharingField.fitSum (2944, 1280) r (reshareHeld t i o)
  require (i ∈ t.receivers)
  let x ← fitted t.parties t.f l; let y ← fitted t.receivers (G.f ρ) l
  require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d.sum))

omit X in
theorem reshareLate_split (key : KeyInfo) (ρ no : ℕ) (d : Broadcast G) (r : KP × ResharingField.Kq) :
    reshareLate t i key ρ no d r = reshareRows t i ρ d r >>= fun _ =>
      storing t.receivers { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + d.sum) := by
  unfold reshareLate reshareRows
  simp only [flow_bind_assoc]

omit X in
theorem flow_done_bind {O Q : Type} {R : Q → Type} {β γ : Type} (b : β) (f : β → PartySteps G O Q R γ) :
    (PartySteps.done b : PartySteps G O Q R β) >>= f = f b := rfl

structure ReshareRows {R S : Type} (I : prep.Running R) (line : R → Line) (p : Role G S) (keep : OutputShares) (ρ : ℕ)
    (r : KP × ResharingField.Kq) (At : ℕ → R → S → Prop) (entry : alloc.vec.Vec U8) : Prop where
  rows : ∀ x σ v, At 3 x σ → resharing.rows = ok v → LandsLate p keep line X.toTables (I.carry x v (vecOne entry))
    (rowsSent t i r) σ (line x) fun ld x' _ l σ' => At 4 x' σ' ∧ ∃ (okOP okNP okOQ okNQ : Prop) (zo zn : Vals),
      AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar IsP ld 0#usize .Old 0#usize 16 (fun k => (zo k).1) okOP ∧
      AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar IsP ld 0#usize .New 0#usize 16 (fun k => (zn k).1) okNP ∧
      AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar IsQ ld 0#usize .Old 1#usize 32 (fun k => (zo k).2) okOQ ∧
      AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar IsQ ld 0#usize .New 1#usize 32 (fun k => (zn k).2) okNQ ∧
      (okOP ∧ okOQ ↔ (fit G.point t.parties t.f l).isSome) ∧ (okNP ∧ okNQ ↔ (fit G.point t.receivers (G.f ρ) l).isSome) ∧
      (∀ c, fit G.point t.parties t.f l = some c → (∀ k < 16, (c 0 k).1 = (zo k).1) ∧ ∀ k < 32, (c 0 k).2 = (zo k).2) ∧
      (∀ c, fit G.point t.receivers (G.f ρ) l = some c → (∀ k < 16, (c 0 k).1 = (zn k).1) ∧ ∀ k < 32, (c 0 k).2 = (zn k).2)
  notedL : ∀ x σ o, At 4 x σ → ∃ x', I.noted x key.LISTS o = ok (o, x') ∧ (o = .Ok () → At 5 x' σ) ∧ line x' = line x
  notedT : ∀ x σ o, At 5 x σ → ∃ x', I.noted x key.TIES o = ok (o, x') ∧ (o = .Ok () → At 6 x' σ) ∧ line x' = line x

theorem opened_test_meets {R S : Type} {I : prep.Running R} {line : R → Line} {p : Role G S} {keep : OutputShares}
    {serve : (x : Ask) → StateT S Prg x.Ans} {At : ℕ → R → S → Prop} {entry : alloc.vec.Vec U8} {ρ : ℕ}
    {d : Broadcast G} {r : KP × ResharingField.Kq} (O : ReshareRows t i I line p keep ρ r At entry)
    {o : Opened} (h4 : IsLp o.r.1 r.1) (h8 : IsLq o.r.2 r.2) (hd4 : Tab IsP o.d.1.val 2960 (fun k => (d.sum k).1))
    (hd8 : Tab IsQ o.d.2.val 1312 (fun k => (d.sum k).2)) (hi : i ∈ t.receivers) {x : R} {σ : S} (h3 : At 3 x σ) :
    Meets X.toTables line endKind (Opened.test I o x entry) ((lateP p keep serve (reshareRows t i ρ d r)).run σ)
      (line x) fun r' x' v => At 6 x' v.2 ∧ r' = .Ok () ∧ v.1 = .done () := by
  unfold Opened.test
  have hrows : rows ⦃ _ => True ⦄ := by
    unfold rows ELEMENTS
    step as ⟨v0, hv0⟩
    step as ⟨v1, hv1⟩
    refine spec_bind (field_new_total _ _) fun f _ => ?_
    step*
  refine Check.meets_step (ok_self hrows) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  have hE : reshareRows t i ρ d r = .send (rowsSent t i r) fun _ l => (require (i ∈ t.receivers) >>= fun _ =>
      fitted t.parties t.f l >>= fun x => fitted t.receivers (G.f ρ) l >>= fun y =>
        require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d.sum))) := rfl
  rw [hE]
  refine meets_round_late_pair (O.rows x σ v h3 hv) ?_ ?_
  · rintro ld L' r' l σ' ⟨h4', okOP, okNP, okOQ, okNQ, zo, zn, hOP, hNP, hOQ, hNQ, hO, hN, hzo, hzn⟩
    rcases o with ⟨⟨d1, d2⟩, ⟨r1, r2⟩⟩
    simp only [Check.branch_ok, bind_tc_ok, Std.uncurry_apply_pair] at *
    have e1 : (alloc.vec.Vec.deref d1).val = d1.val := by simp [alloc.vec.Vec.deref]
    have e2 : (alloc.vec.Vec.deref d2).val = d2.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨a, ea, xa, ya, hav, hxa, hya⟩ := spec_imp_exists
      (differ_p_spec (d := alloc.vec.Vec.deref d1) (v := d.sum) h4 (by rw [e1]; exact hd4) hOP hNP)
    obtain ⟨b, eb, xb, yb, hbv, hxb, hyb⟩ := spec_imp_exists
      (differ_q_spec (d := alloc.vec.Vec.deref d2) (v := d.sum) h8 (by rw [e2]; exact hd8) hOQ hNQ)
    have i0 : a.index_usize 0#usize = ok xa := by
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (Array.index_usize_spec a 0#usize (by simp))
      rw [ez, hz]; simp [hav]
    have i1 : a.index_usize 1#usize = ok ya := by
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (Array.index_usize_spec a 1#usize (by simp))
      rw [ez, hz]; simp [hav]
    have j0 : b.index_usize 0#usize = ok xb := by
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (Array.index_usize_spec b 0#usize (by simp))
      rw [ez, hz]; simp [hbv]
    have j1 : b.index_usize 1#usize = ok yb := by
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (Array.index_usize_spec b 1#usize (by simp))
      rw [ez, hz]; simp [hbv]
    simp only [ea, eb, i0, i1, j0, j1, bind_tc_ok]
    have hc : ∀ (tt : Test) b, b = false → check tt b = ok (.Err (.Failed tt)) := by
      rintro tt b rfl; exact Check.check_eq_ite tt (p := False) (by simp)
    have hreq : require (i ∈ t.receivers) = (PartySteps.done () : PostCommit G Unit) := by simp [require, hi]
    rw [hreq]
    cases hfo : fit G.point t.parties t.f l with
    | none =>
      have hn : ¬ (xa = true ∧ xb = true) := fun ⟨h1, h2⟩ => by
        have := hO.1 ⟨(hxa.1 h1).1, (hxb.1 h2).1⟩
        rw [hfo] at this
        simp at this
      obtain ⟨x2, hn2, -, hl2⟩ := O.notedL L' σ' (.Err (.Failed .OpenedDegree)) h4'
      by_cases h1 : xa = true
      · have h2 : xb = false := by
          cases xb
          · rfl
          · exact absurd ⟨h1, rfl⟩ hn
        rw [if_pos h1, hc _ xb h2]
        simp only [bind_tc_ok, hn2, Std.uncurry_apply_pair, Check.branch_err, Check.residual_err]
        simp only [fitted, hfo, Option.elim]
        exact meets_halt rfl hl2 rfl
      · rw [if_neg h1, hc _ false rfl]
        simp only [bind_tc_ok, hn2, Std.uncurry_apply_pair, Check.branch_err, Check.residual_err]
        simp only [fitted, hfo, Option.elim]
        exact meets_halt rfl hl2 rfl
    | some c =>
      cases hfn : fit G.point t.receivers (G.f ρ) l with
      | none =>
        have hn : ¬ (xa = true ∧ xb = true) := fun ⟨h1, h2⟩ => by
          have := hN.1 ⟨(hxa.1 h1).2, (hxb.1 h2).2⟩
          rw [hfn] at this
          simp at this
        obtain ⟨x2, hn2, -, hl2⟩ := O.notedL L' σ' (.Err (.Failed .OpenedDegree)) h4'
        by_cases h1 : xa = true
        · have h2 : xb = false := by
            cases xb
            · rfl
            · exact absurd ⟨h1, rfl⟩ hn
          rw [if_pos h1, hc _ xb h2]
          simp only [bind_tc_ok, hn2, Std.uncurry_apply_pair, Check.branch_err, Check.residual_err]
          simp only [fitted, hfo, hfn, Option.elim]
          exact meets_halt rfl hl2 rfl
        · rw [if_neg h1, hc _ false rfl]
          simp only [bind_tc_ok, hn2, Std.uncurry_apply_pair, Check.branch_err, Check.residual_err]
          simp only [fitted, hfo, hfn, Option.elim]
          exact meets_halt rfl hl2 rfl
      | some c' =>
        have ho' := hO.2 (by rw [hfo]; rfl)
        have hn' := hN.2 (by rw [hfn]; rfl)
        have hxa' : xa = true := hxa.2 ⟨ho'.1, hn'.1⟩
        have hxb' : xb = true := hxb.2 ⟨ho'.2, hn'.2⟩
        obtain ⟨x2, hn2, h42, hl2⟩ := O.notedL L' σ' (.Ok ()) h4'
        rw [if_pos hxa', Check.check_eq_ite .OpenedDegree (p := True) (by simp [hxb'])]
        simp only [if_true, bind_tc_ok, hn2, Std.uncurry_apply_pair, Check.branch_ok]
        replace hya : ya = true ↔ ∀ i < 16, (c 0 i).1 - (c' 0 i).1 = (ResharingField.fitSum (2944, 1280) r d.sum i).1 := by
          rw [hya]
          exact forall₂_congr fun k hk => by rw [(hzo c hfo).1 k hk, (hzn c' hfn).1 k hk]
        replace hyb : yb = true ↔ ∀ i < 32, (c 0 i).2 - (c' 0 i).2 = (ResharingField.fitSum (2944, 1280) r d.sum i).2 := by
          rw [hyb]
          exact forall₂_congr fun k hk => by rw [(hzo c hfo).2 k hk, (hzn c' hfn).2 k hk]
        have hT : (ya = true ∧ yb = true) ↔ ResharingField.wide (c 0 - c' 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d.sum) := by
          rw [hya, hyb, wide_eq_iff]
          simp [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
        simp only [fitted, hfo, hfn, Option.elim]
        by_cases hw : ResharingField.wide (c 0 - c' 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d.sum)
        · obtain ⟨hy1, hy2⟩ := hT.2 hw
          obtain ⟨x3, hn3, h43, hl3⟩ := O.notedT x2 σ' (.Ok ()) (h42 rfl)
          rw [if_pos hy1, Check.check_eq_ite .ResharedRows (p := True) (by simp [hy2])]
          simp only [if_true, bind_tc_ok, hn3]
          simp only [flow_done_bind, require, hw, if_true]
          exact meets_pure rfl (hl3.trans hl2) ⟨h43 rfl, rfl, rfl⟩
        · obtain ⟨x3, hn3, h43, hl3⟩ := O.notedT x2 σ' (.Err (.Failed .ResharedRows)) (h42 rfl)
          have ec : (if ya = true then do
                let r3 ← check Test.ResharedRows yb
                I.noted x2 key.TIES r3
              else do
                let r3 ← check Test.ResharedRows false
                I.noted x2 key.TIES r3) = ok (.Err (.Failed .ResharedRows), x3) := by
            by_cases hy1 : ya = true
            · have hy2 : yb = false := by
                cases yb
                · rfl
                · exact absurd (hT.1 ⟨hy1, rfl⟩) hw
              rw [if_pos hy1, hc _ yb hy2, bind_tc_ok, hn3]
            · rw [if_neg hy1, hc _ false rfl, bind_tc_ok, hn3]
          rw [ec]
          simp only [flow_done_bind, require, hw, if_false]
          exact meets_halt rfl (hl3.trans hl2) rfl
  · intro e L'
    simp [Check.branch_err, Check.residual_err]
end Refine.MoulinMajorityFull
