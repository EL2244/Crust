import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.KeyRunOnCode
import Refine.MoulinMajorityFull.Proof.KeyRunOnInit
open Common MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup}

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem three_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} (hi : i ∈ t.parties)
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 3) {o : PartyState G}
    (ho : p.own s = o) {c : program.Program} {pts0 pts : dealt.Points} (hc : SizesMade dealt.Sizes.KEY pts0 c pts)
    (hpts : DealtAt t i o pts0) {cls : params.Params}
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (Outputs Affine × List OpenedRelation × ℕ × Broadcast G) × S → Prop}
    (hok : ∀ x' s' c' (r : Broadcast G), Rel x' s' → nOf s' = 4 → p.own s' = o →
      Prog.Is c' (threeModel pts0 (ptsG t i o) r) → r.audited = ∅ → (∀ n, 30984 ≤ n → (r.sum n).1 = 0) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (fun _ => q0 t i o r) (eshows t i r) ((threeModel pts0 (ptsG t i o) r).take true 5632).2 4 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterSquares I x' c' cls)
        ((earlyP p ((eshows t i r).bind fun z => .done (z.1, z.2.1, z.2.2, r))).run s') (line x') Rf) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (key.run_on I x c cls)
      ((earlyP p (makeShows t i)).run s) (line x) Rf := by
  rw [run_on_eq, makeShows_send]
  obtain ⟨i33, e33, h33⟩ := spec_imp_exists (show (moved.CHECKS + moved.OMEGA) ⦃ z => z.val = 33 ⦄ by
    unfold moved.CHECKS moved.OMEGA; step*)
  rw [e33, bind_tc_ok]
  have hs0 := start_is hc (ptsG t i o)
  set m0 := startModel pts0 (ptsG t i o) with hm0
  have pre : m0.PreTake true 33 := by
    simp only [Prog.PreTake, hm0, startModel_taken, startModel_dealt, key_dealt]; simp
  refine Check.meets_step (Prog.take_spec hs0 .Kept i33 (by simpa [dealtKind, h33] using pre)) fun r ⟨his, hw, hext⟩ => ?_
  simp only [dealtKind, h33] at his hw
  rcases r with ⟨a1, c2⟩
  dsimp only at his hw
  obtain ⟨fs, efs, hfs⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Dealt)
  simp only [efs, bind_tc_ok, Std.lift]
  set ret := alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [alloc.vec.Vec.new U8] (by simp) :
    Array (alloc.vec.Vec U8) 1#usize)) with hret
  have hretv : ret.val = [alloc.vec.Vec.new U8] := rfl
  let K : core.result.Result Received End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let z ← program.Program.test_squares L.2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch z.1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ => afterSquares I L.1 z.2 cls
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
        ok (r2, L.1, z.2)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r1, L.1, L.2)
  show Meets _ _ _ (prep.reveal_beside I x c2 fs ret >>= fun z => K z.1 z.2) _ _ _
  subst htask
  have hm1 : Prog.Is c2 (m0.take true 33).2 := his
  set m1 := (m0.take true 33).2 with hm1def
  have hw1 : m1.waiting = 30984 := take_waiting pts0 (ptsG _ i o)
  have hsq : ∀ j < 30984, (m1.boarding (m1.path 0)).getD j 0 = (Task.keygen (G := G) ρ).plan.eval (Task.keygen (G := G) ρ) i o (cell false j) ^ 2 := by
    intro j hj
    rw [hm1def, take_boarding, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
      start_val rfl hpts _ (by omega), sq]
    rfl
  have hfol1 : i ∈ (Task.keygen (G := G) ρ).dealers → m1.follows = false := by
    intro hd
    have hp := hpts.2.2
    rw [if_pos hd] at hp
    have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
      intro e; rw [e] at hp; have := hp.1.1; simp [Task.plan, Plan.count] at this
    rw [hm1def]
    show (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).follows = false
    unfold startModel; rw [if_neg hne]; rfl
  have hland1 : m1.landed = m1.values.length := by
    rw [hm1def]
    show (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).landed = (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).values.length
    unfold startModel; split <;> rfl
  have h32 : nOf s < 32 := by rw [hn]; norm_num
  have hform1 : ∃ rest, (Task.keygen (G := G) ρ).rounds.getD (nOf s - 1) [] = .sum (Task.keygen (G := G) ρ).dealers [(false, m1.waiting)] :: rest :=
    ⟨[.echo "dealt" (Task.keygen (G := G) ρ).partyList (Task.keygen (G := G) ρ).partyList], by rw [hn, hw1]; simp [Task.rounds]⟩
  have hm := show_beside_meets hI hx hm1 (hL.ready x s c2 m1 hx hm1 hfol1 hland1 h32 hform1) fs ret (by obtain ⟨c0, e0, -⟩ := hfs; simp only [e0, List.length_singleton]; scalar_tac)
    (by rw [hretv]; simp only [List.length_singleton]; scalar_tac)
    (b := (sent3 (Task.keygen (G := G) ρ) i).body (p.own s)) (echo := (Task.keygen (G := G) ρ).parties) (lists := false) (spread := false) (step := .other)
    (fun e fs' dt' hsh hbf hdt => by
      refine hL.beside3 s m1.waiting e fs fs' dt' _ ⟨x, hx⟩ hw1 efs hbf (by rw [hdt, hretv]) ?_ hn
      rw [hL.shown s c2 m1 _ hsh hm1 hfol1 hland1 h32 hform1, hn, hw1]
      simp only [sent3, ho]
      split_ifs
      · rw [padded_congr (Task.keygen (G := G) ρ) i o 3 30984 (x := fun j => (m1.boarding (m1.path 0)).getD j 0)
          (y := fun n => (Task.keygen (G := G) ρ).plan.eval (Task.keygen (G := G) ρ) i o (cell false n) ^ 2) hsq]
        rfl
      · rfl)
    (fun fs' ld x' s' y hbf hR hout => hL.sums3 _ fs fs' ld s' y efs hbf hw1 ⟨x', hR⟩ hout)
  have hm' := meets_and_exec hm (fun b => match b.1 with | .done y => nOf b.2 = 4 ∧ p.own b.2 = o ∧ y.n + 2 = nOf b.2 | .last _ => True)
    (fun b l' hb => by
      rcases b with ⟨y | _, s'⟩
      · obtain ⟨h1, h2, h3⟩ := hL.head3 _ s _ l' y s' hb
        exact ⟨h1.trans (by rw [hn]), h2.trans ho, h3⟩
      · trivial)
  refine meets_send_head (s := sent3 (Task.keygen (G := G) ρ) i)
    (Q := fun d L' y σ' => Rel L'.1 σ' ∧ (∃ fs', BesideFields m1.waiting fs fs' ∧ Out fs' d σ' y) ∧
      Prog.Is L'.2 (m1.land (landedSums m1.waiting y.r)) ∧
      nOf σ' = 4 ∧ p.own σ' = o ∧ y.n + 2 = nOf σ') ?_ ?_ ?_
  · refine meets_weaken hm' (fun _ _ h => h) ?_
    rintro _ L' ⟨b1, σ'⟩ ⟨⟨hR, fs', ld, y, hbf, rfl, hv, hout, his', hext'⟩, hPb⟩
    simp only at hv hPb hR hout
    subst hv
    exact ⟨ld, y, rfl, rfl, hR, ⟨fs', hbf, hout⟩, his', hPb⟩
  · rintro d L' y σ' ⟨hR, ⟨fs', hbf', hout⟩, his', hn', ho', hyn⟩
    obtain ⟨σ₁, e1, hR1, hn1, ho1⟩ := hL.quiet y σ' hyn (by omega) (by omega)
    replace ho1 := ho1 _ hR
    refine ⟨σ₁, σ₁, e1, hL.after3 σ₁, ?_⟩
    simp only [K, prep_branch_ok, bind_tc_ok]
    have hv0 : m0.values = [] ∧ m0.signs = 30984 ∧ m0.kept = [] := by
      rw [hm0]; unfold startModel; split <;> simp [Prog.start]
    have hv3 : (m1.land (landedSums m1.waiting y.r)).values = landedSums 30984 y.r := by
      rw [hw1]; simp [Prog.land, hm1def, Prog.take, hv0.1]
    have hsig : (m1.land (landedSums m1.waiting y.r)).signs = 30984 := by
      simp [Prog.land, hm1def, Prog.take, hv0.2.1]
    have hkept : (m1.land (landedSums m1.waiting y.r)).kept = [] := by
      simp [Prog.land, hm1def, Prog.take, hv0.2.2]
    refine Check.meets_step (Prog.test_squares_spec his' hkept (by rw [hsig, hv3]; simp [landedSums]) (by rw [hsig]; norm_num))
      fun z hz => ?_
    obtain ⟨r1, c4⟩ := z
    simp only
    have haud := hL.audit fs' d σ' y ⟨_, hR⟩ hout
    have hcut : ∀ n, 30984 ≤ n → (y.r.sum n).1 = 0 := fun n hn4 => hL.sumsCut _ fs fs' d σ' y efs hbf' hw1 ⟨_, hR⟩ hout n (by rw [hw1]; exact hn4)
    rcases hz with ⟨hok2, hr1, his4, -⟩ | ⟨hnot, hr1, hc4⟩
    · subst hr1
      simp only [prep_branch_ok, bind_tc_ok]
      have hsqr : ∀ n < 30984, (y.r.sum n).1 ≠ 0 ∧ IsSquare (y.r.sum n).1 := by
        intro n hn4
        have := hok2 n (by rw [hsig]; exact hn4)
        rwa [hv3, landedSums, List.getD_eq_getElem _ _ (by simpa using hn4), List.getElem_map, List.getElem_range] at this
      have hcond : (∀ n < (Task.keygen (G := G) ρ).plan.signs, (y.r.sum n).1 ≠ 0 ∧ IsSquare (y.r.sum n).1) ∧
          #y.r.audited = (Task.keygen (G := G) ρ).attempts ∧ y.r.audited ⊆ range (2 * (Task.keygen (G := G) ρ).attempts) := by
        refine ⟨hsqr, ?_, ?_⟩ <;> simp [haud, Task.attempts]
      have hr3 : rest3 (Task.keygen (G := G) ρ) i y.r =
          (eshows (Task.keygen (G := G) ρ) i y.r).bind fun z => .done (z.1, z.2.1, z.2.2, y.r) := by
        simp only [rest3, require, if_pos hcond]
        rfl
      rw [hr3]
      refine hok L'.1 σ₁ c4 y.r (hR1 _ hR) (hn1.trans hn') (ho1.trans ho') ?_ haud hcut (shows_init rfl hpts y.r)
      rw [hw1] at his4
      exact his4
    · subst hr1
      simp only [prep_branch_err, bind_tc_ok, prep_residual_err]
      have hfail : rest3 (Task.keygen (G := G) ρ) i y.r = .fail := by
        simp only [rest3, require]
        rw [if_neg]
        · rfl
        · rintro ⟨h1, -⟩
          apply hnot
          intro n hn4
          rw [hsig] at hn4
          rw [hv3, landedSums, List.getD_eq_getElem _ _ (by simpa using hn4), List.getElem_map, List.getElem_range]
          exact h1 n hn4
      rw [hfail]
      exact Check.meets_fail (by intro h; cases h) _ _
  · intro e L'
    simp [K]

end Refine.MoulinMajorityFull.Key
