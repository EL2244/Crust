import Refine.MoulinMajorityFull.Proof.OnlineLawsParts
import Refine.MoulinMajorityFull.Proof.OnlineLocalW6
import Refine.MoulinMajorityFull.Proof.OnlineRun
open Common MoulinMajority
open moulin_majority_full.link.Link.Insts moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def Signed (r : core.result.Result (Option (alloc.vec.Vec U8)) End) (_ : link.Link) (v : Last Bool × Here G) : Prop :=
  match v.1 with
  | .done b => b = false ∧ r = .Ok none
  | .last m => ∃ y, r = .Ok (some y) ∧ Rust.bytes y.val = m

omit X in
theorem endKind_err_iff {α β : Type} (e : End) (h : Halt) :
    endKind (.Err e : core.result.Result α End) h ↔ endKind (.Err e : core.result.Result β End) h := by
  cases e <;> first | exact Iff.rfl | (rename_i c; cases c <;> exact Iff.rfl)

theorem sign_on_meets (ok : G.Ok) {H : Here G} {L : link.Link} {w : Signing} {p : ReadyBatch} {keep : OutputShares}
    {z : ℕ → ℕ → Fq} {ts : List ℕ} {m : Bytes} {d : Duty G}
    (hL : LinkIs L H .committed) (hshort : ShortLine L.line) (hbare : H.bare = false) (hat : H.l.runBelow = .inr 0)
    (hstart : H.l.start = H.l.n) (htries : H.l.attempts = ts.length) (hlive : H.l.live = 0) (hts : ts ≠ [])
    (hn2 : 2 ≤ H.l.n) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsmall : Small H.l.task) (hold : H.l.party ∈ H.l.task.parties)
    (hlen : ts.length ≤ 255) (h32 : ∀ τ ∈ ts, τ < 32) (hrise : ts.Pairwise (· < ·)) (hmk : ¬ (H.l.task matches .keygen _))
    (hkeys0 : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
    (hshows0 : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (h64 : System.Platform.numBits = 64) (hnew : H.l.task.receiverList = []) (hk0 : H.l.task.slots = 0) (hsz : H.l.task.partyList.length ≤ 128)
    (hw : OnlineIs w p (G.params H.l.task.committee) (some keep) z ts (Fips.muOf X.H ⟨p.key.rho, p.A, high p.key.t⟩ m)) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (sign_on L w)
      ((late X.K keep (serve d keep) (signingHere H.l.task H.l.party p ts m)).run H) L.line Signed := by
  have hn : H.l.n ≠ 0 := by omega
  have hnd : ts.Nodup := hrise.imp ne_of_lt
  have hI : RunningCore X.toTables Moulin_majority_fullPrepRunning (·.line) (partyRole (G := G) X.K) (LinkRel .committed)
      (fun H => H.l.sid) (fun H => H.l.task) true (LinkRoundK .committed) SendOut := Link.runningCoreKAt ok .committed false
  have hts32 : ts.length ≤ 32 := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card fun τ hτ => Finset.mem_range.2 (h32 τ (List.mem_toFinset.1 hτ))).trans (by simp)
  have hW := partyOnlineLaws ok d keep H ts htOk hnp hsmall (by omega) hold htries hlen hts hmk hk0 hkeys0 hshows0 h64 hnew hk0 hsz hts32 hnd
  have hx : PartyAt H ts 0 u0 L H := ⟨⟨hL, hn, hbare, hshort⟩, rfl, rfl, rfl, rfl, by omega, hat, hbare, rfl, rfl, rfl, fun h => absurd h (by omega), by omega⟩
  rw [signingHere_eq, late, lateP_bind]
  unfold sign_on
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]
  rw [StateT.run_bind]
  have hnear : (G.params H.l.task.committee).row.near = 122 := by cases G.params H.l.task.committee <;> rfl
  refine meets_bind_fun (run_meets Moulin_majority_fullOpenOpener (fun x => x.line) (partyRole X.K) (LinkRel .committed)
    (fun H => H.l.sid) (fun H => H.l.task) true (LinkRoundK .committed) SendOut (fun _ _ _ => True) hI hW hx rfl hlen h32 hrise hnear (by simpa using hw))
    ?_ ?_
  · rintro r L₁ ⟨a, H₁⟩ hR
    rcases a with (_ | ⟨taken, pick, wt⟩) | mlast
    ·
      obtain ⟨-, acc, rfl, hacc⟩ := hR
      show Meets _ _ _ _ (pure (Last.done false, H₁)) _ _
      refine meets_pure (t := .Ok none) (L' := L₁) ?_ rfl ⟨rfl, rfl⟩
      simp [Check.branch_ok, secret.Secret.new, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      have hlp : ∀ n : Usize, ∃ v, last_points w.entered.val acc (alloc.vec.Vec.with_capacity field.Fq n) = Result.ok v :=
        fun n => by
          obtain ⟨v, e, -⟩ := spec_imp_exists (last_points_spec (X := X) hw.entered (accepted := acc) (taken := [])
            (chs := fun _ => 0) (by rw [hacc]; exact List.Forall₂.nil) (by simp)
            (points := alloc.vec.Vec.with_capacity field.Fq n) (by simp [alloc.vec.Vec.with_capacity]))
          exact ⟨v, e⟩
      simp only [hacc, List.length_nil, lt_irrefl, if_false]
      obtain ⟨i1, e1, -⟩ := spec_imp_exists Fips.len_l_spec
      rw [e1, bind_tc_ok]
      obtain ⟨i2, e2, -⟩ := spec_imp_exists (UScalar.mul_spec (x := i1) (y := Usize.ofNatCore 0 (by positivity)) (by simp))
      obtain ⟨v, hv⟩ := hlp i2
      rw [e2, bind_tc_ok, hv, bind_tc_ok]
    ·
      obtain ⟨⟨y, hA5, hne, htk⟩, acc, rfl, hlen', hall⟩ := hR
      simp only [bind_tc_ok, secret.Secret.new, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      simp [Check.branch_ok]
      have hacc : acc.val.length = taken.length := hlen'
      have htl : taken.length ≤ 255 := by
        rw [htk]; exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans hlen)
      obtain ⟨i1, e1, h1⟩ := spec_imp_exists Fips.len_l_spec
      rw [e1, bind_tc_ok]
      obtain ⟨i2, e2, -⟩ := spec_imp_exists (UScalar.mul_spec (x := i1)
        (y := Usize.ofNatCore acc.val.length (by scalar_tac)) (by simp only [h1, Usize.ofNatCore_val_eq]; scalar_tac))
      rw [e2, bind_tc_ok]
      have hA : List.Forall₂ (fun (e : moulin_majority_full.pick.Pick × Attempt) τ => ∃ y P, Steer.PickIs p.A P e.1 y ∧
          y.c = ((pick τ).map (·.c)).getD 0 ∧ y.c = sampleInBall (X.H y.ct) ∧ Fips.Full (X.H y.ct) ∧ PointsIs e.2 τ keep)
          acc.val taken := by
        refine List.forall₂_iff_get.2 ⟨hacc, fun n hn1 hn2 => ?_⟩
        obtain ⟨pk, tr, img, y', P, hget, -, htr, hpick, -, hpk, hc, hfull⟩ := hall n hn2
        have hg : acc.val.get ⟨n, hn1⟩ = (pk, tr) := by
          rw [List.getElem?_eq_getElem hn1] at hget; exact Option.some.inj hget
        refine ⟨y', P, by rw [hg]; exact hpk, by simp [hpick], hc, hfull, by rw [hg]; exact htr.points keep (by simp)⟩
      have hsm : 1280 * taken.length ≤ Usize.max := by
        have h1 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨pts, e3, h3⟩ := spec_imp_exists (last_points_spec hw.entered hA hsm
        (points := alloc.vec.Vec.with_capacity field.Fq i2) (by simp [alloc.vec.Vec.with_capacity]))
      rw [e3, bind_tc_ok, if_pos (by rw [hacc]; exact List.length_pos_of_ne_nil hne)]
      obtain ⟨hR5, ht5, hs5, hst5, htr5, hn5, -, -, -, -, -, -, htk5⟩ := hA5
      dsimp only at hR5 ht5 hs5 hst5 htr5 hn5 htk5
      have htk' : takenOf ts (pick, wt, y) = taken := by rw [htk]; rfl
      have hf : H₁.l.fields = [.toCoordinator H₁.l.task.partyList [(true, 1280 * taken.length)]] := by
        rw [Link.fields, if_neg (by rw [htr5, htries]; exact fun h => hts (List.eq_nil_of_length_eq_zero h)),
          show H₁.l.n - H₁.l.start = 5 by omega, htk5 rfl, htk']
        rfl
      refine meets_weaken (w6_meets ok hR5 (ht5 ▸ htOk) (ht5 ▸ hnp) (ht5 ▸ hsmall) (ht5 ▸ hs5 ▸ hold)
        (by rw [htr5, htries]; exact fun h => hts (List.eq_nil_of_length_eq_zero h)) hf (by simp [hacc]) htl h3) (fun _ _ h => h) ?_
      rintro r' x' v ⟨b, rfl, -, m', hm, hb⟩
      unfold Signed; rw [hm]; exact ⟨b, rfl, hb⟩
    · exact hR.elim
  · rintro r L₁ h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    exact ⟨.Err e, by simp [Check.branch_err, Check.residual_err], (endKind_err_iff e h).1 hk⟩

end Refine.MoulinMajorityFull.Online
