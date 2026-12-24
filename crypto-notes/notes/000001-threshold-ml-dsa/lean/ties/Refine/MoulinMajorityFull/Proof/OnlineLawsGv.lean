import Refine.MoulinMajorityFull.Proof.BatchSpreadEcho
import Refine.MoulinMajorityFull.Proof.BatchSpreadRows
import Refine.MoulinMajorityFull.Proof.OnlineLaws
import Refine.MoulinMajorityFull.Proof.OnlineLawsAccFrame
import Refine.MoulinMajorityFull.Proof.OnlineLawsAccRun
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OpenSpreadList
open Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Spread
open moulin_majority_full.field.Fp.Insts moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
omit X in
theorem gv_fp_bits : field.Scalar.BITS Moulin_majority_fullFieldScalar = ok 44#u32 := by
  show ok Moulin_majority_fullFieldScalar.BITS = ok 44#u32
  unfold Moulin_majority_fullFieldScalar.BITS; rfl

omit X in
theorem tab_halfRow_p {points : List field.Fp} {count : ℕ} {f : ℕ → Moulin.Fp} (h : Audit.Tab Audit.IsP points count f)
    (v : Vals) (hv : ∀ k < count, (v k).1 = f k) :
    Goods fpLaws points ∧ points.map fpLaws.val = halfRow halfP v count := by
  refine ⟨fun y hy => ?_, List.ext_getElem (by simp [halfRow, h.1]) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (h.2 i hi).1
  · have hi : i < points.length := by simpa using h1
    simp only [List.getElem_map, halfRow, List.getElem_range, halfP]
    rw [(h.2 i hi).2, hv i (h.1 ▸ hi)]

omit X in
theorem live_count {ts : List ℕ} {P : ℕ → Prop} [DecidablePred P] (hoff : ∀ τ, τ ∉ ts → ¬ P τ) (hnd : ts.Nodup)
    (h32 : ∀ τ ∈ ts, τ < 32) : (List.range 32).countP (fun τ => decide (P τ)) = (ts.filter fun τ => decide (P τ)).length := by
  rw [List.countP_eq_length_filter]
  refine List.Perm.length_eq (List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range).filter _) (hnd.filter _) ?_)
  ext τ
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨-, hp⟩; exact ⟨by_contra fun h => hoff τ h hp, hp⟩
  · rintro ⟨hm, hp⟩; exact ⟨h32 τ hm, hp⟩

variable (gok : G.Ok) (d : Duty G) (keep : OutputShares) (H0 : Here G) (ts : List ℕ)

include gok in
theorem party_gv (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task) (hsmall : Small H0.l.task) (hstart : 2 ≤ H0.l.start)
    (hold : H0.l.party ∈ H0.l.task.parties) (htries : H0.l.attempts = ts.length) (hts : ts.length ≤ 255) (hne : ts ≠ [])
    (hmk : ¬ (H0.l.task matches .keygen _)) (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max)
    (hw : System.Platform.numBits = 64) (hnew : H0.l.task.receiverList = []) (hk0 : H0.l.task.slots = 0) (hsz : H0.l.task.partyList.length ≤ 128) (hts32 : ts.length ≤ 32) :
    ∀ (x : link.Link) (s : Here G) (xv : OutputShares → Vals) (pick : ℕ → Option Moulin.Proof.Pick) (wt : ℕ → Option Digits) (count : Usize)
      (points : secret.Secret (alloc.vec.Vec field.Fp)) (more : alloc.vec.Vec U8),
      PartyAt H0 ts 3 (pick, wt, 0) x s → Rust.bytes more.val = Here.picksOf (fun τ => (pick τ).map (·.c)) → (∀ τ ∉ ts, pick τ = none) → ts.Nodup → (∀ τ ∈ ts, τ < 32) →
        count.val = (List.filter (fun τ => decide (Option.map (fun x => x.c) (pick τ) ≠ none)) ts).length →
        cut (count.val, 0) (xv keep) = xv keep →
        (if true = true then Audit.Tab Audit.IsP points.val count.val (fun k => (xv keep k).1) else points.val = []) →
        Meets X.toTables (fun x : link.Link => (x.line : Line)) endKind
          («open».list_named Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener x wire.Name.Gv more points count)
          ((lateP (partyRole X.K) keep (serve d keep)
            (openChecked H0.l.task H0.l.party xv (Step.testValue fun τ => Option.map (fun x => x.c) (pick τ)))).run s) x.line
          fun r x' v => PartyAt H0 ts 4 (pick, wt, 0) x' v.2 ∧ ∃ vals y, r = core.result.Result.Ok vals ∧
            v.1 = Last.done y ∧ Goods fpLaws vals.val ∧ List.map fpLaws.val vals.val = halfRow halfP y count.val := by
  intro x s xv pick wt count points more hx hmore hoff hnd h32 hc hcut hpts
  obtain ⟨hR, ht, hse, hst', htr, hnk, hat, hb, hk, hr, hsd, -, -⟩ := hx
  have hL := hR
  obtain ⟨hLi, hn0, hbare, hsl⟩ := hL
  set c : ℕ → Option Shared.Gauss.Chal := fun τ => (pick τ).map (·.c) with hcdef
  have htr0 : s.l.attempts ≠ 0 := by rw [htr, htries]; exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hcnt32 : count.val ≤ 32 := by rw [hc]; exact (List.length_filter_le _ _).trans hts32
  have hlive : (List.range 32).countP (fun τ => decide (c τ ≠ none)) = count.val := by
    rw [hc]; exact live_count (fun τ hτ => by simp [hcdef, hoff τ hτ]) hnd h32
  set F : List (MoulinMajority.Field G) := [.echo "gv" s.l.task.partyList s.l.task.partyList [(false, count.val)]] with hFdef
  have hfl : (s.staged (.testValue c)).l.fields = F := by
    simp only [Here.staged]
    rw [Link.fields, if_neg htr0, show s.l.n - s.l.start = 3 by omega, hlive]; rfl
  have hg := tab_halfRow_p (by simpa using hpts) (xv keep) fun k _ => rfl
  have hlen : points.val.length = count.val := by simpa using hpts.1
  have hcr : QuorumIs x.quorum.val s.l.task := hLi.group
  have hO : PartyIs Moulin_majority_fullOpenOpener x.quorum.val s.l.task (fun q => ∃ σ, ARel s q σ) := by
    have core := Link.runningCoreKAt (X := X) gok .committed false
    refine ⟨fun p ⟨σ, hp⟩ => ?_, fun p => ?_, hcr, gok, ht ▸ hnp, ht ▸ hsmall, ht ▸ htOk⟩
    · obtain ⟨c', hc', hci⟩ := core.group p σ hp.1
      rw [show Moulin_majority_fullOpenOpener.prepRunningInst = Moulin_majority_fullPrepRunning from rfl, hc']
      exact (spec_ok _).2 (hp.2.1.t ▸ hci)
    · simp [Moulin_majority_fullPrepRunning.link]
  rw [← ht, ← hse]
  refine meets_weaken (open_meets_exec (open_list_named_meets Moulin_majority_fullOpenOpens fpLaws Moulin_majority_fullOpenOpener
    (·.line) (partyRole X.K) (ARel s) (fun H => H.l.sid) (fun H => H.l.task) true _ _ (acc_running gok s F) halfP hO
    (fun q _ _ s' hq => (spec_ok _).2 ⟨hq, rfl⟩) (fun _ _ _ s' => ⟨s', rfl, fun _ h => h⟩) ⟨hR, Kept.refl s, le_rfl⟩
    (keep := keep) (serve := serve d keep) (xv := xv) (step := .testValue c) wire.Name.Gv more points count ?_ ?_ ?_ gv_fp_bits
    (by decide) hg.1 ?_ ?_ ?_)) (fun _ _ h => h) ?_
  ·
    intro fs dt hf
    obtain ⟨c1, e1, hfs, hdt, hnm, hc1, he1⟩ := formed_echo sided_p (fun h => absurd rfl h) hf (xv keep) hg.1 hg.2 (by rw [hlen]; have := hcnt32; scalar_tac)
    refine ⟨?_, rfl, hfl⟩
    have hseat : s.l.party ∈ s.l.task.parties := by rw [hse, ht]; exact hold
    exact Spread.echoRound_ok (H := s) (s := .committed) (step := .testValue c) gok hw hn0 (by decide) (by rw [hat]; simp) (ht ▸ htOk) (ht ▸ hnp)
      (ht ▸ hsmall) (ht ▸ hnew) hseat (by rw [ht, hse, hk]; exact hkeys0) (by rw [hsd, ht, hse, hr]; exact hshows0)
      "gv" [(false, count.val)] (by simp [Form.size, width]; omega) hfl hfs (fun kept => hc1 _ _ kept (ht ▸ hk0)) (by simp)
      (by simpa [Form.span, span] using hcut) hdt he1 (by rw [hnm, hmore]; rfl)
  ·
    intro fs dt l' s' y _ hex
    have hh := sendHead_kept X.toTables _ _ _ _ _ s s' y _ _ hn0 hex
    exact acc_quiet X.K s y s' (by rw [hh.2.2]; omega) (by rw [hh.1.t, ht]; exact fun c' => hmk c'.2)
  ·
    rintro fs dt ld s' y - ⟨hO', H1, hfr, hk1, hf1⟩
    have ht' : s'.l.task = s.l.task := hfr.t.trans hk1.t
    have h := listRows_party sided_p hw gok hO' hfr (hfr.bare.trans (hk1.bare.trans hbare))
      (by rw [hf1, hFdef, ht']) (ht' ▸ hcr) (ht' ▸ ht ▸ hnp) (ht' ▸ ht ▸ htOk) (ht' ▸ ht ▸ hsmall) (ht' ▸ ht ▸ hnew)
      (show count.val < 2 ^ 22 by omega)
    rw [ht'] at h
    exact h
  · rw [hlen, show (44#u32 : U32).val = 44 from rfl]; scalar_tac
  · have := Nat.mul_le_mul hcnt32 (ht ▸ hsz); omega
  · have h1 := Nat.mul_le_mul hcnt32 (ht ▸ hsz)
    have := Nat.mul_le_mul h1 (ht ▸ hsz); scalar_tac
  · rintro r x' ⟨v, H'⟩ ⟨⟨hR', vals, y, rfl, hv, hgd, hmap⟩, l', hex⟩
    simp only at hv
    subst hv
    obtain ⟨hk', hn', hlv, -⟩ := opened_taken X.toTables X.K keep (serve d keep) _ _ xv _ s H' y _ _ (by omega)
      (by rw [ht]; exact hmk) rfl hex
    refine ⟨⟨hR'.1, hk'.t.trans ht, hk'.party.trans hse, hk'.start.trans hst', hk'.attempts.trans htr, by rw [hn', hnk],
      hk'.at'.trans hat, by rw [hk'.bare]; exact hb, hk'.keys.trans hk, hk'.runs.trans hr, hk'.seeds.trans hsd,
      fun _ => by rw [hlv]; simp only [Here.staged]; rw [hlive, hc], fun h => absurd h (by omega)⟩, vals, y, rfl, rfl, hgd, hmap⟩

end Refine.MoulinMajorityFull.Online
