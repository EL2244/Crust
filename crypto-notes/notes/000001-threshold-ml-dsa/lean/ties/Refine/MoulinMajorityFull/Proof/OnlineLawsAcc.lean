import Refine.MoulinMajorityFull.Proof.BatchSpreadEcho
import Refine.MoulinMajorityFull.Proof.BatchSpreadRows
import Refine.MoulinMajorityFull.Proof.OnlineLaws
import Refine.MoulinMajorityFull.Proof.OnlineLawsAccFrame
import Refine.MoulinMajorityFull.Proof.OnlineLawsAccRun
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OpenSpreadList
open Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Spread Moulin
open moulin_majority_full.field.Fp.Insts moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
variable (gok : G.Ok) (d : Duty G) (keep : OutputShares) (H0 : Here G) (ts : List ℕ)

omit X in
theorem acc_idxOf_nodup : ∀ (l : List ℕ), l.Nodup → ∀ j (hj : j < l.length), l.idxOf l[j] = j
  | [], _, j, hj => absurd hj (by simp)
  | a :: l, _, 0, _ => by simp
  | a :: l, hnd, j + 1, hj => by
    have hj' : j < l.length := by simpa using hj
    have hne : a ≠ l[j] := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem hj')
    have ih := acc_idxOf_nodup l (List.nodup_cons.1 hnd).2 j hj'
    simp [List.idxOf_cons, hne, ih]

omit X in
theorem takenOf_length (ts : List ℕ) (hnd : ts.Nodup) (u : OnlineU) :
    (takenOf ts u).length = (List.range (ts.filter fun τ => (u.1 τ).map (·.c) ≠ none).length).countP
      fun n => (u.2.2 n).1 = 1 := by
  set l := ts.filter fun τ => (u.1 τ).map (·.c) ≠ none with hl
  have hnd' : l.Nodup := hnd.filter _
  have e : l = (List.range l.length).map (l.getD · 0) :=
    List.ext_getElem (by simp) fun n h1 h2 => by simp [List.getElem?_eq_getElem h1]
  unfold takenOf
  rw [← hl]
  have key : (l.filter fun τ => (u.2.2 (l.idxOf τ)).1 = 1).length =
      (((List.range l.length).map (l.getD · 0)).filter fun τ => (u.2.2 (l.idxOf τ)).1 = 1).length := by rw [← e]
  rw [key, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  refine List.countP_congr fun j hj => ?_
  have hj' : j < l.length := List.mem_range.1 hj
  simp only [Function.comp, List.getD_eq_getElem _ _ hj', acc_idxOf_nodup l hnd' j hj']

omit X in
theorem acc_tab_halfRow_p {points : List field.Fp} {count : ℕ} {f : ℕ → Fp} (h : Audit.Tab Audit.IsP points count f)
    (v : Vals) (hv : ∀ k < count, (v k).1 = f k) :
    Goods fpLaws points ∧ points.map fpLaws.val = halfRow halfP v count := by
  refine ⟨fun y hy => ?_, List.ext_getElem (by simp [halfRow, h.1]) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (h.2 i hi).1
  · have hi : i < points.length := by simpa using h1
    simp only [List.getElem_map, halfRow, List.getElem_range, halfP]
    rw [(h.2 i hi).2, hv i (h.1 ▸ hi)]

omit X in
theorem acc_fp_bits : field.Scalar.BITS Moulin_majority_fullFieldScalar = ok 44#u32 := by
  show ok Moulin_majority_fullFieldScalar.BITS = ok 44#u32
  unfold Moulin_majority_fullFieldScalar.BITS; rfl

include gok in
theorem party_acc (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task) (hsmall : Small H0.l.task) (hstart : 2 ≤ H0.l.start)
    (hold : H0.l.party ∈ H0.l.task.parties) (htries : H0.l.attempts = ts.length) (hts : ts.length ≤ 255)
    (hmk : ¬ (H0.l.task matches .keygen _)) (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max)
    (hw : System.Platform.numBits = 64) (hnew : H0.l.task.receiverList = []) (hk0 : H0.l.task.slots = 0) (hsz : H0.l.task.partyList.length ≤ 128) (hts32 : ts.length ≤ 32)
    (hnd : ts.Nodup) (hne : ts ≠ []) :
    ∀ (x : link.Link) (s : Here G) (xv : OutputShares → Vals) (gv : ℕ → Option Fp) (pick : ℕ → Option Proof.Pick)
      (wt : ℕ → Option Digits) (count : Usize) (points : secret.Secret (alloc.vec.Vec field.Fp)),
      PartyAt H0 ts 4 (pick, wt, 0) x s →
        count.val = (List.filter (fun τ => decide (Option.map (fun x => x.c) (pick τ) ≠ none)) ts).length →
        cut (count.val, 0) (xv keep) = xv keep →
        (if true = true then Audit.Tab Audit.IsP points.val count.val (fun k => (xv keep k).1) else points.val = []) →
        Meets X.toTables (fun x : link.Link => (x.line : Line)) endKind
          («open».list Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener x wire.Name.Acc points count)
          ((lateP (partyRole X.K) keep (serve d keep) (openChecked H0.l.task H0.l.party xv (Step.accept gv))).run s) x.line
          fun r x' v => ∃ vals y, r = core.result.Result.Ok vals ∧ v.1 = Last.done y ∧
            PartyAt H0 ts 5 (pick, wt, y) x' v.2 ∧ Goods fpLaws vals.val ∧
              List.map fpLaws.val vals.val = halfRow halfP y count.val := by
  intro x s xv gv pick wt count points hx hc hcut hpts
  obtain ⟨hR, ht, hse, hst, htr, hnk, hat, hb, hk, hr, hsd, hlive, -⟩ := hx
  have hlv : s.l.live = count.val := by rw [hlive le_rfl, hc]
  obtain ⟨hL, hn0, hbare, hsl⟩ := hR
  have htOk' : s.l.task.Ok := ht ▸ htOk
  have hnp' : NewPoints s.l.task := ht ▸ hnp
  have hsm' : Small s.l.task := ht ▸ hsmall
  have hnew' : s.l.task.receiverList = [] := ht ▸ hnew
  have hsz' : s.l.task.partyList.length ≤ 128 := ht ▸ hsz
  have hseat' : s.l.party ∈ s.l.task.parties := by rw [hse, ht]; exact hold
  have hkeys' : ∀ j ∈ s.l.task.partyList, j ≠ s.l.party → (s.keys j).length = 64 := by rw [ht, hse, hk]; exact hkeys0
  have hshow' : (s.seeds.flatten ++ (s.l.task.partners s.l.party).flatMap s.runs).length ≤ Usize.max := by
    rw [hsd, ht, hse, hr]; exact hshows0
  have htr0 : s.l.attempts ≠ 0 := by rw [htr, htries]; exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hcount : count.val ≤ 32 := hc ▸ (List.length_filter_le _ _).trans hts32
  have hF : s.l.fields = [.echo "acc" s.l.task.partyList s.l.task.partyList [(false, count.val)]] := by
    rw [Link.fields, if_neg htr0, show s.l.n - s.l.start = 4 by omega]
    show (onlineRounds s.l.task s.l.attempts s.l.live s.l.taken).getD 4 [] = _
    rw [hlv]; rfl
  have hI := acc_running gok s [.echo "acc" s.l.task.partyList s.l.task.partyList [(false, count.val)]]
  have hcr : QuorumIs x.quorum.val s.l.task := hL.group
  have hO : PartyIs Moulin_majority_fullOpenOpener x.quorum.val s.l.task (fun q => ∃ σ, ARel s q σ) := by
    refine ⟨fun p ⟨σ, hp⟩ => ?_, fun p => ?_, hcr, gok, hnp', hsm', htOk'⟩
    · obtain ⟨c, hc', hci⟩ := hI.group p σ hp
      rw [show Moulin_majority_fullOpenOpener.prepRunningInst = Moulin_majority_fullPrepRunning from rfl, hc']
      exact (spec_ok _).2 (hp.2.1.t ▸ hci)
    · simp [Moulin_majority_fullPrepRunning.link]
  obtain ⟨hpg, hpv⟩ := acc_tab_halfRow_p (by simpa using hpts) (xv keep) fun k _ => rfl
  have hplen : points.val.length = count.val := by simpa [halfRow] using congrArg List.length hpv
  have hbig : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  rw [← ht, ← hse]
  refine meets_weaken (open_meets_exec (open_list_named_meets Moulin_majority_fullOpenOpens fpLaws
    Moulin_majority_fullOpenOpener (·.line) (partyRole X.K) (ARel s) (fun H => H.l.sid) (fun H => H.l.task) true _ _ hI
    halfP hO (fun q _ _ s' hq => (spec_ok _).2 ⟨hq, rfl⟩) (fun _ _ _ s' => ⟨s', rfl, fun _ h => h⟩)
    ⟨⟨hL, hn0, hbare, hsl⟩, Kept.refl s, le_rfl⟩ (keep := keep) (serve := serve d keep) (xv := xv) (step := .accept gv)
    wire.Name.Acc (alloc.vec.Vec.new U8) points count ?_ ?_ ?_ acc_fp_bits (by decide) hpg
    (by rw [hplen]; show count.val * 44 ≤ Usize.max; omega) (lt_of_le_of_lt (Nat.mul_le_mul hcount hsz') (by norm_num))
    (le_trans (Nat.mul_le_mul (Nat.mul_le_mul hcount hsz') hsz') (by omega))))
    (fun _ _ h => h) ?_
  ·
    intro fs dt hf
    obtain ⟨c, e, hfs, hdt, hnm, hci, he⟩ := formed_echo sided_p (fun _ => rfl) hf (xv keep) hpg hpv (by rw [hplen]; omega)
    refine ⟨Spread.echoRound_ok gok hw hn0 (by decide) (by rw [hat]; simp) htOk' hnp' hsm' hnew' hseat' hkeys' hshow'
      (step := .accept gv) "acc" [(false, count.val)] (by simp [Form.size, show width false = 44 from rfl]; omega)
      (by simp only [Here.staged]; exact hF) hfs (fun kept => hci _ _ kept (ht ▸ hk0)) (by simp)
      (by simpa [Form.span, span] using hcut) hdt he (by rw [hnm]; rfl), rfl, by simp only [Here.staged]; exact hF⟩
  ·
    intro fs dt l' s' y _ hex
    have hh := sendHead_kept X.toTables _ _ _ _ _ s s' y _ _ hn0 hex
    exact acc_quiet X.K s y s' (by rw [hh.2.2]; omega) (by rw [hh.2.2, hh.1.t, ht]; exact fun c => hmk c.2)
  ·
    intro fs dt ld s' y hf ⟨hO', H, hfr, hkH, hfl'⟩
    have ht' : s'.l.task = s.l.task := hfr.t.trans hkH.t
    have hrows := listRows_party sided_p hw gok hO' hfr (by rw [hfr.bare, hkH.bare]; exact hbare)
      (w := "acc") (g := count.val) (by rw [hfl', ht']) (ht' ▸ hcr) (ht' ▸ hnp') (ht' ▸ htOk') (ht' ▸ hsm')
      (ht' ▸ hnew') (by omega)
    rw [ht'] at hrows
    exact hrows
  ·
    rintro r x' ⟨v1, v2⟩ ⟨⟨hR', vals, y, rfl, hy, hg, hv'⟩, l', hex⟩
    simp only at hy
    subst hy
    obtain ⟨hkv, hnv, hlvv, htkv⟩ := opened_taken X.toTables X.K keep (serve d keep) s.l.task s.l.party xv (.accept gv) s v2 y
      x.line l' (by omega) (ht ▸ hmk) rfl hex
    refine ⟨vals, y, rfl, rfl, ⟨hR'.1, hkv.t.trans ht, hkv.party.trans hse, hkv.start.trans hst, hkv.attempts.trans htr,
      by rw [hnv, hnk], hkv.at'.trans hat, by rw [hkv.bare]; exact hbare, hkv.keys.trans hk, hkv.runs.trans hr,
      hkv.seeds.trans hsd, fun _ => ?_, fun _ => ?_⟩, hg, hv'⟩
    · rw [hlvv]; simp only [Here.staged]; exact hlive le_rfl
    · rw [htkv, takenOf_length ts hnd]; simp only [Here.staged]; rw [hlive le_rfl]

end Refine.MoulinMajorityFull.Online
