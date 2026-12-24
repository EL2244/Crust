import Refine.MoulinMajorityFull.Proof.BatchSpreadCarry
import Refine.MoulinMajorityFull.Proof.BatchSpreadList
import Refine.MoulinMajorityFull.Proof.BatchSpreadRound
open Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Spread MoulinMajority
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure TwoFrames (H H' : Here G) : Prop where
  (n : H'.l.n = H.l.n + 2)
  (t : H'.l.task = H.l.task)
  (party : H'.l.party = H.l.party)
  (attempts : H'.l.attempts = H.l.attempts)
  (start : H'.l.start = H.l.start)
  (sid : H'.l.sid = H.l.sid)
  (bare : H'.bare = H.bare)
  (keys : H'.keys = H.keys)
  (runs : H'.runs = H.runs)
  (seeds : H'.seeds = H.seeds)
  (at' : H'.l.runBelow = H.l.runBelow)

theorem party_spread_and_list (hok : G.Ok) (hw : System.Platform.numBits = 64) {F : Type} {m : ℕ} [Fact m.Prime]
    {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} (hS : Sided OpI L h q')
    {s : Stage} {x : link.Link} {H : Here G} (hx : LinkRel s x H) (hs : s ≠ .shows)
    (hat : ¬ (H.l.task.attempts ≠ 0 ∧ H.l.runBelow.isLeft)) (hn2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.task matches .keygen _))
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsm : Small H.l.task) (hnew : H.l.task.receiverList = []) (hk0 : H.l.task.slots = 0)
    (hsz : H.l.task.partyList.length ≤ 128) (hseat : H.l.party ∈ H.l.task.parties)
    (hkeys : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    {keep : OutputShares} {serve : (y : Ask) → StateT (Here G) Prg y.Ans} {xv : OutputShares → Vals} {step : MoulinMajority.Step}
    (hgv : ∀ c, step ≠ .testValue c) (sp li : wire.Name) (points : secret.Secret (alloc.vec.Vec F)) (count : Usize)
    (hcount : 0 < count.val) (hfew : count.val < 2 ^ 17)
    (hf1 : (H.staged step).l.fields = [.batched (nameOf sp) (q', count.val)])
    (hf2 : ∀ l₁ : Link G, l₁.task = H.l.task → l₁.attempts = H.l.attempts → l₁.start = H.l.start → l₁.live = (H.staged step).l.live →
      l₁.n = H.l.n + 1 → l₁.fields = [.echo (nameOf li) H.l.task.partyList H.l.task.partyList [(q', H.l.task.groups count.val)]])
    (hcnt : h.cnt (if q' then (0, count.val) else (count.val, 0)) = count.val) (hpts : Goods L points.val)
    (hval : points.val.map L.val = halfRow h (cut (if q' then (0, count.val) else (count.val, 0)) (xv keep)) count.val) :
    Meets X.toTables (·.line) endKind
      (open.spread_and_list OpI Moulin_majority_fullOpenOpener x (Array.make 2#usize [sp, li] (by simp)) points count)
      ((lateP (partyRole X.K) keep serve (openBatched H.l.task H.l.party (if q' then (0, count.val) else (count.val, 0)) xv 0 step)).run H)
      x.line
      fun r x' v => LinkRel s x' v.2 ∧ TwoFrames H v.2 ∧ ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods L vals.val ∧
        vals.val.map L.val = halfRow h y.1 count.val := by
  obtain ⟨hL, hn0, hbare, hsl⟩ := hx
  have hcr : QuorumIs x.quorum.val H.l.task := hL.group
  have hI := Spread.running s H keep xv q' count.val sp li L h points hok hw hS hnew hsz (by omega) hcr step hf1 hf2
    hgv hseat hcount hpts hval
  have hx' : Spread.SRel s H x H := ⟨⟨hL, hn0, hbare, hsl⟩, Kept.refl H, le_rfl, rfl⟩
  obtain ⟨b, hB, hbw⟩ := hS.bits
  have hb64 : b.val ≤ 64 := by rw [hbw]; unfold width; split <;> omega
  have hlen : points.val.length = count.val := by
    have := congrArg List.length hval; simpa [halfRow] using this
  have hf1' : H.l.task.f + 1 ≤ H.l.task.partyList.length := f_lt_olds ht
  have big := Out.wide hw
  have hgN : groupsN count.val H.l.task.f ≤ count.val + 1 := by
    unfold groupsN; have := Nat.div_le_self count.val (H.l.task.f + 1); split <;> omega
  have hO : PartyIs Moulin_majority_fullOpenOpener x.quorum.val H.l.task (fun q => ∃ σ, Spread.SRel s H q σ) := by
    have core := Link.runningCoreKAt (X := X) hok s false
    refine ⟨fun p ⟨σ, hp⟩ => ?_, fun p => ?_, hcr, hok, hnp, hsm, ht⟩
    · obtain ⟨c, hc, hci⟩ := core.group p σ hp.1
      rw [show Moulin_majority_fullOpenOpener.prepRunningInst = Moulin_majority_fullPrepRunning from rfl, hc]
      exact (spec_ok _).2 (hp.2.1.t ▸ hci)
    · simp [Moulin_majority_fullPrepRunning.link]
  have hmis : ∀ q (rows : Slice F) (first : Usize) s', Spread.SRel s H q s' →
      Moulin_majority_fullOpenOpener.misfits OpI q rows first ⦃ q' => Spread.SRel s H q' s' ∧ q'.line = q.line ⦄ :=
    fun q _ _ s' hq => (spec_ok _).2 ⟨hq, rfl⟩
  have hafter : ∀ e li sp (s' : Here G), ∃ s'', ((partyRole X.K).after e li sp).run s' = pure ((), s'') ∧
      ∀ x', Spread.SRel s H x' s' → Spread.SRel s H x' s'' := fun _ _ _ s' => ⟨s', rfl, fun _ h => h⟩
  have hmeet : ∀ q (a b : Slice F) s', Spread.SRel s H q s' →
      Moulin_majority_fullOpenOpener.meet OpI.fieldScalarInst q a b ⦃ r => r.1 = .Ok () ∧ Spread.SRel s H r.2 s' ∧
        r.2.line = q.line ⦄ := fun q _ _ s' hq => (spec_ok _).2 ⟨rfl, hq, rfl⟩
  refine meets_weaken (open_meets_exec (open_spread_and_list_meets OpI L Moulin_majority_fullOpenOpener (·.line)
    (partyRole X.K) (Spread.SRel s H) (fun H => H.l.sid) (fun H => H.l.task) true _ _ hI h hO hmis hafter
    hmeet hx' sp li points count ?_ ?_ ?_ ?_ ?_ ?_ hB hb64 hpts ?_ ?_ hcnt ?_ ?_)) (fun _ _ h => h) ?_
  · intro fs dt hf
    exact ⟨spreadRound_ok hok hw hS hn0 hbare hs hat ht hnp hsm hnew hk0 hseat hkeys hgv hcount (by omega) hf1 points
      hpts hval hcnt hshow fs dt hf, hgv, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun hc => (Spread.coded_apart sp li (Spread.coded_spread sp hf) hc).elim⟩
  · intro fs dt l' s' y _ hex
    have hh := sendHead_kept X.toTables _ _ _ _ _ H s' y _ _ hn0 hex
    exact Spread.quiet s H X.K y s' (by omega) (by rw [hh.2.2, hh.1.t]; exact fun c => hmk c.2)
  · intro fs dt ld s' y hf hout
    exact hout.2.1 (Spread.coded_spread sp hf)
  · intro x' s' own sy fs dt l₀ hex hR hsy hgs hf
    have hn1 : s'.l.n = H.l.n + 1 := by
      unfold spreadHead at hex
      obtain ⟨a, H₁, l₁, h1, h2⟩ := lateP_bind_ok X.toTables X.K keep serve _ _ _ _ _ _ _ hex
      obtain ⟨-, n1⟩ := lateP_round_ok X.toTables X.K keep serve _ _ _ _ _ _ hn2 (fun c => hmk c.2) h1
      obtain ⟨r, lv⟩ := a
      have e := lateP_fitted_ok X.toTables X.K keep serve _ _ _ _ _ _ _ _ h2
      subst e
      exact n1
    exact ⟨symbolsRound_ok hok hw hS hR.2.1 hn1 hR.2.2.2 hs hat ht hnp hsm hnew hk0 hseat hkeys hshow hgv hcr hcount
      hfew hf2 hsy hgs hf, fun c => by simp, fun hc => (Spread.coded_apart sp li hc (Spread.coded_symbols li hf)).elim,
      fun _ => ⟨hn1, rfl⟩⟩
  · intro x' s' own sy fs dt l₀ l' s'' y _ hR _ _ _ hex
    have hh := sendHead_kept X.toTables _ _ _ _ _ s' s'' y _ _ (by have := hR.2.2.1; omega) hex
    exact Spread.quiet s H X.K y s'' (by have := hR.2.2.1; omega) (by rw [hh.1.t, hR.2.1.t]; exact fun c => hmk c.2)
  · intro sy fs dt ld s' y hf hout
    exact hout.2.2 (Spread.coded_symbols li hf)
  · rw [hlen, big]
    have : count.val * b.val ≤ 2 ^ 17 * 64 := Nat.mul_le_mul hfew.le hb64
    omega
  · rw [big]
    have : groupsN count.val H.l.task.f * b.val ≤ (2 ^ 22 + 1) * 64 := Nat.mul_le_mul (by omega) hb64
    omega
  · have : (count.val + H.l.task.f + 1) * H.l.task.partyList.length ≤ (2 ^ 22 + 128) * 128 :=
      Nat.mul_le_mul (by omega) hsz
    omega
  · rw [big]
    have h1 : (count.val + H.l.task.f + 1) * H.l.task.partyList.length ≤ (2 ^ 22 + 128) * 128 := Nat.mul_le_mul (by omega) hsz
    have : (count.val + H.l.task.f + 1) * H.l.task.partyList.length * H.l.task.partyList.length ≤ (2 ^ 22 + 128) * 128 * 128 :=
      Nat.mul_le_mul h1 hsz
    omega
  · rintro r x' ⟨v, H'⟩ ⟨⟨hR, vals, y, rfl, hv, hg, hmap⟩, l', hex⟩
    simp only at hv
    subst hv
    obtain ⟨hk, hnn⟩ := spread_kept X.toTables X.K keep serve _ _ _ xv 0 step H H' y x.line l' hn2 hmk hex
    exact ⟨hR.1, ⟨hnn, hk.t, hk.party, hk.attempts, hk.start, hk.sid, hk.bare, hk.keys, hk.runs, hk.seeds, hk.at'⟩,
      vals, y, rfl, rfl, hg, hmap⟩

end Refine.MoulinMajorityFull
