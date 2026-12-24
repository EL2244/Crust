import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyHead
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyReady
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyRound
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.KeyOpenRunBridge
import Refine.MoulinMajorityFull.Proof.KeyRunOnStep
import Refine.MoulinMajorityFull.Proof.LinkPadded
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Task
import Moulin.Proof.Chain.GateInst
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common _root_.Rust MoulinMajority
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def MRel (s : Stage) (bare : Bool) (t : MoulinMajority.Task G) (i : Party G) (x : link.Link) (H : Here G) : Prop :=
  LinkRelAt s bare x H ∧ H.l.task = t ∧ H.l.party = i ∧ H.l.start = 0 ∧ LinkFits t ∧ ArcsGood H ∧
    (i ∈ t.dealers → ∀ f < 32, ShowArcs H f) ∧ (∀ j ∈ t.partners i, (H.runs j).length = 64) ∧ H.l.attempts = 0 ∧
    (H.seeds.flatten ++ (t.partners i).flatMap H.runs).length ≤ Usize.max ∧
    (bare = false → ∀ j ∈ t.partyList.erase i, (H.keys j).length = 64)

def MShown (t : MoulinMajority.Task G) (i : Party G) (q : program.Program) (H : Here G) (e : Bytes) : Prop :=
  H.l.n + 1 < 32 ∧ ∀ m, Prog.Is q m → (i ∈ t.dealers → m.follows = false) ∧ m.landed = m.values.length ∧
    m.waiting < 2 ^ 21 ∧ e = if i ∈ t.dealers then MoulinMajority.pack [(false, m.waiting)]
      (H.own.padded t i (H.l.n + 1) m.waiting fun j => (m.boarding (m.path 0)).getD j 0) else []

theorem ShowArcs.keep {H H' : Here G} {f : ℕ} (h : ShowArcs H f) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party)
    (hr : H'.runs = H.runs) (hn : H'.streams = H.streams) : ShowArcs H' f := by
  have e : H'.own.streams = H.own.streams := by simp [Here.own, hn]
  unfold ShowArcs at *
  rw [e, ht, hs, hr]
  exact h

def MOut (fs : alloc.vec.Vec wire.Field) (ld : link.received.Received) (H' : Here G) (y : Landing G) : Prop :=
  SendOut fs ld H' y ∧ (∃ w a c, y.r = H'.l.common y.x w a c) ∧ H'.l.n = y.n + 1 ∧ ∀ e ∈ ld.held.val, e.val = []

theorem party_shown (hG : G.Ok) (s : Stage) (hl : s ≠ .committed) (bare : Bool) (t : MoulinMajority.Task G) (i : Party G) :
    ∀ x H q m, MRel s bare t i x H → Prog.Is q m → (∃ e, MShown t i q H e) →
      ∃ v, Moulin_majority_fullPrepRunning.revealed x q = .ok v ∧ MShown t i q H (bytes v.val) := by
  rintro x H q m ⟨⟨hx, hn, -, -⟩, ht, hi, hst, hLF, hA, hS, hr64, -, -, -⟩ hq ⟨e, h32, he⟩
  subst ht hi
  have hpl : x.place.val < (allParties H.l.task).length := by
    have := hx.place; rw [partyOfPlace_eq] at this; exact (List.getElem?_eq_some_iff.1 this).1
  have hseat : (allParties H.l.task)[x.place.val] = H.l.party := by
    have := hx.place; rw [partyOfPlace_eq, List.getElem?_eq_getElem hpl] at this; exact Option.some.inj this
  have hdeal : x.place.val < dealersEnd H.l.task ↔ H.l.party ∈ H.l.task.dealers := by
    rw [dealersEnd_parties hLF.task hpl, hseat]
  unfold Moulin_majority_fullPrepRunning.revealed
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (quorum_is_dealer_spec hx.group hLF.small x.place)
  rw [eb, bind_tc_ok]
  by_cases hd : H.l.party ∈ H.l.task.dealers
  · have hb' : b = true := by rw [hb]; simpa [hdeal] using hd
    subst hb'
    simp only [if_true]
    obtain ⟨vals, ev, hv⟩ := spec_imp_exists (Prog.boarding_spec hq)
    obtain ⟨f1, f2, f3, -⟩ := he m hq
    rw [ev, bind_tc_ok]
    have hlt {p} (hp : p ∈ sidePlaces H.l.task .Dealers) : p < (allParties H.l.task).length := by
      have := placesOf_le_length H.l.task .Dealers
      simp only [sidePlaces, Finset.mem_Ico] at hp; omega
    have at_ {p} (hp : p ∈ sidePlaces H.l.task .Dealers) : placeParty H.l.task p H.l.party = (allParties H.l.task)[p]'(hlt hp) :=
      List.getD_eq_getElem _ _ (hlt hp)
    have part {p} (hp : p ∈ sidePlaces H.l.task .Dealers) (ne : p ≠ x.place.val) :
        placeParty H.l.task p H.l.party ∈ H.l.task.partners H.l.party := by
      rw [at_ hp, Task.partners, if_pos (.inl hd)]
      refine (List.mem_erase_of_ne ?_).2 (List.getElem_mem (hlt hp))
      rw [← hseat]; exact fun c => ne ((allParties_nodup hLF.task).getElem_inj_iff.1 c)
    have hin : x.place.val ∈ sidePlaces H.l.task .Dealers := by
      simp only [sidePlaces, placesOf, Finset.mem_Ico, Nat.zero_le, true_and]; exact hdeal.2 hd
    have hflight : x.round.val = H.l.n + 1 := by have := hx.round_eq hl; omega
    have hlen : vals.val.length = m.waiting := by
      rw [← List.length_map (f := fpOf), (hv.1 (f1 hd)).2 0, boarding_length _ f2]
    obtain ⟨r, er, hr⟩ := spec_imp_exists (engine.padded_game hG hx hl hn hLF.task hLF.points hLF.small vals hin
      (fun p hp ne => hr64 _ (part hp ne)) (by omega) (fun v hv' => (hv.1 (f1 hd)).1 v hv')
      (fun p hp ne => by
        have me := (at_ hin).trans hseat
        refine hA.show (part hp ne) (ne_of_partner hLF.task (part hp ne)) ?_ (by omega) (by omega)
        rcases le_total x.place.val p with c | c
        · rw [min_eq_left c, max_eq_right c]; exact .inl ⟨me, rfl⟩
        · rw [min_eq_right c, max_eq_left c]; exact .inr ⟨rfl, me⟩)
      (by omega) (hS hd _ (by omega)) (fun k => (vals.val.map fpOf).getD k 0) (fun _ _ => rfl))
    refine ⟨r, er, h32, fun m' hq' => ?_⟩
    obtain ⟨g1, g2, g3, -⟩ := he m' hq'
    refine ⟨g1, g2, g3, ?_⟩
    have hv2 := (spec_ok _).1 (ev ▸ Prog.boarding_spec hq')
    have hv' : vals.val.map fpOf = m'.boarding (m'.path 0) := (hv2.1 (g1 hd)).2 0
    have hlen' : vals.val.length = m'.waiting := by rw [← List.length_map (f := fpOf), hv', boarding_length _ g2]
    rw [if_pos hd, hr, hlen', hflight, hv']
  · have hb' : b = false := by rw [hb]; simpa [hdeal] using hd
    subst hb'
    refine ⟨_, rfl, h32, fun m' hq' => ?_⟩
    obtain ⟨f1, f2, f3, f4⟩ := he m' hq'
    refine ⟨f1, f2, f3, ?_⟩
    rw [if_neg hd] at f4 ⊢
    rfl

theorem partyRunning (hG : G.Ok) (s : Stage) (hl : s ≠ .committed) (bare : Bool) (t : MoulinMajority.Task G) (i : Party G) :
    RunningIs X.toTables Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (MRel s bare t i) (fun H => H.l.sid)
      (fun H => H.l.task) true (LinkRoundK s) MOut (MShown t i) := by
  have c := Link.runningCoreKAt (G := G) hG s bare
  refine ⟨?_, ?_, ?_, ?_, ?_, party_shown hG s hl bare t i⟩
  · intro x H fs dt b echo lists spread step ⟨⟨hx, hn, hb, hsl⟩, ht, hi, hst, hLF, hA, hS, hr64, htr, hsl2, hk64⟩
      ⟨⟨hF, hok, hfit, htk, hnp, hs⟩, htf⟩
    refine meets_weaken (Link.send_held_spec hG hx hn htk hnp hs hF hok hfit htf hsl) (fun _ _ h => h) ?_
    rintro r x' ⟨v, H'⟩ ⟨hx', hsl', ld, y, rfl, hv, hout, hfr, -, -, hheld⟩
    refine ⟨⟨⟨hx', by rw [hfr.next]; omega, hfr.bare.trans hb, hsl'⟩, hfr.t.trans ht, hfr.party.trans hi,
      hfr.start.trans hst, hLF, hA.keep hfr.keys hfr.runs (hfr.sid hn) hfr.t hfr.party,
      fun hd f hf => ShowArcs.keep (hS hd f hf) hfr.t hfr.party hfr.runs hfr.named, fun j hj => by rw [hfr.runs]; exact hr64 j hj,
      hfr.attempts.trans htr, by rw [hfr.seeds, hfr.runs]; exact hsl2, by rw [hfr.keys]; exact hk64⟩, ld, y, rfl, hv, hout, hfr.common,
      hfr.next, hheld⟩
  · intro x H c' o ⟨hR, rest⟩ hc
    obtain ⟨x', e, hR', hl⟩ := c.noted x H c' o hR hc
    exact ⟨x', e, ⟨hR', rest⟩, hl⟩
  · intro x H ⟨hR, _⟩; exact c.sid x H hR
  · intro x H ⟨hR, _⟩; exact c.group x H hR
  · intro x H ⟨hR, _⟩; exact c.link x H hR

omit X in
theorem plan_show_small {t : MoulinMajority.Task G} (hf : LinkFits t) {n k : ℕ} {rest : List (MoulinMajority.Field G)}
    (h : t.rounds.getD n [] = .sum t.dealers [(false, k)] :: rest) : k < 2 ^ 21 := by
  exact plan_sum_small hf h

theorem party_round (hG : G.Ok) (s : Stage) (_hl : s ≠ .committed) (bare : Bool) (t : MoulinMajority.Task G) (i : Party G)
    (hsh : t.attempts ≠ 0 → bare = false → s = .shows) :
    ∀ (H : Here G) k (e : alloc.vec.Vec U8) (fs' : alloc.vec.Vec wire.Field) (dt' : alloc.vec.Vec (alloc.vec.Vec U8))
      (b : Message G), (∃ x, MRel s bare t i x H) → t.rounds.getD (H.l.n + 1 - 1) [] = [.sum t.dealers [(false, k)]] →
      BesideFields k (alloc.vec.Vec.new wire.Field) fs' → dt'.val = [e] →
      bytes e.val = (if i ∈ t.dealers then MoulinMajority.pack [(false, k)] b.sum else []) → b = { sum := b.sum } →
      LinkRoundK s fs' dt' H b ∅ false false .other := by
  rintro H k e fs' dt' b ⟨x, ⟨hx, -, hbare, -⟩, ht, hi, -, hfit, -, -, hr64, htr, hlen, -⟩ hfl hbf hd he -
  subst ht hi
  have hk := plan_show_small hfit (n := H.l.n) (rest := []) (by simpa using hfl)
  exact show_round hG hx hfit htr (fun a b' => hsh a (hbare ▸ b')) hlen (fun _ => hr64) hk (by simpa using hfl) hbf hd he

omit X in
theorem party_sums : ∀ k (fs' : alloc.vec.Vec wire.Field) ld (H' : Here G) y,
    BesideFields k (alloc.vec.Vec.new wire.Field) fs' → MOut fs' ld H' y → SumsAt ld k y.r := by
  rintro k fs' ld H' y ⟨n, rfl, f, ef, e⟩ ⟨⟨kept, common, private', hL, hfs, -, hcut⟩, ⟨w, a, cc, hr⟩, -⟩
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
  obtain rfl : f' = f := by simpa [e'] using ef
  have hF : ({ H'.l with n := y.n } : Link G).fields = [.sum H'.l.task.dealers [(false, n.val)]] := by
    have fa := hL.fields
    rw [hfs, e] at fa
    generalize ({ H'.l with n := y.n } : Link G).fields = u at fa
    cases fa with
    | cons fa rest => cases rest; rw [fa.unique (shown_fieldIs sp _ _)]
  obtain ⟨hpk, hsz⟩ := sum_cut_whole hF hcut
  rw [hF] at hL
  have hc : CommonFits H'.l.task [.sum H'.l.task.dealers [(false, n.val)]] common := by
    simp [CommonFits, formsOf, Field.common, formsSize, hsz]
  refine spec_mono (landed_values_p_spec hL hc 0#usize (by simp) (m := n.val) (by simp [fieldForms, Field.common]))
    fun r h => ?_
  obtain ⟨ha, e2⟩ := Bits.holdsP_iff.1 h
  refine ⟨ha, e2.trans ?_⟩
  rw [hr, landedSums, Check.sum_one hF hcut H'.l w a cc]
  simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, hsz, Bits.wordsOf, Function.comp_def]

theorem party_ready (s : Stage) (bare : Bool) (t : MoulinMajority.Task G) (i : Party G) :
    ∀ x (H : Here G) c m, MRel s bare t i x H → Prog.Is c m → (i ∈ t.dealers → m.follows = false) →
      m.landed = m.values.length → H.l.n + 1 < 32 →
      (∃ rest, t.rounds.getD (H.l.n + 1 - 1) [] = .sum t.dealers [(false, m.waiting)] :: rest) →
      ∃ e, MShown t i c H e := by
  rintro x H c m ⟨-, -, -, -, hfit, -⟩ hc hfol hland h32 ⟨rest, hfl⟩
  have hw : m.waiting < 2 ^ 21 := plan_sum_small hfit hfl
  refine ⟨if i ∈ t.dealers then MoulinMajority.pack [(false, m.waiting)]
    (H.own.padded t i (H.l.n + 1) m.waiting fun j => (m.boarding (m.path 0)).getD j 0) else [], h32, fun m' hm' => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := shown_agrees hc hm'
  refine ⟨fun hd => f1.trans (hfol hd), by rw [f2, f3]; exact hland, by rw [f4]; exact hw, ?_⟩
  split_ifs with hd
  · rw [f4, f5 (hfol hd)]
  · rfl

theorem partyShowParty (hG : G.Ok) (s : Stage) (hl : s ≠ .committed) (bare : Bool) (t : MoulinMajority.Task G) (i : Party G)
    (hsh : t.attempts ≠ 0 → bare = false → s = .shows) :
    ShowParty (X := X) (partyRole X.K) (MRel s bare t i) (fun H => H.l.n + 1) t i (LinkRoundK s) MOut (MShown t i) where
  shown := fun H c m e he hq _ _ _ _ => ((he.2 m hq).2.2.2)
  round := party_round hG s hl bare t i hsh
  sums := fun k fs' ld s' y hb _ ho => party_sums k fs' ld s' y hb ho
  head := fun b H l l' y H' h => by
    have hn := sendHead_n X.toTables b ∅ false false .other H H' y l l' h
    exact ⟨by rw [hn.2], sendHead_own X.toTables b ∅ false false .other H H' y l l' h, by rw [hn.2, hn.1]⟩
  after := fun _ => rfl
  ready := party_ready s bare t i
end Refine.MoulinMajorityFull
