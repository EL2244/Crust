import Refine.FrazilRobust.Proof.Safe.Served.Sheets
import Refine.FrazilRobust.Proof.Safe.Served.Dead
import Refine.SeedEngineFirm.Proof.Mirror
import Refine.SeedEngineFirm.Proof.Party
import Refine.FrazilRobust.Proof.Items.Source
import Refine.FrazilRobust.Proof.Case.Origin
/-! # The basic rows of a dead batch -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open seed_engine.firm.dispute (Basic)
open seed_engine.store (Data)
open Refine.SeedEngineFirm.Proof.Sheet
variable {t : Terms} {s : items.Source} {L : Layout} {G : Plan} {j n : ℕ} {u : Sheet}

/-- The claim on a row has the form that the row reads. -/
def RowOk (m : ℕ) (row : Basic) (x : Option Data) : Prop := match row with
  | .Join => ∀ d ∈ x, ∃ v, AreRows m .K 1 d v
  | .Word r => (r = .K ∨ r = .L 22#usize) ∧ ∀ d ∈ x, ∃ v, AreRows m r 1 d v
  | .Lane .. => True
  | .Carried r _ => ∃ n, r = .Z n
theorem tally_one (B : BatchPlan t s L G) : ∃ c, SeedEngineFirm.tallies G = [c] ∧ TallyOk G c :=
  let ⟨c, e, _⟩ := (B.ok.1.batch B.ok.2.1).tally; ⟨c, e, B.ok.1.tallies.2 c (by simp [e])⟩
/-- The tally of a batch has tests in K and over 2^22 alone. -/
theorem tally_rings (B : BatchPlan t s L G) : (ringsOf G 0).Sublist [.K, .L 22#usize] := by
  obtain ⟨c, e, ok⟩ := tally_one B
  have sub := ok.rings.2
  rw [B.bits.1, show Build.word 22 = 22#usize from UScalar.eq_of_val_eq SeedEngineFirm.Dispute.Two.word22] at sub
  have all : ∀ r ∈ c.tests.val.map (·.ring), r ≠ .F ∧ r ≠ .P26 := fun r m => by
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    obtain ⟨w, lt, q, -⟩ := test_wire (ok.tests a ma)
    have := B.rings _ (List.getElem_mem lt)
    rw [Batch.Proof.node_eq lt, q] at this
    rcases this with k | k | ⟨_, k⟩ | k <;> simp [k]
  rw [ringsOf, e, List.getElem!_cons_zero, ← List.filter_eq_self.2 fun r m => decide_eq_true (all r m)]
  simpa using sub.filter fun r => r ≠ .F ∧ r ≠ .P26
theorem rows_or {m c ring} (d : Data) (h : ring = .Bit ∨ ring = .K ∨ (∃ n, ring = .Z n) ∨ ring = .L 22#usize) :
    (∃ v, AreRows m ring c d v) ∨ ¬ SeedEngineFirm.Sized m ring c d := by
  refine (Classical.em _).imp_left fun k => ?_
  rcases h with rfl | rfl | ⟨_, rfl⟩ | rfl <;> cases d <;> simp only [SeedEngineFirm.Sized, reduceCtorEq, false_and, or_self, true_and] at k
  exacts [⟨_, _, rfl, k, rfl⟩, ⟨.k _, ⟨rfl, k, rfl⟩, nofun⟩, ⟨_, _, rfl, k, rfl⟩]
theorem one_row {ring v} (h : ring = .K ∧ v.ks.length ≤ 1 ∨ ring = .L 22#usize ∧ (v.ls 22).length ≤ 1) (y) :
    entries ((plainRows ring v y).getD y) ≤ entries y + 1 := by
  obtain ⟨rfl, k⟩ | ⟨rfl, k⟩ := h
  · have := (shelfK.count y (rowsOn y.k v.ks)).1
    rw [(size_rows ..).1] at this
    show entries { y with k := _ } ≤ _
    omega
  · have := (shelfB.count y (rowsOn y.b (v.ls 22))).1
    rw [(size_rows ..).1] at this
    rw [plainRows, if_pos (by simp)]
    show entries { y with b := _ } ≤ _
    omega

variable [X : Ext] {aes : Cipher} (O : Outside aes)
include O
theorem last_sure (B : BatchPlan t s L G) : Sure (ask (seed_engine.firm.lanes.Plan.last_tally G)) fun x => 0 < x.1.val ∧ x.2.val = ringsOf G 0 := by
  obtain ⟨c, e, ok⟩ := tally_one B
  refine .ask (spec_mono ((SeedEngineFirm.Proof.named_holds O.1.words).2.2.1 G B.ok.1.laid (by simp [e])) ?_)
  rintro ⟨r, l⟩ ⟨rfl, b⟩
  exact ⟨by simpa [e] using Nat.lt_of_succ_le ok.rounds.1, b⟩
theorem before_sure (B : BatchPlan t s L G) (views) : Sure (beforeCommit G views) (·.length = 64) :=
  (last_sure O B).bind fun x h => (Sure.demand h.1).bind fun _ _ => .pure (by cases views[x.1.val - 1]? <;> simp [zeros])
theorem rowIn_ends (B : BatchPlan t s L G) (b : Bytes) : Ends (rowIn s G b) fun row => match row with
    | .Join => (b.getD 0 0).val = 0
    | .Word r => (b.getD 0 0).val = 1 ∧ number ((b.drop 1).take 4) < (ringsOf G 0).length ∧ r = (ringsOf G 0)[number ((b.drop 1).take 4)]!
    | .Lane .. => True
    | .Carried r _ => r = .Z 22#usize := by
  refine (Ends.test _ _).bind fun _ _ => (last_sure O B).ends.bind fun x h => .ite (fun k => .pure k.1) fun _ => .ite
    (fun k => .pure ⟨k.1, h.2 ▸ k.2.1, by rw [h.2]⟩) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => .pure rfl) fun _ => .refuse _
  refine (Ends.ask (spec_mono ((SeedEngineFirm.Proof.named_holds O.1.words).1 G _ _ B.ok.1.toFramed) fun _ _ => trivial)).bind fun y _ => .plainly fun a e => ?_
  cases q : y.filter (·.2.2 = none) <;> rw [q] at e <;> cases e
  trivial
variable (B : BatchPlan t s L G) (h : Sheeted t j n u) (hn : n < 2 ^ 20)
include B h hn
theorem word_ends {k : Option Keys} (hk : ∀ a ∈ k, SeedEngineFirm.Seeded a ∧ a.terms = t) {ring x} (hr : ring = .K ∨ ring = .L 22#usize)
    (hx : ∀ d ∈ x, ∃ v, AreRows (degreeOf t) ring 1 d v) (rid round g U rings) :
    Ends (changed (Sheet.word u k (rid, round, g) (U, rings, ring) x)) (Sheeted t j (n + 200)) := by
  obtain ⟨p, hp, rfl, e2, a, b⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, ∀ d ∈ x, AreRows (degreeOf p.terms) ring 1 d v := by
    cases x with
    | none => exact ⟨.none, nofun⟩
    | some d => exact (hx d rfl).imp fun v q _ e => by cases e; exact q
  refine .changed (spec_mono (SeedEngineFirm.Proof.wordRows_holds O.1.words _ aes O.1.cipher u p k rid g round U rings ring x v hp
    ⟨B.ok.2.2.1 ▸ B.ok.1.terms, by omega, by omega⟩ hk hv) ?_)
  rintro ⟨r, s'⟩ q rfl
  dsimp only [uncurry'] at q
  split at q
  swap; · cases q.1
  rename_i c
  refine added q ⟨rfl, e2⟩ ?_ (by have := c.2.2.2.1; simp [List.length_flatMap]; omega)
  rcases k with _ | k <;> rcases x with _ | d <;> simp only [Option.bind_none, Option.bind_some, Option.getD_none] <;> try omega
  all_goals refine (one_row ?_ _).trans (by omega)
  · rcases hr with rfl | rfl
    · obtain ⟨l, -, rfl, e⟩ := (hv d rfl).1.k (hv d rfl).2
      exact .inl ⟨rfl, by simp [Batch.Vec.neg, Batch.Vec.ks, elsK, e]⟩
    · obtain ⟨l, -, e, rfl⟩ := hv d rfl
      exact .inr ⟨rfl, by simp [Batch.Vec.neg, Batch.Vec.ls, e]⟩
  · rcases hr with rfl | rfl
    · exact .inl ⟨rfl, by simp [weighedWord, narrowed, wholeOf, Batch.Vec.scale, Batch.Vec.ks]⟩
    · exact .inr ⟨rfl, by simp [weighedWord, narrowed, wholeOf, Batch.Vec.scale, Batch.Vec.ls]⟩
theorem value_ends {ring} (hr : ring = .Bit ∨ ring = .K ∨ (∃ n, ring = .Z n) ∨ ring = .L 22#usize) (x) :
    Ends (valueRow G ring x u) (Sheeted t j (n + 200)) := by
  have ht : Valid t := B.ok.2.2.1 ▸ B.ok.1.terms
  have plain (d) := (plain_ends O.1.words ht h (c := 1) (by omega) (rows_or d hr)).mono fun _ k => k.mono (show _ ≤ n + 200 by omega)
  refine (Ends.plainly (Q := fun _ => True) fun _ _ => trivial).bind fun d _ => ?_
  split
  swap; · exact plain d
  refine (last_sure O B).ends.bind fun y _ => ?_
  split
  swap; · exact plain d
  exact (Ends.ask (spec_mono ((SeedEngineFirm.onFirm_holds O.1.words G B.ok.1).2.1 _) fun _ _ => trivial)).bind fun _ _ =>
    (lowered_ends O.1.words ht h (c := 1) (by omega) ..).mono fun _ k => k.mono (by omega)
theorem row_ends' {k : Option Keys} (hk : ∀ a ∈ k, SeedEngineFirm.Seeded a ∧ a.terms = t) (last) {row x} (hx : RowOk (degreeOf t) row x) :
    Ends (basicRow k s G last row x u) (Sheeted t j (n + 200)) := by
  refine (last_sure O B).ends.bind fun y _ => ?_
  cases row with
  | Join => exact word_ends O B h hn hk (.inl rfl) hx ..
  | Word r => exact word_ends O B h hn hk hx.1 hx.2 ..
  | Carried r _ => exact value_ends O B h hn (.inr (.inr (.inl hx))) x
  | Lane w i =>
    refine (Ends.ask ((SeedEngineFirm.Proof.named_holds O.1.words).1 G w i B.ok.1.toFramed)).bind fun y e =>
      (Ends.plainly (Q := (y = some ·)) fun a q => by cases y <;> cases q; rfl).bind fun a q => value_ends O B h hn ?_ x
    dsimp only at e
    rw [q] at e
    split at e
    swap; · cases e
    have := B.rings _ (List.getElem_mem ‹_ ∧ _›.1)
    rw [Batch.Proof.node_eq ‹_ ∧ _›.1] at this
    split at e
    · cases e; exact this
    · split at e <;> cases e; exact .inl rfl
    · cases e; exact this
    · cases e
omit h hn
theorem basic_ends {g} (hs : IsSource g s) (hj : j < 32) (last) {row claim} (hx : RowOk (degreeOf t) row (some claim)) :
    Ends (basicShadow t j s G last row claim) (Cased t j) := by
  refine (new_ends O.1.words hj none).bind fun u h => ?_
  have rest (x) (hx : RowOk (degreeOf t) row (some x)) : Ends (basicRow none s G last row (some x) u >>= fun sheet =>
      pure (headOf 6 s ++ askBytes row ++ (if ∃ r, row = .Word r then bytes last.val else []) ++ originOf G row, sheet)) (Cased t j) := by
    refine (row_ends' O B h (by omega) (k := none) (fun _ => nofun) last hx).bind fun u k =>
      .pure ⟨?_, k.shadowed (c := 0) (B.ok.2.2.1 ▸ B.ok.1.terms) (by omega)⟩
    have := IsSource.bytes_length hs
    have := Parts.origin_le G row
    cases row <;> simp [headOf, askBytes, *] <;> omega
  refine .ite (fun _ => Ends.bind (.pure hx) rest) fun c => Ends.bind ?_ rest
  have free : ∀ d, (∀ l, claim ≠ .K l) → RowOk (degreeOf t) row (some d) := fun d n => by
    cases row with
    | Join => obtain ⟨v, a, b⟩ := hx _ rfl; obtain ⟨l, e, -⟩ := a.k b; exact (n l e).elim
    | Word r => exact (c ⟨r, rfl⟩).elim
    | _ => exact hx
  unfold negated
  split
  · exact .pure (free _ nofun)
  · exact .ite (fun _ => .pure (free _ nofun)) fun _ => .map ((Ends.each (R := fun _ _ => True) _ fun y _ =>
      .ask (spec_mono (SeedEngine.Polys.lam_minus _ y 32#usize (by simp)) fun _ _ => trivial)).mono fun _ _ => free _ nofun)
  · exact .pure hx

end Refine.FrazilRobust.Proof.Served
