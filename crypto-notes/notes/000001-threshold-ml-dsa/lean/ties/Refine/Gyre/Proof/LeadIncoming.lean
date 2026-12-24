import Refine.Gyre.Proof.Conduct
import Refine.Gyre.Proof.LeadAside
import Refine.Gyre.Proof.LeadBook
import Refine.Gyre.Proof.LeadDealt
import Refine.Gyre.Proof.LeadParts
import Refine.Gyre.Proof.LeadSort
/-! # coordinator.rs: the replies of a round come in -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

/-- What the code does with the answers of a round. -/
def dispatch (c : Coordinator) (s : Slice (U32 × Str)) : Result (coordinator.Event × Coordinator) :=
  match c.stage with
  | .Dealing => Coordinator.dealt c s
  | .Answers => Coordinator.answered c s
  | .Products | .Folding | .Last => Coordinator.parts c s
  | .EchoView => do
    let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq c.task.kind task.Kind.Reshare
    let next ← if b then ok Stage.EchoUse else ok Stage.Ends
    Coordinator.echoes c s next
  | .Ends => Coordinator.ends c s
  | .Votes => Coordinator.relay c s message.VOTED .Seeds
  | .Seeds => conduct.Coordinator.replay c s
  | _ => conduct.Coordinator.in_use c s
theorem dispatch_done (hW : Words64) (hA : Answers O) {R} (hS : Simulates O R) {a} (h : Takes O c d a) (h1 : c.stage ≠ .Idle) (h2 : c.stage ≠ .Over) :
    dispatch c a ⦃ e c' => Done O (answerTo O d (said a.val)) e c' ⦄ := by
  have sh := h.prog.shape h.is h.starts.toFirm
  have md := h.is.mode
  have use := in_use_done hW hA h
  have sum (hs : Summing c.stage) (s : ∃ v g, d.plan = .sum v g ∧ v.length = d.sums.length) (m : mode c.stage = .running) :
      Coordinator.parts c a ⦃ e c' => Done O (answerTo O d (said a.val)) e c' ⦄ := by
    obtain ⟨v, g, e, -⟩ := s
    rw [answerTo, ← md, m, e]
    exact parts_done hW hA (announces hW hA) h hs e
  unfold dispatch
  cases hs : c.stage <;> rw [hs] at sh md <;> dsimp only
  case Idle => exact absurd hs h1
  case Over => exact absurd hs h2
  case Dealing => rw [answerTo, ← md]; exact dealt_done hW hA h hs
  case Answers => rw [answerTo, ← md]; exact answered_done hW hA h hs
  case Products => exact sum (.inl hs) sh.2.2 (by rw [hs]; rfl)
  case Folding => exact sum (.inr (.inl hs)) sh.2.2 (by rw [hs]; rfl)
  case Last => exact sum (.inr (.inr hs)) sh.2.2 (by rw [hs]; rfl)
  case Seeds => rw [answerTo, ← md]; exact replay_done hW hA hS h hs
  case Ends => obtain ⟨-, v, g, e⟩ := sh; rw [answerTo, ← md, show d.plan = _ from e]; exact ends_done hW hA h hs e
  case Votes =>
    rw [answerTo, ← md]
    have e : message.VOTED.val = 9 := by unfold message.VOTED; rfl
    have := relay_done hW hA h.is h.starts.toOpen (by rw [← md]; nofun) h.room.log a h.starts.ans
      (h.prog.kind h.is h.starts.toFirm (by simp [hs])) message.VOTED .Seeds id (fun x => ⟨_, _, _, _, by rw [e]; rfl⟩) (fun _ _ => trivial)
      ⟨nofun, nofun, fun h => nomatch h.1⟩
    rwa [e] at this
  case EchoView =>
    obtain ⟨l, k, e⟩ := sh
    have l : d.locked = false := l
    obtain ⟨p1, p2⟩ := h.prog.viewed hs e
    have go (next : Stage) (hP : (core c).At (node (d.enter H E k)) next) (hn : mode next = .running ∧ ¬ Summing next ∧
        ¬ (next = .EchoUse ∧ c.task.kind = .Sign)) : Coordinator.echoes c a next ⦃ e c' => Done O (answerTo O d (said a.val)) e c' ⦄ := by
      rw [answerTo, ← md, show d.plan = _ from e]
      dsimp only [mode, answerAt]
      rw [if_neg (fun q => by rw [l] at q; exact nomatch q.1)]
      exact echoes_done hW hA h (.inl hs) e (iff_of_true l hs) next hP hn
    rw [kind_eq, bind_tc_ok]
    by_cases q : c.task.kind = .Reshare
    · rw [if_pos (by rw [q]; rfl), bind_tc_ok]
      exact go _ (p1 q) ⟨rfl, nofun, fun z => by rw [q] at z; exact nomatch z.2⟩
    · rw [if_neg (by revert q; cases c.task.kind <;> simp [kindIdx]), bind_tc_ok]
      exact go _ (p2 q) ⟨rfl, nofun, fun z => nomatch z.1⟩
  all_goals exact use (by simp [hs])
/-- A locked batch waits for a message, and a disclosure may need the tags. -/
def Waits (d : Party.Lead) : Prop := d.mode matches .running ∧ d.locked ∧ (d.plan matches .ask _ ∨ d.plan matches .stop)
def Opens' (d : Party.Lead) : Prop := d.mode matches .seeds ∨ (d.mode matches .running ∧ ¬ d.locked ∧ d.plan matches .show ..)
def Short (d : Party.Lead) (n : ℕ) : Prop := (n < d.task.who.T ∨ Opens' d) ∧ d.lacking ≠ [] ∧ d.vouched.1 + 1 = d.log.length
theorem incoming_eq (d : Party.Lead) (r) : d.incoming O H E Ends decoder assemble r =
    if Waits d then (.ready, d) else if d.mode = .over then (.failed, d) else if d.side = .attest then d.attested O (arranged d r) else
    let s := d.sort O (arranged d r)
    if s.2.side = .again then answerTo O { s.2.name s.2.lacking with held := [], side := .none } (s.2.held.merge s.1 fun x y => x.1 < y.1)
    else if s.2.side = .none ∧ Short s.2 s.1.length then (.next, { s.2 with held := s.1, side := .attest }) else answerTo O s.2 s.1 := by
  unfold Party.Lead.incoming
  refine if_congr Iff.rfl rfl (if_congr (by cases d.mode <;> simp) rfl (if_congr (by cases d.side <;> simp) rfl ?_))
  unfold arranged
  dsimp only
  generalize d.sort O _ = s
  obtain ⟨a, y⟩ := s
  dsimp only
  by_cases q : y.side = .again
  · rw [if_neg (by rw [q]; simp), if_pos q, if_pos (by rw [q])]; rfl
  rw [if_neg q]
  by_cases q' : y.side = .none ∧ Short y a.length
  · rw [if_pos q', if_pos (by exact ⟨by rw [q'.1], q'.2⟩)]
  · rw [if_neg q', if_neg (by exact fun h => q' ⟨by have := h.1; revert this; cases y.side <;> simp, h.2⟩),
      if_neg (by revert q; cases y.side <;> simp)]; rfl
theorem stage_tests (hi : Mirrors c d) (s : Shape c.task (node d) c.stage) :
    (Waits d ↔ c.stage = .Idle) ∧ (d.mode = .over ↔ c.stage = .Over) ∧ (Opens' d ↔ c.stage = .Seeds ∨ c.stage = .Ends) := by
  unfold Waits Opens'
  rw [← hi.mode]
  revert s
  cases c.stage <;> simp only [Shape, node, mode] <;> intro s <;> (try casesm* _ ∧ _, _ ∨ _, ∃ _, _) <;> simp [*]
theorem needs_spec (hW : Words64) (hi : Mirrors c d) (n : Usize) (hv : d.vouched.1 < 2 ^ 57) : Coordinator.needs_signatures c n ⦃ b => b = true ↔
    (n.val < d.task.who.T ∨ c.stage = .Seeds ∨ c.stage = .Ends) ∧ d.lacking ≠ [] ∧ d.vouched.1 + 1 = d.log.length ⦄ := by
  unfold Coordinator.needs_signatures
  have := links_max hW
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ n.val < d.task.who.T ∨ c.stage = .Seeds ∨ c.stage = .Ends) ?_ fun b hb => ?_
  · have := hi.T
    simp only [lead_stage_eq, bind_tc_ok, decide_eq_true_eq]
    exact when_both (fun q => (spec_ok _).2 (iff_of_true rfl (.inl (by scalar_tac)))) fun q => when_both
      (fun q => (spec_ok _).2 (iff_of_true rfl (.inr (.inl q)))) fun q' => (spec_ok _).2 (by
        simp [q', show ¬ n.val < d.task.who.T by scalar_tac])
  rw [← hb, ← hi.lacking, ← hi.vouched.1, ← hi.length]
  refine when_both (fun q => spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b1 e1 => when_both (fun q1 => (spec_ok _).2 ?_) fun q1 =>
    spec_bind (Usize.add_spec (by rw [hi.vouched.1]; simp; omega)) fun i ei => (spec_ok _).2 ?_) fun q => (spec_ok _).2 (by simp [q])
  · simp_all [nats]
  · simp_all [nats, UScalar.eq_equiv]
theorem Keeps.flags {c' : Coordinator} (k : Keeps c c') : Summing c'.stage = Summing c.stage ∧ Asking c' = Asking c ∧ Past c' = Past c := by
  unfold Asking Past; rw [k.2, k.task]; exact ⟨rfl, rfl, rfl⟩
theorem incoming_done (hW : Words64) (hA : Answers O) {R} (hS : Simulates O R) (h : CInv O c d) (hr : Room d)
    (r : alloc.vec.Vec (U32 × Option Str)) (hb : ∀ a ∈ r.val, ∀ b ∈ a.2, b.val.length < 2 ^ 40) :
    Coordinator.incoming c r ⦃ e c' => Done O (d.incoming O H E Ends decoder assemble (heard r.val)) e c' ⦄ := by
  have f := h.tidy.toFirm
  obtain ⟨t1, t2, -⟩ := stage_tests h.is (h.prog.shape h.is f)
  have hb' : ∀ x ∈ heard r.val, ∀ b ∈ x.2, b.length < 2 ^ 40 := fun x hx b hb' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hb'
    simpa using hb a ha y hy
  generalize hs : d.incoming O H E Ends decoder assemble (heard r.val) = s
  rw [incoming_eq] at hs
  unfold Coordinator.incoming
  simp only [lead_stage_eq, lead_side_eq, bind_tc_ok, decide_eq_true_eq]
  refine when_both (fun q => ?_) fun q0 => ?_
  · rw [if_pos (t1.2 q)] at hs; exact (spec_ok _).2 (hs ▸ ⟨trivial, h⟩)
  rw [if_neg (mt t1.1 q0)] at hs
  refine when_both (fun q => ?_) fun q1 => ?_
  · rw [if_pos (t2.2 q)] at hs; exact (spec_ok _).2 (hs ▸ ⟨trivial, h⟩)
  have hm := mt t2.1 q1
  rw [if_neg hm] at hs
  refine spec_bind (arrange_spec h.is f r) fun r1 e1 => ?_
  rw [← e1] at hs
  have sd := h.is.side
  refine when_both (fun q => ?_) fun q2 => ?_
  · rw [q] at sd
    rw [if_pos (show d.side = .attest from sd.symm)] at hs
    exact hs ▸ attested_done hW hA h hr q1 sd.symm r1 (by rw [e1, arranged, List.length_map, Party.Lead.served, ← sd]; simp [side])
  have na : d.side ≠ .attest := by rw [← sd]; revert q2; cases c.side <;> simp [side]
  rw [if_neg na] at hs
  dsimp only at hs
  refine spec_bind (sort_spec hW hA h.is f r1 (by rw [e1, arranged_fst]; exact (served_members f na).1)) ?_
  rintro ⟨a, c1⟩ ⟨ea, m, k⟩
  have n := (sorted_by (O := O) d (heard r1.val)).noted
  have p1 := h.prog.keeps k n.node
  obtain ⟨g1, g2, g3⟩ := k.flags
  have s1 : (d.sort O (heard r1.val)).2.side = d.side := by rw [n.rest]
  have back (x : Coordinator) (y) (s : alloc.vec.Vec (U32 × Str)) (t : Takes O x y s.deref) (kx : Keeps c x) :
      dispatch x s.deref ⦃ e c' => Done O (answerTo O y (said s.val)) e c' ⦄ := by
    have := dispatch_done hW hA hS t (kx.2 ▸ q0) (kx.2 ▸ q1)
    rwa [deref_val] at this
  refine when_both (fun q => ?_) fun q3 => ?_
  · have ag : d.side = .again := by rw [← s1, ← m.side, q]; rfl
    obtain ⟨a1, a2, a3, a4⟩ := h.tidy.rejoined hm ag hb'
    rw [← e1, ← ea] at a1 a4
    rw [← e1] at a2 a3
    refine spec_bind (rejoin_spec hW m a3 a a1 a2) ?_
    rintro ⟨a', c2⟩ ⟨e2, m2, k2⟩
    obtain ⟨j1, j2, j3⟩ := (k.trans k2).flags
    have := back c2 _ a' ⟨m2, by rw [deref_val, e2, j1, j2, j3]; exact a4, p1.keeps k2 rfl, ((hr.noted n).noted (noted_name _ _) :)⟩ (k.trans k2)
    rw [if_pos (s1.trans ag), ← ea, ← e2] at hs
    rw [hs] at this
    revert this
    unfold dispatch
    rcases c2 with ⟨_, _, st, _⟩
    cases st <;> exact id
  have no : d.side = .none := by
    rw [← s1, ← m.side] at na ⊢
    revert na q3; cases c1.side <;> simp [side]
  rw [if_neg (by rw [s1, no]; nofun)] at hs
  obtain ⟨a1, a2⟩ := h.tidy.sorted hm no hb' fun e1 e2 k e3 => q0 (t1.1 (by unfold Waits; rw [e1, e3]; exact ⟨rfl, e2, .inl rfl⟩))
  rw [← e1] at a1 a2
  obtain ⟨-, -, t4⟩ := stage_tests m (p1.shape m a1.toFirm)
  have t : Takes O c1 _ a.deref := ⟨m, by rw [deref_val, ea, g1, g2, g3]; exact a1, p1, hr.noted n⟩
  have la : (alloc.vec.Vec.len a).val = (d.sort O (heard r1.val)).1.length := by rw [← ea]; simp [said]
  refine spec_bind (needs_spec hW m _ (a1.tagged.elim (fun e => by omega) fun ⟨e, he, _⟩ =>
    (List.getElem?_eq_some_iff.1 he).1.trans t.room.log)) fun b eb => ?_
  rw [la, ← t4] at eb
  refine when_both (fun q => ?_) fun q => ?_
  · rw [if_pos ⟨s1.trans no, eb.1 q⟩] at hs
    exact (spec_ok _).2 (hs ▸ ⟨trivial, { m with side := rfl, held := ea }, (g1 ▸ g2 ▸ g3 ▸ a2 (eb.1 q).2.1 (eb.1 q).2.2 :), p1⟩)
  · have := back c1 _ a t k
    rw [if_neg (fun h => q (eb.2 h.2)), ← ea] at hs
    rw [hs] at this
    revert this
    unfold dispatch
    cases c1.stage <;> exact id
/-- At most 64 attempts are left. While the coordinator runs and is locked, none is left if the plan stops, and some are if it asks. -/
theorem left_done (h : CInv O c d) : conduct.Coordinator.attempts_left c ⦃ n => n.val ≤ 64 ∧ (d.mode = .running → d.locked = true →
    (d.plan = .stop → n.val = 0) ∧ ∀ k, d.plan = .ask k → 0 < n.val) ⦄ := by
  refine spec_mono (left_spec h.is.attempts) fun n e => ⟨by have := h.is.attempts.2; rw [e]; simp [Core.rest, core]; omega, fun m l => ?_⟩
  have idle (q : Waits d) : Rest c.task.form d.task (core c).rest none d.plan := by
    have p := h.prog
    rw [Prog, (stage_tests h.is (h.prog.shape h.is h.tidy.toFirm)).1.1 q] at p
    exact p.2.2.2
  rw [e]
  refine ⟨fun s => by_contra fun z => ?_, fun k s => List.length_pos_iff.2 fun z => ?_⟩
  · obtain ⟨k, ek, -⟩ := (idle ⟨by rw [m], l, .inr (by rw [s])⟩).ask fun q => z (by rw [q]; rfl)
    cases s.symm.trans ek
  · cases (Rest.nil (z ▸ idle ⟨by rw [m], l, .inl (by rw [s])⟩)).symm.trans s
/-- The invariant at the name that the book holds. -/
def Leading (O : Party.Oracles) (c : Coordinator) (d : Party.Lead) : Prop := CInv (ofRecord := ⟨c.book.record, c.book.f⟩) O c d
theorem CInv.leading (h : CInv O c d) : Leading O c d := by
  have e := h.is.record.1
  obtain ⟨r, f⟩ := ofRecord
  obtain rfl : c.book.record = r := e.1
  obtain rfl : c.book.f = f := e.2
  exact h
omit ofRecord in
theorem coordinates (hW : Words64) (hA : Answers O) (hM : Members O) : Coordinates O := by
  obtain ⟨_, hS⟩ := hM
  refine ⟨decoder, decoder_decodes, Leading O, fun task m b hellos ht => ?_, fun c _ h => ?_, fun c d b h => ?_, fun c _ h hr => ?_,
    fun c _ r h hr hb => ?_, fun c _ m p a h hr hl => ?_, fun c _ h => ?_, fun c _ h _ => ?_, fun c _ r h hr => ?_,
    fun task m b hellos ht => ?_, fun c _ h hr => ⟨fun r hb => ?_, fun m p a hl => ?_⟩⟩
  · exact spec_mono (new_done (ofRecord := ⟨b.record, b.f⟩) hW hA task m b hellos ht ⟨rfl, rfl⟩) fun r q => ⟨fun e => by
      have := q.1 e
      generalize Party.lead _ _ _ _ = w at this
      cases this with
      | some p => exact .some (CInv.leading (ofRecord := ⟨b.record, b.f⟩) p)
      | none => exact .none, q.2⟩
  all_goals try letI : OfRecord := ⟨c.book.record, c.book.f⟩
  all_goals try replace h : CInv O c _ := h
  · exact ⟨h.is.book, h.tidy.fits, by rw [h.is.record.2, h.is.task.who]; rfl, rfl⟩
  · have m := h.is; have t := h.tidy; have p := h.prog
    have n : c.book.lied.val.length = d.task.who.keys.length := (congrArg List.length m.lied).trans t.fits.1
    have own : Beside c.book c.book := ⟨rfl, rfl, by rw [n, m.book]; exact t.fits⟩
    have f : c.book.f.val = d.task.who.f := by rw [m.record.2, m.task.who]; rfl
    unfold Coordinator.merge
    refine spec_bind (books.2 c.book b) fun ⟨ok, r⟩ q => (spec_ok _).2 ⟨fun hb => ?_, fun hb => ?_⟩
    swap
    · obtain ⟨rfl, rfl⟩ := q.2 fun s => hb s.2
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hr, e⟩ := q.1 ⟨own, hb⟩
    refine ⟨rfl, hr, ?_⟩
    rw [m.book, f] at e
    rw [← e]
    have bf := hr.2.1.trans m.record.2
    letI : OfRecord := ⟨r.record, r.f⟩
    show CInv O { c with book := r } { d with book := book r }
    exact ⟨{ m with book := rfl, record := ⟨⟨rfl, rfl⟩, bf⟩ }, ⟨{ t.toFirm with fits := n ▸ hr.2.2 }, t.live⟩, p⟩
  · exact outgoing_spec hW h hr
  · exact spec_mono (incoming_done hW hA hS h hr r hb) fun _ q => ⟨q.1, q.2.leading⟩
  · exact spec_mono (lead_sign_spec hW hA h hr m p a hl) fun _ q => ⟨q.1, q.2.leading⟩
  · exact left_done h
  · exact lead_gifts_spec hW hA h.is h.tidy.toFirm
  · exact lead_erasure_spec hW h.is h.tidy.toFirm r hr
  · refine spec_mono (new_done (ofRecord := ⟨b.record, b.f⟩) hW hA task m b hellos ht ⟨rfl, rfl⟩) fun r q => ?_
    rintro c rfl
    have := q.1 (by_contra fun n => nomatch q.2 n)
    generalize Party.lead _ _ _ _ = w at this
    cases this with | some p => exact (Mirrors.record (ofRecord := ⟨b.record, b.f⟩) (CInv.is (ofRecord := ⟨b.record, b.f⟩) p)).1
  · exact spec_mono (incoming_done hW hA hS h hr r hb) fun _ q => q.2.is.record.1
  · exact spec_mono (lead_sign_spec hW hA h hr m p a hl) fun _ q => q.2.is.record.1
end Refine.Gyre
