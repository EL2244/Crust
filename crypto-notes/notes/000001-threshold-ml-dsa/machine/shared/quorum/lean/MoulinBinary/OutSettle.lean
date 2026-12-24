import MoulinBinary.SettleStmt
import MoulinBinary.OutEnd
import Coordinator.STop
import Coordinator.SBytes
/-! A phase and the dispute on its claim, on machine code. -/
namespace Threshold.Moulin.Out.S
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
variable {ι ι' ε τ : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {R J : Coordinator} {ask : Lang.Proc} {x : Runner} {w : World Store}
  {c : Docket × Octets} {m m' : Nat → Machine XQ Store}

theorem run_wide (O : Oracle) (x : Runner) (s : Stage τ) (p : Lang.Proc) (a b : Bytes) : ∃ r z f,
    Gives O (s.run p a b) (r, { s with phaseCoord := z, flag := s.flag || f }) ∧ (Mimic O x p → Upto (2 ^ 31) s.phaseCoord.1 ∧ Upto (2 ^ 31) s.phaseCoord.2 →
      Upto (2 ^ 32) a → Upto (2 ^ 32) b → (s.flag || f) = true ∨
        Gives O (s.run p a b [] [] x) (r, { s with phaseCoord := z, flag := s.flag || f }) ∧ Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2) := by
  refine ⟨_, _, _, (events_gives O p _).map _, fun hp hs ha hb => ?_⟩
  have six := six_upto (Nat.le_refl _) ⟨hs.1.mono (by decide), hs.2.mono (by decide)⟩ ha hb .nil .nil
  have ct := cut_trace (O := O) (ins := [s.phaseCoord.1, s.phaseCoord.2, a, b, [], []]) (hp.1.body .make).1 (hp.1.body .make).2
  have wd := words_trace (O := O) (hp.1.head .make).1 (hp.1.head .make).2.1 (hp.1.body .make).1 fun v q =>
    ⟨Nat.lt_of_le_of_lt (six v q).1 (by decide), (six v q).2⟩
  refine (hp.2 s.phaseCoord a b [] [] six).imp (fun f => by rw [decide_eq_true f, Bool.or_true]) fun ⟨u, g, e1, e2, e3⟩ => ⟨?_, kept_upto hs fun z q =>
    ⟨⟨Nat.le_trans (Nat.le_of_eq (ct _ q).1) hs.1.1, (wd _ q).1⟩, Nat.le_trans (Nat.le_of_eq (ct _ q).2) hs.2.1, (wd _ q).2⟩⟩
  have := g.map fun l => (heard l, ({ s with phaseCoord := (stored l).getD s.phaseCoord, flag := s.flag || decide (wrong l) } : Stage τ))
  rwa [e1, e2, e3] at this
theorem charge_upto (a : Octets) {y : Bytes} (h : Upto (2 ^ 31) y) : Upto (2 ^ 32) (charge c a.nat y) := by
  refine ⟨?_, charge_nat (c := c) (a := a) h.2 ▸ st_isBytes_nat _⟩
  have := h.1
  simp only [charge, Terms.cut, List.length_append, List.length_cons, List.length_take, List.length_nil]
  omega
theorem sue_apes (hR : Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) (hA : Mimic O x ask)
    (hJ : Mimic O x J.open ∧ Mimic O x J.take ∧ Mimic O x J.next ∧ Mimic O x J.call) (hN : (W c.1.d).N ≤ 256) (hf : Upto (2 ^ 31) c.2.nat)
    (h : Apes O (fun y : PartySlots => ∀ k, Slim (y k)) (c.1.serve m) (c.1.serve m'))
    (h' : ∀ p a, ∃ r, Gives O (answerOn m' W w p a) r ∧ (Upto (2 ^ 31) a → r.2.2 = true ∨ Gives O (answerOn m W w p a) r ∧ Upto (2 ^ 31) r.1))
    (s : Stage Suit) (y : Move) :
    Goes O (fun z : Suit => ∀ k, Slim (z.1 k)) s y.Brief (sue R J ask W c w m x s y) (sue R J ask W c w m' Lang.Proc.events s y) := by
  have go := move_apes (J := fun z : Suit => ∀ k, Slim (z.1 k)) (hon := fun k => Honest W (c.1.who k))
    (sv := fun z k a => (c.1.serve m z.1 k a).map fun r => (r.1, (r.2.1, z.2), r.2.2))
    (sv' := fun z k a => (c.1.serve m' z.1 k a).map fun r => (r.1, (r.2.1, z.2), r.2.2)) hR
    (Nat.le_trans (Nat.min_le_right c.1.S.length 128) (by decide)) (fun z k a => let ⟨_, u, v⟩ := h z.1 k a
      ⟨_, u.map _, fun j l => (v j l).imp_right fun e => ⟨e.1.map _, e.2⟩⟩) s y
  unfold sue
  dsimp only
  split
  · exact sit_apes hJ.2 hN (fun _ p a => let ⟨r, u, v⟩ := h' p a; ⟨r, u, fun _ => v⟩) s y
  split
  case h_2 => exact go
  next k a =>
  split
  · exact go
  obtain ⟨r, z, f, g, t⟩ := run_apes O x s ask [a.nat.getD 0 0 % 128, a.nat.getD 1 0 % 128, a.nat.getD 2 0 % 6] [] [] []
  obtain ⟨r', z', f', g', t'⟩ := run_wide O x (⟨(.replicate (2 ^ 20) 0, []), (s.side.1, some (a.nat, r, s.phaseCoord)), fun _ => [],
    (List.range (W c.1.d).N).filter fun k => Honest W (c.1.d, k), s.flag || f, [], 0, 0⟩ : Stage Suit) J.open (charge c a.nat r) c.2.nat
  refine ⟨none, _, g.bind (g'.map _), fun e => by simp only [e, Bool.true_or], fun j _ => ?_⟩
  rcases t hA j.2.1 ((Upto.cons (by omega) (Upto.cons (by omega) (Upto.cons (by omega) (Upto.nil (n := 0))))).mono (by decide)) .nil .nil .nil with e | e
  · exact .inl (by simp only [e, Bool.true_or])
  · exact (t' hJ.1 ⟨.zeros (by decide), .nil⟩ (charge_upto a e.2.1) (hf.mono (by decide))).imp_right fun v =>
      ⟨e.1.bind (v.1.map _), j.1, v.2, fun _ _ q => absurd q List.not_mem_nil⟩
attribute [local irreducible] hearAt
theorem last_equal (s : Stage Suit) : Equal O ((restS code W c w s).map fun y => decide (LostS W c w y))
    ((restS (fun e => opened (code e)) W c w s).map fun y => decide (LostS W c w y)) :=
  Equal.map ((hear_equal ..).bind fun _ => (hear_equal ..).bind fun _ => (hear_equal ..).map _) _
theorem last_one {s : Stage Suit} (f : s.flag = true) :
    1 ≤ (Orc.under O ((restS (fun e => opened (code e)) W c w s).map fun y => decide (LostS W c w y))).E ind :=
  (last_equal s).one (Always.map (Always.bind (Always.triv.mono fun _ _ => Always.bind (Always.triv.mono fun _ _ =>
    Always.map (Always.triv.mono fun _ _ => decide_eq_true (.inl f))))))
theorem settles_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) (hE : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], ∃ e, phaseEntry e = p)
    {red} (g : Settles (fun e => opened (code e)) R J ask red) : SettlesOn B code D phaseEntry R J ask (reduceOn tr (noDocket, []) red) := by
  refine bounded_on hB hT hD hN _ g (fun O W c w X x P hW hw hX hx hs hP => ?_) fun O W c w _ f => ?_
  all_goals simp only [unsettled_eq, playS, bind_map', bind_bind, map_bind']
  · have k : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], Mimic O x p := fun p m => (hE p m).elim fun e q => q ▸ hx e
    simp only [List.forall_mem_cons] at k hs
    obtain ⟨a, b, d, e, f, g, i, j, k, -⟩ := k
    exact opening_le (sue_apes ⟨b, d, e⟩ f ⟨g, i, j, k⟩ (Nat.le_trans (hW _).2.2.2.1 (by decide)) hs.1
      (serve_apes hB hT hX _ (hs.2 _ (.tail _ (.head _)))) (answer_apes hB hT hX hw)) (fun r _ => (last_equal r.2).le) (fun _ => last_one) hP a
      (partySlots_slim hw) hs.2
  · exact opening_one (fun _ => last_one) f _
end Threshold.Moulin.Out.S
namespace Threshold.Moulin.On
open Lang Processor Out JCode
noncomputable def reductionE := reduceOn (shows JCode.entry) (noDocket, []) (reduceG S.tailS S.finS (fun e => opened (JCode.entry e)) fits)
/-- **A claim of a phase is settled without harm to honest parties, with parties and coordinator on machine code.** -/
theorem settles : SettlesOn (moulin JCode.entry) JCode.entry (phaseCoord phaseEntry) phaseEntry coordinator disputeCoord JCode.claims reductionE :=
  S.settles_on (fun i => (carried i).1) tidy (fun i => (coordinator_carried i).1) phaseEntry_tidy (by
      simp only [List.forall_mem_cons]
      exact ⟨⟨.r_open, rfl⟩, ⟨.r_take, rfl⟩, ⟨.r_next, rfl⟩, ⟨.r_call, rfl⟩, ⟨.r_claim, rfl⟩, ⟨.h_open, rfl⟩, ⟨.h_take, rfl⟩, ⟨.h_next, rfl⟩,
        ⟨.h_call, rfl⟩, nofun⟩)
    (S.settles_of (refines_opened (room_eq ▸ JPf.refines)) (laid_opened laid) RPf.serves_keep F.firsts F.found S.bytewise JPf.sits)
end Threshold.Moulin.On
