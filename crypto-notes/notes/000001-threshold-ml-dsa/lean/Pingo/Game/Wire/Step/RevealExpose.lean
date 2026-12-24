import Pingo.Game.Wire.Step.RevealExposeOpens

/-! # Pingo: the state of a signer opens -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger Expose
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ}

theorem Expose.idle (g : Table Γ) (l : List Bytes) : L.Idle g ((l.map fun y => ⟨.fips y, hashOn g y⟩) ++ L) :=
  ⟨_, rfl, fun e m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact ⟨nofun, fun _ _ q => by cases q; rfl⟩⟩
/-- The call that opens the state, and the values that are set after it. -/
theorem Expose.opening {p r} (R : Ripe J X s p) (K : J.Known X h s L) (H : X.Held h s L) (nb : ¬ Broken X.C s L)
    (S : ShutBut X.C s J.ct p) (c : Closes J X s L p r) {d} (hd : d = s.book.cm J.pid J.b p) :
    X.Tri (do
      let (sd, pad) ← M.inner X.C X.p.key X.part (.opens J.ct p (r.map (J.msg, ·)))
      M.program (.digest (.commit J.pid J.b (J.Y.S p) sd)) d
      (List.finRange _).forM fun k => if k < J.Y.size then M.program (.pad J.pid J.b (J.Y.S p) sd k) (pad k) else pure ()
      M.change fun s => { s with opened := fun c l => s.opened c l ∨ (c, l) = (J.ct, p) }) s L fun _ s' L' =>
      X.Held h s' L' ∧ Shut X.C s' ∧ Change X.C (J.opens p) s L h s' L' h := by
  subst hd
  obtain ⟨l, e⟩ := yields (p := p) (r := r) K H R.place L
  have run := M.run_straight (part := X.part) (key := X.p.key) X.g L (R.allowed K H c) trivial
  rw [e, PMF.pure_map] at run
  refine .after run (.after (M.run_program ..) ?_)
  obtain ⟨t, e, pads, rest⟩ := programs_run (g := X.g) (L := (l.map fun y => ⟨.fips y, hashOn X.g y⟩) ++ L)
    (s := { after J X s p r s.book.table with book := { s.book with table := (update s.book.table (.other (.digest
      (.commit J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p)))) (some (s.book.cm J.pid J.b p))) } })
    (List.finRange _) (· < J.Y.size) (fun k => .pad J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p) k) (s.truth.pad J.pid J.b p)
    fun _ _ _ _ e => (Other.pad.inj e).2.2.2.2
  refine .after e (.change (held_after R K H nb S c (idle _ l) (t := t) ((rest _ (by simp)).trans 
    (@update_self _ _ (fun _ _ => propDecidable _) _ _ _))
    (fun k hk => pads k (List.mem_finRange k) hk) fun z n n' => (rest z fun k _ => n' k).trans 
      (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ n _ _)))

theorem Job.expose (hc : Calls) (hu : Unmoved) (K : J.Known X h s L) (H : X.Held h s L) {p : Place Γ}
    (pl : s.ledger.place J.ct = some (J.pid, J.b, J.Y)) (S : ShutBut X.C s J.ct p) :
    X.Tri (M.expose X.C X.p.key X.part J.Y J.pid J.ct J.b J.msg p) s L fun _ s' L' =>
      X.Held h s' L' ∧ Shut X.C s' ∧ Change X.C (J.opens p) s L h s' L' h := by
  refine .unbroken (fun nb => ?_) (.expose ..)
  unfold M.expose
  refine .book_seq (tri_ite (fun ⟨rp, no, gt⟩ => ?_) fun n => .pure ⟨H, fun c j rp gt => ?_, .grow H.lawful List.suffix_rfl⟩)
  · have R : Ripe J X s p := ⟨pl, rp, no, gt⟩
    have st (r : Option Cells) : Steady (do
        let (sd, pad) ← M.inner X.C X.p.key X.part (.opens J.ct p (r.map (J.msg, ·)))
        M.program (.digest (.commit J.pid J.b (J.Y.S p) sd)) (s.book.cm J.pid J.b p)
        (List.finRange _).forM fun k => if k < J.Y.size then M.program (.pad J.pid J.b (J.Y.S p) sd k) (pad k) else pure ()
        M.change fun s => { s with opened := fun c l => s.opened c l ∨ (c, l) = (J.ct, p) }) :=
      .seq (.inner ..) fun _ => .seq (.program ..) fun _ => .seq (.fors (fun _ => inferInstance) _) fun _ => .change _
    refine (Expose.closing hc hu K H nb pl rp gt).seq (fun r s' L' ⟨H', q, c⟩ => .unbroken (fun nb' => ?_) (st r)) st
    have ch : Change X.C (J.opens p) s L h s' L' h := .quiet q H.lawful
    exact (Expose.opening (R.quiet q) (K.frame ch fun _ v => .inr (.inr (.inr ⟨p, v⟩))) H' nb' (shutBut_quiet S q) (c.quiet q)
      (by rw [q.book])).mono fun _ _ _ ⟨a, b, c⟩ => ⟨a, b, ch.trans c⟩
  · by_cases e : (c, j) = (J.ct, p)
    · cases e
      exact by_contra fun no => n ⟨rp, no, gt _ pl⟩
    · exact S c j e rp gt
end Pingo.Game
