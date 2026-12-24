import Rime.BoundSessions.Proof.KeyGeneration.ShellInvKeeps
import Rime.BoundSessions.Proof.KeyGeneration.ShellOffSpill
import Rime.BoundSessions.Proof.KeyGeneration.ShellOffWent
import Rime.BoundSessions.Proof.KeyGeneration.ShellOneCorr
open Common.Hop
namespace Rime.BoundSessions.Keygen.Shell.Off
export Rime.Keygen.Shell.Off (Grew)
end Rime.BoundSessions.Keygen.Shell.Off
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.Off
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S : Kept T} {t : Right T} {p : Description G} {m : ℕ}
theorem Off.step_off {u : Up T} {i : Party G} {a : BoundSessions.Run G} (off : ¬ OnRun u m) (hi : Honest i) (one : ¬ a matches .one ..) (e : Reply G) :
    Keygen.step C' ld p i m u (zero a) e = if u.mine = some m then ((fun x => (x.1, x.2, u.run)) <$> going p i m (zero a) e) <|> quit
      else (fun x => (x.1, x.2, u.run)) <$> going p i m (zero a) e := by
  have o : (u.run.filter fun R => R.ms i = m) = none :=
    Option.filter_eq_none_iff.2 fun R hR k => off ⟨R, hR, i, hi, of_decide_eq_true k⟩
  unfold Keygen.step
  simp only [o, Option.isSome_none, Bool.false_eq_true, false_or]
  cases a <;> cases e <;> first | rfl | simp at one
theorem Off.right_idle (hC : Corr g C' ld r S t) (h : ¬ ∃ p i a, S.1.1.description = some p ∧ S.1.1.runs[m]? = some (i, some a)) (e : Reply G) :
    Keygen.serve C' ld r (.step m e) t.1 = pure (none, t.1) := by
  simp only [Keygen.serve]; split
  · rename_i p i a hp hm
    have l := hC.length ▸ (List.getElem?_eq_some_iff.1 hm).1
    rcases k : S.1.1.runs[m] with ⟨j, _ | b⟩
    · have := hC.insts m j none (by rw [List.getElem?_eq_getElem l, k]); rw [hm] at this; cases this
    · exact (h ⟨p, j, b, hC.params ▸ hp, by rw [List.getElem?_eq_getElem l, k]⟩).elim
  · rfl
theorem steps_off : Steps fun x S t => ∃ m e, x = .step m e ∧ ∀ a, alive S.1 m = some a → ¬ a matches .one .. ∧ ¬ OnRun t.1 m := by
  rintro G T C' ld w g r _ S t f - ⟨m, e, rfl, h⟩ hI hC F F' hF
  have no : ¬ (Call.step (T := T) m e).isOra := by simp [Call.isOra]
  suffices k : ∃ y, fixed g (left (.step m e) S) = .pure y ∧ (Inv g y.2 → Ext S y.2 → Tie g C' ld r y (Hop.eval g (right C' ld r (.step m e) t))) by
    obtain ⟨y, a, b⟩ := k
    have c := (keeps G T C' ld w g f).2.1 _ S hI y (by rw [a]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
    rw [a, fixed_eval g (noDraw_right C' ld r _ t (by simp)), avg_pure, avg_pure]
    exact hF _ _ c.1 (b c.1 c.2)
  cases n : spotted g S.1 (.step m e) with
  | some y => exact ⟨_, left_spot g no hC.fresh n, fun _ _ => .inl fun F x _ z => by simpa [z.2.1] using x.forged rfl⟩
  | none =>
  by_cases k : ∃ p i a, S.1.1.description = some p ∧ S.1.1.runs[m]? = some (i, some a)
  swap
  · refine ⟨_, (left_hands g no hC.fresh n).trans (fixed_hands g (by rw [hands_idle k]; trivial) _), fun _ x => .inr (.inr ?_)⟩
    rw [eval_right, right_idle hC k, hands_idle k] at *
    exact ⟨rfl, corr_quiet hC f x rfl rfl hC.fresh (by show t.1 = { t.1 with away := S.1.1.away }; rw [← hC.away]) rfl rfl rfl rfl
      (fun _ => .inl) (fun _ => .inl) fun _ => .inl⟩
  obtain ⟨p, i, a, hp, hm⟩ := k
  obtain ⟨q, hq, rfl⟩ := hI.record hm
  have al : alive S.1 m = some a := by simp [alive, hm]
  obtain ⟨one, off⟩ := h a al
  have hi := (hI.past m q hq).1
  obtain ⟨n₁, n₂, n₃⟩ := hands_step g hp hm e
  refine ⟨_, (left_hands g no hC.fresh n).trans (fixed_hands g n₁ _), fun i' x => ?_⟩
  generalize hS : (((Hop.eval g (hands (.step m e) S.1)).2, logOf g (asked g (hands (.step m e) S.1)) ++ looked g S (.step m e)) : Kept T) = S' at i' x ⊢
  by_cases d : Dead g r S'
  · exact .inl d
  have noted : Noted g S' q.i (plan p q.i a e) := fun z hz wz => by
    rw [← hS]; exact List.mem_append_left _ (mem_logOf g (n₃ hz) wz)
  obtain ⟨⟨b', M, B, run, grew, macs, pads⟩, old, short, late⟩ := went f hI hC hp hq off al (by cases a <;> simp at one ⊢) e x noted d
  have st : (jobOf g (S.1.1.vk q.i) q.i ((Hop.eval (reads g q.i) (plan p q.i a e).run).map (·.1))).1 = Hop.eval (reads g q.i) (a.step (T := T) p 0 q.i e).run := by
    rw [step_plan, eval_optionBind]
    cases Hop.eval (reads g q.i) (plan p q.i a e).run
    · rfl
    · exact job_text hi ((hI.vk _).trans (if_pos hi)) _
  generalize Hop.eval (reads g q.i) (a.step (T := T) p 0 q.i e).run = o at run late st
  obtain ⟨new, v⟩ : ∃ new, One.Moved S S' m q.i q (o.bind (·.2)) new ∧ (o = none → new = []) := by
    rw [← hS, n₂, stepped]; simp only [st]
    cases o
    · exact ⟨[], ⟨hq, (List.getElem?_eq_some_iff.1 hm).1, rfl, by simp only [List.append_nil]; exact (List.modify_id ..).symm, hC.fresh⟩, fun _ => rfl⟩
    · exact ⟨_, ⟨hq, (List.getElem?_eq_some_iff.1 hm).1, rfl, rfl, hC.fresh⟩, fun h => nomatch h⟩
  have val : (Hop.eval g (hands (.step m e) S.1)).1 = o.elim (Hop.eval (reads g q.i) (a.spill (T := T) q.i e).run) fun x => some x.1 := by
    rw [n₂, stepped]; simp only [st]
  have ins := hC.insts m q.i _ hm
  rw [Option.map_some, blank_zero fun j y => off y.1] at ins
  have go : Shell.run g C' ld (Keygen.step C' ld p q.i m t.1 (zero a) e).run t.2 = (o.map fun z => (z.1, z.2.map zero, t.1.run), b') := by
    have base : Shell.run g C' ld ((fun x => (x.1, x.2, t.1.run)) <$> going p q.i m (zero a) e).run t.2 =
        (o.map fun z => (z.1, z.2.map zero, t.1.run), b') := by rw [run_wmap, run, Option.map_map]; rfl
    rw [step_off off hi one]
    split
    · rename_i mine
      cases o with
      | none =>
        refine (d (dead_mine i' (v.1.mine.trans (hC.mine.1.symm.trans mine)) v.1.here ?_ v.1.alive f.honest)).elim
        rw [v.2 rfl, List.append_nil]; exact short
      | some z => refine (run_bind g C' ld _ _ _).trans ?_; erw [base]; rfl
    · exact base
  refine .inr (.inr ?_)
  obtain ⟨b₂, sp, more⟩ : ∃ b₂, Shell.run g C' ld ((o.map fun z => (z.1, z.2.map zero, t.1.run)).elim (Keygen.spill q.i m (zero a) e).run
      fun z => pure (some z.1)) b' = (o.elim (Hop.eval (reads g q.i) (a.spill (T := T) q.i e).run) fun x => some x.1, b₂) ∧ Grew m M B b' b₂ := by
    cases o
    · refine spill_run e ((ready hI hC hq off).grew grew) ?_
      have km := hC.kem m a al
      rw [grew.eq]
      rcases (hI.chain hp hq).alive al with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ | ⟨-, _, _, _, _, -, rfl⟩ | ⟨-, _, _, _, _, _, _, -, rfl⟩
      exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, km⟩, ⟨rfl, rfl⟩]
    · exact ⟨b', rfl, .refl⟩
  rw [One.right_step (hC.params.trans hp) ins go, sp, val]
  refine ⟨rfl, corr_off f hC x v.1 off ?_ (grew.trans more) macs pads (fun y hy => ?_) old⟩
  · cases o <;> simp [One.after]
  · obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 hy; exact late z hz y hy
end Rime.BoundSessions.Keygen.Shell
