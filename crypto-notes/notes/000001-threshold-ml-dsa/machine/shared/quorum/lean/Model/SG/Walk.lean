import Model.SG.Defs
import Model.SKC.Puts
import Model.SR.TwB
/-! The list of key generations grows at the commit point only. -/
namespace E2E.SG
open MM Classical Skel E2E E2E.RO E2E.SK E2E.SKC
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {l : Y → Prop} {s : RWorld K} {h : Nat} {P : RProc K} {rid : Y}

theorem pass_two {R : Par} {i ω t x o cs f} (h : (R.step ω t (.reply i x)).1 = .pass o cs f) : 2 ≤ (t.tr i).length := by
  simp only [Par.step] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  unfold Par.emit at h; dsimp only at h; split at h
  · next n => have := n.1; have := (SR.tw_stop_le R i).1; rw [List.length_append, List.length_singleton] at *; omega
  · cases h
abbrev KG (l : Y → Prop) (T : RP K) : Prop := All (fun r => Each l r.2.kgs) T
theorem kg_ite {c : Prop} [Decidable c] {a b : RP K} (ha : KG l a) (hb : KG l b) : KG l (if c then a else b) := by split <;> assumption
theorem kg_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, Each l (f x).2.kgs) : KG l (X.map f) := All.bind' _ hf
variable (e : Each l s.kgs)
include e
theorem kg_onOk {v} {k : (Id → Vec) → RP K} (hk : ∀ v, KG l (k v)) : KG l (ronOk s h P v k) := by
  unfold ronOk; split
  · exact e
  · exact e
  · exact hk _
theorem kg_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, KG l (k c th)) : KG l (receive U s h P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => kg_ite e (All.bind' _ fun _ => hk _ _)
theorem kg_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ v, KG l (k v)) : KG l (echoIn U s h P th nm sent len x k) :=
  All.bind' _ fun _ => kg_ite e (kg_onOk e hk)
theorem kg_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ v, KG l (k v)) : KG l (spreadIn U s h P th nm sent x k) :=
  All.bind' _ fun _ => kg_ite e (kg_onOk e hk)
theorem kg_emit (m hs) : KG l (emit U s h P rid m hs) := All.bind' _ fun _ => kg_map _ fun _ => e
theorem kg_write (k d) : KG l (rwrite U s h P rid k d) := All.bind' _ fun _ => kg_emit (by exact e) _ _
theorem kg_passed (hk : P.hd.kind = .keygen → l rid) (cs first) : KG l (rpassed U cap E s h P rid cs first) := by
  unfold rpassed; split
  · next k =>
    refine kg_ite (All.fail _) (kg_emit (show Each l (if _ then _ else _) from ?_) _ _)
    split
    · exact e
    · exact List.forall_mem_append.2 ⟨e, List.forall_mem_singleton.2 (hk k)⟩
  · exact kg_ite (All.fail _) (All.bind' _ fun _ => kg_emit (by exact e) _ _)
  · split
    · exact kg_write e _ _
    · exact All.fail _
theorem kg_last (x sum rc) : KG l (rlast U s h P x sum rc) := by
  refine kg_receive e fun _ _ => kg_echo e fun _ => ?_
  split
  · exact e
  · exact All.fail _
theorem kg_keygen (cs x sum rc) : KG l (rkeygen U E s h P rid cs x sum rc) :=
  kg_ite (kg_last e _ _ _) (kg_receive e fun _ _ => kg_ite (kg_ite e (All.bind' _ fun _ => kg_emit e _ _))
    (kg_ite (kg_echo e fun _ => All.bind' _ fun _ => All.bind' _ fun _ => kg_emit e _ _)
      (kg_ite (kg_spread e fun _ => All.bind' _ fun _ => kg_emit e _ _) (kg_echo e fun _ => kg_ite e (kg_write e _ _)))))
theorem kg_batch (cs x sum rc) : KG l (rbatch U s h P rid cs x sum rc) :=
  kg_ite e (kg_receive e fun _ _ => kg_ite (kg_spread e fun _ => All.bind' _ fun _ => kg_emit e _ _) (kg_echo e fun _ => e))
theorem kg_begin (cs k ms I M) : KG l (rbegin U E s h P rid cs k ms I M) :=
  kg_ite e (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => kg_map _ fun _ => e)
attribute [local irreducible] Par.step in
theorem kg_run (hk : P.hd.kind = .keygen → P.t.dead P.i = false → 2 ≤ (P.t.tr P.i).length → l rid) (x sum rc) :
    KG l (rrun U cap E s h P rid x sum rc) := by
  unfold rrun; dsimp only; split
  · exact e
  rename_i c
  refine kg_receive e fun _ _ => kg_ite e (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_)
  split
  · exact All.bind' _ fun _ => kg_emit e _ _
  · next y => exact kg_passed e (fun k => by exact hk k (Bool.eq_false_iff.2 fun d => c (.inl d)) (pass_two y)) _ _
  · exact e
  · exact e
theorem kg_hello (p hd name per seed) : KG l (rhello U s p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => kg_map _ fun _ => e
attribute [local irreducible] Par.step in
theorem kg_first (ns cts rc) : KG l (rfirst U cap s h P ns cts rc) := by
  unfold rfirst
  refine All.bind' _ fun u => ?_
  split
  · exact e
  refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
  dsimp only
  split
  · exact e
  · exact All.fail _
theorem kg_step (np : Nat) (named : Bool) (q : RCmd K) (hq : ∀ P rid, Due s q P rid → l rid) : KG l (rstep U cap E np named s q) := by
  cases q with
  | first h ns cts rc => simp only [rstep]; split; exact kg_ite e (kg_first e _ _ _); exact e
  | hash x => exact kg_map _ fun _ => e
  | ro c => exact kg_map _ fun _ => e
  | ek p => exact kg_map _ fun _ => e
  | setEk p y => simp only [rstep]; split <;> exact e
  | okRun p a => exact e
  | approve p a => exact kg_ite e e
  | withdraw p a => exact e
  | task p hd name per seed =>
    refine kg_ite e (kg_ite (All.fail _) (kg_ite (kg_hello e _ _ _ _ _) ?_))
    split
    · exact kg_hello (by exact e) _ _ _ _ _
    · exact e
  | drop h => simp only [rstep]; split <;> exact e
  | copy h => simp only [rstep]; split; exact kg_ite (All.fail _) e; exact e
  | handed h t =>
    simp only [rstep]; split
    · exact kg_ite e (kg_ite e (All.bind' _ fun _ => e))
    · exact e
  | fin h =>
    simp only [rstep]; split
    · split
      · exact kg_ite e (All.bind' _ fun _ => kg_map _ fun _ => e)
      · exact e
    · exact e
  | reply h x sum rc =>
    simp only [rstep]; split
    · next P hP =>
      split
      · next a b c => exact kg_run e (fun k d n => hq P _ ⟨⟨_, _, _, _, rfl, hP⟩, a, b, c, k, d, n⟩) _ _ _
      · split
        · exact kg_keygen e _ _ _ _
        · exact kg_batch e _ _ _ _
        · exact kg_last e _ _ _
      · exact e
    · exact e
  | request h ms I M =>
    simp only [rstep]; split
    · split
      · exact kg_begin e _ _ _ _ _
      · exact e
    · exact e
  | phase h t x sum lk => exact pk_phase (p := fun t => Each l t.kgs) np named e (fun _ => e) _ _ _ _
  | check h t j ys => exact pk_check (p := fun t => Each l t.kgs) np named e _ _ _
  | free h t j b x => exact pk_free (p := fun t => Each l t.kgs) np named e (fun _ => e) _ _ _ _
  | hear a nm x => exact pk_hear (p := fun t => Each l t.kgs) np named e _ _ _
  | _ => exact pk_unseal (p := fun t => Each l t.kgs) np named e _ _
theorem kg_ctrl (np : Nat) (named : Bool) (q : RCmd K) (hq : ∀ P rid, Due s q P rid → l rid) : KG l (rctrl U cap E np named s q) :=
  kg_step (by cases q <;> exact e) np named q (by cases q <;> exact hq)

end E2E.SG
