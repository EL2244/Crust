import Model.AN.WalkB
import Model.AN.WalkC
/-! All honest parties. -/
namespace E2E.AN
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX E2E.AC
variable {K : Kem1} {Z : Seeds K}

theorem procs_tW (s : RWorld K) (h : Nat) : (tW Z s).procs[h]? = (s.procs[h]?).map (tP Z) := List.getElem?_map
theorem len_tW (s : RWorld K) : (tW Z s).procs.length = s.procs.length := List.length_map _
theorem wake_tW (s : RWorld K) (q : RCmd K) : (tW Z s).wake (tCmd Z q) = tW Z (s.wake q) := by cases q <;> rfl
theorem Like.then {α β γ δ : Type} {f : α → β} {g : γ → δ} {T T'} (a : Like Z f T T') {u : α → γ} {v : β → δ} (e : ∀ x, v (f x) = g (u x)) :
    Like Z g (T.map u) (T'.map v) := by
  rw [show T' = _ from a]
  unfold Like
  rw [tp_map]
  unfold Prog.map
  rw [bind_assoc, bind_assoc]
  exact congrArg _ (funext fun x => congrArg Prog.ret (e x))
theorem like_rstep (U cap E np named) (s : RWorld K) (q : RCmd K) :
    LikeR Z (rstep U cap E np named s q) (rstep U cap E np named (tW Z s) (tCmd Z q)) := by
  cases q with
  | hash x => exact Like.map (tp_getY _) fun _ => rfl
  | ro c => exact Like.map (tp_getBig _) fun _ => rfl
  | ek p => exact Like.map (tp_getEk _) fun _ => rfl
  | setEk p e =>
    simp only [rstep, tCmd]
    by_cases c : K.ok e = true ∧ s.eks p = none
    · rw [if_pos c, if_pos (show K.ok e = true ∧ (tW Z s).eks p = none from c)]; exact like_still _
    · rw [if_neg c, if_neg (show ¬ (K.ok e = true ∧ (tW Z s).eks p = none) from c)]; exact like_still _
  | okRun p a => exact like_still _
  | approve p a => exact Like.ite (fun _ => like_still _) fun _ => like_still _
  | withdraw p a => exact like_still _
  | task p hd name per seed =>
    simp only [rstep, tCmd, len_tW]
    refine Like.ite (fun _ => like_still _) fun _ => Like.ite (fun _ => Like.fail) fun _ => Like.ite (fun _ => like_rhello ..) fun _ => ?_
    rw [show (tW Z s).okRun = s.okRun from rfl]
    cases List.find? _ s.okRun with
    | none => exact like_still _
    | some x => exact like_rhello U { s with okRun := s.okRun.erase x } p hd name per seed
  | drop h =>
    simp only [rstep, tCmd, procs_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P => exact like_put s h { P with dead := true }
  | copy h =>
    simp only [rstep, tCmd, procs_tW, len_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P => exact Like.ite (fun _ => Like.fail) fun _ => Like.ret' (by simp only [tW, List.map_append]; rfl)
  | first h ns cts rc =>
    simp only [rstep, tCmd, procs_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P => exact Like.ite (fun _ => like_still _) fun _ => like_rfirst ..
  | fin h =>
    simp only [rstep, tCmd, procs_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P =>
      dsimp only [Option.map]
      rw [show (tP Z P).dead = P.dead from rfl, show (tP Z P).rid = P.rid from rfl, show (tP Z P).cs = P.cs from rfl]
      cases P.dead <;> cases P.rid <;> cases P.cs <;> first | exact like_still _ | exact like_rfin ..
  | handed h tags =>
    simp only [rstep, tCmd, procs_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P => exact Like.ite (fun _ => like_still _) fun _ => like_rhanded ..
  | reply h x sum rc =>
    simp only [rstep, tCmd, procs_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P =>
      dsimp only [Option.map]
      rw [show (tP Z P).dead = P.dead from rfl, show (tP Z P).rid = P.rid from rfl, show (tP Z P).cs = P.cs from rfl,
        show (tP Z P).hd = P.hd from rfl]
      rcases P.dead with _ | _
      · rcases P.rid with _ | rid
        · exact like_still _
        · rcases P.cs with _ | cs
          · exact like_rrun ..
          · cases P.hd.kind
            all_goals first | exact like_rlast .. | exact like_rbatch .. | exact like_rkeygen ..
      · exact like_still _
  | request h ms I M =>
    simp only [rstep, tCmd, procs_tW]
    cases s.procs[h]? with
    | none => exact like_still _
    | some P =>
      dsimp only [Option.map]
      rw [show (tP Z P).dead = P.dead from rfl, show (tP Z P).rid = P.rid from rfl, show (tP Z P).cs = P.cs from rfl,
        show (tP Z P).hd = P.hd from rfl]
      rcases P.dead with _ | _
      · rcases P.rid with _ | rid
        · exact like_still _
        · rcases P.cs with _ | cs
          · exact like_still _
          · rcases P.hd.kh with _ | k
            · exact like_still _
            · exact like_rbegin ..
      · exact like_still _
  | «unseal» h t tags => exact like_inPhase s h t fun _ _ _ _ _ => like_runseal ..
  | phase h t x sum lk => exact like_inPhase s h t fun _ _ _ _ _ => like_ronline ..
  | check h t j ys => exact like_inPhase s h t fun _ _ _ _ _ => like_rcheck ..
  | free h t g bit x => exact like_inPhase s h t fun _ _ _ _ _ => like_rfree ..
  | hear p name x => exact (like_rhear U s p name x).then fun _ => rfl
theorem step_like (Z : Seeds K) : StStep Z := fun U cap E np named s q => by
  unfold rctrl; rw [wake_tW]; exact like_rstep ..

end E2E.AN
