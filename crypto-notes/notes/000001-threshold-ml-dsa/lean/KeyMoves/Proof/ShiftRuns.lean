import KeyMoves.Proof.ShiftTools

/-! # A shift commutes with the steps of key runs and set-ups -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {σ : Shift T} {st : State T} {t t' : Pos T → Val T} {A : Prop} {p n : ℕ}

theorem invite_shift {v new} (h : A → σ.point p (st.place p).count = match v with | .rows _ _ R .. => if new then 0 else σ.stored p R | _ => 0) :
    Moved σ t t' A (invite D st p v new) (invite D (st.shift σ) p v new) := by
  refine .same (seat_shift p) ?_
  rintro ⟨K, j⟩ -
  refine .guard .rfl fun _ => ?_
  have fin (r r' : Run T) (e : r.shift σ p (st.place p).count = r') (l ws) :
      (((st.put p ((st.place p).keep l)).putRun p (st.place p).count (some r)).sign D p ws).shift σ =
        (((st.shift σ).put p (((st.shift σ).place p).keep l)).putRun p (st.place p).count (some r')).sign D p ws := by
    rw [State.sign_shift, State.putRun_eq e, State.put_shift]; rfl
  rcases v with _ | ⟨old, S, R, K', S', ticket⟩
  · exact .get rfl rfl <| .done (fun _ => rfl) fun hA => fin _ _ (by simp only [Run.shift, h hA, add_zero]; rfl) ..
  refine .same rfl fun _ _ => .ite .rfl (fun e => .get rfl rfl <| .done (fun _ => rfl) fun hA => fin _ _ (by simp only [Run.shift, h hA, if_pos e, add_zero]; rfl) ..)
    fun e => .bind (f := (· + σ.stored p R)) ?_ fun a _ => .done (fun _ => rfl) fun hA => fin _ _ (by simp only [Run.shift, h hA, if_neg e]; rfl) ..
  simp only [val_map, val_some?, State.shift_place, Local.shift_lookup, Option.map_map]; rfl
theorem hear_shift {list leaf} : Moved σ t t' A (hear D st p n list leaf) (hear D (st.shift σ) p n list leaf) := by
  refine .bind (run_shift p n 0) fun r hr => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => ?_
  have := (run_of hr).2
  rw [State.sign_shift, State.putRun_shift]; cases r; cases this; rfl
theorem openCoins_shift {l} : Moved σ t t' A (openCoins D st p n l) (openCoins D (st.shift σ) p n l) := by
  refine .bind (f := (·.shift σ p n)) ?_ fun r hr => .same rfl fun a _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => ?_
  · rw [val_orElse _ (plain_run ..), val_orElse _ (plain_run ..), run_shift (t := t), run_shift (t := t), Option.map_or]
  · rw [State.show_shift, State.putRun_shift, State.put_shift]; rfl
theorem takeTask_shift {x} : Moved σ t t' A (takeTask D st p n x) (takeTask D (st.shift σ) p n x) := by
  refine .bind (run_shift p n 1) fun r hr => ?_
  have := (run_of hr).2
  rcases r with ⟨_ | _⟩ <;> cases this <;> rcases x with _ | _
  · exact .guard .rfl fun _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.putRun_shift ..
  · exact .refuse
  · exact .refuse
  · exact .same rfl fun _ _ => .guard .rfl fun _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.putRun_shift ..
theorem State.quit_shift (r ks) : (st.quit p n r ks).shift σ = (st.shift σ).quit p n (r.shift σ p n) ks := by
  simp only [State.quit, ← State.putRun_none]; rfl
theorem disclose_shift : Moved σ t t' A (disclose D st p n) (disclose D (st.shift σ) p n) := by
  refine .same (seat_shift p) ?_
  rintro ⟨K, j⟩ -
  exact .bind (f := (·.shift σ p n)) rfl fun r _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.quit_shift ..
theorem complain_shift {l} : Moved σ t t' A (complain D st p n l) (complain D (st.shift σ) p n l) := by
  refine .same (seat_shift p) fun _ _ => .bind (f := (·.shift σ p n)) rfl fun r _ => .same rfl fun a _ => .guard .rfl fun _ => ?_
  rcases r with ⟨_ | _⟩ <;> exact .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.quit_shift ..

theorem Run.nodeKey_shift (r : Run T) (y came m) : (r.shift σ p n).nodeKey D y came m = r.nodeKey D y came m := by
  induction m with
  | zero => rfl
  | succ m ih => funext W; simp only [Run.nodeKey, ih]; rfl
theorem send_shift : Moved σ t t' A (send D st p n) (send D (st.shift σ) p n) := by
  refine .bind (setupRun_shift p n 2) ?_
  rintro ⟨r, K, kind, y⟩ hr
  refine .done (fun _ => rfl) fun _ => ?_
  have := (setupRun_of hr).2
  simp only [State.tag_shift, State.wrap_shift, State.putRun_shift, Run.nodeKey_shift]; cases r; cases this; rfl
theorem roots_shift {part} (h : A → σ.mask p n = 0 ∧ σ.share p n = 0) : Moved σ t t' A (roots D st p n part) (roots D (st.shift σ) p n part) := by
  refine .bind (setupRun_shift p n 3) ?_
  rintro ⟨r, K, kind, y⟩ hr
  refine .guard .rfl fun _ => .done (fun _ => rfl) fun hA => ?_
  have := (setupRun_of hr).2
  simp only [State.putRun_shift, Run.nodeKey_shift, Option.map_some]
  rw [Run.shift_high (by simp), (h hA).1, (h hA).2, add_zero, add_zero]; cases r; cases this; rfl
theorem accept_shift {list} : Moved σ t t' A (accept D st p n list) (accept D (st.shift σ) p n list) := by
  refine .bind (setupRun_shift p n 4) ?_
  rintro ⟨r, K, kind, y⟩ hr
  refine .guard .rfl fun _ => .done (fun _ => rfl) fun hA => ?_
  refine State.past_shift ?_
  rw [State.sign_shift, State.put_shift, ← State.putRun_none]; rfl
theorem admit_shift {kind L heard list} : Moved σ t t' A (admit D st p kind L heard list) (admit D (st.shift σ) p kind L heard list) := by
  refine .same (seat_shift p) ?_
  rintro ⟨K, j⟩ -
  refine .same rfl fun s _ => .guard .rfl fun _ => .done (fun _ => rfl) fun hA => ?_
  exact State.past_shift (State.put_shift ..)
theorem dropSetup_shift {su} : Moved σ t t' A (dropSetup D st p su) (dropSetup D (st.shift σ) p su) := by
  refine .same (seat_shift p) fun _ _ => .done (fun _ => rfl) fun hA => ?_
  rw [State.put_shift]; congr 1
  simp only [State.shift_place, Local.shift, filter_map_opt]

end KeyMoves
