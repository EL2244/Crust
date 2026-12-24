import Rime.Estimates.Repair.Proof.KeyGeneration.ShellSpec
import Rime.Estimates.Repair.Proof.Via
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {n m : ℕ}

def Job.text : Job G.W.identity β → Y T β
  | .done b => pure b
  | .sign c d rnd k => k <$> identitySign 0 c d rnd
theorem ite_bind' {b : Prop} [Decidable b] (p p' : Y T α) (f : α → Y T β) :
    (if b then p else p') >>= f = if b then p >>= f else p' >>= f := by split_ifs <;> rfl
theorem step_plan (p : Description G) (i : Party G) (a : Repair.Run G) (r : Reply G) :
    a.step (T := T) p 0 i r = plan p i a r >>= fun j => j.1.text := by
  have e (q : Y T (Message G × Option (Repair.Run G))) : q = ((fun x => (Job.done x, (0 : Dig))) <$> q) >>= fun j => j.1.text := by
    simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind, Job.text, bind_pure]
  cases a <;> cases r <;> first
    | exact e _
    | (simp only [plan, reach, Run.step, Job.text, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, ite_bind']; try rfl)
theorem away_plan (o : (z : Ora T) → z.Ans) (x : Away G) : Hop.eval o (x.answer (T := T) 0).run =
    Hop.eval o (planAway (some (G.W.identity.gen (o (.h (.identity 0)))).1) x >>= Job.text).run := by
  have t (P : Prop) : Hop.eval o (test (T := T) P).run = if P then some () else none := by unfold test; split_ifs <;> rfl
  cases x <;> simp only [planAway, Away.answer, Job.text, H, t, eval_optionBind, eval_optionLift, eval_call,
    eval_optionPure, Option.bind_some, Option.bind_assoc, Option.mem_def, Option.some.injEq, exists_eq_left', id_eq,
    Option.bind_fun_some, map_eq_pure_bind]
theorem eval_job (o : (z : Ora T) → z.Ans) (c d rnd) (k : G.W.identity.Sig → β) : Hop.eval o (Job.text (T := T) (.sign c d rnd k)).run =
    ((G.W.identity.sign (G.W.identity.gen (o (.h (.identity 0)))).2 (context c) d.bytes rnd).filter
      fun s => G.W.identity.verify (G.W.identity.gen (o (.h (.identity 0)))).1 (context c) d.bytes s).map k := by
  simp only [Job.text, identitySign, eval_optionMap, eval_optionBind, H, eval_optionLift, eval_call, Option.bind_some, need]
  cases G.W.identity.sign (G.W.identity.gen (o (.h (.identity 0)))).2 (context c) d.bytes rnd with
  | none => rfl
  | some s => by_cases h : G.W.identity.verify (G.W.identity.gen (o (.h (.identity 0)))).1 (context c) d.bytes s <;> simp [test, h, Option.filter]

def safe : Ora T → Bool | .h (.identity _) => false | _ => true
section Plain
variable {Q : Type} {R : Q → Type} {c : Q → Bool}
theorem plain_mono {p : Prog Q R α} (h : Law.Plain c p n) (l : n ≤ m) : Law.Plain c p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih => exact ⟨h.1, by have := h.2.1; omega, fun r => ih r (h.2.2 r) (by omega)⟩
theorem plain_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Plain c p n) (h' : ∀ a, Law.Plain c (f a) m) :
    Law.Plain c (p >>= f) (n + m) := by
  show Law.Plain c (p.bind f) _
  induction p generalizing n with
  | ret a => exact plain_mono (h' a) (by omega)
  | draw q k ih => exact h.elim
  | ask x k ih => exact ⟨h.1, by have := h.2.1; omega, fun r => plain_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem plain_noDraw {p : Prog Q R α} (h : Law.Plain c p n) : NoDraw p := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h.2.2 r)
theorem plain_calls {c' : Q → Bool} {p : Prog Q R α} (h : Law.Plain c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih =>
    have := h.2.1; have := Bool.toNat_le (c' x)
    exact ⟨by omega, fun r => Law.calls_mono (ih r (h.2.2 r)) (by omega)⟩
theorem plain_none {c' : Q → Bool} (e : ∀ x, c x → c' x = false) {p : Prog Q R α} (h : Law.Plain c p n) : Law.Calls c' p 0 := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih => exact ⟨by simp [e x h.1], fun r => by simpa using ih r (h.2.2 r)⟩
end Plain
def Pl (p : Y T α) (n : ℕ) : Prop := Law.Plain safe p.run n
theorem pl_mono {p : Y T α} (h : Pl p n) (l : n ≤ m) : Pl p m := plain_mono h l
theorem pl_pure (a : α) : Pl (pure a : Y T α) 0 := trivial
theorem pl_fail : Pl (failure : Y T α) 0 := trivial
theorem pl_need (a : Option α) : Pl (need a : Y T α) 0 := trivial
theorem pl_test (a : Prop) : Pl (test a : Y T Unit) 0 := by unfold test; split_ifs <;> trivial
theorem pl_H {x : Point G} (h : safe (T := T) (.h x) = true) : Pl (H x : Y T _) 1 := ⟨h, one_pos, fun _ => trivial⟩
theorem pl_expand (x : Key) : Pl (expandA x : Y T _) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
theorem pl_bind {p : Y T α} {f : α → Y T β} (h : Pl p n) (h' : ∀ a, Pl (f a) m) : Pl (p >>= f) (n + m) :=
  plain_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem pl_map {p : Y T α} (f : α → β) (h : Pl p n) : Pl (f <$> p) n :=
  plain_bind (p := p.run) (m := 0) h fun | some _ => trivial | none => trivial
theorem pl_discard {p : Y T α} (h : Pl p n) : Pl (discard p) n := pl_map _ h
theorem pl_ite {p p' : Y T α} {b : Prop} [Decidable b] (h : Pl p n) (h' : Pl p' m) : Pl (if b then p else p') (n + m) := by
  split_ifs
  · exact pl_mono h (by omega)
  · exact pl_mono h' (by omega)
theorem pl_elim {o : Option β} {p : Y T α} {f : β → Y T α} (h : Pl p n) (h' : ∀ b, Pl (f b) m) : Pl (o.elim p f) (n + m) := by
  cases o
  · exact pl_mono h (by omega)
  · exact pl_mono (h' _) (by omega)
theorem pl_mapM {l : List ι} {f : ι → Y T α} (hl : l.length ≤ G.width) (h : ∀ i, Pl (f i) n) : Pl (l.mapM f) (G.width * n) := by
  refine pl_mono (n := l.length * n) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact pl_mono (pl_bind (h a) fun _ => pl_bind ih fun _ => pl_pure _) (by simp [add_mul]; omega)
theorem pl_all {l : List ι} {f : ι → Y T Unit} (hl : l.length ≤ G.width) (h : ∀ i, Pl (f i) n) : Pl (all l f) (G.width * n) := by
  refine pl_mono (n := l.length * n) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => trivial
  | cons a l ih => exact pl_mono (pl_bind (h a) fun _ => ih) (by simp [add_mul]; omega)
theorem len_seats : (parties G).length ≤ G.width := by simp [parties, Setting.width]
theorem len_part {l : List (Party G)} (h : l.length ≤ G.width) (f : Party G → Bool) : (l.filter f).length ≤ G.width :=
  (List.length_filter_le ..).trans h
theorem len_above (i : Party G) : (above i).length ≤ G.width := len_part len_seats _
theorem len_below (i : Party G) : (below i).length ≤ G.width := len_part len_seats _
theorem len_others (i : Party G) : (others i).length ≤ G.width := len_part len_seats _
theorem len_led (i : Party G) : (dealtBy i).length ≤ G.width := (List.length_filter_le ..).trans (Nat.le_add_left ..)
theorem len_held (i : Party G) : (held i).length ≤ G.width := (List.length_filter_le ..).trans (Nat.le_add_left ..)
theorem len_sent (i j : Party G) : (sent i j).length ≤ G.width := (List.length_filter_le ..).trans (len_led i)
theorem len_goods : (goods G).length ≤ G.width := (List.length_filterMap_le ..).trans len_seats
theorem len_zip {l : List ι} (h : l.length ≤ G.width) (l' : List α) : (l.zip l').length ≤ G.width := by
  rw [List.length_zip]; omega
theorem pl_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : Pl (pieceTries (T := T) key sid C l) l.length := by
  induction l with
  | nil => exact pl_fail
  | cons r l ih =>
    simp only [pieceTries]
    refine pl_mono (pl_bind (n := 1) (m := 0 + (0 + l.length)) (pl_H (x := .piece ..) rfl) fun _ => ?_) (by simp; omega)
    with_reducible exact pl_bind (pl_need _) fun _ => pl_ite (pl_pure _) ih
theorem pl_piece (x : Key) (sid : Dig) (C : PieceSet G) : Pl (piece (T := T) x sid C) 65 :=
  pl_bind (n := 1) (m := 64) (pl_H (x := .pieceKey ..) rfl) fun k =>
    pl_mono (pl_tries k.1 sid C (List.finRange 64)) (List.length_finRange (n := 64)).le
theorem pl_lead (rs : Dig) (i : Party G) (C : PieceSet G) (f : Party G → Key) : Pl (T := T) (match dealer C with
    | some j => if j = i then H (.dealDraw rs (.seed C)) else pure (f j) | none => failure) 1 := by
  split
  · exact pl_ite (pl_H rfl) (pl_pure _)
  · trivial
theorem pl_view (V k es) : Pl (view (T := T) V k es) (G.width + 1) := by
  refine pl_mono (by
    simp only [view]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _) (by omega)
theorem pl_label {x : T.P} (f : T.A x → α) : Pl (OptionT.lift (f <$> call (Ora.s x)) : Y T α) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
theorem pl_seedId (x : Key) (sid : Dig) (C : PieceSet G) : Pl (seedId (T := T) x sid C) 1 := pl_map _ (pl_H rfl)
theorem pl_load (P i x) : Pl (load (T := T) P i x) (132 * G.width + 5) := by
  refine pl_mono (by
    simp only [load, noise_answer]
    repeat' first
      | with_reducible exact pl_label _
      | with_reducible exact pl_seedId ..
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _) (by omega)
theorem pl_tested (P : Public G) (l : List (PieceSet G × Key)) : Pl (tested (T := T) P l) l.length := by
  induction l with
  | nil => exact pl_pure _
  | cons x l ih =>
    unfold tested at ih ⊢; rw [List.mapM_cons]
    exact pl_mono (pl_bind (pl_bind (pl_seedId ..) fun _ => pl_pure _) fun _ => pl_bind ih fun _ => pl_pure _) (by simp; omega)
theorem pl_install (q P l) : Law.Plain safe (install (T := T) q P l) (l.length + 132 * G.width + 5) := by
  unfold install
  refine plain_bind (m := 132 * G.width + 5) (pl_tested P l) fun o => ?_
  dsimp only; split
  · exact plain_bind (m := 0) (pl_load ..) fun _ => trivial
  · exact trivial
theorem pl_unbox (x gid i b) : Pl (unbox (T := T) x gid i b) 2 := by
  refine pl_mono (by
    simp only [unbox]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _) (by omega)
theorem pl_check (p r) : Pl (check (T := T) p r) (G.width + 4) := by
  refine pl_mono (by
    simp only [check]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _) (by omega)
theorem pl_recover (p x i r) : Pl (Repair.recover (T := T) p x i r) (133 * G.width + 11) :=
  pl_mono (pl_bind (pl_check ..) fun _ => pl_bind (pl_unbox ..) fun _ => pl_bind (pl_load ..) fun _ => pl_pure _) (by omega)
theorem pl_opened (p x i r) : Pl (unboxed (T := T) p x i r) (G.width + 6) :=
  pl_bind (n := G.width + 4) (m := 2) (pl_check ..) fun _ => pl_unbox ..
theorem pl_spill (i a r) : Pl (Run.spill (T := T) i a r) (3 * G.width + 3) := by
  cases a <;> cases r <;> first
    | exact pl_mono (pl_pure _) (Nat.zero_le _)
    | refine pl_mono (by
    simp only [Run.spill]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_view .. | exact pl_pure _ | exact len_above _ | exact len_led _ | apply pl_bind | apply pl_mapM | intro _) (by omega)
theorem pl_seals (p r) : Pl (seals (T := T) p r) (G.width + 3) := by
  refine pl_mono (by
    simp only [seals]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _) (by omega)
theorem pl_plan (p i a r) : Pl (plan (T := T) p i a r) (10 * G.width ^ 2 + 400 * G.width + 50) := by
  have v V k es := pl_view (T := T) V k es
  have l P x := pl_load (T := T) P i x
  have u gid b := pl_unbox (T := T) 0 gid (number i) b
  cases a <;> cases r <;> first
    | exact pl_mono (pl_map _ pl_fail) (Nat.zero_le _)
    | refine pl_mono (by
    simp only [plan, reach, Run.step, dealSeeds]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact v .. | exact l .. | exact u .. | exact pl_seedId ..
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _
      | exact pl_lead ..) (by nlinarith)
theorem pl_root (z : Root G) : Pl (z.value (T := T)) 1 := by cases z <;> exact pl_H rfl
theorem pl_trail (z : Trail G) : Pl (z.value (T := T)) 2 := by
  cases z
  · exact pl_mono (pl_root _) (by omega)
  · exact pl_bind (n := 1) (m := 1) (pl_root _) fun _ => pl_H (x := .view ..) rfl
  · exact pl_bind (n := 1) (m := 1) (pl_H (x := .view ..) rfl) fun _ => pl_H (x := .view ..) rfl
theorem pl_away (vk) (x : Away G) : Pl (planAway (T := T) vk x) 6 := by
  cases x <;> refine pl_mono (by
    simp only [planAway, Away.answer]
    repeat' first
      | ((with_reducible refine pl_H ?_); rfl)
      | with_reducible first
        | exact pl_root _ | exact pl_trail _
        | exact pl_pure _ | exact pl_fail | exact pl_need _ | exact pl_test _ | exact pl_expand _ | exact pl_piece ..
        | exact len_seats | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_sent .. | exact len_goods | exact len_part (len_above _) _ | exact len_zip (len_above _) _
        | exact len_zip (len_below _) _ | apply pl_bind | apply pl_map | apply pl_discard | apply pl_ite | apply pl_elim
        | apply pl_mapM | apply pl_all | intro _) (by omega)
theorem pl_brought (s : State T) (x : Call T) : Pl (brought s x) (2 * G.width + 3) := by
  unfold brought
  split
  · split
    · exact pl_mono (pl_mapM len_goods fun _ => pl_bind (pl_H rfl) fun _ => pl_bind (pl_H rfl) fun _ => pl_pure _) (by omega)
    · trivial
  · exact pl_mono (pl_elim (pl_pure _) fun _ => pl_seals ..) (by omega)
  · exact pl_mono (pl_elim (pl_pure _) fun _ => pl_seals ..) (by omega)
  · split
    · exact pl_mono (pl_bind (pl_root _) fun _ => pl_bind (pl_H rfl) fun _ => pl_bind (pl_H rfl) fun _ => pl_pure _) (by omega)
    · trivial
  · trivial
end Rime.Estimates.Repair.Still.Keygen.Shell
