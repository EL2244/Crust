import Rime.Estimates.Repair.Proof.LongDigest.Plan
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β γ δ : Type}
def LockO (P : α → β → Prop) (p : Act T α) (p' : Act T β) : Prop := Lock quiet (Option.Rel P) p.run p'.run
def Calm (p : Act T α) : Prop := Uses quiet p.run
section
variable {P : γ → δ → Prop}
theorem both_pure {a b} (h : P a b) : LockO (T := T) P (pure a) (pure b) := .ret (.some h)
theorem both_fail : LockO (T := T) P failure failure := .ret .none
theorem both_must {c : Prop} {f : Unit → Act T γ} {f' : Unit → Act T δ} (h : c → LockO P (f ()) (f' ())) :
    LockO P (must c >>= f) (must c >>= f') := by
  by_cases e : c <;> simp only [must, e, if_true, if_false]
  · exact h e
  · exact both_fail
theorem both_got {o : Option α} {f : α → Act T γ} {f' : α → Act T δ} (h : ∀ a, o = some a → LockO P (f a) (f' a)) :
    LockO P (got o >>= f) (got o >>= f') := by
  cases o with
  | none => exact both_fail
  | some a => exact h a rfl
theorem both_bind {p : Act T α} {f : α → Act T γ} {f' : α → Act T δ} (h : Calm p) (h' : ∀ a, LockO P (f a) (f' a)) :
    LockO P (p >>= f) (p >>= f') := lock_bind (p := p.run) h fun | some a => h' a | none => both_fail
end
theorem calm_bind {p : Act T α} {f : α → Act T β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  uses_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem calm_pure (a : α) : Calm (T := T) (pure a) := trivial
theorem calm_got (o : Option α) : Calm (T := T) (got o) := trivial
theorem calm_must (c : Prop) : Calm (T := T) (must c) := by unfold must; split <;> trivial
theorem calm_up {p : Low T α} (h : Uses quiet p) : Calm (up p) := uses_bind h fun _ => trivial
theorem calm_ite {c : Prop} [Decidable c] {p p' : Act T α} (h : Calm p) (h' : Calm p') : Calm (if c then p else p') := by
  split <;> assumption
theorem calm_mapM {ι : Type} {f : ι → Act T α} (h : ∀ i, Calm (f i)) (l : List ι) : Calm (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact calm_bind (h a) fun _ => calm_bind ih fun _ => trivial
theorem uses_sample {u : Low₀ T → Prop} (q : PMF α) : Uses u (sample q : Low T α) := fun _ => trivial
theorem uses_cell {c : Cell G} (h : quiet (T := T) (.inr c)) : Uses quiet (cell (T := T) c) := uses_call h
theorem uses_base {z : Ora T} (h : quiet (T := T) (.inl z)) : Uses quiet (base z) := uses_call h
theorem discard_eq (p : Act T α) : discard p = p >>= fun _ => pure () := by simp [Functor.discard, map_const]
variable (C' : PieceSet G) (ld : Party G) (c : Win) (y : Key × Dig × Mat) (t : Option (Tossed G)) (s : Box' T)
theorem image_eq (V j x) : read ld 11 (reset y t s) (.image V j x) = read ld 10 s (.image V j x) := by
  simp only [read, readImage, Nat.reduceLeDiff]
theorem image_quiet (V j x) : Uses quiet (read ld 10 s (.image V j x)) := by
  simp only [read, readImage, Nat.reduceLeDiff, if_false]
  split <;> [split_ifs; skip] <;> first | exact uses_call trivial | trivial
theorem serves_eq (i k) : serves C' 11 (reset y t s) i k = serves C' 10 s i k := rfl
theorem serves_quiet (i k x) : Uses quiet (serves C' 10 s i k x) := by
  cases x with
  | h x => exact uses_call trivial
  | f x => exact uses_call trivial
  | own u =>
    refine uses_map _ (show Calm _ from ?_)
    simp only [ownF, starOf, discard_eq, Nat.reduceLeDiff, if_true]
    repeat' first | exact calm_pure _ | exact calm_got _ | exact calm_must _ | exact calm_up (uses_cell trivial) | (refine calm_bind ?_ fun _ => ?_)
  | pair j u =>
    simp only [serves]; split
    · refine uses_map _ (show Calm _ from ?_)
      simp only [bothF, discard_eq, Nat.reduceLeDiff, if_true]
      repeat' first | exact calm_pure _ | exact calm_got _ | exact calm_must _ | exact calm_up (uses_cell trivial) | (refine calm_bind ?_ fun _ => ?_)
    · trivial
theorem kept_make {s s' : Box' T} {m i p b} {a₁ a₂ a₃ a₄ : Prop} (h : a₁ ∧ a₂ ∧ a₃ ∧ (∀ q ∈ s.pid, q = p) ∧ a₄) (e : s'.pid = some p)
    (f : s'.toss = s.toss) : Kept (.make m i p b) s s' := ⟨f, e, h.2.2.2.1⟩
set_option maxHeartbeats 1600000 in
theorem act_lock (x : Op T) (hx : framed x) : LockO (fun r r' => r' = (r.1, reset y t r.2) ∧ Kept x s r.2)
    (act C' ld 10 s x) (act C' ld 11 (reset y t s) x) := by
  cases x <;> first | exact hx.elim | skip
  all_goals
    simp only [act, drawOf, dealOf, starOf, kemOf, keyOf, siOf, pairOf, ownF, bothF, hidAt, seedsOf, leadOf, settled, fill,
      Stem.plain, Stem.places, image_eq, serves_eq, discard_eq,
      Nat.reduceLeDiff, Nat.reduceLT, if_true, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, and_true, true_and]
    repeat' first
      | exact both_pure ⟨rfl, rfl, rfl, rfl⟩ | exact both_pure ⟨rfl, kept_make ‹_› rfl rfl⟩
      | exact both_fail | (refine both_must fun _ => ?_) | (refine both_got fun _ _ => ?_)
      | exact calm_pure _ | exact calm_got _ | exact calm_must _ | exact calm_up (uses_sample _) | exact calm_up (uses_cell trivial)
      | exact calm_up (uses_base trivial) | exact calm_up (uses_via (uses_true _) fun z _ => serves_quiet C' s _ _ z)
      | apply calm_ite | (refine calm_mapM (fun _ => ?_) _) | (refine calm_bind ?_ fun _ => ?_) | (refine both_bind ?_ fun _ => ?_)
      | exact calm_up (uses_each fun _ => uses_bind (by split; exacts [trivial, image_quiet ..]) fun _ => trivial)
      | (split <;> try dsimp only)
theorem verdict_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (h : Bytes → Prog Z V Out) (k l a b d e) :
    (verdict T c h k l a b d e).via r = verdict T c (fun y => (h y).via r) k l a b d e := by
  have p (m x) : (pointOf h k m x).via r = pointOf (fun y => (h y).via r) k m x := by
    unfold pointOf; cases Strong.sigDecode x <;>
      simp only [Option.elim, verify, recompute, Common.digest, Common.via_bind, Common.via_pure]
  simp only [verdict, Common.via_bind, Common.via_pure, p]
theorem ending_quiet (o) : Uses quiet (ending c o s) := by
  unfold ending; split_ifs <;> try trivial
  split <;> try trivial
  have := verdict_via (T := T) c (V := fun _ : Bytes => Out) (fun y => base (T := T) (.f y)) call
  simp only [via_call] at this
  rw [← this]; exact uses_via (uses_true _) fun _ _ => uses_call trivial
theorem ask_once (z : Ora T) : Law.Plain (fun _ => true) (ask ld 10 s z) 1 := by
  have o (z) : Law.Plain (fun _ => true) (call z : Low T _) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  cases z with
  | h x =>
    cases x with
    | coin | dealDigest | pieceKey | partyKey | rho | image =>
      simp only [ask, read, readImage, readHid, Stem.plain, Nat.reduceLeDiff, false_and, if_false]; (repeat' split) <;> first | exact o _ | trivial
    | _ => exact o _
  | a => simp only [ask, Nat.reduceLeDiff, false_and, if_false]; exact o _
  | _ => exact o _
theorem ok_quiet (z : Low₀ T) (h : quiet z) : ok t z := by
  rcases z with z | z
  · trivial
  · cases z <;> trivial
theorem ask_ok (z : Ora T) : Uses (ok s.toss) (ask ld 10 s z) := by
  cases z with
  | h x =>
    cases x with
    | image V j x => exact uses_mono (image_quiet ld s V j x) (ok_quiet _)
    | rho V k =>
      simp only [ask, read, Nat.reduceLeDiff, false_and, if_false]
      split
      · split_ifs
        · exact uses_call (by simp [ok, *])
        · exact uses_call trivial
      · exact uses_call trivial
    | coin | dealDigest | pieceKey | partyKey => simp only [ask, read, readHid, Stem.plain]; (repeat' split) <;> exact uses_call trivial
    | _ => exact uses_call trivial
  | a rho => simp only [ask, Nat.reduceLeDiff, false_and, if_false]; exact uses_call trivial
  | _ => exact uses_call trivial
theorem act_ok (x : Op T) : Uses (ok s.toss) (act C' ld 10 s x).run ∧
    Leaves (fun o => ∀ r ∈ o, ∀ e, s.toss = some e → r.2.toss = some e) (act C' ld 10 s x).run := by
  by_cases hx : framed x
  · have := act_lock C' ld 0 none s x hx
    refine ⟨uses_mono this.uses (ok_quiet _), this.leaves ?_⟩
    rintro _ _ (⟨-, k⟩ | _) r ⟨⟩ e he
    exact k.1.trans he
  have b {α β : Type} {L : Option β → Prop} {p : Act T α} {f : α → Act T β} (n : L none) (h : Uses (ok s.toss) p.run)
      (h' : ∀ a, Uses (ok s.toss) (f a).run ∧ Leaves L (f a).run) : Uses (ok s.toss) (p >>= f).run ∧ Leaves L (p >>= f).run :=
    ⟨uses_bind (p := p.run) h fun | some a => (h' a).1 | none => trivial,
      leaves_bind (p := p.run) (leaves_true _) fun | some a, _ => (h' a).2 | none, _ => n⟩
  have m {α : Type} {p : Act T α} (h : Calm p) : Uses (ok s.toss) p.run := uses_mono h (ok_quiet _)
  have u {α : Type} {p : Low T α} (h : Uses (ok s.toss) p) : Uses (ok s.toss) (up p).run := uses_bind h fun _ => trivial
  cases x <;> first | exact (hx trivial).elim | skip
  all_goals simp only [act, hash, discard_eq, Nat.reduceLeDiff, if_true, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  · exact b (by simp) (u (ask_ok ..)) fun _ => ⟨trivial, by rintro _ ⟨⟩ _ h; exact h⟩
  · by_cases e : s.toss = none
    · refine b (by simp) (m (calm_must _)) fun _ => b (by simp) (m (calm_got _)) fun _ => b (by simp) (u (uses_sample _)) fun _ => ⟨trivial, ?_⟩
      rintro _ - _ h; simp [e] at h
    · rw [must, if_neg e]; exact ⟨trivial, fun _ h => nomatch h⟩
  · refine b (by simp) (m (calm_got _)) fun _ => b (by simp) (m (calm_got _)) fun _ => b (by simp) (m (calm_got _)) fun _ =>
      b (by simp) (u (uses_each fun _ => by split; exacts [trivial, uses_call trivial])) fun _ => b (by simp) (m (calm_must _)) fun _ =>
      b (by simp) (u (ask_ok ld s (.h (.rho ..)))) fun _ => b (by simp) (u (ask_ok ld s _)) fun _ => ⟨trivial, ?_⟩
    rintro _ ⟨⟩ _ h; exact h
theorem answer_ok (x : Op T) : Uses (ok s.toss) (answer C' ld 10 x s) ∧
    Leaves (fun r => ∀ e, s.toss = some e → r.2.toss = some e) (answer C' ld 10 x s) := by
  have k (x : Op T) : Uses (ok s.toss) (refuse C' ld 10 s x) ∧
      Leaves (fun r => ∀ e, s.toss = some e → r.2.toss = some e) (refuse C' ld 10 s x) := by
    unfold refuse; split
    · exact ⟨trivial, fun _ => id⟩
    · refine ⟨uses_map _ (act_ok C' ld s x).1, leaves_bind (act_ok C' ld s x).2 ?_⟩
      rintro (_ | r) h
      exacts [fun _ => id, h r rfl]
  cases x <;> first | exact k _ | skip
  exact ⟨uses_map _ (ask_ok ..), leaves_map _ fun _ _ => id⟩
end Rime.Estimates.Repair.Still.Keygen.Cd
