import Rime.BoundSessions.Proof.KeyGeneration.KemShape
import Rime.Proof.Costs.AskBase
import Rime.Proof.Costs.AskUp
open Common.Hop Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
open Rime.Keygen (alone)
open Rime.Keygen.Shape (Gives few_then few_first few_else few_map few_ite few_mapM few_discard few_fail few_lift gives_any gives_pure gives_fail gives_stop gives_ite gives_map gives_over gives_bind gives_true gives_sure)
open Rime.BoundSessions.Keygen.Shape (gives_must)
open Rime.Costs (few_bind few_max few_elim few_list few_lists zero_pure zero_fail spends_and Pays run_pays leaves_serve leaves_through leaves_imp)
variable {G : Setting} {T : Signer G} {α : Type} {a : Keygen.Op T → Bool} {g k : ℕ}
section
def rare : Keygen.Op T → Bool | .dec .. | .take .. | .kid _ | .ids .. | .guessKid .. => true | _ => false
structure Quiet (a : Keygen.Op T → Bool) : Prop where off : ∀ {y}, rare y = false → (a y).toNat ≤ 0
theorem mk_of {y : Keygen.Op T} {n : ℕ} (h : (a y).toNat ≤ n) : Law.Calls a (call y : Mid T _) n := calls_call _ h
def Ids (a : Keygen.Op T → Bool) (g : ℕ) : Prop :=
  (∀ j, (a (.kid j)).toNat ≤ g) ∧ (∀ j l, (a (.ids j l)).toNat ≤ g) ∧ ∀ j d, (a (.guessKid j d)).toNat ≤ g
variable (h : Quiet a) {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
include h
theorem zero_route (z : Ora T) : Law.Calls a (route i m z) 0 := by
  unfold route
  split <;> first | exact _root_.Rime.Keygen.Shape.calls_map (mk_of (h.off rfl)) | exact mk_of (h.off rfl)
theorem zero_text {q : Y T α} : _root_.Rime.Keygen.Shape.Few a 0 (text i m q) := calls_via (k := 0) (_root_.Rime.Keygen.Shape.calls_none q.run) (zero_route h)
theorem zero_quit : _root_.Rime.Keygen.Shape.Few a 0 (quit : W T α) := _root_.Rime.Keygen.Shape.calls_map (mk_of (h.off rfl))
theorem zero_keep (b : Prop) : _root_.Rime.Keygen.Shape.Few a 0 (keep b : W T Unit) := few_ite (fun _ => trivial) fun _ => zero_quit h
theorem zero_rest (j) : _root_.Rime.Keygen.Shape.Few a 0 (restOf (T := T) C' i m j) := few_mapM fun _ => few_ite (fun _ => trivial) fun _ => zero_text h
theorem zero_start (mine) : _root_.Rime.Keygen.Shape.Few a 0 (Keygen.start (T := T) C' p i m mine) := by
  unfold Keygen.start; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem zero_found (s : Up T) (V e) : _root_.Rime.Keygen.Shape.Few a 0 (found i m s V e) := by
  unfold found; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem zero_one (s : Up T) (mine e) : _root_.Rime.Keygen.Shape.Few a 0 (replyOne p i m s mine e) := by
  unfold replyOne; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | exact zero_found h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem zero_claim (s : Up T) (r b) : _root_.Rime.Keygen.Shape.Few a 0 (claim s r b) := by
  unfold claim; split
  · exact few_then (zero_keep h _) fun _ => few_ite (fun _ => few_then (mk_of (h.off rfl)) fun _ => trivial) fun _ => trivial
  · trivial
theorem zero_recover (s : Up T) (r) : _root_.Rime.Keygen.Shape.Few a 0 (Keygen.recover p i s r) := by
  refine few_then (zero_text h) fun _ => few_then (zero_claim h ..) fun o => ?_
  cases o; exacts [few_then (zero_keep h _) fun _ => few_map (zero_text h), trivial]
theorem few_three (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (b c d e f x y z) :
    _root_.Rime.Keygen.Shape.Few a ((G.n - 1) * k) (replyThree (T := T) p i m b c d e f x y z) := by
  unfold replyThree; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (hd _) | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem few_onTwo (hg : Ids a g) (R b c d e f x) : _root_.Rime.Keygen.Shape.Few a (G.n * g) (onRun (T := T) C' ld p i m R (.two b c d e f) (.two x)) := by
  simp only [onRun]; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | exact mk_of (hg.1 _) | exact mk_of (hg.2.1 _ _) | intro _ | dsimp only | split
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ G.n from i.pos)
  simp [e, Nat.add_mul]
theorem few_onThree (hg : Ids a g) (ht : ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (R b c d e f x y z u v w) :
    _root_.Rime.Keygen.Shape.Few a (G.n * g + (G.n - 1) * k) (onRun (T := T) C' ld p i m R (.three b c d e f x y z u) (.three v w)) := by
  simp only [onRun]; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | exact mk_of (hg.2.2 _ _) | exact mk_of (ht _ _ _) | intro _ | dsimp only | split
  simp
theorem zero_onFour (R b c d e f x y z u v w) :
    _root_.Rime.Keygen.Shape.Few a 0 (onRun (T := T) C' ld p i m R (.four b c d e f x y z u v) (.four w)) := by
  simp only [onRun]; apply _root_.Rime.Keygen.Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact Costs.len_above _ | exact Costs.len_below _ | exact Costs.len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
end
section
variable {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
def stage : Option (Run G) → ℕ | none => 0 | some (.four ..) => 1 | some (.three ..) => 2 | some (.two ..) => 3 | some (.one ..) => 4
def spend (G : Setting) (g k : ℕ) : Run G → ℕ | .two .. => G.n * g | .three .. => G.n * g + (G.n - 1) * k | _ => 0
theorem few_on (h : Quiet a) (hg : Ids a g) (ht : ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (R x r) :
    _root_.Rime.Keygen.Shape.Few a (spend G g k x) (onRun (T := T) C' ld p i m R x r) := by
  cases x <;> cases r <;> first | exact few_fail | exact few_onTwo h hg .. | exact few_onThree h hg ht .. | exact zero_onFour h ..
theorem step_forms (s : Up T) (x r) (P : W T (Message G × Option (Run G) × Option (Keygen.Run G)) → Prop)
    (one : ∀ u v mine e (b : Prop), x = .one u v mine → P (do
      keep b; let x ← replyOne p i m s mine e; pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)))
    (ours : ∀ R ∈ s.run, R.ms i = m → P ((fun x => (x.1, x.2.1, some x.2.2)) <$> onRun C' ld p i m R x r))
    (three : ∀ u v w V₂ e₁ rho sid k mine e parcel, x = .three u v w V₂ e₁ rho sid k mine →
      P ((fun x => (x.1, x.2, s.run)) <$> replyThree p i m V₂ e₁ rho sid k mine e parcel))
    (off : P ((fun x => (x.1, x.2, s.run)) <$> text i m (x.step p 0 i r))) (other : ∀ q, P q → P (q <|> quit)) :
    P (Keygen.step C' ld p i m s x r) := by
  unfold Keygen.step
  dsimp only
  split_ifs
  on_goal 1 => apply other
  all_goals
    generalize e : Option.filter (fun R => decide (R.ms i = m)) s.run = o
    split
    · exact one _ _ _ _ _ rfl
    · exact ours _ (Option.filter_eq_some_iff.1 e).1 (by simpa using (Option.filter_eq_some_iff.1 e).2)
    · exact three _ _ _ _ _ _ _ _ _ _ _ rfl
    · exact off
theorem few_step' (h : Quiet a) (hg : Ids a g) (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (s : Up T)
    (ht : ∀ R ∈ s.run, R.ms i = m → ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (x r) :
    _root_.Rime.Keygen.Shape.Few a (spend G g k x) (Keygen.step C' ld p i m s x r) :=
  step_forms s x r _ (fun _ _ _ _ _ _ => few_then (zero_keep h _) fun _ => few_then (zero_one h ..) fun _ => trivial)
    (fun R e e' => few_map (few_on h hg (ht R e e') ..))
    (fun _ _ _ _ _ _ _ _ _ _ _ e => few_map ((few_three h hd ..).mono (by rw [e]; exact Nat.le_add_left ..)))
    (few_map ((zero_text h).mono (Nat.zero_le _))) fun _ u => few_else u (zero_quit h)
theorem gives_text {P : α → Prop} {q : Y T α} (h : Gives P q) : Gives P (text i m q) := leaves_through h _
theorem gives_quit {P : α → Prop} : Gives P (quit : W T α) := fun _ _ e => nomatch e
theorem gives_else {P : α → Prop} {q : W T α} (h : Gives P q) : Gives P (q <|> quit) :=
  leaves_bind (p := q.run) h fun | some _, u => u | none, _ => gives_quit
theorem next_text (x : Run G) (r) : Gives (fun o => stage o.2 < stage (some x)) (Run.step (T := T) p 0 i x r) := by
  cases x <;> cases r <;> simp only [Run.step]
  all_goals
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
  all_goals simp [stage]
theorem next_on (R : Keygen.Run G) (x : Run G) (r) :
    Gives (fun o => stage o.2.1 < stage (some x) ∧ o.2.2.ms = R.ms) (onRun (T := T) C' ld p i m R x r) := by
  cases x <;> cases r <;> simp only [onRun]
  all_goals
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
  all_goals simp [stage]
theorem next_three (b c d e f x y z) : Gives (fun o => stage o.2 < 2) (replyThree (T := T) p i m b c d e f x y z) := by
  unfold replyThree
  refine gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_text ?_
  repeat' first
    | with_reducible first
      | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
    | dsimp only | split
  all_goals simp [stage]
theorem step_cases (s : Up T) (x r) (P : W T (Message G × Option (Run G) × Option (Keygen.Run G)) → Prop)
    (one : ∀ mine e (b : Prop), stage (some x) = 4 → P (do
      keep b; let x ← replyOne p i m s mine e; pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)))
    (rest : ∀ q, Gives (fun o => stage o.2.1 < stage (some x) ∧ ∀ R' ∈ o.2.2, ∃ R ∈ s.run, R'.ms = R.ms) q → P q)
    (other : ∀ q, P q → P (q <|> quit)) : P (Keygen.step C' ld p i m s x r) :=
  step_forms s x r P (fun _ _ _ _ _ e => one _ _ _ (by rw [e]; rfl))
    (fun R e _ => rest _ (gives_over (next_on R x r) fun o u => ⟨u.1, fun R' e' => ⟨R, e, by cases e'; exact u.2⟩⟩))
    (fun _ _ _ _ _ _ _ _ _ _ _ e => rest _ (gives_over (next_three _ _ _ _ _ _ _ _) fun o u => ⟨by rw [e]; exact u, fun R' e' => ⟨R', e', rfl⟩⟩))
    (rest _ (gives_over (gives_text (next_text x r)) fun o u => ⟨u, fun R' e' => ⟨R', e', rfl⟩⟩)) other
theorem next_step (s : Up T) (x r) : Gives (fun o => stage o.2.1 < stage (some x)) (Keygen.step C' ld p i m s x r) :=
  step_cases s x r _ (fun _ _ _ e => gives_any fun _ => gives_any fun _ => gives_pure (by rw [e]; simp [stage]))
    (fun _ u => leaves_imp u fun _ v o e => (v o e).1) fun _ => gives_else
theorem next_recover (s : Up T) (r) : Gives (fun s' => s'.insts = s.insts ∧ ∀ R' ∈ s'.run, ∃ R ∈ s.run, R'.ms = R.ms)
    (Keygen.recover p i s r) := by
  refine gives_any fun b => gives_bind (P := fun o => ∀ R' ∈ o, ∃ R ∈ s.run, R'.ms = R.ms) ?_ fun o u => ?_
  · unfold claim; split
    · rename_i R e
      have := (Option.filter_eq_some_iff.1 e).1
      repeat' first
        | with_reducible first
          | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
        | dsimp only | split
      all_goals exact fun _ e => ⟨R, this, by cases e; rfl⟩
    · exact gives_pure fun _ e => nomatch e
  · cases o
    · exact gives_any fun _ => gives_map fun _ => ⟨rfl, fun R e => ⟨R, e, rfl⟩⟩
    · exact gives_pure ⟨rfl, u⟩
end
variable {C' : PieceSet G} {ld : Party G} {r : ℕ}
theorem few_spill (h : Quiet a) {k m : ℕ} {i : Party G} (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (b y) :
    _root_.Rime.Keygen.Shape.Few a (spend G 0 k b) (spill (T := T) i m b y) := by
  unfold spill; split
  · refine _root_.Rime.Keygen.Shape.Few.mono (few_map (few_list (n := k) (Costs.len_below i) fun _ => ?_)) (Nat.le_add_left ..)
    exact mk_of (hd _)
  · exact (zero_text h).mono (Nat.zero_le _)
theorem spends_after {β γ δ : Type} {p : Mid T β} {q : β → Mid T γ} {f : β → γ → δ} {n n' : ℕ} {S : β → Prop} {P : δ → Prop}
    (u : Law.Spends a p n fun o _ => S o) (v : ∀ o, Law.Calls a (q o) n') (w : ∀ o c, S o → P (f o c)) :
    Law.Spends a (p >>= fun o => f o <$> q o) (n + n') fun y _ => P y := by
  induction p generalizing n with
  | ret b => exact Law.spends_map.2 (Law.spends_of_calls (v b) (Nat.le_add_left ..) fun c _ _ => w b c u)
  | draw d k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1.trans (Nat.le_add_right ..), fun y => by
      rw [show n + n' - (a x).toNat = n - (a x).toNat + n' by have := u.1; omega]; exact ih y (u.2 y)⟩
theorem serve_moves (h : Quiet a) (hg : Ids a g) (k : ℕ → ℕ) (hd : ∀ m ct, (a (.dec m ct)).toNat ≤ k m) (s : Up T)
    (ht : ∀ R ∈ s.run, ∀ i j V ct, (a (.take i j V ct)).toNat ≤ k (R.ms i)) (x : Call T) :
    (Law.Spends a (serve C' ld r x s) 0 fun y _ => y.2.insts = s.insts ∨ s.insts.length < G.W.qRun ∧ ∃ e, y.2.insts = s.insts ++ [e]) ∨
    ∃ m i b, s.insts[m]? = some (i, some b) ∧ Law.Spends a (serve C' ld r x s) (spend G g (k m) b + spend G 0 (k m) b) fun y _ =>
      ∃ o, stage o < stage (some b) ∧ y.2.insts = s.insts.set m (i, o) := by
  cases x with
  | ora z => exact .inl ⟨h.off rfl, fun _ => .inl rfl⟩
  | name p => exact .inl (.inl (by dsimp only; split <;> rfl))
  | start i =>
    left; rw [serve]; split
    · split
      · rename_i e
        exact Law.spends_map.2 ((spends_of (zero_start h _) (leaves_true _)).imp fun _ _ _ => .inr ⟨e.2.1, _, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  | step m y =>
    rw [serve]; split
    · rename_i p i b _ e
      refine .inr ⟨m, i, b, e, spends_after (spends_of (few_step' h hg (hd m) s (fun R u v => v ▸ ht R u i) b y) (next_step s b y))
        (fun o => by cases o; exacts [few_spill h (hd m) b y, trivial]) fun o _ u => ⟨_, ?_, rfl⟩⟩
      cases o
      · cases b <;> simp [stage]
      · exact u _ rfl
    · exact .inl (.inl rfl)
  | recover i y =>
    left; rw [serve]; split
    · split
      · refine spends_after (n := 0) (n' := 0) (spends_of (zero_recover h s y) (next_recover s y))
          (fun o => by cases o; exacts [zero_text h, trivial]) fun o _ u => .inl ?_
        cases o; exacts [rfl, (u _ rfl).1]
      · exact .inl rfl
    · exact .inl rfl
  | request n l y =>
    left; rw [serve]; split
    · exact Law.spends_map.2 ((spends_of (calls_via (k := 0) (_root_.Rime.Keygen.Shape.calls_none _) fun _ => mk_of (h.off rfl)) (leaves_true _)).imp
        fun _ _ _ => .inl rfl)
    · exact ⟨h.off rfl, fun _ => .inl rfl⟩
    · exact .inl rfl
  | away i y =>
    left; rw [serve]; split
    · exact Law.spends_map.2 ((spends_of (zero_text h) (leaves_true _)).imp fun _ _ _ => .inl rfl)
    · exact .inl rfl
theorem spends_alone {p : Mid T α} {n : ℕ} {P : α → ℕ → Prop} (h : Law.Spends a p n P) : Law.Spends (onBelow a) (alone p) n P := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem ends_quiet (h : Quiet a) : (∀ i, Law.Spends (onBelow a) ((upper C' ld T r).first i) 0 fun y _ => y.2.insts = [] ∧ y.2.run = none) ∧
    ∀ b s, Law.Calls (onBelow a) ((upper C' ld T r).last b s) 0 := by
  refine ⟨fun _ => spends_alone (spends_of (calls_add (n := 0) (m := 0) ?_ fun _ => trivial) (leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩)),
    fun b s => Law.calls_iff.2 (spends_alone (Law.calls_iff.1 ?_))⟩
  · simpa using calls_each (n := 0) fun i => by split; exacts [zero_text h, trivial]
  · exact few_then (p := OptionT.mk (pure s.params)) trivial fun _ => few_then (zero_text h) fun _ => few_then (zero_claim h ..) fun _ =>
      few_then (few_discard trivial) fun _ => trivial
end Rime.BoundSessions.Costs
