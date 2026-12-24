import Rime.Estimates.Repair.Proof.LongDigest.Frame
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
section
variable {Z α : Type} {V : Z → Type} {u : Z → Prop} {p : Prog Z V α} {g g' : (z : Z) → V z}
theorem fixed_congr (h : Uses u p) (e : ∀ z, u z → g z = g' z) : fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask z k ih => simp only [fixed, ← e z h.1]; exact ih _ (h.2 _)
theorem eval_congr (h : Uses u p) (e : ∀ z, u z → g z = g' z) : Hop.eval g p = Hop.eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => simp only [eval_ask, ← e z h.1]; exact ih _ (h.2 _)
theorem plain_noDraw {c : Z → Bool} {n} (h : Law.Plain c p n) : NoDraw p := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h.2.2 v)
end
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G) (f : (z : Masks G) → z.Ans)
  (y : Key × Dig × Mat) (g : (z : (Bool × Place G) ⊕ Low₀ T) → Far T z)
def left (t : Option (Tossed G)) (z : Low₀ T) : Below T z := Hop.eval g (route f y t z)
def boxTab (z : Low₀ T) : Below T z := g (.inr z)
def tab (z : Spot G ⊕ Low₀ T) : Two Spot.Ans (Below T) z := Hop.eval g (settle f z)
theorem left_quiet (t) (z : Low₀ T) (h : quiet z) : left f y g t z = boxTab g z := by
  rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> first | rfl | exact h.elim
theorem route_noDraw (t) (z : Low₀ T) : NoDraw (route f y t z) := by
  rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> (try simp only [route]) <;> (try split) <;> first | trivial | exact noDraw_call _
theorem settle_noDraw (z : Spot G ⊕ Low₀ T) : NoDraw (settle f z) := by
  rcases z with (_ | _) | _ <;> first | trivial | exact noDraw_call _
theorem coins_noDraw (pid) (k : Party G → Key) :
    NoDraw (each G.n fun j => if Honest j then pure 0 else base (T := T) (.h (.coin pid j (k j)))) :=
  noDraw_each fun j => by split; exacts [trivial, noDraw_call _]
theorem ask_noDraw (b : Box' T) (z : Ora T) : NoDraw (ask ld 11 b z) := by
  cases z with
  | h x =>
    cases x with
    | rho =>
      simp only [ask, read]; (repeat' split) <;> try exact noDraw_call _
      exact noDraw_bind (coins_noDraw ..) fun _ => by split; exacts [trivial, noDraw_call _]
    | coin | dealDigest | pieceKey | partyKey | image =>
      simp only [ask, read, readImage, readHid, Stem.plain, Nat.reduceLeDiff, if_false]; (repeat' split) <;> first | exact noDraw_call _ | trivial
    | _ => exact noDraw_call _
  | a => simp only [ask]; split; exacts [trivial, noDraw_call _]
  | _ => exact noDraw_call _

def ran (p : Over T α) (b : Box' T) : PMF (α × Box' T) := fixed (tab f g) (p.serve (Hop.under Spot.Ans (answer C' ld 11)) b)
theorem ran_bind (p : Over T α) (k : α → Over T β) (b) : ran C' ld f g (p >>= k) b = (ran C' ld f g p b).bind fun r => ran C' ld f g (k r.1) r.2 := by
  unfold ran; rw [← fixed_bind]; exact congrArg _ (Law.serve_bind ..)
theorem ran_map (p : Over T α) (k : α → β) (b) : ran C' ld f g (k <$> p) b = (ran C' ld f g p b).map fun r => (k r.1, r.2) := ran_bind ..
theorem ran_relay (x : Op T) (b) : ran C' ld f g (relay x) b = fixed (boxTab g) (answer C' ld 11 x b) := by
  have : (relay x).serve (Hop.under Spot.Ans (answer C' ld 11)) b = second (answer C' ld 11 x b) := bind_pure (second _)
  unfold ran; rw [this]; exact fixed_via _ (fun _ => noDraw_call _) _
def view (b : Box' T) : (z : Ora T ⊕ Spot G) → Two Ora.Ans Spot.Ans z
  | .inl z => Hop.eval (boxTab g) (ask ld 11 b z) | .inr z => tab f g (.inl z)
theorem ran_look {p : Look T α} (h : NoDraw p) (b) : ran C' ld f g (look p) b = .pure (Hop.eval (view ld f g b) p, b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask z k ih =>
    rcases z with z | z
    · refine (ran_bind C' ld f g (relay (.pub z)) (fun v => look (k v)) b).trans ?_
      rw [ran_relay, answer, fixed_map, fixed_eval _ (ask_noDraw ..), PMF.pure_map, PMF.pure_bind]
      exact ih _ (h _)
    · exact ih _ (h _)

def relisted (pid : Dig) (t : Tossed G) : Tossed G := (t.1, t.2.1, t.2.2.1, fun j => if Honest j then 0 else
  boxTab g (.inl (.h (.coin pid j (opening f t.2.2.1 t.2.2.2 j)))))
def opened (t : Tossed G) : Place G × Key × Dig := ((t.2.1, update (opening f t.2.2.1 t.2.2.2) G.W.h t.1), y.1, y.2.1)
def twin (s : Box' T) : (Dig × Opened G) × Box' T :=
  ((s.pid.getD 0, s.toss.map (opened f y)), reset y (s.toss.map (relisted f g (s.pid.getD 0))) s)
def Inv (s : Box' T) : Prop := (s.mine.isSome → s.pid.isSome) ∧ (s.toss.isSome → s.pid.isSome)
def Bad (s : Box' T) : Prop := s.lost ∧ ¬ s.won
variable {C' ld f y g}
theorem coin_corrupt (hh : Honest G.W.h) {j : Party G} (hj : ¬ Honest j) (lv) (s : Box' T) (p k) :
    read ld lv s (.coin p j k) = base (.h (.coin p j k)) := by
  rw [read, if_neg fun e : _ ∧ j = G.W.h ∧ _ => hj (e.2.1 ▸ hh)]
theorem read_opened (hh : Honest G.W.h) {b : Box' T} {t : Tossed G} (e : b.toss = some (relisted f g (b.pid.getD 0) t)) :
    Hop.eval (boxTab g) (read ld 11 b (.rho t.2.1 (opened f y t).1.2)) = (b.rho₀, b.sid₀) := by
  have u (j) (n : j ≠ G.W.h) : (opened f y t).1.2 j = opening f t.2.2.1 t.2.2.2 j := update_of_ne n ..
  simp only [read, e, relisted, Nat.reduceLeDiff, true_and, if_true]
  rw [if_pos (by simp [opened]), eval_bind, eval_each, if_pos, eval_pure]
  intro j; split
  · intro n; rw [u j n, opening, if_pos ‹_›]
  · beta_reduce; rw [if_neg ‹_›, u j fun n => ‹¬ _› (n ▸ hh)]; rfl
theorem pub_eq (hh : Honest G.W.h) (s : Box' T) (z : Ora T) : Hop.eval (left f y g s.toss) (ask ld 10 s z) =
    Hop.eval (view ld f g (twin f y g s).2) (reads (twin f y g s).1.2 z) := by
  have q {α : Type} {p : Low T α} (h : Uses quiet p) : Hop.eval (left f y g s.toss) p = Hop.eval (boxTab g) p := eval_congr h (left_quiet f y g _)
  cases z with
  | h x =>
    cases x with
    | coin p j k =>
      by_cases hj : Honest j
      · simp only [reads, if_pos hj, ora, eval_call, view, ask, read, twin, Option.map_map, Nat.reduceLeDiff, true_and]
        rw [show ((fun x : Tossed G => x.1) ∘ relisted f g (s.pid.getD 0)) = fun x => x.1 from rfl]
        split
        · rfl
        · simp only [base, eval_call, left, route, if_pos hj]; rfl
      · simp only [reads, if_neg hj, ask, coin_corrupt hh hj, base, eval_call, left, route]; rfl
    | rho V k =>
      simp only [reads, ask, read, twin, Nat.reduceLeDiff, false_and, if_false, true_and]
      rcases e : s.toss with _ | ⟨k', V', cs, ds⟩
      · rfl
      simp only [Option.map_some, opened, update_self, ne_eq, ite_not]
      split
      · rename_i hk
        have i : (some (listed f (k', V', cs, ds)) = some (V, update k G.W.h 0)) ↔ (V, k) = (V', update (opening f cs ds) G.W.h k') := by
          simp only [listed, Option.some.injEq, Prod.mk.injEq]
          refine ⟨fun h => ⟨h.1.symm, ?_⟩, fun h => ⟨h.1.symm, by rw [h.2, update_idem]⟩⟩
          rw [← update_idem 0, h.2, update_idem, ← hk, update_eq_self]
        simp only [cell, eval_call, left, route, Option.map_some, i]
        split <;> rfl
      · rfl
    | image V j x => exact (q (image_quiet ..)).trans (congrArg (Hop.eval _) (image_eq ld y _ s V j x).symm)
    | dealDigest | pieceKey | partyKey =>
      refine (q ?_).trans ?_
      · simp only [ask, read, readHid, Stem.plain]; (repeat' split) <;> exact uses_call trivial
      · simp only [reads, ora, eval_call, view, ask, read, readHid, twin, Nat.reduceLeDiff, true_and]; rfl
    | _ => rfl
  | a rho =>
    simp only [reads, ora, eval_call, view, ask, twin, Nat.reduceLeDiff, false_and, if_false, true_and, base, left, route]
    split <;> rfl
  | _ => rfl
end Rime.Estimates.Repair.Still.Keygen.Cd
