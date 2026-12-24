import Graupel.Adaptive.Keygen.Proof.NetBack.Carries.Fall
/-! # In the cell of h, the pads may carry the move of the rows and the offset -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Carry
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins)
open Graupel.Keygen.Whole (Names Padded View Halves Public honest lead)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Whole.Mirror (map_same with_left)
open Net (Seat Base World Tosses)
open Back.Gather (Low low Ans inCell desk)
open Back.Gather.Carry (pads pads_left Flow next honest_insert)
open Pads (Edge Cover)
open Plays (mem_honest)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {h : Seat N} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {s : Crs (Base N)} {π : Trapdoor (Base N)}

/-! ## The two hosts -/
variable (D U) in
abbrev Left := Cover × Kept × (World N × Firsts N × Bool × Desk D) × Tosses N × Low U
/-- The values that the other run has moved, its counts and its move. -/
abbrev Ghost := (Party × Party → Padded) × Counts × Keygen.Whole.Held
abbrev Ask (T N : ℕ) (F : Primitives E) := Net.Move T N F ⊕ Edge
abbrev Ask.Ans (D : Tape) : Ask T N F → Type := Two (Net.Move.Ans T N D F) fun _ => Option Padded
variable (h d o s π) in
def ghost : (x : Ask T N F) → x.Ans D → Left D U → Ghost → Ghost
  | .inl (.base (.fall i)), y, u, g => if y.isSome then
      (next N o i u.1.fallen g.1, if u.2.2.1.1.passed then step N i u.1.fallen g.2.1 else g.2.1, g.2.2) else g
  | .inl (.pass y), _, (_, _, (w, f, _, k), _), g => if ¬ w.passed ∧ w.Tagged k.fallen .final y then
      (g.1, g.2.1, d.whole - (total s π (· = h) w f k.fallen y).getD 0) else g
  | _, _, _, g => g
variable (loads n h P d b o s π) in
def marked (x : Ask T N F) (u : Left D U × Ghost) : PMF (x.Ans D × Left D U × Ghost) :=
  (left loads n h U P d b o s π x u.1).map fun r => (r.1, r.2, ghost h d o s π x r.1 u.1 u.2)
variable (loads n h U P d b o s π) in
def right := under (wide U) (answer T N loads D F n P d b o s π (· = h))
def Sane (u : Left D U) : Prop := u.1.fallen = u.2.2.1.2.2.2.fallen ∧ U.fallen u.2.2.2.2.2 = u.1.fallen ∧ #u.1.fallen < T
variable (h o) in
def Opened (z : Ghost) (u : Left D U × Ghost) : Prop := Sane u.1 → let C := u.1.1.fallen
  Flow N h.party o z.1 C u.2.1 ∧ if u.1.2.2.1.1.passed then Stream N h.party z.2.1 C u.2.2.1 ∧ u.2.2.2 = z.2.2
    else ∀ p : Party × Party, p.1 ∈ C ∨ p.2 ∈ C → z.2.1 p = u.2.2.1 p
variable (h o) in
def Linked (z : Ghost) (u : Left D U × Ghost) (v : Stage N D × Tab (Two (fun _ : Edge => Padded) fun _ : Echo × Net.Digest N => Coins (Base N)) × Low U) : Prop :=
  Sane u.1 ∧ ∃ tb, v.2 = (merge tb u.1.2.2.2.1, u.1.2.2.2.2) ∧ v.1.world = u.1.2.2.1.1 ∧ v.1.firsts = u.1.2.2.1.2.1 ∧
    v.1.lost = u.1.2.2.1.2.2.1 ∧ (v.1.cover.moved, v.1.took, v.1.move) = u.2 ∧ (v.1.world.passed = false → v.1.took = 0) ∧
    Tie h o v.1.world.passed z.2.2 u.1.1 v.1.cover u.1.2.2.1.2.2.2 v.1.desk ∧ Apart z.1 z.2.1 z.2.2 u.1.2.1 tb

/-! ## The answers in the cell -/
section
variable (c : Cover) (tb : Kept) (w : World N) (f : Firsts N) (g : Bool) (k : Desk D) (τ : Tosses N) (l : Low U)
theorem left_base (x) : left loads n h U P d b o s π (.inl (.base x)) (c, tb, (w, f, g, k), τ, l) =
    (lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell (.inl (.inl x)) c) (tb, k, l)).map fun r =>
      (r.1.1, r.1.2, r.2.1, (w, f, g, r.2.2.1), τ, r.2.2.2) :=
  (congrArg (PMF.map _) (left_lifted ..)).trans (PMF.map_comp ..)
theorem left_look (z) : left loads n h U P d b o s π (.inr z) (c, tb, (w, f, g, k), τ, l) =
    (lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell (.inr z) c) (tb, k, l)).map fun r =>
      (r.1.1, r.1.2, r.2.1, (w, f, g, r.2.2.1), τ, r.2.2.2) :=
  (congrArg (PMF.map _) (left_lifted ..)).trans (PMF.map_comp ..)
theorem left_other (x : Net.Move T N F) (a : ∀ y, x ≠ .base y) : left loads n h U P d b o s π (.inl x) (c, tb, (w, f, g, k), τ, l) =
    (lawWith (mid U) (owned T N loads D F n h P d b o s π x (w, f, g, k)) (τ, l)).map fun r => (r.1.1, c, tb, r.1.2, r.2) := by
  have e : Net.Padded.answer T N D F (.inl x) c = (·, c) <$> call (Sum.inl x) := by cases x <;> first | rfl | exact (a _ rfl).elim
  rw [left, under, e, lawWith_map, lawWith_call, keeps_left, under, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem left_fall (i) : left loads n h U P d b o s π (.inl (.base (.fall i))) (c, tb, (w, f, g, k), τ, l) =
    if N ≤ i.val then .pure (none, c, tb, (w, f, g, k), τ, l) else (U.answer (.inl (.inl (.corrupt i))) l.2).map fun r =>
      ((shows T N F k i r.1).1, if r.1.isSome then c.fell i else c, tb, (w, f, g, (shows T N F k i r.1).2), τ, l.1, r.2) := by
  rw [left_base]
  simp only [Pads.answer]
  rw [lawWith_map, Pads.game, lawWith_call, pads_left, own_fall]
  split_ifs
  · simp only [PMF.pure_map]; rfl
  · simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨y, _⟩ => by cases y <;> rfl)
theorem left_pass (y) : left loads n h U P d b o s π (.inl (.pass y)) (c, tb, (w, f, g, k), τ, l) =
    .pure ((), c, tb, (if ¬ w.passed ∧ w.Tagged k.fallen .final y then let x := total s π (· = h) w f k.fallen y
      ({ w with passed := true }, f, x.isNone, { k with run := { k.run with
        held := update (w.rows s y) h.party (w.rows s y h.party + (d.whole - x.getD 0)), round := fun _ => 22 } }) else (w, f, g, k)), τ, l) :=
  (left_other c tb w f g k τ l (.pass y) nofun).trans (PMF.pure_map ..)
end
/-- How an answer moves the fallen parties, the pass and the values beside the run. -/
theorem moves_left (x : Ask T N F) {u} (ok : Sane u.1) : ∀ r ∈ (marked loads n h P d b o s π x u).support, Sane (U := U) (D := D) r.2.1 ∧
    ∀ z, Opened h o z r.2 → o.2.2.2 = 0 → Opened h o z u := by
  obtain ⟨⟨c, tb, ⟨w, f, g, k⟩, τ, l⟩, m⟩ := u
  intro r₀ hr₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr₀
  clear hr₀
  dsimp only at hr ok
  have still {c' tb' w' f' k' τ' l'} (a : Cover.fallen c' = c.fallen) (a' : Desk.fallen k' = k.fallen) (a'' : U.fallen (Prod.snd l') = U.fallen l.2)
      (p : Net.World.passed w' = w.passed) : Sane (U := U) (D := D) (c', tb', (w', f', g, k'), τ', l') ∧
      ∀ z, Opened h o z ((c', tb', (w', f', g, k'), τ', l'), m) → o.2.2.2 = 0 → Opened h o z ((c, tb, (w, f, g, k), τ, l), m) := by
    have sane : Sane (U := U) (D := D) (c', tb', (w', f', g, k'), τ', l') :=
      ⟨a.trans (ok.1.trans a'.symm), a''.trans (ok.2.1.trans a.symm), a ▸ ok.2.2⟩
    exact ⟨sane, fun z e _ _ => by have := e sane; dsimp only at this ⊢; rwa [a, p] at this⟩
  have plain (x : Call T N F) (n' : ∀ i, x ≠ .fall i) {r} (hr : r ∈ (left loads n h U P d b o s π (.inl (.base x)) (c, tb, (w, f, g, k), τ, l)).support) :
      Sane (U := U) (D := D) r.2 ∧ ∀ z, Opened h o z (r.2, m) → o.2.2.2 = 0 → Opened h o z ((c, tb, (w, f, g, k), τ, l), m) := by
    rw [left_base] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, a', a''⟩ := later_keeps (fun i e => n' i (by cases e; rfl)) y hy
    exact still a a' a'' rfl
  have engine (x : Net.Move T N F) (a : ∀ y, x ≠ .base y) (a' : ∀ y, x ≠ .pass y) {r}
      (hr : r ∈ (left loads n h U P d b o s π (.inl x) (c, tb, (w, f, g, k), τ, l)).support) :
      Sane (U := U) (D := D) r.2 ∧ ∀ z, Opened h o z (r.2, m) → o.2.2.2 = 0 → Opened h o z ((c, tb, (w, f, g, k), τ, l), m) := by
    obtain ⟨q, keep, e, -⟩ := turn (loads := loads) (n := n) (h := h) (P := P) (d := d) (b := b) (o := o) (s := s) (π := π) x a a' k.fallen w f
    rw [left_other _ _ _ _ _ _ _ _ x a, e (g, k) rfl, lawWith_map, mid, law_above, PMF.map_comp, PMF.map_comp] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact still rfl rfl rfl (keep τ y hy)
  rcases x with ((x | z | ⟨i, x, O, u⟩ | i) | j | ⟨j, i, y, x⟩ | ⟨e, y⟩ | y | j) | z
  · exact plain (.move x) nofun hr
  · exact plain (.stream z) nofun hr
  · exact plain (.reply i x O u) nofun hr
  · rw [left_fall] at hr
    split_ifs at hr with big
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact still rfl rfl rfl rfl
    obtain ⟨⟨_ | y, v⟩, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> obtain ⟨iff, e⟩ := U.falls i _ _ hv
    · exact still rfl rfl e rfl
    obtain ⟨new, lt⟩ := iff.1 rfl
    rw [ok.2.1] at new lt
    have sane : Sane (U := U) (D := D) (c.fell i, tb, (w, f, g, { k with fallen := insert i k.fallen }), τ, l.1, v) :=
      ⟨congrArg (insert i) ok.1, e.trans (congrArg (insert i) ok.2.1), (card_insert_of_notMem new).trans_lt lt⟩
    refine ⟨sane, fun z e zero _ => ?_⟩
    obtain ⟨a, a'⟩ := e sane
    refine ⟨flow_before zero a, ?_⟩
    dsimp only [ghost, shows, Option.elim_some, Option.isSome_some] at a' ⊢
    by_cases p : w.passed
    · simp only [p, if_true] at a' ⊢; exact ⟨a'.1.before, a'.2⟩
    · simp only [p, Bool.false_eq_true, if_false] at a' ⊢; exact fun q hq => a' q (hq.imp mem_insert_of_mem mem_insert_of_mem)
  · exact engine (.start j) nofun nofun hr
  · exact engine (.reply j i y x) nofun nofun hr
  · exact engine (.coin e y) nofun nofun hr
  · rw [left_pass] at hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    dsimp only [ghost]
    split_ifs with q
    · refine ⟨ok, fun z e _ _ => ?_⟩
      obtain ⟨a, a'⟩ := e ok
      exact ⟨a, (if_neg q.1).mpr a'.1.shown⟩
    · exact ⟨ok, fun z e _ => e⟩
  · exact engine (.tape j) nofun nofun hr
  · rw [left_look] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, a', a''⟩ := later_keeps (x := .inr z) nofun y hy
    exact still a a' a'' rfl

/-! ## One answer in both games -/
theorem enter_held {M : Type} [AddCommGroup M] (x : Party → M) (y : M) (j : Party) (C a) :
    update x (lead N C) (x (lead N C) + y) a = update x j (x j + y) a + extra N j C a • y := by
  simp only [extra, update_apply]
  split_ifs <;> simp_all
theorem step_both (zero : o.2.2.2 = 0) (z : Ghost) (x : Ask T N F) {u v} (opens : Opened h o z u) (e : Linked (D := D) (U := U) h o z u v) :
    Coupled (fun r r' => ¬ Opened h o z r.2 ∨ r.1 = r'.1 ∧ Linked h o z r.2 r'.2) 1 0
      (marked loads n h P d b o s π x u) (right loads n h U P d b o s π x v) := by
  obtain ⟨μ, ν, Δ⟩ := z
  suffices Coupled (fun r r' => Sane r.2.1 → ¬ Opened h o (μ, ν, Δ) r.2 ∨ r.1 = r'.1 ∧ Linked h o (μ, ν, Δ) r.2 r'.2) 1 0
      (marked loads n h P d b o s π x u) (right loads n h U P d b o s π x v) from
    (with_left this fun r hr => (moves_left x e.1 r hr).1).mono (fun _ _ a => a.2 a.1) le_rfl le_rfl
  obtain ⟨⟨c, tb, ⟨w, f, g, k⟩, τ, l⟩, _⟩ := u
  obtain ⟨v, _⟩ := v
  obtain ⟨ok, tb', rfl, e₁, e₂, e₃, e₄, early, tie, apart⟩ := e
  dsimp only at e₁ e₂ e₃ e₄
  subst e₁ e₂ e₃ e₄
  obtain ⟨flow, rest⟩ := opens ok
  dsimp only at early tie apart flow rest
  have same : v.desk.fallen = k.fallen := by obtain ⟨y, e, -⟩ := tie.desk; rw [e]
  have takes : (fun z : Edge => v.took z.1 • added v.move z.2.1 z.2.2) = taken v.took Δ := by
    by_cases p : v.world.passed
    · rw [if_pos p] at rest; rw [rest.2]
    · funext z; simp only [taken, early (Bool.eq_false_iff.2 p), Pi.zero_apply, zero_smul]
  have stream (p : v.world.passed = true) : Stream N h.party ν c.fallen v.took := ((if_pos p).mp rest).1
  have later' (y : Pads.Call T N F) (a : Coupled (Went h o v.world.passed Δ μ ν c.fallen v.cover.moved) 1 0
      (lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell y c) (tb, k, l))
      (lawWith (moving (taken v.took Δ) (own loads h U P d b 0)) (Pads.answer T N D F (Back.carry N o) y v.cover) (tb', v.desk, l))) :
      Coupled (fun (r : y.Ans T N D F × Left D U × Ghost) r' => Sane r.2.1 → ¬ Opened h o (μ, ν, Δ) r.2 ∨ r.1 = r'.1 ∧ Linked h o (μ, ν, Δ) r.2 r'.2) 1 0
        (((lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell y c) (tb, k, l)).map fun r =>
          (r.1.1, r.1.2, r.2.1, (v.world, v.firsts, v.lost, r.2.2.1), τ, r.2.2.2)).map fun r => (r.1, r.2, v.cover.moved, v.took, v.move))
        ((lawWith (wide U) (later T N loads D F P d b o y v) (merge tb' τ, l)).map fun r => (r.1.1, r.1.2, r.2)) := by
    rw [right_later (h := h), takes, PMF.map_comp, PMF.map_comp]
    refine Coupled.map (a.mono ?_ le_rfl le_rfl)
    rintro r r' ⟨a₁, a₂, a₃, a₄, -, a₆⟩ sane
    exact .inr ⟨a₁, sane, _, congrArg (merge r'.2.1 τ, ·) a₄.symm, rfl, rfl, rfl, by rw [← a₆]; rfl, early, a₂, a₃⟩
  have calm (y : Call T N F) (q : Below T N F (y.Ans T N D F)) (a : ∀ o k', (∃ y, k' = { k with run := { k.run with held := y } }) →
        own loads h U P d b o (.inl y) (k', l) = (lawWith (low U) q l).map fun r => (r.1, k', r.2))
      (a' : ∀ fell c, Pads.answer T N D F fell (.inl (.inl y)) c = (·, c) <$> call (Sum.inl (Sum.inl y))) :
      Coupled (Went h o v.world.passed Δ μ ν c.fallen v.cover.moved) 1 0
        (lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell (.inl (.inl y)) c) (tb, k, l))
        (lawWith (moving (taken v.took Δ) (own loads h U P d b 0)) (Pads.answer T N D F (Back.carry N o) (.inl (.inl y)) v.cover) (tb', v.desk, l)) := by
    rw [a', a', lawWith_map, lawWith_map, lawWith_call, lawWith_call, moving, pads_left, pads_left, a o k ⟨_, rfl⟩,
      a 0 v.desk (tie.desk.imp fun _ => And.left)]
    simp only [PMF.map_comp]
    exact map_same _ fun r _ => ⟨rfl, tie, apart, rfl, rfl, rfl⟩
  have engine (x : Net.Move T N F) (a : ∀ y, x ≠ .base y) (a' : ∀ y, x ≠ .pass y) :
      Coupled (fun (r : x.Ans T N D F × Left D U × Ghost) r' => Sane r.2.1 → ¬ Opened h o (μ, ν, Δ) r.2 ∨ r.1 = r'.1 ∧ Linked h o (μ, ν, Δ) r.2 r'.2) 1 0
        ((left loads n h U P d b o s π (.inl x) (c, tb, (v.world, v.firsts, v.lost, k), τ, l)).map fun r => (r.1, r.2, v.cover.moved, v.took, v.move))
        (right loads n h U P d b o s π (.inl x) (v, merge tb' τ, l)) := by
    obtain ⟨q, keep, e, e'⟩ := turn (loads := loads) (n := n) (h := h) (P := P) (d := d) (b := b) (o := o) (s := s) (π := π) x a a'
      k.fallen v.world v.firsts
    rw [left_other _ _ _ _ _ _ _ _ x a, e (v.lost, k) rfl, lawWith_map, mid, law_above, right, under, e' v rfl rfl same, lawWith_map, law_far]
    simp only [PMF.map_comp]
    refine map_same _ fun r hr sane => .inr ⟨rfl, sane, tb', rfl, rfl, rfl, rfl, rfl, ?_, ?_, apart⟩ <;> dsimp only [comp_apply] <;> rw [keep τ r hr]
    exacts [early, tie]
  rcases x with ((x | y | ⟨i, x, O, u⟩ | i) | j | ⟨j, i, y, x⟩ | ⟨e, y⟩ | y | j) | y
  · rw [marked, left_base]
    refine later' _ (calm (.move x) (if Open T N F k.run x then pass T N F x else pure (refusal T N F x)) ?_ fun _ _ => rfl)
    rintro o _ ⟨y, rfl⟩
    exact (congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..)
  · rw [marked, left_base]
    refine later' _ (calm (.stream y) (relay T N F P (.inr y)) ?_ fun _ _ => rfl)
    rintro o _ ⟨y, rfl⟩
    exact (congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..)
  · rw [marked, left_base]
    exact later' _ (reply_both zero flow stream tie apart l i x O u)
  · rw [marked, left_fall, right, under]
    simp only [answer]
    rw [lawWith_map, right_later (h := h)]
    simp only [Pads.answer]
    rw [lawWith_map, Pads.game, lawWith_call, moving, pads_left, own_fall]
    have stay {l'} (sane) : Linked (D := D) (U := U) h o (μ, ν, Δ) ((c, tb, (v.world, v.firsts, v.lost, k), τ, l'), v.cover.moved, v.took, v.move)
      (v, merge tb' τ, l') := ⟨sane, tb', rfl, rfl, rfl, rfl, rfl, early, tie, apart⟩
    split_ifs with big
    · simp only [PMF.pure_map]
      exact Coupled.pure fun sane => .inr ⟨rfl, stay sane⟩
    simp only [PMF.map_comp]
    refine map_same _ ?_
    rintro ⟨_ | y, l'⟩ hy sane
    · exact .inr ⟨rfl, stay sane⟩
    refine (Classical.em _).symm.imp_right fun opens => ?_
    have new := ((U.falls i _ _ hy).1.1 rfl).1
    rw [ok.2.1] at new
    obtain ⟨a₁, ⟨y', a₂, a₃⟩, a₄, a₅, a₆, a₇, a₈, a₉, a₀⟩ := tie.fall (fun p => ((if_pos p).mp rest).2) (mem_honest.2 ⟨not_le.1 big, new⟩) (opens sane).1.safe
    refine ⟨?_, sane, tb', rfl, a₇, a₈, a₀, ?_, ?_, ?_, apart⟩
    · show (shows T N F k i (some y)).1 = (shows T N F (v.handed N D i).desk i (some y)).1
      rw [a₂]
      simp only [shows, Run.inside, a₃]
      rfl
    · show ((Back.carry N o i (v.handed N D i).cover).moved, (v.handed N D i).took, (v.handed N D i).move) = (next N o i c.fallen _, _, _)
      rw [a₄, a₉, Back.carry, a₅, a₆]; rfl
    · show (v.handed N D i).world.passed = false → (v.handed N D i).took = 0
      rw [a₇, a₄]
      exact fun p => (if_neg (Bool.eq_false_iff.1 p)).trans (early p)
    · show Tie h o (v.handed N D i).world.passed Δ _ _ _ _
      rw [a₇]; exact a₁
  · exact engine (.start j) nofun nofun
  · exact engine (.reply j i y x) nofun nofun
  · exact engine (.coin e y) nofun nofun
  · rw [marked, left_pass, right, under]
    simp only [answer, same, lawWith_pure, PMF.pure_map, ghost]
    refine Coupled.pure fun sane => ?_
    split_ifs at sane ⊢ with q
    swap
    · exact .inr ⟨trivial, sane, tb', rfl, rfl, rfl, rfl, rfl, early, tie, apart⟩
    refine (Classical.em _).symm.imp_right fun opens => ⟨trivial, sane, tb', rfl, rfl, rfl, rfl, rfl, nofun, ?_, apart⟩
    obtain ⟨-, -, move⟩ := opens sane
    dsimp only at move ⊢
    rw [move]
    have wait := tie.early (Bool.eq_false_iff.2 q.1)
    obtain ⟨y', e, -⟩ := tie.desk
    refine ⟨tie.plain, tie.adds, tie.round, tie.view, tie.fallen, tie.same, ⟨_, by rw [e], fun a _ => ?_⟩, fun a _ l => ?_, nofun,
      fun _ a _ _ => ⟨(wait a).2.1, (wait a).2.2.1.trans ?_⟩⟩
    · rw [tie.same]; exact enter_held ..
    · have := (wait a).2.1; omega
    · simp only [Run.view, (wait a).2.2.2, Option.getD_none]
  · exact engine (.tape j) nofun nofun
  · rw [marked, left_look]
    refine later' (.inr y) ?_
    simp only [Pads.answer, tie.fallen]
    split_ifs with q
    swap
    · exact Coupled.pure ⟨rfl, tie, apart, rfl, rfl, rfl⟩
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ((pad_both (m := v.took) tie.plain.1 y (t := (k, l)) (t' := (v.desk, l)) ⟨apart, rfl, rfl⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨_, tb, _⟩ ⟨w, tb', _⟩ ⟨rfl, apart, rfl, rfl⟩
    refine ⟨congrArg some ?_, tie, apart, rfl, rfl, rfl⟩
    have count : ν y.1 = v.took y.1 := by
      split_ifs at rest
      exacts [rest.1.shown _ q, rest _ q]
    rw [gap, count, sub_self, zero_smul, add_zero, moves, Back.Gather.Carry.shift, Pi.sub_apply, flow.shown _ q, sub_self, ite_self, add_zero]
end Graupel.Adaptive.Keygen.NetBack.Carry
namespace Graupel.Adaptive.Keygen.NetBack
open Common Carry in
theorem carries : Carries := fun T N loads D E F _ n h U P d b o l room most lt zero start s π y x A => by
  let u : Left D U := (.start 0, fun _ => none, (empty N, fun _ => [], false, Back.Gather.desk D y x), fun _ => none, l)
  have abs := lawWith_abs (h := marked loads n h P d b o s π) Prod.fst (h' := Carry.left loads n h U P d b o s π)
    (fun x s => (PMF.map_comp ..).trans (PMF.map_id _)) (A s) (u, 0, 0, 0)
  have := Adaptive.cells _ _ _ _ _ _ (marked loads n h P d b o s π) (right loads n h U P d b o s π) (.pure (u, 0, 0, 0))
    (.pure (⟨empty N, fun _ => [], .start (Back.carrier N o), 0, 0, Back.Gather.desk D y x, false⟩, fun _ => none, l)) (·.2)
    (fun v => (v.1.cover.moved, v.1.took, v.1.move)) (Carry.Opened h o) (Carry.Linked h o)
    (fun r => ind (¬ r.2.1.2.2.1.2.2.1) * Back.Gather.inCell h.party U r.1 r.2.1.2.2.1.2.2.2.fallen r.2.1.2.2.2.2.2)
    (fun r => ind (¬ r.2.1.lost) * Back.Gather.inCell h.party U r.1 r.2.1.desk.fallen r.2.2.2.2) ?_ ?_ ?_
    (fun z x u v => step_both zero z x) (fun _ => mul_le_one' (ind_le_one _) (mul_le_one' (ind_le_one _) (U.le_one ..))) ?_ (A s)
  · rw [PMF.pure_bind, PMF.pure_bind] at this
    rw [mean_lawWith_serve (Carry.wide U)]
    refine le_trans (le_of_eq ?_) this
    refine (mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans
      ((mean_lawWith_serve ..).trans ?_))))
    exact (congrArg (mean · _) abs.symm).trans (mean_map ..)
  · intro r ne sane
    have e : Keygen.Whole.lead N r.2.1.1.fallen = h.party := by_contra fun q =>
      ne (mul_eq_zero_of_right _ (mul_eq_zero_of_left (ind_neg (sane.1 ▸ q)) _))
    have safe := e ▸ (Plays.lead_mem room most sane.2.2).1
    refine ⟨.done safe e, ?_⟩
    split_ifs
    exacts [⟨.done safe e, rfl⟩, fun _ _ => rfl]
  · intro z x u shut r hr opens
    exact shut fun sane => (moves_left x sane r hr).2 z opens zero sane
  · refine fun z => Coupled.pure ((Classical.em _).symm.imp_right fun _ => ⟨⟨rfl, start, (Nat.zero_le _).trans_lt lt⟩, fun _ => none,
      congrArg (·, l) Keygen.Whole.Start.merge_none.symm, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        ⟨_, rfl, fun a _ => ?_⟩, fun a _ l => absurd (show 30 ≤ 22 from l) (by decide), fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, nofun⟩, fun _ => rfl⟩)
    exact ((congrArg (_ + ·) (zero_smul ..)).trans (add_zero _)).symm
  · rintro a u v ⟨-, tb, e, -, -, lost, cell, -, tie, -⟩ -
    obtain ⟨y', e', -⟩ := tie.desk
    exact ⟨cell, by dsimp only; rw [lost, e, e']⟩
end Graupel.Adaptive.Keygen.NetBack
