import Graupel.Adaptive.Keygen.Proof.NetBack.Exact.Engine
import Graupel.Adaptive.Keygen.Proof.NetBack.Tame
import Graupel.Adaptive.Keygen.Proof.NetBack.Ties
import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Join
/-! # Part (b) on the lattice engine: each move of the cell under the simulator, beside the parties' own code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins scene lawD Quiet)
open Graupel.Keygen.Whole (Names Padded Halves Public)
open Graupel.Keygen.Whole.Mirror (bind_same map_same with_left of_left)
open Graupel.Keygen.Program (rules)
open Net (Seat Base World Opens Tosses Far string root named Spare rivals)
open Net.Exact (far state Linked Dead Noted Gone touch touched near)
open Back.Gather (Low low)
variable {T N : ℕ} (loads : Table → Prop) {D : Tape} {E : Evaluator} {F : Primitives E} (c : Count) {h : Seat N} (U : Back.Under T N F)
  (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (s : Crs (Far N h)) (π : Trapdoor (Far N h))

variable (h) in
abbrev one := Back.alone T N h.party F P d.made b d.whole o (Back.totalOf d)
variable (h) in
def lo := under (low U) (one h P d b o)
variable (D h) in
abbrev Left := (Prop × World N × Desk D × Spare N) × Net.Exact.Stat h (Back.Lone × Low U)
variable (D) in
abbrev Right := (World N × Firsts N × (Prop × Desk D) × Back.Lone) × Tosses N × Low U
def left : (x : Net.Move T N F) → Left D h U → PMF (x.Ans T N D F × Left D h U) :=
  under (far c 1 h (lo h U P d b o)) (serving T N loads D F c 1 h (string s))
/-- The parties' own code, where the toss of a tag of h is drawn at once. -/
def eager (x : Net.Move T N F) (u : World N × Firsts N × (Prop × Desk D) × Back.Lone) :=
  guessed T N loads D F 1 h P d b o (string s) π x u >>= fun r => (touch h r.2.1 : Mid T N F Unit) >>= fun _ => pure r
def right : (x : Net.Move T N F) → Right D U → PMF (x.Ans T N D F × Right D U) := under (mid U) (eager loads P d b o s π)
variable {U}
def Lost (u : Left D h U) : Prop := u.1.1 ∨ Dead h u.1.2.1 ∧ h.party ∉ u.1.2.2.1.fallen ∨ Long u.2.1.2
def Alongside (u : Left D h U) (v : Right D U) : Prop := ∃ W, u.2 = state s π W (v.1.2.2.2, v.2.2) ∧ Linked h u.1.2.2.2 v.1.1 v.2.1 u.1.2.1 W ∧
  Net.Exact.Sane h v.1.1 ∧ Noted s π (v.1.2.1 h) W ∧ u.1.1 = v.1.2.2.1.1 ∧ u.1.2.2.1 = v.1.2.2.1.2 ∧ h.party ∉ u.1.2.2.1.fallen ∧
  (v.1.1.passed = false → v.1.2.2.2.1 = false)
variable {loads c P d b o s π}

/-! ## The later game -/
theorem refuses (u) : ∀ r ∈ (lo h U P d b o (.inl (.move (.corrupt h.party))) u).support, r.1 = none := fun r m => by
  obtain ⟨⟨n, z, C⟩, l⟩ := u
  simp only [lo, under, Back.alone, if_true, lawWith_pure, PMF.pure_map] at m
  rw [(PMF.mem_support_pure_iff ..).1 m]
/-- The layer never lists h as fallen, over a host g whose answer to the fall of h is none. -/
theorem playing_safe {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} 
    (e : (x : Solo.Call T N F ⊕ Names) → Prog Q R (Tamper.Named (Solo.Call.Ans T N F) Names x))
    (no : ∀ t, ∀ r ∈ (lawWith g (e (.inl (.move (.corrupt h.party)))) t).support, r.1 = none) (x) {k : Desk D} (safe : h.party ∉ k.fallen) (t) :
    ∀ r ∈ (lawWith g ((playing T N h.party F loads D x k).via e) t).support, h.party ∉ r.1.2.fallen := fun r m => by
  rcases x with x | z | ⟨i, x, O, u⟩ | i <;> simp only [playing] at m
  · split_ifs at m
    · rw [via_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact safe
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact safe
  · rw [via_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact safe
  · split_ifs at m
    · rw [via_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact safe
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact safe
  · split_ifs at m
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact safe
    erw [via_bind] at m
    obtain ⟨⟨_ | y, t'⟩, hy, m⟩ := mem_lawWith_seq.1 m
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact safe
    rw [Option.elim_some, via_map] at m
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m
    rw [ask, via_call] at hy
    exact fun q => (mem_insert.1 q).elim (fun q => by subst q; cases no t _ hy) safe
theorem left_named {α : Type} {p : Solo.Caller T N F α} (e : Plays.Left p) (u) :
    ∀ r ∈ (lawWith (lo h U P d b o) p u).support, r.2.1.1 = u.1.1 := by
  induction p generalizing u with
  | ret a => exact fun r m => by rw [mem_lawWith_pure.1 m]
  | draw q k ih => exact fun r m => let ⟨a, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih a (e a) u r m
  | ask x k ih =>
    intro r m
    obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine (ih _ (e.2 _) _ r m).trans ?_
    obtain ⟨⟨n, z, C⟩, l⟩ := u
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rcases x with (x | x | x | x | x | x) | x
    · rcases x with x | x | x | x | x | x <;> simp only [Back.alone] at hw <;> (try split_ifs at hw) <;>
        first | rw [show w = _ from mem_lawWith_pure.1 hw] | (obtain ⟨⟨y, _⟩, -, rfl⟩ := mem_lawWith_map.1 hw; first | rfl | (cases y <;> rfl))
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; rfl
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; rfl
    · rw [show w = _ from mem_lawWith_pure.1 hw]
    · rw [show w = _ from mem_lawWith_pure.1 hw]
    · simp only [Back.alone] at hw
      split_ifs at hw
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; rfl
      · rw [show w = _ from mem_lawWith_pure.1 hw]
    · exact absurd e.1 (by simp)

/-! ## One move -/
section
variable {γ : Type} {p : Moulin.Engine.PartyProg (Base N) γ} (q : Quiet p) (g : γ → Moulin.Engine.Steps (Base N) (Net.Ends N)) (j : Seat N) (i : ℕ)
variable (h U p) in
/-- A start on exact draws, and then the draw of a toss. -/
def opens (w : World N) (t : Tosses N × Low U) := (advance p (w.tape j)).bind fun y => y.1.elim (fun x => (lawWith (mid U) (touched h
  (sample (settle { w with tape := update w.tape j y.2 } j i [] (g x)))) t).map fun r => ((some x, r.1), r.2)) fun _ => .pure ((none, none, w), t)
include q
theorem start_of {β : Type} (w : World N) (f : _ → β × World N × Firsts N × (Prop × Desk D) × Back.Lone) (e : ∀ r, (f r).2.1 = r.2.2) (t) :
    lawWith (mid U) ((f <$> sample ((advance p (w.tape j)).bind fun y => y.1.elim (fun x => (settle { w with tape := update w.tape j y.2 } j i []
      (g x)).map (some x, ·)) fun _ => .pure (none, none, w))) >>= fun r => (touch h r.2.1 : Mid T N F Unit) >>= fun _ => pure r) t =
    (opens h U p g j i w t).map fun r => (f r.1, r.2) := by
  rw [bind_map_left, lawWith_sample_seq, PMF.bind_bind, opens, PMF.map_bind]
  refine bind_congr_support _ fun y m => ?_
  obtain ⟨x, q⟩ := advance_quiet q _ y m
  obtain ⟨_, l⟩ := y
  cases q
  simp only [Sum.elim_inl, PMF.bind_map, touched, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_apply, e, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
theorem start_other (hN : N ≤ 128) {a w τ w' W f z l} (net : Linked h a w τ w' W) (sane : Net.Exact.Sane h w) (noted : Noted s π f W)
    (own : j ≠ h) : Coupled (fun r r' => Gone s π a (z, l) l w.passed f (r.1.2, r.2) r') 1 0 (opens h U p g j i w (τ, l))
      (lawWith (far c 1 h (lo h U P d b o)) (sample (settle w' j i [] (OptionT.lift p >>= g))) (state s π W (z, l))) := by
  rw [settle_eq, Moulin.Engine.run_lift_bind, advance_bind, lawWith_sample, PMF.map_comp, PMF.map_bind, (net.others j own).2]
  refine bind_same _ fun y m => ?_
  obtain ⟨x, e⟩ := advance_quiet q _ y m
  obtain ⟨_, t⟩ := y
  cases e
  have := Net.Exact.settle_other (c := c) (lo := lo h U P d b o) (g := low U) (m₀ := l) (z := (z, l)) hN (net.tape_other j t) sane noted own i [] (g x)
  rw [lawWith_sample, settle_eq { w' with tape := _ }, PMF.map_comp] at this
  simp only [update_self, comp_def, after_tape] at this
  intro G G' one le
  exact (mean_map ..).trans_le (this _ G' (fun _ => one _) fun r r' e => le _ _ e)
end
theorem first_alike (t) : Coupled (fun y x => y.1 = .inl (Net.drawsDown x)) 1 0 (advance (Moulin.Engine.drawn (G := Base N) h) t)
    (lawD true (Moulin.Engine.drawn (G := Far N h) h)) := fun G G' one le => by
  have law := (Net.Exact.first_draws (C := rivals N h) h).law
  rw [Net.Exact.aheadWith, Net.Exact.ahead_quiet (Quiet.drawn (G := Far N h) h), ← Net.Exact.exact_law _ t, PMF.bind_map] at law
  have joint : Coupled (fun (u : (_ × List ℕ) × Coins (Base N)) x => u.1.1 = .inl (Net.drawsDown x)) 1 0
      ((advance (Moulin.Engine.drawn (G := Base N) h) t).bind fun y => (unif _).map (y, ·)) (lawD true (Moulin.Engine.drawn (G := Far N h) h)) := by
    refine Coupled.mono (Coupled.of_map (f := fun u : (_ × List ℕ) × Coins (Base N) => (u.1.1, u.2)) (g := Sum.inl)
      (Rel := Net.Exact.Steps (C := rivals N h) fun x x' => x = Net.drawsDown x') ?_) ?_ le_rfl le_rfl
    · rw [PMF.map_bind]; simp only [PMF.map_comp]; exact law
    · rintro ⟨⟨x | x, l⟩, v⟩ x' e
      exacts [congrArg _ e, e.elim]
  have := joint (fun u => G u.1) G' (fun _ => one _) fun u x e => le _ _ e
  simpa only [mean_bind, mean_map, mean_const] using this
attribute [local irreducible] advance settle Moulin.Engine.drawn Moulin.Engine.Scene.party in
theorem start_own (hN : N ≤ 128) {a w τ w' W f z l} (net : Linked h a w τ w' W) (sane : Net.Exact.Sane h w) (noted : Noted s π f W)
    (q : (w.runs h).length < 1) : Coupled (fun r r' => Gone s π a (z, l) l w.passed (f ++ [r.1.1]) (r.1.2, r.2) r') 1 0
      (opens h U (Moulin.Engine.drawn h) ((scene (rules N N ∅ 0 0) (string s) (Net.task _)).party h) h (w.runs h).length (w.fresh h) (τ, l))
      (lawWith (far c 1 h (lo h U P d b o)) (Net.static T N F c h (.start h (Net.task _)) >>=
        Net.watch T N F c h (w.runs h).length [] (w'.fresh h)) (state s π W (z, l))) := by
  rw [Net.static, lawWith_call_seq, Net.Exact.far_start hN s π W _ (net.len.2 ▸ q), PMF.bind_bind, opens]
  refine Coupled.mono ((first_alike _).bind (k₂ := 1) (ε₂ := 0) ?_) (fun _ _ => id) (one_mul _).le (add_zero _).le
  rintro ⟨_, t⟩ x rfl
  simp only [Sum.elim_inl, PMF.bind_map, net.len.2]
  have := Net.Exact.start_from (c := c) (lo := lo h U P d b o) (g := low U) (m₀ := l) (z := (z, l)) hN net sane noted q x t
  intro G G' one le
  exact (mean_map ..).trans_le (this _ G' (fun _ => one _) fun r r' e => le _ _ e)
section
variable (hN : N ≤ 128) {lost : Prop} {w w' : World N} {k : Desk D} {p : Spare N} {f : Firsts N} {z : Back.Lone} {τ : Tosses N} {l : Low U}
  {W : Moulin.Engine.World (Far N h)} (net : Linked h p w τ w' W) (sane : Net.Exact.Sane h w) (noted : Noted s π (f h) W)
  (safe : h.party ∉ k.fallen) (waits : w.passed = false → z.1 = false)
include hN in
theorem still {α : Type} (y : α) {τ p w₂ w₂' W₂ a₂} (l) (net : Linked h p w₂ τ w₂' W₂) : lawWith (mid U) ((touch h w₂ : Mid T N F Unit) >>= fun _ =>
    pure (y, w₂, (a₂ : Firsts N × (Prop × Desk D) × Back.Lone))) (τ, l) = .pure ((y, w₂, a₂), τ, l) := by
  rw [lawWith_seq, show lawWith (mid U) (touch h w₂) (τ, l) = _ from Net.Exact.touch_old hN net, PMF.pure_bind]; rfl
include safe waits in
theorem gone {α : Type} {f₂ : Firsts N} {r : (α × World N) × Tosses N × Low U} {r'} (g : Gone s π p (z, l) l w.passed (f₂ h) r r') :
    Lost (U := U) ((lost, r'.1.2, k, p), r'.2) ∨ r'.1.1 = r.1.1 ∧ Alongside s π ((lost, r'.1.2, k, p), r'.2) ((r.1.2, f₂, (lost, k), z), r.2) := by
  rcases g with g | ⟨⟨e, q, τ, W, e₁, e₂, net⟩, sane, noted⟩
  · exact .inl (.inr (.inl ⟨g, safe⟩))
  · rw [e₂] at noted
    exact .inr ⟨e.symm, W, by rw [e₁, e₂], by rw [e₁]; exact net, sane, noted, rfl, rfl, safe, fun u => waits (q ▸ u)⟩
variable (loads c P d b o s π lost w w' k p f z τ l W) in
/-- The answers to the move x are alike, or the cell is lost. -/
def Alike (x : Net.Move T N F) : Prop := Coupled (fun r r' => Lost (U := U) (r'.1.2, r'.2) ∨ r'.1.1 = r.1.1 ∧ Alongside s π (r'.1.2, r'.2) (r.1.2, r.2)) 1 0
  (lawWith (mid U) (eager loads P d b o s π x (w, f, (lost, k), z)) (τ, l))
  (lawWith (far c 1 h (lo h U P d b o)) (serving T N loads D F c 1 h (string s) x (lost, w', k, p)) (state s π W (z, l)))
include hN net sane noted safe waits
attribute [local irreducible] advance settle Moulin.Engine.drawn Moulin.Engine.Scene.party
theorem base_alike (x) : Alike loads c P d b o s π lost w w' k p f z τ l W (.base x) := by
  unfold Alike
  have right : lawWith (mid U) (eager loads P d b o s π (.base x) (w, f, (lost, k), z)) (τ, l) =
      (lawWith (lo h U P d b o) (playing T N h.party F loads D x k) (z, l)).map fun r =>
        ((r.1.1, w, f, (lost ∨ x = .fall h.party ∧ #k.fallen + 1 < T, r.1.2), r.2.1), τ, r.2.2) := by
    refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((lawWith_map ..).trans (congrArg (PMF.map _) ((law_below ..).trans
      (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_serve ..)))))))).trans ?_)
    simp only [PMF.bind_map, PMF.map_comp]
    exact congrArg (PMF.bind _) (funext fun r => still hN _ _ net)
  have left : lawWith (far c 1 h (lo h U P d b o)) (serving T N loads D F c 1 h (string s) (.base x) (lost, w', k, p)) (state s π W (z, l)) =
      (lawWith (lo h U P d b o) (playing T N h.party F loads D x k) (z, l)).map fun r =>
        ((r.1.1, lost ∨ x = .fall h.party ∧ #k.fallen + 1 < T, w', r.1.2, p), state s π W r.2) := by
    refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _)
      (Net.Exact.far_onward s π W _ _ (Plays.left_playing x k))))).trans ?_)
    simp only [PMF.map_comp, comp_def, Net.Move.base.injEq]
  rw [left, right]
  refine map_same _ fun r m => .inr ⟨rfl, W, rfl, net, sane, noted, rfl, rfl, ?_, fun q => (left_named (Plays.left_playing x k) _ r m).trans (waits q)⟩
  refine playing_safe (loads := loads) (g := lo h U P d b o) call (fun t r m => refuses t r (lawWith_call .. ▸ m)) x safe (z, l) r ?_
  rwa [via_self]
theorem start_alike (j) : Alike loads c P d b o s π lost w w' k p f z τ l W (.start j) := by
  unfold Alike
  simp only [eager, guessed, netted, serving, Net.engine, net.length]
  by_cases q : j.party ∉ k.fallen ∧ (w.runs j).length < 1
  swap
  · rw [if_neg q, if_neg q, pure_bind, still hN _ _ net]
    exact Coupled.pure (.inr ⟨rfl, W, rfl, net, sane, noted, rfl, rfl, safe, waits⟩)
  rw [if_pos q, if_pos q]
  unfold begin
  rw [start_of (Quiet.drawn j) _ j _ _ _ (fun _ => rfl), lawWith_map]
  refine Coupled.map ?_
  by_cases own : j = h
  · subst own
    rw [if_neg (not_not.2 rfl)]
    refine (start_own hN net sane noted q.2).mono (fun r r' g => ?_) le_rfl le_rfl
    exact gone safe waits (r := (r.1.2, r.2)) (f₂ := update f j (f j ++ [r.1.1])) (by rwa [update_self])
  · rw [if_pos own, begin_of _ _ _ (Quiet.drawn j)]
    have sane' : Net.Exact.Sane h (w.fresh j) := ⟨by simpa only [Net.World.fresh, update_of_ne (Ne.symm own)] using sane.1, sane.2⟩
    have := start_other (c := c) (U := U) (P := P) (d := d) (b := b) (o := o) (z := z) (l := l) (Quiet.drawn j)
      ((scene (rules N N ∅ 0 0) (string s) (Net.task _)).party j) j (w.runs j).length hN (net.fresh_other own) sane' noted own
    refine this.mono (fun r r' g => ?_) le_rfl le_rfl
    exact gone safe waits (r := (r.1.2, r.2)) (f₂ := update f j (f j ++ [r.1.1])) (by rwa [update_of_ne (Ne.symm own)])
theorem reply_alike (j i r held) : Alike loads c P d b o s π lost w w' k p f z τ l W (.reply j i r held) := by
  unfold Alike
  have shape : eager (T := T) (F := F) loads P d b o s π (.reply j i r held) (w, f, (lost, k), z) = (fun r => (r.1, r.2, f, (lost, k), z)) <$> touched h
      (Net.engine N 1 k.fallen (fun e d => call (Sum.inr (e, root d))) (fun _ _ w => pure (none, w))
        (fun j i r x a w => sample (goes N j i r x a w)) (.inr (j, i, r, held)) w) := by
    simp only [eager, guessed, netted, touched, bind_map_left, _root_.map_bind, map_pure]
  rw [shape, lawWith_map]
  simp only [serving]
  rw [lawWith_map]
  exact Coupled.map ((Net.Exact.reply_gone (g := low U) hN net sane noted safe j i r held _ _).mono (fun r r' g => gone safe waits g) le_rfl le_rfl)
theorem coin_alike (e y) : Alike loads c P d b o s π lost w w' k p f z τ l W (.coin e y) := by
  unfold Alike
  simp only [eager, guessed, netted, serving, Net.serving, net.opened_iff, reduceCtorEq, false_and, or_false]
  split_ifs with a
  · rw [bind_map_left, lawWith_seq, lawWith_map, lawWith_map, Net.look, net.tags]
    generalize q : List.find? _ w.tags = u
    rcases u with _ | ⟨j, e', d'⟩
    swap
    · have found := List.find?_some q
      obtain ⟨rfl, rfl, same⟩ := of_decide_eq_true found
      have m := List.mem_of_find?_eq_some q
      rw [← same, show lawWith (mid U) _ (τ, l) = _ from Net.Exact.toss_some (net.coin hN a.1 m), PMF.pure_bind, still hN _ _ net, Option.elim_some,
        lawWith_map, Net.Exact.far_toss hN net a.1 m, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, W, rfl, net, sane, noted, rfl, rfl, safe, waits⟩)
    have free : ¬ Net.Owned h w (e, root y) := fun ⟨d', m, r⟩ => by simpa [r] using List.find?_eq_none.1 q _ m
    rw [Option.elim_none, net.spare _ free]
    rcases v : τ (e, root y) with _ | x
    · rw [show lawWith (mid U) _ (τ, l) = _ from Net.Exact.toss_none v, PMF.bind_map, Option.elim_none, lawWith_map, lawWith_sample,
        PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine bind_same _ fun x _ => ?_
      have net' := net.draw (a.2 h safe) free x
      exact (congrArg (Coupled _ 1 0 · _) (still hN (some x) _ net')).mpr
        (Coupled.pure (.inr ⟨rfl, W, rfl, net', sane, noted, rfl, rfl, safe, waits⟩))
    · rw [show lawWith (mid U) _ (τ, l) = _ from Net.Exact.toss_some v, PMF.pure_bind, still hN _ _ net, Option.elim_some, lawWith_pure,
        PMF.pure_map, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, W, rfl, net, sane, noted, rfl, rfl, safe, waits⟩)
  · rw [pure_bind, still hN _ _ net]
    exact Coupled.pure (.inr ⟨rfl, W, rfl, net, sane, noted, rfl, rfl, safe, waits⟩)
theorem pass_alike (y) : Alike loads c P d b o s π lost w w' k p f z τ l W (.pass y) := by
  unfold Alike
  simp only [eager, guessed, netted, serving, net.tagged_iff, net.passed]
  by_cases q : ¬ w.passed ∧ w.Tagged k.fallen .final y
  swap
  · rw [if_neg q, if_neg q, pure_bind, still hN _ _ net]
    exact Coupled.pure (.inr ⟨trivial, W, rfl, net, sane, noted, rfl, rfl, safe, waits⟩)
  rw [if_pos q, if_pos q, pure_bind, still hN _ _ (net.pass 0), lawWith_map, Net.static, lawWith_call]
  have new : w.passed = false := Bool.eq_false_iff.2 q.1
  have tag := q.2 h safe
  obtain ⟨ne, i, a, run, -, last⟩ := net.tagged _ y tag
  obtain ⟨rfl, kept, -⟩ := last rfl
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨a', e, run', far', twin⟩ := net.each i a run
  have lt := (List.getElem?_eq_some_iff.1 run).1
  obtain rfl : i = 0 := by have := sane.1; omega
  have first {α : Type} {l : List α} {x : α} (r : l[0]? = some x) {t : α → Bool} (u : t x) : l.find? t = some x ∧ l.findIdx t = 0 := by
    rcases l with _ | ⟨_, l⟩ <;> cases r
    exact ⟨List.find?_cons_of_pos u, by rw [List.findIdx_cons, u]; rfl⟩
  have ended := twin.kept κ kept
  rcases kept' : e.kept with _ | κ' <;> rw [kept'] at ended
  · exact ended.elim
  obtain ⟨out, u⟩ := Option.isSome_iff_exists.1 ended.2.2
  obtain ⟨draws, read⟩ := noted.2 0 e far'
  rw [(first run' (decide_eq_true twin.dg)).2]
  by_cases modest : Modest e.x
  swap
  · refine flip (of_left _ fun r m _ => .inl (.inr (.inr ?_)))
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [Net.Exact.far_eq] at hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact long_stays _ ⟨_, List.mem_map_of_mem (List.mem_of_getElem? far'), Net.Exact.leads hN twin.party (by rw [twin.digest]; rfl), modest⟩ x hx
  rcases Net.Exact.far_pass (c := c) (n := 1) (lo := lo h U P d b o) hN s π W (z, l) a.dg far' twin.party twin.digest kept'
    (ended.2.1.symm.trans u) one_pos (net.new new) (net.tag_iff.2 tag) with v | v <;> rw [v]
  · rw [PMF.pure_map]; exact Coupled.pure (.inl (.inl (.inr rfl)))
  have sums : e.sums ∘ Net.field = Moulin.Engine.Reading.sums a.dg := by
    obtain ⟨r, last⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 ne)
    funext x
    simp only [Moulin.Engine.Run.sums, twin.digest, named, List.getLast?_map, Moulin.Engine.Reading.sums, last, Option.map_some, Option.elim_some, comp_apply]
    exact congrArg r.body.ring ((Net.field_field x).trans (Net.field_self x))
  obtain ⟨short, hand⟩ := Moulin.Engine.Reading.joins (n := 1) hN π W e κ' out twin.party (by rw [twin.digest]; rfl) read.first read.rest
    (read.sound κ' kept') modest (first far' (decide_eq_true ⟨twin.party, rfl⟩)).1 kept'
  rw [sums] at short hand
  have total := Moulin.Engine.Reading.total_own (w := w) (f := f) (d := a.dg) (k := κ) (out := out)
    ⟨a, by rw [(first run (decide_eq_true rfl)).2]; exact run, kept, by rw [(first run (decide_eq_true rfl)).2]; exact draws, u⟩ safe short
  have row : w.rows (string s) a.dg h.party = Keygen.Program.held (Keygen.Program.unlisted (out.held.map
      ((scene (rules N N ∅ 0 0) (string s) (Net.task _)).share h κ'.σ))) := by
    rw [Net.World.rows, Moulin.Engine.nth, dif_pos ((Net.party_val hN h).trans_lt h.2)]
    simp only [Net.party_val hN, Fin.eta, (first run (t := (·.dg = a.dg)) (decide_eq_true rfl)).1, Option.bind_some, kept, Option.elim_some, u, ended.1]
  obtain ⟨n, z, C⟩ := z
  obtain rfl : n = false := waits new
  simp only [lo, under, Back.alone, lawWith_pure, PMF.pure_map, Bool.false_eq_true, if_false]
  refine Coupled.pure (.inr ⟨trivial, { W with passed := [0] }, ?_, net.pass 0, ⟨sane.1, fun _ => ⟨_, tag⟩⟩, noted, ?_, ?_, safe, nofun⟩)
  · rw [hand, total, row, ended.1]; rfl
  · simp only [total, reduceCtorEq]
  · simp only [net.rows hN]
theorem tape_alike (j) : Alike loads c P d b o s π lost w w' k p f z τ l W (.tape j) := by
  unfold Alike
  simp only [eager, guessed, netted, serving, Net.serving, reduceCtorEq, false_and, or_false]
  rw [pure_bind, still hN _ _ net]
  refine Coupled.pure (.inr ⟨ite_congr rfl (fun m => ?_) fun _ => rfl, W, rfl, net, sane, noted, rfl, rfl, safe, waits⟩)
  exact (net.others j fun q => safe (q ▸ m)).2
end
theorem step (hN : N ≤ 128) (x : Net.Move T N F) (u : Left D h U) (v : Right D U) (e : Alongside s π u v) :
    Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Alongside s π r.2 r'.2) 1 0 (left loads c U P d b o s x u) (right loads U P d b o s π x v) := by
  obtain ⟨⟨lost, w', k, p⟩, _⟩ := u
  obtain ⟨⟨w, f, ⟨lost', k'⟩, z⟩, τ, l⟩ := v
  obtain ⟨W, e₀, net, sane, noted, e₁, e₂, safe, waits⟩ := e
  dsimp only at e₀ net sane noted e₁ e₂ safe waits
  subst e₀ lost' k'
  refine flip (Coupled.map (show Alike loads c P d b o s π lost w w' k p f z τ l W x from ?_))
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨e, y⟩ | y | j
  exacts [base_alike hN net sane noted safe waits x, start_alike hN net sane noted safe waits j, reply_alike hN net sane noted safe waits j i r held,
    coin_alike hN net sane noted safe waits e y, pass_alike hN net sane noted safe waits y, tape_alike hN net sane noted safe waits j]
end Graupel.Adaptive.Keygen.NetBack
