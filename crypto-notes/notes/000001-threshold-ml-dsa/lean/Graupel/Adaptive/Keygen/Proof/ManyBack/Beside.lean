import Graupel.Adaptive.Keygen.Proof.ManyBack.Exact.Engine
import Graupel.Adaptive.Keygen.Proof.ManyBack.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Beside
/-! # Part (b) for many key generations: each move of the cell under the simulator, beside the parties' own code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins scene lawD Quiet)
open Graupel.Keygen.Whole (Names Padded Halves Public)
open Graupel.Keygen.Whole.Mirror (bind_same map_same with_left of_left)
open Graupel.Keygen.Program (rules)
open Net (Seat Base World Opens Tosses Far string root named rivals)
open Net.Exact (far state)
open Many (Target proj renamed mem_proj proj_run)
open Many.Exact (Beside More Gone Stopped touch touched farther)
open NetBack (Firsts Mid mid lo Long advance settle begin goes advance_quiet settle_eq advance_bind after_tape begin_of flip law_below
  playing_safe refuses left_named first_alike long_stays Modest)
open Back.Gather (Low low)
variable {T N : ℕ} (loads : Table → Prop) {D : Tape} {E : Evaluator} {F : Primitives E} (c : Count) (n : ℕ) {h : Seat N} (m : ℕ)
  (U : Back.Under T N F) (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (s : Crs (Far N h)) (π : Trapdoor (Far N h))

variable (D h) in
abbrev Left := (Prop × World N × Desk D) × Tosses N × Net.Exact.Stat h (Back.Lone × Low U)
def left : (x : Bare T N F) → Left D h U → PMF (x.Ans T N D F × Left D h U) :=
  under (farther c h (lo h U P d b o)) (serving T N loads D F c n h m (string s))
/-- The parties' own code, where the toss of a tag of run m is drawn at once. -/
def eager (x : Bare T N F) (u : World N × Firsts N × (Prop × Desk D) × Back.Lone) :=
  guessed T N loads D F n h m P d b o (string s) π x u >>= fun r => (touch h m r.2.1 : Mid T N F Unit) >>= fun _ => pure r
def right : (x : Bare T N F) → NetBack.Right D U → PMF (x.Ans T N D F × NetBack.Right D U) := under (mid U) (eager loads n m P d b o s π)
variable {U}
def Lost (u : Left D h U) : Prop := u.1.1 ∨ Stopped h m u.1.2.1 ∧ h.party ∉ u.1.2.2.fallen ∨ Long u.2.2.1.2
def Alongside (u : Left D h U) (v : NetBack.Right D U) : Prop := ∃ W, u.2.2 = state s π W (v.1.2.2.2, v.2.2) ∧
  Beside h m v.1.1 v.2.1 u.1.2.1 u.2.1 W v.1.1.passed ∧ More m v.1.1.passed s π (v.1.2.1 h)[m]?.toList v.1.1 W ∧
  (v.1.2.1 h).length = (v.1.1.runs h).length ∧ u.1.1 = v.1.2.2.1.1 ∧ u.1.2.2 = v.1.2.2.1.2 ∧ h.party ∉ u.1.2.2.fallen ∧
  (v.1.1.passed = false → v.1.2.2.2.1 = false)
variable {loads c n m P d b o s π}

/-! ## Starts -/
theorem settle_length {w : World N} {j i y p t} : ∀ r ∈ (lawWith (mid U) (touched h m (sample (settle w j i y p))) t).support,
    (r.1.2.runs h).length = (w.runs h).length := fun r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨(_ | k) | ⟨v, k⟩, l⟩, -, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hy).1 <;>
    rw [mem_lawWith_pure.1 hr, ← e] <;> exact Many.length_put ..
section
variable {γ : Type} {p : Moulin.Engine.PartyProg (Base N) γ} (q : Quiet p) (g : γ → Moulin.Engine.Steps (Base N) (Net.Ends N)) (j : Seat N) (i : ℕ)
variable (h m U p) in
/-- A start on exact draws, and then the draw of a toss. -/
def opens (w : World N) (t : Tosses N × Low U) := (advance p (w.tape j)).bind fun y => y.1.elim (fun x => (lawWith (mid U) (touched h m
  (sample (settle { w with tape := update w.tape j y.2 } j i [] (g x)))) t).map fun r => ((some x, r.1), r.2)) fun _ => .pure ((none, none, w), t)
include q
theorem start_of {β : Type} (w : World N) (f : _ → β × World N × Firsts N × (Prop × Desk D) × Back.Lone) (e : ∀ r, (f r).2.1 = r.2.2) (t) :
    lawWith (mid U) ((f <$> sample ((advance p (w.tape j)).bind fun y => y.1.elim (fun x => (settle { w with tape := update w.tape j y.2 } j i []
      (g x)).map (some x, ·)) fun _ => .pure (none, none, w))) >>= fun r => (touch h m r.2.1 : Mid T N F Unit) >>= fun _ => pure r) t =
    (opens h m U p g j i w t).map fun r => (f r.1, r.2) := by
  rw [bind_map_left, lawWith_sample_seq, PMF.bind_bind, opens, PMF.map_bind]
  refine bind_congr_support _ fun y m => ?_
  obtain ⟨x, q⟩ := advance_quiet q _ y m
  obtain ⟨_, l⟩ := y
  cases q
  simp only [Sum.elim_inl, PMF.bind_map, touched, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_apply, e, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
attribute [local irreducible] settle advance in
theorem opens_length {w t} : ∀ r ∈ (opens h m U p g j i w t).support, (r.1.2.2.runs h).length = (w.runs h).length := fun r hr => by
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨x, e⟩ := advance_quiet q _ y hy
  rw [e, Sum.elim_inl] at hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := settle_length v hv
  exact this
theorem start_other (hN : N ≤ 128) {a w τ τ' w' W f z l} (near : Beside h m w τ w' τ' W a) (more : More m a s π f w W) (own : ¬ (j = h ∧ i = m)) :
    Coupled (fun r r' => Gone m l a s π (z, l) f (r.1.2, r.2) r') 1 0 (opens h m U p g j i w (τ, l))
      (lawWith (farther c h (lo h U P d b o)) (sample (settle w' j i [] (OptionT.lift p >>= g))) (τ', state s π W (z, l))) := by
  rw [settle_eq, Moulin.Engine.run_lift_bind, advance_bind, lawWith_sample, PMF.map_comp, PMF.map_bind, opens]
  have first : Coupled (fun y y' => (∃ x, y.1 = .inl x) ∧ y.1 = y'.1 ∧ (j ≠ h → y.2 = y'.2)) 1 0 (advance p (w.tape j)) (advance p (w'.tape j)) := by
    refine with_left ?_ (advance_quiet q _)
    by_cases l : j = h
    · have := Coupled.refl (Net.Exact.ahead p)
      rw [← Net.Exact.exact_law _ (w.tape j)] at this
      conv at this => rhs; rw [Net.Exact.exact_law, ← Net.Exact.exact_law _ (w'.tape j)]
      exact this.of_map.mono (fun _ _ e => ⟨e, fun n => absurd l n⟩) le_rfl le_rfl
    · rw [near.tape l]; exact (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, fun _ => rfl⟩) le_rfl le_rfl
  refine Coupled.mono (first.bind (k₂ := 1) (ε₂ := 0) ?_) (fun _ _ => id) (one_mul _).le (add_zero _).le
  rintro ⟨y, t⟩ ⟨y', t'⟩ ⟨⟨x, u⟩, v, e⟩
  dsimp only at u v e
  subst u v
  have := Many.Exact.other_gone (c := c) (lo := lo h U P d b o) (g₀ := low U) (m₀ := l) (z := (z, l)) hN (near.tapes j t t' e)
    (f := f) ⟨more.early, more.noted⟩ own (d := []) (fun _ => nofun) (g x)
  rw [lawWith_sample, settle_eq { w' with tape := _ }, PMF.map_comp] at this
  simp only [update_self, comp_def, after_tape] at this
  intro G G' one le
  simp only [Sum.elim_inl]
  exact (mean_map ..).trans_le (this _ G' (fun _ => one _) fun r r' e => le _ _ e)
end
attribute [local irreducible] advance settle Moulin.Engine.drawn Moulin.Engine.Scene.party in
theorem start_own (hN : N ≤ 128) {a w τ τ' w' W f z l} (near : Beside h m w τ w' τ' W a) (more : More m a s π f w W)
    (len : (w.runs h).length = m) : Coupled (fun r r' => Gone m l a s π (z, l) [r.1.1] (r.1.2, r.2) r') 1 0
      (opens h m U (Moulin.Engine.drawn h) ((scene (rules N N ∅ 0 0) (string s) (Net.task _)).party h) h m (w.fresh h) (τ, l))
      (lawWith (farther c h (lo h U P d b o)) (Many.up T N F c h (Net.static T N F c h (.start h (Net.task _)) >>=
        Many.watch T N F c h m [] (w'.fresh h))) (τ', state s π W (z, l))) := by
  have zero : W.runs.length = 0 := near.link.len.2.trans (by simp [proj, len])
  rw [Many.Exact.law_up, Net.static, lawWith_call_seq, Net.Exact.far_start hN s π W _ (zero ▸ one_pos), PMF.bind_bind, PMF.map_bind, opens]
  refine Coupled.mono ((first_alike _).bind (k₂ := 1) (ε₂ := 0) ?_) (fun _ _ => id) (one_mul _).le (add_zero _).le
  rintro ⟨_, t⟩ x rfl
  simp only [Sum.elim_inl, PMF.bind_map, PMF.map_bind, zero]
  have := Many.Exact.start_from (c := c) (lo := lo h U P d b o) (g₀ := low U) (m₀ := l) (z := (z, l)) hN near more len x t
  intro G G' one le
  exact (mean_map ..).trans_le (this _ G' (fun _ => one _) fun r r' e => le _ _ e)
theorem reply_length {C u y} {w : World N} {t} : ∀ r ∈ (lawWith (mid U) (touched h m (Net.engine N n C (fun e d => call (Sum.inr (e, root d))) u
    (fun j i r x a w => sample (goes N j i r x a w)) (.inr y) w)) t).support, (r.1.2.runs h).length = (w.runs h).length := fun r hr => by
  obtain ⟨j, i, r', x⟩ := y
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  simp only [Net.engine] at hy
  rcases e : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [e] at hy
  · rw [mem_lawWith_pure.1 hy]
  rw [Option.elim_some] at hy
  rcases e' : a.wait with _ | v <;> rw [e'] at hy
  · rw [mem_lawWith_pure.1 hy]
  rw [Option.elim_some] at hy
  split_ifs at hy
  · obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨⟨(_ | k) | ⟨v, k⟩, l⟩, -, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hy).1 <;> rw [← e] <;> exact Many.length_put ..
  · rw [mem_lawWith_pure.1 hy]; exact Many.length_put ..
theorem find_alike {α β : Type} {p : α → Bool} {f : α → β} : ∀ {l l' : List α}, l'.length = l.length →
    (∀ (i : ℕ) a a', l[i]? = some a → l'[i]? = some a' → p a' = p a ∧ (p a → f a' = f a)) → (l'.find? p).map f = (l.find? p).map f
  | [], [], _, _ => rfl
  | a :: l, a' :: l', len, e => by
    have rest := find_alike (p := p) (f := f) (Nat.succ.inj len) fun i => e (i + 1)
    obtain ⟨u, v⟩ := e 0 a a' rfl rfl
    rcases q : p a with _ | _
    · simp only [List.find?_cons, u, q, rest]
    · simp only [List.find?_cons, u, q, Option.map_some, v q]

/-! ## One move -/
section
variable (hN : N ≤ 128) {lost : Prop} {w w' : World N} {k : Desk D} {f : Firsts N} {z : Back.Lone} {τ τ' : Tosses N} {l : Low U}
  {W : Moulin.Engine.World (Far N h)} (near : Beside h m w τ w' τ' W w.passed) (more : More m w.passed s π (f h)[m]?.toList w W)
  (len : (f h).length = (w.runs h).length) (safe : h.party ∉ k.fallen) (waits : w.passed = false → z.1 = false)
include hN in
theorem still {α : Type} (y : α) {τ τ' w₂ w₂' W₂ a a₂} (l) (near : Beside h m w₂ τ w₂' τ' W₂ a) :
    lawWith (mid U) ((touch h m w₂ : Mid T N F Unit) >>= fun _ => pure (y, w₂, (a₂ : Firsts N × (Prop × Desk D) × Back.Lone))) (τ, l) =
      .pure ((y, w₂, a₂), τ, l) := by
  rw [lawWith_seq, show lawWith (mid U) (touch h m w₂) (τ, l) = _ from Many.Exact.touch_old hN near, PMF.pure_bind]; rfl
include safe waits in
theorem gone {α : Type} {f₂ : Firsts N} {r : (α × World N) × Tosses N × Low U} {r'} (g : Gone m l w.passed s π (z, l) (f₂ h)[m]?.toList r r')
    (len : (f₂ h).length = (r.1.2.runs h).length) :
    Lost m (U := U) ((lost, r'.1.2, k), r'.2) ∨ r'.1.1 = r.1.1 ∧ Alongside m s π ((lost, r'.1.2, k), r'.2) ((r.1.2, f₂, (lost, k), z), r.2) := by
  rcases g with g | ⟨⟨e, τ, τ', W, e₁, e₂, near⟩, more⟩
  · exact .inl (.inr (.inl ⟨g, safe⟩))
  · rw [e₂] at more
    have q := near.passed.1
    exact .inr ⟨e.symm, W, by rw [e₁, e₂], by rw [e₁, e₂]; exact q.symm ▸ near, q.symm ▸ more, len, rfl, rfl, safe, fun u => waits (q ▸ u)⟩
include near more in
/-- The layer holds all rows of another session. -/
theorem rows_other {y} (g : ¬ Target N h m y) : w'.rows (string s) y = w.rows (string s) y := by
  funext i
  unfold Net.World.rows Moulin.Engine.nth
  refine dite_congr rfl (fun lt => ?_) fun _ => rfl
  by_cases p : (⟨i, lt⟩ : Seat N) = h
  swap
  · simp only [near.others p]
  simp only [p]
  have e {β : Type} (x : Option (Net.Run N)) (g : Net.Ends N → β) (y : β) : (x.bind (·.kept)).elim y g = (x.map (·.kept.elim y g)).getD y := by
    cases x <;> rfl
  rw [e, e, find_alike (near.len h) fun j a a' run run' => ?_]
  by_cases q : j = m
  swap
  · cases run'.symm.trans ((near.runs h j fun u => q u.2).trans run); exact ⟨rfl, fun _ => rfl⟩
  subst q
  obtain ⟨_, u, same, dg, far', twin⟩ := near.own run
  cases run'.symm.trans same
  refine ⟨by rw [dg], fun e => ?_⟩
  have nil : a.dg = [] := by_contra fun ne => g (of_decide_eq_true e ▸ Many.target_of ne (near.nonce j a run))
  have none := (more.noted.2 0 u far').2.early (by rw [twin.digest, Many.moved, nil]; rfl)
  rcases v : a.kept with _ | κ
  · rcases v' : a'.kept with _ | κ'
    · rfl
    · simp only [Option.elim_some, Option.elim_none, twin.empty κ' v']
  · have := twin.kept κ v
    rw [none] at this; exact this.elim
variable (loads c n m P d b o s π lost w w' k f z τ τ' l W) in
/-- The answers to the move x are alike, or the cell is lost. -/
def Alike (x : Bare T N F) : Prop := Coupled (fun r r' => Lost m (U := U) (r'.1.2, r'.2) ∨ r'.1.1 = r.1.1 ∧ Alongside m s π (r'.1.2, r'.2) (r.1.2, r.2)) 1 0
  (lawWith (mid U) (eager loads n m P d b o s π x (w, f, (lost, k), z)) (τ, l))
  (lawWith (farther c h (lo h U P d b o)) (serving T N loads D F c n h m (string s) x (lost, w', k)) (τ', state s π W (z, l)))
include hN near more len safe waits
attribute [local irreducible] advance settle Moulin.Engine.drawn Moulin.Engine.Scene.party
theorem base_alike (x) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inl (.base x)) := by
  unfold Alike
  have right : lawWith (mid U) (eager loads n m P d b o s π (.inl (.base x)) (w, f, (lost, k), z)) (τ, l) =
      (lawWith (lo h U P d b o) (playing T N h.party F loads D x k) (z, l)).map fun r =>
        ((r.1.1, w, f, (lost ∨ x = .fall h.party ∧ #k.fallen + 1 < T, r.1.2), r.2.1), τ, r.2.2) := by
    refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((lawWith_map ..).trans (congrArg (PMF.map _) ((law_below ..).trans
      (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_serve ..)))))))).trans ?_)
    simp only [PMF.bind_map, PMF.map_comp]
    exact congrArg (PMF.bind _) (funext fun r => still hN _ _ near)
  have left : lawWith (farther c h (lo h U P d b o)) (serving T N loads D F c n h m (string s) (.inl (.base x)) (lost, w', k)) (τ', state s π W (z, l)) =
      (lawWith (lo h U P d b o) (playing T N h.party F loads D x k) (z, l)).map fun r =>
        ((r.1.1, lost ∨ x = .fall h.party ∧ #k.fallen + 1 < T, w', r.1.2), τ', state s π W r.2) := by
    refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((Many.Exact.law_up ..).trans (congrArg (PMF.map _)
      (Net.Exact.far_onward s π W _ _ (Plays.left_playing x k))))).trans ?_)
    simp only [PMF.map_comp, comp_def]
  rw [left, right]
  refine map_same _ fun r q => .inr ⟨rfl, W, rfl, near, more, len, rfl, rfl, ?_, fun e => (left_named (Plays.left_playing x k) _ r q).trans (waits e)⟩
  refine playing_safe (loads := loads) (g := lo h U P d b o) call (fun t r q => refuses t r (lawWith_call .. ▸ q)) x safe (z, l) r ?_
  rwa [via_self]
theorem start_alike (j) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inl (.start j)) := by
  unfold Alike
  simp only [eager, guessed, widened, NetBack.guessed, NetBack.netted, serving, Net.engine, near.len]
  by_cases q : j.party ∉ k.fallen ∧ (w.runs j).length < n
  swap
  · rw [if_neg q, if_neg q, pure_bind, still hN _ _ near]
    exact Coupled.pure (.inr ⟨rfl, W, rfl, near, more, len, rfl, rfl, safe, waits⟩)
  rw [if_pos q, if_pos q]
  unfold begin
  rw [start_of (Quiet.drawn j) _ j _ _ _ (fun _ => rfl), lawWith_map]
  refine Coupled.map ?_
  have grown (x) : (update f j (f j ++ [x]) h).length = ((w.fresh j).runs h).length := by
    by_cases e : h = j
    · subst e; simp only [Net.World.fresh, update_self, List.length_append, len, List.length_singleton]
    · simp only [Net.World.fresh, update_of_ne e, len]
  by_cases own : j = h ∧ (w.runs j).length = m
  · obtain ⟨rfl, e⟩ := own
    rw [if_pos ⟨rfl, e⟩, e]
    refine (with_left (start_own hN near more e) (opens_length (Quiet.drawn j) _ j _)).mono (fun r r' g => ?_) le_rfl le_rfl
    refine gone safe waits (l := l) (r := (r.1.2, r.2)) (f₂ := update f j (f j ++ [r.1.1])) ?_ ((grown _).trans g.1.symm)
    rw [update_self, show (f j ++ [r.1.1])[m]? = some r.1.1 from (len.trans e) ▸ List.getElem?_concat_length ..]
    exact g.2
  · rw [if_neg own, begin_of _ _ _ (Quiet.drawn j)]
    have := start_other (c := c) (U := U) (P := P) (d := d) (b := b) (o := o) (z := z) (l := l) (Quiet.drawn j)
      ((scene (rules N N ∅ 0 0) (string s) (Net.task _)).party j) j (w.runs j).length hN (near.fresh_other own) ⟨more.early, more.noted⟩ own
    refine (with_left this (opens_length (Quiet.drawn j) _ j _)).mono (fun r r' g => ?_) le_rfl le_rfl
    refine gone safe waits (l := l) (r := (r.1.2, r.2)) (f₂ := update f j (f j ++ [r.1.1])) ?_ ((grown _).trans g.1.symm)
    have same : (update f j (f j ++ [r.1.1]) h)[m]? = (f h)[m]? := by
      by_cases e : h = j
      · subst e
        rw [update_self]
        rcases lt_or_ge m (f h).length with u | u
        · exact List.getElem?_append_left u
        · have : (f h).length < m := u.lt_of_ne fun v => own ⟨rfl, len ▸ v⟩
          rw [List.getElem?_eq_none_iff.2 u, List.getElem?_eq_none_iff.2 (by simp; omega)]
      · rw [update_of_ne e]
    rw [same]; exact g.2
theorem reply_alike (j i r held) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inl (.reply j i r held)) := by
  unfold Alike
  have shape : eager (T := T) (F := F) loads n m P d b o s π (.inl (.reply j i r held)) (w, f, (lost, k), z) =
      (fun r => (r.1, r.2, f, (lost, k), z)) <$> touched h m (Net.engine N n k.fallen (fun e d => call (Sum.inr (e, root d)))
        (fun _ _ w => pure (none, w)) (fun j i r x a w => sample (goes N j i r x a w)) (.inr (j, i, r, held)) w) := by
    simp only [eager, guessed, widened, NetBack.guessed, NetBack.netted, touched, bind_map_left, _root_.map_bind, map_pure]
  rw [shape, lawWith_map]
  simp only [serving]
  rw [lawWith_map]
  exact Coupled.map ((with_left (Many.Exact.reply_gone (g₀ := low U) hN near more safe j i r held _ _) reply_length).mono
    (fun r r' g => gone safe waits g.2 (len.trans g.1.symm)) le_rfl le_rfl)
theorem coin_alike (e y) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inl (.coin e y)) := by
  unfold Alike
  simp only [eager, guessed, widened, NetBack.guessed, NetBack.netted, serving, near.opened_iff]
  split_ifs with a
  · rw [bind_map_left, lawWith_seq, lawWith_map]
    have := (Many.Exact.look_both (c := c) (lo := lo h U P d b o) (g₀ := low U) (m₀ := l) (s := s) (π := π) (z := (z, l)) hN near a.1
      (a.2 h safe)).bind (k₂ := 1) (ε₂ := 0) (Rel₂ := fun r r' => Lost m (U := U) (r'.1.2, r'.2) ∨ r'.1.1 = r.1.1 ∧
        Alongside m s π (r'.1.2, r'.2) (r.1.2, r.2)) (f := fun r => lawWith (mid U) ((touch h m w : Mid T N F Unit) >>= fun _ =>
          pure (some r.1, w, f, (lost, k), z)) r.2) (f' := fun r => .pure ((some r.1, lost, w', k), r.2)) ?_
    · rw [one_mul, add_zero] at this; exact this
    rintro ⟨x, _⟩ ⟨_, _⟩ ⟨⟨⟩, τ, τ', ⟨⟩, ⟨⟩, near⟩
    rw [still hN _ _ near]
    exact Coupled.pure (.inr ⟨rfl, W, rfl, near, more, len, rfl, rfl, safe, waits⟩)
  · rw [pure_bind, still hN _ _ near]
    exact Coupled.pure (.inr ⟨rfl, W, rfl, near, more, len, rfl, rfl, safe, waits⟩)
theorem pass_alike (y) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inl (.pass y)) := by
  unfold Alike
  simp only [eager, guessed, widened, NetBack.guessed, NetBack.netted, serving, near.tagged_iff, near.passed.2]
  by_cases q : Target N h m y ∧ ¬ w.passed ∧ w.Tagged k.fallen .final y
  swap
  · have e {α : Type} (u v : α) : (if Target N h m y then (pure ((), if ¬ w.passed ∧ w.Tagged k.fallen .final y then u else v) : Mid T N F _)
        else pure ((), v)) = pure ((), v) := by
      split_ifs with a a'
      exacts [(q ⟨a, a'⟩).elim, rfl, rfl]
    rw [e, if_neg q, pure_bind, still hN _ _ near]
    exact Coupled.pure (.inr ⟨trivial, W, rfl, near, more, len, rfl, rfl, safe, waits⟩)
  have new : w.passed = false := Bool.eq_false_iff.2 q.2.1
  have near₂ : Beside h m { w with passed := true } τ { w' with passed := true } τ' { W with passed := [0] } true :=
    { near with link := near.link.pass 0, passed := ⟨rfl, rfl⟩ }
  rw [if_pos q.1, if_pos q.2, if_pos q, pure_bind, still hN _ _ near₂, lawWith_map, Many.Exact.law_up, Net.static, lawWith_call, PMF.map_comp]
  have tag := q.2.2 h safe
  obtain ⟨a, run, rfl⟩ := near.ended q.1 tag
  obtain ⟨a', e, run', dg, far', twin⟩ := near.own run
  obtain ⟨ne, i, x, run₀, -, last⟩ := near.link.tagged _ _ ((mem_proj q.1).2 tag)
  obtain rfl : x = Many.moved h m a := by simpa [proj, run] using List.mem_of_getElem? run₀
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 (last rfl).2.1
  have ended := twin.kept κ kept
  rcases kept' : e.kept with _ | κ' <;> rw [kept'] at ended
  · exact ended.elim
  obtain ⟨out, u⟩ := Option.isSome_iff_exists.1 ended.2.2
  obtain ⟨draws, read⟩ := more.noted.2 0 e far'
  by_cases modest : Modest e.x
  swap
  · refine flip (of_left _ fun r q _ => .inl (.inr (.inr ?_)))
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    rw [Net.Exact.far_eq] at hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact long_stays _ ⟨_, List.mem_map_of_mem (List.mem_of_getElem? far'), Net.Exact.leads hN twin.party (by rw [twin.digest]; rfl), modest⟩ x hx
  rcases Net.Exact.far_pass (c := c) (n := 1) (lo := lo h U P d b o) hN s π W (z, l) (Many.moved h m a).dg far' twin.party twin.digest kept'
    (ended.2.1.symm.trans u) one_pos (near.link.new new) (near.link.tag_iff.2 ((mem_proj q.1).2 tag)) with v | v <;> rw [v]
  · rw [PMF.pure_map]; exact Coupled.pure (.inl (.inl (.inr rfl)))
  have sums : e.sums ∘ Net.field = Moulin.Engine.Reading.sums a.dg := by
    obtain ⟨r, last⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 q.1.ne)
    funext x
    simp only [Moulin.Engine.Run.sums, twin.digest, named, Many.moved, List.getLast?_map, Moulin.Engine.Reading.sums, last, Option.map_some,
      Option.elim_some, comp_apply]
    exact congrArg r.body.ring ((Net.field_field x).trans (Net.field_self x))
  have found : W.run e.dg h = some e := by
    rcases v : W.runs with _ | ⟨_, l⟩ <;> rw [v] at far' <;> cases far'
    rw [Moulin.Engine.World.run, v]
    exact List.find?_cons_of_pos (decide_eq_true ⟨twin.party, rfl⟩)
  obtain ⟨short, hand⟩ := Moulin.Engine.Reading.joins (n := 1) hN π W e κ' out twin.party (by rw [twin.digest]; rfl) read.first read.rest
    (read.sound κ' kept') modest found kept'
  rw [sums] at short hand
  obtain ⟨one, two⟩ := Net.first_of (p := (·.dg = a.dg)) run (decide_eq_true rfl) fun j x e v => near.only e (of_decide_eq_true v ▸ q.1)
  have drawn : (f h)[m]? = some (some (Net.drawsDown e.x)) := by
    generalize (f h)[m]? = v at draws ⊢
    cases v
    exacts [(nomatch draws), draws]
  have total := Moulin.Engine.Reading.total_own (w := w) (f := f) (d := a.dg) (k := κ) (out := out)
    ⟨a, by rw [two]; exact run, kept, by rw [two]; exact drawn, u⟩ safe short
  have row : w.rows (string s) a.dg h.party = Keygen.Program.held (Keygen.Program.unlisted (out.held.map
      ((scene (rules N N ∅ 0 0) (string s) (Net.task _)).share h κ'.σ))) := by
    rw [Net.World.rows, Moulin.Engine.nth, dif_pos ((Net.party_val hN h).trans_lt h.2)]
    simp only [Net.party_val hN, Fin.eta, one, Option.bind_some, show a.kept = some κ from kept, Option.elim_some, u, ended.1]
  obtain ⟨y, z, C⟩ := z
  obtain rfl : y = false := waits new
  simp only [lo, under, Back.alone, lawWith_pure, PMF.pure_map, Bool.false_eq_true, if_false]
  refine Coupled.pure (.inr ⟨trivial, { W with passed := [0] }, ?_, near₂, ⟨fun _ => ⟨_, q.1, tag⟩, more.noted⟩, len, ?_, ?_, safe, nofun⟩)
  · rw [hand, total, row, ended.1]; rfl
  · simp only [total, reduceCtorEq, comp_apply]
  · simp only [near.rows hN q.1, comp_apply]
theorem tape_alike (j) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inl (.tape j)) := by
  unfold Alike
  simp only [eager, guessed, widened, NetBack.guessed, NetBack.netted, serving]
  rw [pure_bind, still hN _ _ near]
  exact Coupled.pure (.inr ⟨ite_congr rfl (fun p => near.tape fun q => safe (q ▸ p)) fun _ => rfl, W, rfl, near, more, len, rfl, rfl, safe, waits⟩)
theorem side_alike (x) : Alike loads c n m P d b o s π lost w w' k f z τ τ' l W (.inr x) := by
  unfold Alike
  simp only [eager, guessed, widened, serving]
  rw [pure_bind, still hN _ _ near]
  refine Coupled.pure (.inr ⟨?_, W, rfl, near, more, len, rfl, rfl, safe, waits⟩)
  simp only [side, near.tagged_iff]
  exact ite_congr rfl (fun _ => congrArg some (ite_congr rfl (fun _ => rfl) fun g => congrArg some (rows_other near more g))) fun _ => rfl
end
theorem step (hN : N ≤ 128) (x : Bare T N F) (u : Left D h U) (v : NetBack.Right D U) (e : Alongside m s π u v) :
    Coupled (fun r r' => Lost m r.2 ∨ r.1 = r'.1 ∧ Alongside m s π r.2 r'.2) 1 0 (left loads c n m U P d b o s x u)
      (right loads n m U P d b o s π x v) := by
  obtain ⟨⟨lost, w', k⟩, τ', _⟩ := u
  obtain ⟨⟨w, f, ⟨lost', k'⟩, z⟩, τ, l⟩ := v
  obtain ⟨W, e₀, near, more, len, e₁, e₂, safe, waits⟩ := e
  dsimp only at e₀ near more len e₁ e₂ safe waits
  subst e₀ lost' k'
  refine flip (Coupled.map (show Alike loads c n m P d b o s π lost w w' k f z τ τ' l W x from ?_))
  rcases x with (x | j | ⟨j, i, r, held⟩ | ⟨e, y⟩ | y | j) | x
  exacts [base_alike hN near more len safe waits x, start_alike hN near more len safe waits j, reply_alike hN near more len safe waits j i r held,
    coin_alike hN near more len safe waits e y, pass_alike hN near more len safe waits y, tape_alike hN near more len safe waits j,
    side_alike hN near more len safe waits x]
end Graupel.Adaptive.Keygen.ManyBack
