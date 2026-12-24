import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Ties
import Graupel.Adaptive.Keygen.Proof.NetBack.Owed
/-! # Part (b) on real messages: the game for h lies in the static game around the cell -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Moulin.Engine (Crs)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Program (rules Attacker)
open Net (Seat Base Far string rivals)
open NetBack (owes grown owes_congr Pays)
open Rounds (Joint Move tracked moves fell Matched tracked_eq upper state remote afterwards)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {s : Crs (Far N h)}

/-! ## Whole runs on the table samplers -/
abbrev Layer (J : Joint N) := Prop × Rounds.Front J × Finset Party
variable (loads c s) in
def Clean (u : (Prop × Finset Party) × State T J F h) (v : Layer J × Rounds.Right T J loads F c h) : Prop :=
  u.1.2 = u.2.1.2 ∧ (v.1.1 ↔ u.1.1) ∧ (u.2.1.1.world.runs h).length ≤ 1 ∧ Matched loads c 1 s u.2 (v.1.2, v.2)
theorem clean_step (hN : N ≤ 128) (x : Move T J F) (u v) (e : Clean loads c s u v) :
    Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Clean loads c s r.2 r'.2) 1 0
      (under (strict T J loads F c h (string s)) (watching T J F h) x u)
      (under (upper T J loads F c 1 h) (layered (tabled loads c h (string s))) x v) := by
  obtain ⟨⟨f, C₀⟩, ⟨u, C⟩, y⟩ := u
  obtain ⟨⟨l, u', C'⟩, y'⟩ := v
  obtain ⟨e₀, flag, one, e⟩ := e
  obtain rfl : C₀ = C := e₀
  obtain rfl : C' = C₀ := e.1
  have shape : layered (tabled loads c h (string s)) x (l, u', C') = (fun r => (r.1.1, l ∨ r.2 ∨ x = .late (.fall h.party) ∧ #C' + 1 < T, r.1.2)) <$>
      (agreeing (tabled loads c h (string s)) x (u', C') >>= fun r => (r, ·) <$> passing u' r.2.1) := by
    refine Eq.symm ((Prog.bind_assoc ..).trans (congrArg _ (funext fun r => Prog.bind_assoc ..)))
  simp only [under, watching, shape, lawWith_map, lawWith_call, PMF.map_comp]
  refine Coupled.map ((move_both hN x e one).mono (fun r r' q => .inr ⟨q.1, q.2.1.symm, or_congr flag (or_iff_right q.2.2.1), q.2.2.2⟩) le_rfl le_rfl)
variable (loads c s) in
/-- The chance of the layer over the steps P. -/
def around (P : Steps loads c h (T := T) (J := J) (F := F)) (X : Caller T J F) : ℝ≥0∞ :=
  mean (lawWith (under (upper T J loads F c 1 h) (layered P)) X ((False, .start J, ∅), .init _, fun _ => none,
    state loads c 1 s ⟨[], [], [], []⟩ false (Rounds.first T J F) fun _ => none)) fun r => win (ro (Wire.Cell.law J.late))
      ((Rounds.host T J loads F c h).last (if r.2.1.1 ∨ r.2.1.2.1.went h.party = none then spoilt r.1 else r.1) r.2.2.2.2.1.2.2.1.2) r.2.2.2.2.2
theorem tied_le (hN : N ≤ 128) (A : Rounds.Adversary T J F) :
    (mean (lawWith (strict T J loads F c h (string s)) (wary T J F h A (string s)) (outset T J F h)) fun r =>
      ind (r.2.1.1.went h.party ≠ none) * verdict T J loads F c h r.1 r.2) ≤ around loads c s (tabled loads c h (string s)) (A (string s)) := by
  have run := Keygen.Whole.Mirror.run (Lost := fun _ => False) (fun _ _ => False.elim) (clean_step (loads := loads) (c := c) (s := s) hN)
    (A (string s)) (s := ((False, ∅), outset T J F h))
    (t := ((False, .start J, ∅), .init _, fun _ => none, state loads c 1 s ⟨[], [], [], []⟩ false (Rounds.first T J F) fun _ => none))
    ⟨rfl, Iff.rfl, Nat.zero_le _, rfl, notMem_empty _, fun _ => none, ⟨[], [], [], []⟩, [], false, .init _, ⟨rfl, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd rfl q, fun _ => rfl, fun _ _ => rfl, nofun⟩, nofun,
      ⟨nofun, fun _ q => absurd rfl q, nofun, nofun, nofun, nofun⟩, rfl⟩, fun _ => rfl, _, _, _, by rw [merge_none]; rfl, rfl⟩
  refine ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)).trans_le
    ((run _ _ (fun _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)) ?_).trans_eq ((add_zero _).trans (one_mul _)))
  rintro ⟨f, ⟨l, C⟩, u, y⟩ ⟨_, ⟨l', u'⟩, y'⟩ (⟨⟨⟩⟩ | ⟨rfl, -, flag, -, -, -, τ, W, ps, b, z, fronts, -, v, t, g, rfl, rfl⟩)
  dsimp only at flag fronts ⊢
  by_cases went : u.1.went h.party = none
  · exact (mul_eq_zero_of_left (ind_neg fun q => q went) _).le.trans zero_le
  refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
  rw [if_congr (show l' ∨ u'.1.went h.party = none ↔ l from (or_iff_left fun m => went ((congrFun fronts.went _).symm.trans m)).trans flag) rfl rfl]
  exact le_rfl

/-! ## Exact draws in the engine -/
section
variable {τ α : Type} {g : (x : Rounds.Upper T J loads F c h ⊕ Rounds.Toss J) → τ →
  PMF (Two (Rounds.Upper.Ans T J loads F c h) (MoulinUnaided.EngineWire.Tosses.Call.Ans (J.plan ∅)) x × τ)}
variable (g) in
/-- The price b pays for p' in the place of p, where w reads the world from the result. -/
def Covers (b : ℝ≥0∞) (w : α → Net.World N) (p p' : Rounds.Under T J loads F c h α) : Prop := ∀ t,
  (∀ r ∈ (lawWith g p t).support, owes h 1 (w r.1) ≤ b) ∧ ∀ G : α × τ → ℝ≥0∞,
    mean (lawWith g p t) (fun r => grown (owes h 1 (w r.1)) * G r) ≤ grown b * mean (lawWith g p' t) G
variable {b : ℝ≥0∞} {w : α → Net.World N}
theorem Covers.same {p} (e : Yields (fun a => owes h 1 (w a) ≤ b) p) : Covers g b w p p := fun _ =>
  ⟨e.law, fun _ => (mean_mono _ fun r m => mul_le_mul_left (NetBack.grown_mono (e.law r m)) _).trans_eq (mean_mul ..)⟩
theorem Covers.bind {β : Type} (u : Rounds.Under T J loads F c h β) {f f' : β → _} (e : ∀ a, Covers g b w (f a) (f' a)) :
    Covers g b w (u >>= f) (u >>= f') := fun t =>
  ⟨fun r m => let ⟨a, _, m⟩ := mem_lawWith_seq.1 m; (e a.1 a.2).1 r m, fun G => by
    rw [mean_lawWith_seq, mean_lawWith_seq, ← mean_mul]; exact mean_mono _ fun a _ => (e a.1 a.2).2 G⟩
/-- What follows keeps the world. -/
theorem Covers.then {β : Type} {w' : β → Net.World N} {p p'} (e : Covers g b w p p') {f : α → Rounds.Under T J loads F c h β}
    (k : ∀ a, Yields (fun y => w' y = w a) (f a)) : Covers g b w' (p >>= f) (p' >>= f) := fun t =>
  ⟨fun r m => let ⟨a, q, m⟩ := mem_lawWith_seq.1 m; (k a.1).law r m ▸ (e t).1 a q, fun G => by
    rw [mean_lawWith_seq, mean_lawWith_seq]
    refine le_trans (mean_mono _ fun a _ => ?_) ((e t).2 _)
    rw [← mean_mul]
    exact mean_mono _ fun r m => by rw [(k a.1).law r m]⟩
theorem Covers.map {β : Type} {w' : β → Net.World N} {p p'} (e : Covers g b w p p') {f : α → β} (k : ∀ a, w' (f a) = w a) :
    Covers g b w' (f <$> p) (f <$> p') := e.then (f := fun a => pure (f a)) k
theorem watch_runs (p : Rounds.Under T J loads F c h _) (i d) (u : Net.World N) {b} (l : owes h 1 u ≤ b) : Yields (fun r => owes h 1 r.2 ≤ b)
    (p >>= Rounds.watch T J loads F c h i d u) := leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun _ _ =>
  leaves_bind (leaves_true _) fun _ _ => by
    refine le_trans (owes_congr fun j q => ?_).le l
    rcases y with _ | y
    · exact update_of_ne q ..
    · dsimp only [Option.elim_some]; split_ifs <;> exact update_of_ne q ..
theorem moves_covers (s C) (x : Move T J F) (u : Rounds.Front J) (fin : owes h 1 u.world ≠ ⊤) : Covers g (owes h 1 u.world) (·.2.world)
    (moves 1 (tabled loads c h s) C x u) (moves 1 (far T loads F c J h s) C x u) := by
  have stay {α : Type} (a : α) : Covers g (owes h 1 u.world) (fun r : α × Rounds.Front J => r.2.world) (pure (a, u)) (pure (a, u)) := .same le_rfl
  have keep {α β : Type} (p : Rounds.Under T J loads F c h β) (f : β → α) : Covers g (owes h 1 u.world) (fun r : α × Rounds.Front J => r.2.world)
      ((fun y => (f y, u)) <$> p) ((fun y => (f y, u)) <$> p) := .same (leaves_map _ fun _ => le_rfl)
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨y, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin =>
      simp only [moves]
      cases u.went i
      exacts [stay _, keep _ id]
    case seat => exact stay _
    all_goals exact keep _ id
  · simp only [moves]
    split_ifs with l
    · exact stay _
    refine Covers.map (w := (·.2)) ?_ fun _ => rfl
    by_cases q : j = h
    · subst q
      simp only [tabled, far, Rounds.far, ne_eq, not_true_eq_false, if_false]
      exact .same (watch_runs _ _ _ _ (owes_congr fun k ne => update_of_ne ne ..).le)
    simp only [tabled, far, Rounds.far, if_pos q]
    rw [NetBack.begin_eq]
    refine Pays.sample (NetBack.settle_le q (a := ⟨[], none, none⟩) (by simp [Net.World.fresh]) [] (NetBack.entire j s) fin fun x e => ?_)
    rw [← NetBack.owes_fresh q (by omega), e]
    exact add_le_add le_self_add (NetBack.entire_le ..)
  · simp only [moves]
    split_ifs
    · exact stay _
    exact .same fun _ _ _ => le_rfl
  · simp only [moves]
    rcases run : (u.world.runs j)[i]? with _ | a
    · exact stay _
    rcases wait : a.wait with _ | ⟨e, k⟩
    · simp only [Option.bind_some, wait, Option.bind_none, Option.elim_none]; exact stay _
    rcases (u.lines j i).nonces with _ | ns
    · simp only [Option.bind_some, wait, Option.map_none, Option.elim_none]; exact stay _
    simp only [Option.bind_some, wait, Option.map_some, Option.elim_some]
    generalize (if a.dg = [] then ns else r.nonces) = ns'
    generalize (if a.dg = [] then names else (u.lines j i).names) = names'
    split_ifs
    · exact stay _
    refine .bind _ fun ok => ?_
    split_ifs
    swap
    · exact stay _
    refine .bind _ fun y => ?_
    cases y
    · exact stay _
    refine Covers.then (w := fun y : _ × Net.World N => y.2) ?_ fun y => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => Eq.refl y.2
    by_cases q : j = h
    · subst q
      simp only [tabled, far, Rounds.far, ne_eq, not_true_eq_false, if_false]
      exact .same (watch_runs _ _ _ _ le_rfl)
    simp only [tabled, far, Rounds.far, if_pos q]
    refine Pays.sample ?_
    rw [Net.goes, NetBack.goes, wait]
    exact NetBack.settle_le q run _ _ fin fun z e => e ▸ add_le_add_right (by
      rw [NetBack.owed, wait]; exact le_iSup (fun r => NetBack.toll (k r).run) _) _
  · simp only [moves]
    rcases Option.bind _ _ with _ | ⟨a, k⟩
    · exact stay _
    dsimp only [Option.elim_some]
    split_ifs
    · exact stay _
    refine .bind _ fun ok => ?_
    split_ifs
    exacts [.same (leaves_map _ fun _ => le_rfl), stay _]
  · exact keep _ id
  · simp only [moves]; split_ifs; exacts [keep _ some, stay _]
  · exact stay _
  · simp only [moves]; split_ifs; exacts [keep _ some, stay _]
theorem layered_covers (s) (x : Move T J F) (u : Layer J) (fin : owes h 1 u.2.1.world ≠ ⊤) : Covers g (owes h 1 u.2.1.world) (·.2.2.1.world)
    (layered (tabled loads c h s) x u) (layered (far T loads F c J h s) x u) := by
  have plain : Covers g (owes h 1 u.2.1.world) (·.2.1.world) (tracked 1 (tabled loads c h s) x u.2) (tracked 1 (far T loads F c J h s) x u.2) := by
    rw [tracked_eq, tracked_eq]
    exact (moves_covers s _ x _ fin).map fun _ => rfl
  refine Covers.then (w := fun y : _ × Rounds.Front J × Finset Party => y.2.1.world) ?_ fun y => leaves_bind (leaves_true _) fun _ _ => Eq.refl y.2.1.world
  cases x
  case pass => simp only [agreeing]; split_ifs; exacts [plain, .same le_rfl]
  all_goals exact plain
end
attribute [local irreducible] NetBack.owes NetBack.grown layered tabled far in
theorem run_le {τ α : Type} (g) (s) (X : Prog (Move T J F) (Move.Ans T J F) α) (t : τ) (G : α × Layer J × τ → ℝ≥0∞) :
    mean (lawWith (under g (layered (tabled loads c h s))) X ((False, .start J, ∅), t)) G ≤
      .ofReal (Real.exp (N * 2 ^ (-75.79 : ℝ))) * mean (lawWith (under g (layered (far T loads F c J h s))) X ((False, .start J, ∅), t)) G := by
  have pays (x : Move T J F) (u : Layer J × τ) (i : owes h 1 u.1.2.1.world ≠ ⊤) := layered_covers (loads := loads) (c := c) (g := g) s x u.1 i u.2
  have start := NetBack.owes_start h 1
  rw [Nat.cast_one, mul_one] at start
  refine le_trans (mean_mono _ fun r _ => le_mul_of_one_le_left' (NetBack.one_le_grown (owes h 1 r.2.1.2.1.world)))
    ((NetBack.weighed (under g (layered (tabled loads c h s))) (under g (layered (far T loads F c J h s))) (fun u : Layer J × τ => grown (owes h 1 u.1.2.1.world))
      (fun u => owes h 1 u.1.2.1.world ≠ ⊤) (fun x u i r m => ?_) (fun x u G i => ?_) X ((False, .start J, ∅), t) start.2 G).trans (mul_le_mul_left start.1 _))
  · obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ne_top_of_le_ne_top i ((pays x u i).1 y q)
  · simp only [under, mean_map]; exact (pays x u i).2 _
theorem around_le (X : Caller T J F) : around loads c s (tabled loads c h (string s)) X ≤
    .ofReal (Real.exp (N * 2 ^ (-75.79 : ℝ))) * around loads c s (far T loads F c J h (string s)) X := run_le ..

/-! ## The static game -/
attribute [local irreducible] Moulin.Engine.crs in
theorem chance_eq (A : Rounds.Adversary T J F) : .ofReal (((afterwards T J loads F c h).real (rules N N (rivals N h) 0 1)).chance (cell T loads F c J h A)) =
    mean (stringP (Far N h)) fun s => around loads c s (far T loads F c J h (string s)) (A (string s)) := by
  have e : ((afterwards T J loads F c h).real (rules N N (rivals N h) 0 1)).play (cell T loads F c J h A) =
      (Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (cell T loads F c J h A ((), s)).serve
        (Rounds.stat T J loads F c 1 h) (state loads c 1 s ⟨[], [], [], []⟩ false (Rounds.first T J F) fun _ => none).1 >>= fun r =>
          (decide ·) <$> (Rounds.host T J loads F c h).last r.1 r.2.2.2.1.2 : Wire.Code J.late Bool) := by
    simp only [Game.play, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower, Hop.play]
    refine (LawfulMonad.bind_assoc ..).trans (congrArg (Moulin.Engine.draws Moulin.Engine.crs >>= ·) (funext fun s => ?_))
    exact congrArg ((cell T loads F c J h A ((), s)).serve (Rounds.stat T J loads F c 1 h)
      (state loads c 1 s ⟨[], [], [], []⟩ false (Rounds.first T J F) fun _ => none).1 >>= ·) (funext fun r => (Functor.map_map (fun x : Prop => decide x) _
        ((Rounds.host T J loads F c h).last r.1 r.2.2.2.1.2 : Wire.Code J.late Prop)).trans (congrArg (· <$> _) (funext fun x => by simp)))
  rw [Hop.chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_eq_lawWith, ← mean_ind_eq, mean_map, e]
  refine (Net.mean_draws (ro (Wire.Cell.law J.late)) ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_))
  simp only [cell, aside, serving_eq, around, mean_lawWith_map, mean_lawWith_serve]
  refine congrArg _ (funext fun r => (mean_lawWith_map ..).trans (congrArg _ (funext fun y => ?_)))
  simp
theorem lies : Lies := fun T N J loads E F c h A hN => by
  rw [chance_eq, ← mean_mul]
  exact mean_mono _ fun s _ => (tied_le hN A).trans (around_le _)
end Graupel.Adaptive.Keygen.RoundsBack.Part
