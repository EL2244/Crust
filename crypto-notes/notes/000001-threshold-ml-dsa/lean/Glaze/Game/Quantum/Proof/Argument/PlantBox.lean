import Glaze.Game.Quantum.Proof.Argument.Tables
/-! # A path of nodes that are drawn up to a height

A box on the oracle of a pool's tree. A call of `path` names the siblings on the way to a leaf. The box draws the leaf and the nodes up to height
`j`, lists these nodes, and reads the others. One step of reprogramming leads from `j` to `j + 1`. -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Plant
open Common hiding Vec box
open Common.Hop Function Classical Tables
open scoped ENNReal
open Reprogram (atop)

abbrev Pair := Dig × Dig
/-- Listed nodes by their height, where lower heights are looked up first. -/
abbrev Lists := ℕ → Pair → Option Dig
def find (T : Lists) (x : Pair) : Option Dig := (List.range 18).findSome? (T · x)
def seen (T : Lists) (g : Pair → Dig) : Pair → Dig := atop (find T) g
/-- The point of the parent of `c`, by the side of `c` and its sibling. -/
def point (s : Bool × Dig) (c : Dig) : Pair := if s.1 then (c, s.2) else (s.2, c)
inductive Ask | node (x : Pair) | path (d : ℕ) (s : ℕ → Bool × Dig)
abbrev Ask.Ans : Ask → Type | node _ => Dig | path .. => ℕ → Dig
def Ask.isNode : Ask → Bool | node _ => true | path .. => false
/-- The leaf at height 0, and the nodes above it. -/
def child (h : ℕ) : PMF Dig := if h = 0 then (Common.unif Seed).map widen else Common.unif Dig
def drawn : PMF (ℕ → Dig) := (each 18 fun h => child h).map fun w h => if l : h < 18 then w ⟨h, l⟩ else 0
variable (s : ℕ → Bool × Dig)
def listed (c : ℕ → Dig) (k : ℕ) (T : Lists) : Lists := fun h =>
  if 0 < h ∧ h ≤ k then update (T h) (point (s (h - 1)) (c (h - 1))) (some (c h)) else T h
/-- Reads `n` nodes above height `h`. -/
def rise {Q : Type} {R : Q → Type} (read : Pair → Prog Q R Dig) : ℕ → ℕ → (ℕ → Dig) → Prog Q R (ℕ → Dig)
  | 0, _, c => pure c
  | n + 1, h, c => do let y ← read (point (s h) (c h)); rise read n (h + 1) (update c (h + 1) y)
def risen (f : Pair → Dig) : ℕ → ℕ → (ℕ → Dig) → ℕ → Dig
  | 0, _, c => c
  | n + 1, h, c => risen f n (h + 1) (update c (h + 1) (f (point (s h) (c h))))
def growing (j : ℕ) : (x : Ask) → Lists → Prog Pair (fun _ => Dig) (x.Ans × Lists)
  | .node x, T => (·, T) <$> (find T x).elim (call x) pure
  | .path d s, T => do
    let c ← sample drawn; let k := min j (min d 17); let T := listed s c k T
    (·, T) <$> rise s (fun x => (find T x).elim (call x) pure) (min d 17 - k) k c
def grove (j : ℕ) : Game Unit Ask.Ans Bool := box (fun _ => Common.unif Dig) (fun _ _ => none) (growing j) fun _ => True
/-- The box at a fixed table. -/
def grows (j : ℕ) (g : Pair → Dig) : (x : Ask) → Lists → PMF (x.Ans × Lists)
  | .node x, T => .pure (seen T g x, T)
  | .path d s, T => drawn.map fun c => let k := min j (min d 17); let T := listed s c k T; (risen s (seen T g) (min d 17 - k) k c, T)

theorem drawn_update {h : ℕ} (l : h < 18) (φ : (ℕ → Dig) → ℝ≥0∞) :
    mean drawn φ = mean (child h) fun a => mean drawn fun c => φ (update c h a) := by
  simp only [drawn, mean_map]
  rw [mean_each_update _ ⟨h, l⟩]
  refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg φ (funext fun k => ?_)))
  by_cases e : k = h
  · subst e; simp [l]
  · simp [update_apply, e, Fin.ext_iff]
theorem law_rise {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {read : Pair → Prog Q R Dig} {f : Pair → Dig} {t : τ}
    (e : ∀ x, lawWith H (read x) t = .pure (f x, t)) (n h c) : lawWith H (rise s read n h c) t = .pure (risen s f n h c, t) := by
  induction n generalizing h c with
  | zero => rfl
  | succ n ih => rw [rise, lawWith_seq, e, PMF.pure_bind, ih, risen]
theorem fixed_rise {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {read : Pair → Prog Q R Dig} {f : Pair → Dig}
    (e : ∀ x, fixed g (read x) = .pure (f x)) (n h c) : fixed g (rise s read n h c) = .pure (risen s f n h c) := by
  induction n generalizing h c with
  | zero => rfl
  | succ n ih => rw [rise, Hop.fixed_bind, e, PMF.pure_bind, ih, risen]
theorem fixed_find (T : Lists) (g : Pair → Dig) (x : Pair) : fixed g ((find T x).elim (call x) pure) = .pure (seen T g x) := by
  unfold seen atop; cases find T x <;> rfl
theorem fixed_growing (j : ℕ) (g : Pair → Dig) (x : Ask) (T : Lists) : fixed g (growing j x T) = grows j g x T := by
  cases x with
  | node x => rw [growing, Hop.fixed_map, fixed_find, PMF.pure_map, grows]
  | path d s =>
    simp only [growing, grows, Hop.fixed_bind, Hop.fixed_map, KeyOnly.fixed_sample, fixed_rise s (fixed_find _ g), PMF.pure_map]
    rfl
theorem calls_rise {Q : Type} {R : Q → Type} {o : Q → Bool} {read : Pair → Prog Q R Dig} {w : ℕ} (e : ∀ x, Law.Calls o (read x) w) (n h c) :
    Law.Calls o (rise s read n h c) (n * w) := by
  induction n generalizing h c with
  | zero => trivial
  | succ n ih => exact calls_le (e _) (fun _ => ih ..) (by rw [Nat.succ_mul]; omega)

/-! ## The step to one more height -/
abbrev Low := Prog (Redraw.Call Pair Dig) (Redraw.Call.Reply Dig)
def ask (x : Pair) : Low Dig := call (R := Redraw.Call.Reply Dig) (.ask x)
/-- Notes the value of the oracle at the points of the first `k` nodes. -/
def note (c : ℕ → Dig) : ℕ → (Pair → Dig) → Low (Pair → Dig)
  | 0, A => pure A
  | k + 1, A => do let a ← ask (point (s k) (c k)); note c k (update A (point (s k) (c k)) a)
def noted (f : Pair → Dig) (c : ℕ → Dig) (k : ℕ) (A : Pair → Dig) (x : Pair) : Dig := if ∃ h < k, x = point (s h) (c h) then f x else A x
/-- What moves the value of the oracle at a listed point to the listed value. -/
def shift (T : Lists) (A : Pair → Dig) (x : Pair) : Dig := (find T x).elim 0 (· - A x)
/-- The call of `set` draws the child at height `j` and names the point of its parent. -/
def naming (j : ℕ) : PMF (List Pair × Dig) := (child j).map fun a => ([point (s j) a], a)
def stepping (j : ℕ) : (x : Ask) → Lists × (Pair → Dig) → Low (x.Ans × Lists × (Pair → Dig))
  | .node x, u => (·, u) <$> (find u.1 x).elim (ask x) pure
  | .path d s, u => do
    let c ← sample drawn
    let A ← note s c (min j (min d 17)) u.2
    if j < min d 17 then
      let z ← call (R := Redraw.Call.Reply Dig) (.set (naming s j))
      let a := z.elim 0 (·.2); let T := listed s (update c j a) j u.1; let y ← ask (point (s j) a)
      (·, T, A) <$> rise s (fun x => (find T x).elim (ask x) pure) (min d 17 - (j + 1)) (j + 1)
        (update (update c j a) (j + 1) (shift T A (point (s j) a) + y))
    else pure (c, listed s c (min d 17) u.1, A)
variable (m : ℕ) (new : Bool) (g : Pair → Dig)
abbrev Held := ℕ × (Pair → Option Dig)
def redrawn (y : Redraw.Call Pair Dig) (t : Held) : PMF (Redraw.Call.Reply Dig y × Held) := fixed g (Rule.redrawHost m (1 / 2 ^ 384) new y t)
theorem law_ask (x : Pair) (t : Held) : lawWith (redrawn m new g) (ask x) t = .pure (atop t.2 g x, t) := by
  rw [ask, lawWith_call, redrawn, Rule.redrawHost, atop]; cases t.2 x <;> rfl
theorem law_find (T : Lists) (t : Held) (x : Pair) :
    lawWith (redrawn m new g) ((find T x).elim (ask x) pure) t = .pure (seen T (atop t.2 g) x, t) := by
  rw [seen, atop]; cases find T x; exacts [law_ask .., rfl]
theorem law_note (c k A) (t : Held) : lawWith (redrawn m new g) (note s c k A) t = .pure (noted s (atop t.2 g) c k A, t) := by
  induction k generalizing A with
  | zero => exact congrArg (fun A => PMF.pure (A, t)) (funext fun x => by simp [noted])
  | succ k ih =>
    rw [note, lawWith_seq, law_ask, PMF.pure_bind, ih]
    refine congrArg (fun A => PMF.pure (A, t)) (funext fun x => ?_)
    simp only [noted, Nat.exists_lt_succ_right, update_apply]
    by_cases a : ∃ h < k, x = point (s h) (c h) <;> by_cases b : x = point (s k) (c k) <;> simp_all
theorem widen_injective : Injective widen := LeftInverse.injective (g := narrow) fun x => funext fun i => by simp [narrow, widen]
theorem point_injective (s : Bool × Dig) : Injective (point s) := fun a b e => by
  unfold point at e; split_ifs at e <;> simp_all
theorem room (j : ℕ) {c : ℕ} (l : c < m) : Rule.Room m (1 / 2 ^ 384) c (naming s j) := ⟨l, fun x => by
  have one {β : Type} [Fintype β] [Nonempty β] (f : β → Pair) (inj : Injective f) (big : 2 ^ 384 ≤ (Fintype.card β : ℝ≥0∞)) :
      mean (Common.unif β) (fun b => ind (x ∈ [f b])) ≤ .ofReal (1 / 2 ^ 384) := by
    refine (mean_unif_set {b | x ∈ [f b]} 1 (Set.encard_le_one_iff.2 fun a b ha hb => inj ?_)).trans ?_
    · simp only [Set.mem_setOf, List.mem_singleton] at ha hb; exact ha.symm.trans hb
    · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simpa using big
  rw [← mean_ind_true, naming, mean_map, mean_map, child]
  split_ifs
  · rw [mean_map]; exact one _ ((point_injective _).comp widen_injective) card_Seed.ge
  · refine one _ (point_injective _) ?_
    rw [card_Dig]; exact pow_le_pow_right₀ one_le_two (by omega)⟩
theorem mean_one {X Y : Type} [Fintype Y] [Nonempty Y] (x : X) (f : (Fin [x].length → Y) → ℝ≥0∞) (f' : Y → ℝ≥0∞)
    (e : ∀ y, f y = f' (y (0 : Fin 1))) : mean (Common.unif (Fin [x].length → Y)) f = mean (Common.unif Y) f' :=
  (congrArg _ (funext e)).trans (mean_unif_congr (Equiv.funUnique (Fin 1) Y) f')
/-- A call of `path` that passes height `j`. -/
theorem mean_path {j d : ℕ} (l : j < min d 17) (u : Lists × (Pair → Dig)) (t : Held) (r : t.1 < m) (φ) :
    mean (lawWith (redrawn m new g) (stepping j (.path d s) u) t) φ = mean drawn fun c => mean (child j) fun a => mean (Common.unif Dig) fun y =>
      let T := listed s (update c j a) j u.1; let A := noted s (atop t.2 g) c j u.2; let x := point (s j) a
      let W := if new then update t.2 x (some y) else t.2
      φ ((risen s (seen T (atop W g)) (min d 17 - (j + 1)) (j + 1) (update (update c j a) (j + 1) (shift T A x + atop W g x)), T, A), t.1 + 1, W) := by
  simp only [stepping, mean_lawWith_sample, mean_lawWith_seq, law_note, mean_pure, if_pos l, min_eq_left l.le, lawWith_call,
    law_ask, mean_lawWith_map, law_rise s (law_find m new g _ _)]
  refine congrArg _ (funext fun c => ?_)
  rw [redrawn, Rule.redrawHost, if_pos (room s m j r)]
  simp only [fixed, naming, mean_bind, mean_map, mean_pure]
  refine congrArg _ (funext fun a => ?_)
  refine mean_one (point (s j) a) _ _ fun y => ?_
  rw [show Redraw.write t.2 [point (s j) a] y = update t.2 (point (s j) a) (some (y (0 : Fin 1))) by
    rw [Redraw.write, Redraw.write]; congr; exact Subsingleton.elim ..]
  rfl
theorem law_short {j d : ℕ} (l : ¬ j < min d 17) (u : Lists × (Pair → Dig)) (t : Held) : lawWith (redrawn m new g) (stepping j (.path d s) u) t =
    drawn.map fun c => ((c, listed s c (min d 17) u.1, noted s (atop t.2 g) c (min d 17) u.2), t) := by
  simp only [stepping, lawWith_sample, lawWith_seq, law_note, PMF.pure_bind, if_neg l, min_eq_right (not_lt.1 l), lawWith_pure,
    PMF.bind_map]
  rfl

end Glaze.Game.Quantum.Argument.Plant
