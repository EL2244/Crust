import MoulinUnaided.Proof.Whole.Committees.LinesNetBase
import MoulinUnaided.Proof.Whole.Committees.Stay
open _root_.Common Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
variable {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop} {view : ∀ x, Λ.σ x → View G It}
  {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

variable (route) in
def placed (l : List ℕ) (ρ : ℕ) : Fin (n + 1) := (route (l.idxOf ρ) ρ).getD 0
theorem sub_births {K : Kinds} (l : List ℕ) (y : Turn G It B.Other) (d : Done K) : l ⊆ births B l y d := by
  unfold births
  split
  · split_ifs
    exacts [fun _ => id, List.subset_append_left _ _]
  · exact fun _ => id
theorem placed_births {K : Kinds} {l : List ℕ} {y : Turn G It B.Other} {d : Done K} {ρ} (h : ρ ∈ births B l y d) :
    placed route (births B l y d) ρ = placed route l ρ := by
  unfold births at h ⊢
  split at h
  swap; · rfl
  next ρ' _ =>
    split_ifs at h ⊢ with e
    · rfl
    by_cases h' : ρ ∈ l
    · rw [placed, List.idxOf_append_of_mem h', placed]
    · obtain rfl : ρ = ρ' := by simpa [h'] using h
      rw [placed, List.idxOf_append_of_notMem h', List.idxOf_cons_self, placed, List.idxOf_eq_length h']; rfl
theorem births_widen {K : Kinds} (l : List ℕ) (y : Turn G It B.Other) (x : Fin (n + 1)) (d : Done K) :
    births B l y (widen x d) = births B l y d := by
  cases d <;> first | rfl | simp only [births, widen]
def Born (l : List ℕ) (s : St G It Λ) : Prop := ∀ x, ∀ y ∈ (s x).1.runs, ∀ ρ, y.task.kind = .make ρ → ρ ∈ l
theorem born_run {σ : Type} {B : Stack G It Pad Share Long σ R} {C : Codes G It Pad Share Long} {b : Book G It} {v v' o N x m}
    (h : Noting C B b v v' o N x m) : ∀ y ∈ m.2.runs, y ∈ b.runs ∨ m.1 = .started ∧ ∃ j name, x = .start j y.task name := by
  cases h with
  | started j t name => exact fun y hy => (List.mem_append.1 hy).imp_right fun h => ⟨rfl, j, name, by rw [List.mem_singleton.1 h]⟩
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := C) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | opened | turned => rcases pad_cases (A := C) (B := B) (b := b) _ with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact fun _ => .inl
  | _ => exact fun _ => .inl
variable {s : All G It Λ} {T : Tab Λ.V}
theorem Admits.lines {x y} (h : Admits B A route Λ q s x y) : Lines.Admits B A (placed route s.born) q (s.lines · |>.1) x y := by
  cases y with
  | start j t name =>
    obtain ⟨ρ | _ | _⟩ := t
    exacts [show placed route s.born ρ = x by rw [placed, show route _ ρ = some x from h]; rfl, h, h]
  | _ => trivial

variable (B A nb route Λ) in
abbrev starting (p : P) : Game (P × Unit) (Call.Reply (n := n) B) α :=
  { game B A nb route Λ with first := fun _ => (game B A nb route Λ).first p }
variable (B) in
def next (s : All G It Λ) (y : Turn G It B.Other) (d : Done (chained G It Pad Share Long)) (t : St G It Λ) : All G It Λ :=
  ⟨births B s.born y d, t⟩
theorem law_line (x : Fin (n + 1)) {γ : Type} (f : β × Book G It → γ) (y : Coin.Prog Q R (β × Book G It)) :
    ((lazyT Λ.ν (raise ((fun r => (r.1, q, r.2)) <$> (fun r => (f r.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$>
      (ofCoins y).serve (Λ.host x) (s.lines x).2)) T).map fun r => (r.1.1, r.1.2, r.2)) =
    (run (Λ.at x) y ((s.lines x).2, T)).map fun r => (f r.1, (q, { s with lines := Function.update s.lines x (r.1.2, r.2.1) }), r.2.2) := by
  rw [run_eq]
  simp only [raise_map, lazyT_map, PMF.map_comp]; rfl
theorem law_pass_no {x y} (h : ¬ Admits B A route Λ q s x y) (off) : (starting B A nb route Λ p).law (.pass x y off) ((q, s), T) =
    .pure (((none, (s.lines x).1), .nothing), (q, s), T) := by
  rw [Game.law]
  dsimp only [host]
  rw [if_neg h]
  exact PMF.pure_map ..
theorem law_pass_yes {x y} (h : Admits B A route Λ q s x y) (off) : (starting B A nb route Λ p).law (.pass x y off) ((q, s), T) =
    ((Lines.starting B A nb (placed route s.born) Λ p).law (.pass x y off) ((q, s.lines), T)).map fun r =>
      (r.1, (r.2.1.1, next B s y r.1.2 r.2.1.2), r.2.2) := by
  rw [Game.law, Game.law]
  dsimp only [host, Lines.host]
  rw [if_pos h, if_pos h.lines]
  simp only [raise_map, lazyT_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [Function.comp_apply, next, births_widen]
variable (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hB
theorem law_book (x) : (starting B A nb route Λ p).law (.book x) ((q, s), T) =
    .pure (((s.lines x).1, view x (s.lines x).2), (q, s), T) := by
  refine (law_line x Prod.fst _).trans ?_
  rw [layer, run_map, (hB x).look, PMF.pure_map, PMF.pure_map]
  simp only [Prod.mk.eta, Function.update_eq_self]
theorem law_free (y) : ∀ r ∈ ((starting B A nb route Λ p).law (.free y) ((q, s), T)).support, r.2.1 = (q, s) := by
  intro r hr
  have e : (starting B A nb route Λ p).law (.free y) ((q, s), T) = _ := law_line 0 Prod.fst (layer (A q) B nb (.free y) (s.lines 0).1)
  rw [e] at hr
  obtain ⟨r', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := DigestLayer.law_free (A := A q) (nb := nb) (hB 0) (fun _ _ => pure true) y (s.lines 0, T) _
    (by rw [law_atop]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r', h, rfl⟩)
  dsimp only at this ⊢
  rw [this, Function.update_eq_self]
theorem law_cases (y : Call n B) (q s T) : (∀ r ∈ ((starting B A nb route Λ p).law y ((q, s), T)).support, r.2.1 = (q, s)) ∨
    ∃ x c off, Admits B A route Λ q s x c ∧ ((starting B A nb route Λ p).law y ((q, s), T)).map Prod.snd =
      ((Lines.starting B A nb (placed route s.born) Λ p).law (.pass x c off) ((q, s.lines), T)).map fun r =>
        ((r.2.1.1, next B s c r.1.2 r.2.1.2), r.2.2) := by
  cases y with
  | pass x c off =>
    by_cases h : Admits B A route Λ q s x c
    · exact .inr ⟨x, c, off, h, by rw [law_pass_yes h, PMF.map_comp]; rfl⟩
    · exact .inl fun r hr => by rw [law_pass_no h] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | book x => exact .inl fun r hr => by rw [law_book hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | free y => exact .inl (law_free hB y)
theorem Born.step {rt x c off} (h : Born s.born s.lines) :
    ∀ r ∈ ((Lines.starting B A nb rt Λ p).law (.pass x c off) ((q, s.lines), T)).support, Born (births B s.born c r.1.2) r.2.1.2 := by
  intro r hr
  rw [law_pass_lines hB] at hr
  split_ifs at hr
  swap; · cases (PMF.mem_support_pure_iff _ _).1 hr; exact fun x y hy ρ e => sub_births _ _ _ (h x y hy ρ e)
  obtain ⟨r', h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨_, _, _, _, hn⟩ := noting_of_passing h'
  intro x' y hy ρ e
  by_cases hx : x' = x
  swap; · exact sub_births _ _ _ (h x' y (by simpa only [Function.update_of_ne hx] using hy) ρ e)
  subst hx
  rcases born_run hn y (by simpa only [Function.update_self] using hy) with hy | ⟨e', j, name, rfl⟩
  · exact sub_births _ _ _ (h x' y hy ρ e)
  rw [births_widen, show r'.1.2 = .started from e', show y.task = ⟨.make ρ⟩ from congrArg Task.mk e]
  simp only [births]
  split_ifs with h''
  exacts [h'', List.mem_append_right _ (List.mem_singleton_self _)]
end MoulinUnaided.Whole.DigestLayer.Lines.Stay
