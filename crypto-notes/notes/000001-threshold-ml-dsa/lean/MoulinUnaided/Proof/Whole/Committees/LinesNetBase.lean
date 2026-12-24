import MoulinUnaided.Proof.Whole.Committees.LinesNetOne
import MoulinUnaided.Whole.Digest.Lines
open _root_.Common Common.Coin Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

section
variable {σ : Type} (C : Codes G It Pad Share Long) (U : Reach B σ)
theorem links_on (s t) (l : List (Part G It × Option Piece)) : links C (on B U) s t l = links C B s t l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [links, ih]; rfl
theorem chain_on : Hold.chain C (on B U) = Hold.chain C B := funext fun a => by simp only [Hold.chain, links_on]
theorem lost_on (b : Book G It) : b.Lost C (on B U) ↔ b.Lost C B := by simp only [Book.Lost, chain_on]
theorem aim_on (b : Book G It) (v y) : b.aim C (on B U) v y = b.aim C B v y := by
  cases y <;> simp only [Book.aim, chain_on]
theorem deed_on (b : Book G It) (v off y) : b.deed C (on B U) nb v off y = b.deed C B nb v off y := by
  cases y <;> simp only [Book.deed, chain_on, aim_on]
theorem note_on (b : Book G It) (v v' o N y) : b.note C (on B U) v v' o N y = b.note C B v v' o N y := by
  cases y <;> simp only [Book.note, Book.first, Book.echo, Book.next, Book.pad, chain_on] <;> rfl
theorem splits_on (h : Splits C B) : Splits C (on B U) := h
theorem pass_on (y off b) : layer C B nb (.pass y off) b = layer C (on B U) nb (.pass y off) b := by
  simp only [layer, deed_on, note_on]
  refine congrArg _ (funext fun v => ?_)
  cases b.deed C B nb v off y <;> rfl
end

theorem wide_line (x : Fin (n + 1)) (k : ℕ) : Fin.ofNat (n + 1) (wide x k) = x :=
  Fin.ext (by simp [wide, Nat.mod_eq_of_lt x.2])
theorem wide_div (x : Fin (n + 1)) (k : ℕ) : wide x k / (n + 1) = k := by
  rw [wide, add_comm, Nat.add_mul_div_right _ _ n.succ_pos, Nat.div_eq_of_lt x.2, zero_add]
theorem eq_wide (c : ℕ) : ∃ (x : Fin (n + 1)) (k : ℕ), c = wide x k :=
  ⟨.ofNat _ c, c / (n + 1), by simp [wide, Nat.div_add_mod']⟩
theorem apart_old (x : Fin (n + 1)) (t : Moulin.Engine.Task G) : (apart x t).old = t.old := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem apart_new (x : Fin (n + 1)) (t : Moulin.Engine.Task G) : (apart x t).new = t.new := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem apart_ok (x : Fin (n + 1)) {t : Moulin.Engine.Task G} (h : t.Ok) : (apart x t).Ok := by obtain ⟨_ | _ | _⟩ := t <;> exact h
theorem alike_apart {γ : Type} (x : Fin (n + 1)) (t : Moulin.Engine.Task G) (π π' : Pairs G γ) : Pairwise.Alike (apart x t) π π' ↔ Pairwise.Alike t π π' := by
  simp only [Pairwise.Alike, apart_old]

variable (B A nb route Λ) in
abbrev starting (p : P) : Game (P × Unit) (Call.Reply (n := n) B) (Fin (n + 1) × α) :=
  { game B A nb route Λ with first := fun _ => (game B A nb route Λ).first p }
variable {s : St G It Λ} {T : Tab Λ.V}
theorem law_line (x : Fin (n + 1)) {γ : Type} (f : β × Book G It → γ) (y : Coin.Prog Q R (β × Book G It)) :
    ((lazyT Λ.ν (raise ((fun r => (r.1, q, r.2)) <$> (fun r => (f r.1, Function.update s x (r.1.2, r.2))) <$>
      (ofCoins y).serve (Λ.host x) (s x).2)) T).map fun r => (r.1.1, r.1.2, r.2)) =
    (run (Λ.at x) y ((s x).2, T)).map fun r => (f r.1, (q, Function.update s x (r.1.2, r.2.1)), r.2.2) := by
  rw [run_eq]
  simp only [raise_map, lazyT_map, PMF.map_comp]; rfl
variable (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hB
theorem law_pass_lines (x y off) : (starting B A nb route Λ p).law (.pass x y off) ((q, s), T) =
    if Admits B A route q (s · |>.1) x y then (passing (Λ := Λ.at x) (B := on B (S x)) (A q) nb (view x) y off (s x, T)).map fun r =>
      ((r.1.1, widen x r.1.2), (q, Function.update s x r.2.1), r.2.2)
    else .pure (((none, (s x).1), .nothing), (q, s), T) := by
  rw [Game.law]
  dsimp only [host]
  split_ifs
  · rw [← law_pass (hB x) (fun _ _ => pure true), law_atop, PMF.map_comp, ← pass_on, run_eq]
    simp only [raise_map, lazyT_map, PMF.map_comp]; rfl
  · simp only [map_pure]; exact PMF.pure_map ..
theorem law_book_lines (x) : (starting B A nb route Λ p).law (.book x) ((q, s), T) = .pure (((s x).1, view x (s x).2), (q, s), T) := by
  refine (law_line x Prod.fst _).trans ?_
  rw [layer, run_map, (hB x).look, PMF.pure_map, PMF.pure_map]
  simp only [Prod.mk.eta, Function.update_eq_self]
theorem law_free_lines (y) : ∀ r ∈ ((starting B A nb route Λ p).law (.free y) ((q, s), T)).support, r.2.1 = (q, s) := by
  intro r hr
  have e : (starting B A nb route Λ p).law (.free y) ((q, s), T) = _ := law_line 0 Prod.fst (layer (A q) B nb (.free y) (s 0).1)
  rw [e] at hr
  obtain ⟨r', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := law_free (A := A q) (nb := nb) (hB 0) (fun _ _ => pure true) y (s 0, T) _
    (by rw [law_atop]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r', h, rfl⟩)
  dsimp only at this ⊢
  rw [this, Function.update_eq_self]
theorem goes_lines (u : P) (x y off) : (net (n := n) B A).goes (Pairwise.below (starting B A nb route Λ p)) 0 (x, y) off (u, (q, s), T) =
    if Admits B A route q (s · |>.1) x y then (passing (Λ := Λ.at x) (B := on B (S x)) (A q) nb (view x) y off (s x, T)).map fun r =>
      ((r.1.1, widen x r.1.2), u, (q, Function.update s x r.2.1), r.2.2)
    else .pure (((none, (s x).1), .nothing), u, (q, s), T) := by
  show PMF.map _ (run (starting B A nb route Λ p) ((·, u) <$> Coin.call (Call.pass x y off)) ((q, s), T)) = _
  rw [run_map, run_call, law_pass_lines hB, PMF.map_comp]
  split_ifs
  exacts [PMF.map_comp .., PMF.pure_map ..]
theorem grows_lines (y) : ∀ r ∈ ((starting B A nb route Λ p).law y ((q, s), T)).support,
    r.2.1.1 = q ∧ ∀ x, (s x).1.Le (r.2.1.2 x).1 := by
  intro r hr
  cases y with
  | pass x y off =>
    rw [law_pass_lines hB] at hr
    split_ifs at hr
    · obtain ⟨r', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨_, _, _, _, h⟩ := noting_of_passing h
      refine ⟨rfl, fun x' => ?_⟩
      by_cases e : x' = x
      · subst e; simpa using h.le
      · simpa [e] using Book.Le.refl _
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, fun _ => .refl _⟩
  | book x => rw [law_book_lines hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, fun _ => .refl _⟩
  | free y => rw [law_free_lines hB y r hr]; exact ⟨rfl, fun _ => .refl _⟩
end MoulinUnaided.Whole.DigestLayer.Lines
