import Aggregate.Outer.Proof.Oracle.Main
open Compressed

/-! # A game that the start cell chooses among several -/

open Classical
namespace Aggregate.Iop.Oracle
variable {T : Sorts} {ι : Type} (G : ι → Game T) (B : Game T) (s : Start T → ι)

/-- Each chain plays the game that its start cell names. -/
noncomputable def pick : Game T :=
  { B with
    inner st := (G (s st)).inner st
    weight st := (G (s st)).weight st
    room st := (G (s st)).room st
    msgPtrs st := (G (s st)).msgPtrs st
    shape st := (G (s st)).shape st
    caps ch := (G (s ch.start)).caps ch
    isCom st := (G (s st)).isCom st
    derived st := (G (s st)).derived st
    runs ch := (G (s ch.start)).runs ch
    before v := (G (s v.chain.start)).before v
    after v := (G (s v.chain.start)).after v
    ext v := (G (s v.chain.start)).ext v
    line ch := (G (s ch.start)).line ch
    accepts r := (G (s r.chain.start)).accepts r
    holds st := (G (s st)).holds st }

/-- The games read values, lengths, codes and nodes alike. -/
def Shares : Prop := ∀ i, (G i).dig = B.dig ∧ (G i).cv = B.cv ∧ (G i).len = B.len ∧ (G i).msgLab = B.msgLab ∧
  (G i).code = B.code ∧ (G i).kids = B.kids

variable {G B s} (h : Shares G B) {D : DB (Cell T) T.Val}
include h
theorem pick_st (i) : (pick G B s).system.ST D ↔ (G i).system.ST D := by
  refine exists_congr fun c => exists_congr fun c' => exists_congr fun u => exists_congr fun u' => ?_
  cases c <;> cases c' <;> simp only [Game.system, pick, (h i).1, (h i).2.1]
theorem pick_linked (i) (ch : Chain T) : (pick G B s).Linked D ch ↔ (G i).Linked D ch := by
  induction ch with
  | first => rfl
  | next ch k m ih => simp only [Game.Linked, ih, (h i).2.1]; rfl
theorem pick_resolves (st p dg ws) : (pick G B s).Resolves D st p dg ws ↔ (G (s st)).Resolves D st p dg ws := by
  simp only [Game.Resolves, (h (s st)).1, (h (s st)).2.2.1]; rfl
theorem pick_points (ch p dg) : (pick G B s).Points D ch p dg ↔ (G (s ch.start)).Points D ch p dg := by
  constructor <;> intro x
  · induction x with
    | cap a b => exact .cap a (by rw [← Chain.start_of_mem_prefixes_acc a]; exact b)
    | kid _ b c ih => exact .kid ih ((pick_resolves h ..).1 b) (by rw [(h _).2.2.2.2.2]; exact c)
  · induction x with
    | cap a b => exact .cap a (by rw [← Chain.start_of_mem_prefixes_acc a] at b; exact b)
    | kid _ b c ih => exact .kid ih ((pick_resolves h ..).2 b) (by rw [(h _).2.2.2.2.2] at c; exact c)
theorem pick_words (ch) : (pick G B s).words D ch = (G (s ch.start)).words D ch := by
  funext p; simp only [Game.words, pick_points h, pick_resolves h]
theorem pick_msgLists (st) : (pick G B s).msgLists D st = (G (s st)).msgLists D st := by
  funext i
  simp only [Game.msgLists, (h (s st)).1, (h (s st)).2.2.2.1, (h (s st)).2.2.2.2.1]; rfl
theorem pick_view (ch) : (pick G B s).view D ch = (G (s ch.start)).view D ch := by
  simp only [Game.view, pick_words h, pick_msgLists h]
theorem pick_comIs (st com) : (pick G B s).ComIs D st com ↔ (G (s st)).ComIs D st com := by
  simp only [Game.ComIs, pick_words h]; rfl
theorem pick_ready (ch) : (pick G B s).Ready D ch ↔ (G (s ch.start)).Ready D ch := by
  simp only [Game.Ready, pick_linked h (s ch.start), pick_msgLists h, pick_comIs h]; rfl
theorem pick_named (st l) : (pick G B s).Named D st l ↔ (G (s st)).Named D st l := by
  simp only [Game.Named, pick_msgLists h]; rfl
theorem pick_accepted (r) : (G (s r.chain.start)).Accepted D r → (pick G B s).Accepted D r := by
  rintro ⟨⟨a, b, c, d, e⟩, f⟩
  refine ⟨⟨(pick_linked h _ _).2 a, b, (pick_named h ..).2 c, d, fun p ws hp => ?_⟩, f⟩
  obtain ⟨dg, x, y⟩ := e p ws hp
  refine ⟨dg, (pick_resolves h ..).2 x, ?_⟩
  cases p with
  | cap i k =>
    obtain ⟨pre, u, v, w⟩ := y
    exact ⟨pre, u, v, by rw [← Chain.start_of_mem_prefixes_acc u] at w; exact w⟩
  | kid p k => rw [(h _).2.2.2.2.2] at y; exact y
theorem pick_miss (i) (hs : ∀ ch, (G i).runs ch → s ch.start = i) : (G i).Miss D → (pick G B s).Miss D := by
  rintro (x | ⟨r, a, b⟩)
  · exact .inl ((pick_st h i).2 x)
  · obtain rfl := hs _ a.1.2.1
    exact .inr ⟨r, pick_accepted h r a, b⟩

theorem pick_rules [Fintype T.Val] {N : Nums} (i₀ : ι) (R : ∀ i, Rules (G i) N) : Rules (pick G B s) N where
  digs := by have := (R i₀).digs; rwa [(h i₀).1] at this
  cvs := by have := (R i₀).cvs; rwa [(h i₀).2.1] at this
  code st ρ ρ' a b c := (R (s st)).code st ρ ρ' a b (by rw [(h _).2.2.2.2.1]; exact c)
  apart st p lab l a := by have := (R (s st)).apart st p lab l a; rwa [(h _).2.2.2.1] at this
  fields := ⟨fun ch => (R _).fields.1 ch, by have := (R i₀).fields.2; rwa [(h _).2.2.2.2.2] at this⟩
  rounds ch a := ⟨((R _).rounds ch a).1, fun pre b => by
    have := ((R _).rounds ch a).2 pre b
    rwa [← Chain.start_of_mem_prefixes_acc b] at this⟩
  places ch a := (R _).places ch a
  comFirst st p a := (R _).comFirst st p a
  doomFirst D st a b c := by
    rw [pick_view h] at c ⊢
    exact (R (s st)).doomFirst D st (mt (pick_st h _).2 a) ((pick_ready h _).1 b) c
  doomKeeps D ch k m u a b c d := by
    rw [pick_view h] at d ⊢
    exact (R (s ch.start)).doomKeeps D ch k m u (mt (pick_st h _).2 a) ((pick_ready h _).1 b) c d
  doomRefuses D r u a b c d e := by
    rw [pick_view h] at e
    rw [pick_words h] at d
    exact (R (s r.chain.start)).doomRefuses D r u (mt (pick_st h _).2 a) ((pick_ready h _).1 b) ((pick_named h ..).1 c) d e
  doomLine D ch a b c d := by
    rw [pick_view h] at c d ⊢
    exact (R (s ch.start)).doomLine D ch (mt (pick_st h _).2 a) ((pick_ready h _).1 b) c d
  lines ch := (R _).lines ch
  extGives D st com l a b c d e := by
    rw [pick_view h] at e
    exact (R (s st)).extGives D st com l (mt (pick_st h _).2 a) ((pick_ready h _).1 b) ((pick_comIs h ..).1 c)
      ((pick_named h ..).1 d) e

omit h in
/-- The chance of one of two events is at most the sum. -/
theorem Prog.prob_or {C V W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (P : Prog C V W K) (ψ)
    (E E' : DB C V → Prop) : P.prob ψ (fun D => E D ∨ E' D) ≤ P.prob ψ E + P.prob ψ E' := by
  have add (f : C → V) (e e' : DB C V → ℝ) (ψ D) : P.score f (fun D => e D + e' D) (fun _ _ => 0) ψ D =
      P.score f e (fun _ _ => 0) ψ D + P.score f e' (fun _ _ => 0) ψ D := by
    induction P generalizing ψ D with
    | stop => exact add_mul ..
    | call c next ih => simp only [Prog.score, ih, ite_self, zero_mul, zero_add]
    | layer slots next ih => exact ih ..
    | act m op next ih => simp only [Prog.score, ih, Finset.sum_add_distrib]
  simp only [Prog.prob, Prog.mean, ← add_div, ← Finset.sum_add_distrib, ← add]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => Prog.score_mono_end_acc f (fun D => ?_) _ P ψ _)
    (Nat.cast_nonneg _)
  by_cases a : E D <;> by_cases b : E' D <;> simp [a, b]

end Aggregate.Iop.Oracle
