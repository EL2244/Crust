import MoulinMajority.Adaptive.Counted.Proof.Plan
import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # Vectors, streams and dithers as the adversary reads them -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinMajority.Adaptive.Counted
variable {α γ : Type} {E : Library} {v : Val} {c c' d d' : Code} {a b j j' k m m' n N : ℕ}

instance [Data α] {r : Cost.Rep α} [h : Encodes r b c m] : Encodes (fits a r) b c m := ⟨fun E z => h.out E ⟨z.a, z.w, z.ok.1⟩⟩
/-- The code of the results on the cells of a list. -/
theorem ev_map [Data γ] {l : List α} {r : Cost.Rep α} {f : α → γ} (h : Ev E v l (many r k) c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (sized b) c' m') : Ev E v (l.map f) (sized (k * (b + 1) + 1))
      (walk (walk c (.num 0) (.pair (atCell c') (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))) (m + k * (m' + 2 * k.size + 61) + 34) :=
  (Ev.coded inferInstance).le (by ring_nf; omega)
/-- The code of the first n cells of a table. -/
theorem ev_firsts [Data α] {r : Cost.Rep α} {f : ℕ → α} (h : Ev E v f (lower n r) c m) [Up E v n N d j] [Encodes (many r N) b d' j'] :
    Ev E v (Counted.first n f) (sized b) (.comp d' (.comp (upToBy .snd (.num 0) storeRound) (.pair c d))) (m + j + j' + N * (7 * N.size + 47) + 14) :=
  ((Ev.written (f := fun i : Fin n => f i) (h.as fun _ u i => u i i.isLt)).as fun _ u => by
    rw [Counted.first, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]; exact u).le (by ring_nf; omega)

theorem laid_eq [Data α] (f : ℕ → α) : Counted.tabulated n f = canon n f := rfl
attribute [local irreducible] Counted.tabulated
theorem sized_val {x w : Val} (e : w = x) (h : w.size ≤ b) : sized b x w := ⟨e, h⟩
theorem ev_val [Data α] {x : α} (h : Ev E v x (sized a) c m) (e : a ≤ b) (e' : m ≤ n) : Ev E v (code x) (sized b) c n :=
  (h.as fun _ u => sized_val u.1 (u.2.trans e)).le e'
theorem vec_made : Made 256 fun c => ∀ E (z : Held vals), Ev E z.w (Counted.vec z.a) (sized (2 ^ 30)) c (2 ^ 30) :=
  ⟨_, fun E z => (exact_made.spec E z).as fun _ u => sized_val (u.1.trans (laid_eq _).symm) (exact_vals u).1.2, Sized.out.trans (by decide)⟩
instance evVec {x : Vals} [h : Ev E v x vals c m] : Ev E v (Counted.vec x) (sized (2 ^ 30)) (.comp vec_made.code c) (m + 2 ^ 30 + 1) :=
  call1 (vec_made.spec E) h
theorem strand_made : Made 256 fun c => ∀ E (z : Held (table twin : Cost.Rep (Fin (2 ^ 21) → Twin))),
    Ev E z.w (Counted.tabulated (2 ^ 21) (nth z.a)) (sized (11 * 2 ^ 25)) c (11 * 2 ^ 25 + 34) :=
  ⟨_, fun E z => (ev_canon (x := nth z.a) (c := .op .get) (m := 48) (ev_upto (N := 2 ^ 21) (by decide)) (by decide) fun i l =>
    ⟨_, _, rfl, by rw [nth, dif_pos l, i.ok.1]; exact z.ok ⟨i.a, l⟩,
      Nat.mul_le_mul_left 2 ((upto_sized i.ok).2.trans (show wd (2 ^ 21) ≤ 24 by decide +kernel))⟩).as fun _ u =>
    sized_val (u.trans (laid_eq _).symm)
      (u ▸ (size_laid' (N := 2 ^ 21) (k := 24) (s := 70) (by decide +kernel) le_rfl fun _ _ => size_twin _).trans (by decide)),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_strand {x : Fin (2 ^ 21) → Twin} (h : Ev E v x (table twin) c m) :
    Ev E v (Counted.tabulated (2 ^ 21) (nth x)) (sized (11 * 2 ^ 25)) (.comp strand_made.code c) (m + (11 * 2 ^ 25 + 34) + 1) :=
  h.comp fun u p => strand_made.spec E ⟨x, u, p⟩
theorem shownUses_made : Made 457 fun c => ∀ E v, Ev E v Counted.uses (many (sized 11) 38) c 457 :=
  have : (code Counted.uses).size ≤ 457 := (list_size fun u _ => Small.out u).trans (by simp [Counted.uses])
  ⟨_, fun E v => ⟨_, _, run_quote E _ _, (many_code fun u _ => ⟨rfl, Small.out u⟩).le (by simp [Counted.uses]), this⟩, (size_quote _).trans_le this⟩
theorem strands_made : Made 1280 fun c => ∀ E (z : Held arcs), Ev E z.w (Counted.strands z.a) (sized (2 ^ 35)) c (2 ^ 35) :=
  ⟨_, fun E z => ev_val (ev_map (shownUses_made.spec E _) fun y => codePair
      (h := ev_strand (table.get (f := z.a.1) (c := .comp .fst .fst) (m := 3) ⟨_, _, rfl, z.ok.1.1.1, le_rfl⟩ (ev_snd y.ok)))
      (h' := ev_strand (table.get (f := z.a.2) (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, z.ok.1.2.1, le_rfl⟩ (ev_snd y.ok))))
      (by decide) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evStrands {p : PairStreams × PairStreams} [h : Ev E v p arcs c m] :
    Ev E v (Counted.strands p) (sized (2 ^ 35)) (.comp strands_made.code c) (m + 2 ^ 35 + 1) := call1 (strands_made.spec E) h
theorem pair_made : Made 1024 fun c => Encodes (pairs 70) (2 ^ 18) c (2 ^ 20) :=
  ⟨_, ⟨fun E z => (Encodes.out E z).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel)⟩, Sized.out.trans (by decide +kernel)⟩
instance : Encodes (pairs 70) (2 ^ 18) pair_made.code (2 ^ 20) := pair_made.spec
theorem dith_made : Made 1280 fun c => ∀ E (z : Held diths), Ev E z.w (Counted.first 64 z.a) (sized (2 ^ 25)) c (2 ^ 27) :=
  ⟨_, fun E z => (ev_firsts (r := pairs 70) (ev_id z.ok.2)).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evDith {x : ℕ → Pair} [h : Ev E v x diths c m] : Ev E v (Counted.first 64 x) (sized (2 ^ 25)) (.comp dith_made.code c) (m + 2 ^ 27 + 1) :=
  call1 (dith_made.spec E) h
end MoulinMajority.Adaptive.Code
