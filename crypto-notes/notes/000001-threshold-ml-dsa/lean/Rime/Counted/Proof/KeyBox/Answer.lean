import Rime.Counted.Proof.KeyBox.ActA
import Rime.Counted.Proof.KeyBox.ActB
import Rime.Counted.Proof.KeyBox.ActC
import Rime.Counted.Proof.KeyBox.ActCImage
import Rime.Counted.Proof.KeyBox.Serve
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

theorem only {k : ℕ} {C : Code → Prop} (P : Prop) [Decidable P] (h : P → Made k C) : Made (if P then k else 1) fun c => P → C c := by
  split_ifs with e
  exacts [let ⟨c, p, q⟩ := h e; ⟨c, fun _ => p, q⟩, ⟨.id, fun p => absurd p e, le_rfl⟩]
abbrev onFields (c : Code) : Code := .comp (refuseCode c) (.pair (.comp .snd .fst) .snd)
variable (x lv) in
abbrev answers [Level lv] : List Code := [.num 0, onFields (own_made x).code, onFields (make_made x lv).code, onFields (watch_made x).code,
  onFields (draw_made x).code, onFields (deal_made x).code, onFields (dealt_step x lv).code, onFields (ek_step x).code, onFields (dec_step x).code,
  onFields (coinDig_step x lv).code, onFields (named_made x).code, onFields (toss_step x lv).code, onFields (seen_step x lv).code,
  onFields (only (lv = 10 ∨ lv = 13) (send_step x lv)).code, onFields (only (lv = 10 ∨ lv = 13) (take_step x lv)).code, onFields (kid_step x lv).code,
  onFields (ids_step x lv).code, .num 0, onFields (guessKid_step x lv).code, onFields (only (lv = 3) fun _ => tries_step x).code,
  onFields (image_step x lv).code, onFields (guessSi_step x lv).code, onFields (only (lv ≠ 13) fun _ => showSi_step x).code,
  onFields (opened_step x lv).code, onFields (only (lv ≠ 13) fun _ => load_step x).code, onFields (close_step x).code,
  onFields (only (lv ≠ 13) fun _ => name_step x).code, onFields (only (lv ≠ 13) fun _ => request_step x lv).code, onFields (.num 0)]
theorem at_op [Level lv] [_root_.Cost.Data α] {P : α → Prop} {p : Act x.T (α × Box' x.T)} {u t : Val} {r : _root_.Cost.Rep (Option α)} (k : ℕ)
    (hc : (answers x lv)[k]? = some (onFields c)) (g : boxAt a j s t)
    (h : _root_.Cost.Ex E δ (lowPort θ φ) (pair u t) p.run (maybe (both (coded P) (boxAt a (j + 1)))) c n) (l : n ≤ n' - 1200 ∧ 1200 ≤ n')
    (e : ∀ o w, coded (fun o => ∀ y ∈ o, P y) o w → r o w := by exact fun _ _ g => g.1) :
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (num k) u) t) (if s.lost ∨ s.won then pure (none, s) else
                  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> p.run) (both r (boxAt a (j + 1)))
                  (pick (.comp .fst .fst) (answers x lv) 0) n' := by
  have k29 : k < 29 := (List.getElem?_eq_some_iff.1 hc).1
  have := Nat.size_le.2 (show k < 2 ^ 5 by omega)
  have : (k + 1) * (3 + 3 * k.size + 6) ≤ 29 * 24 := Nat.mul_le_mul k29 (by omega)
  exact (Ex.pick (k := k) (m := 3) rfl hc ((ex_refuse h (g.mono j.le_succ)).after (k := 5) rfl)).mono (fun _ _ q => ⟨e _ _ q.1, q.2⟩) (by omega)
theorem le_light [L : Level lv] {p : Price} (h : p.Le (light lv)) : p.at φ ≤ (rates x lv).op.at φ - 1200 ∧ 1200 ≤ (rates x lv).op.at φ := by
  have := h.at φ; simp only [rates, more_at]; omega
theorem le_heavy {p : Price} (h : p.at φ ≤ (heavy x lv).at φ) : p.at φ ≤ (rates x lv).req.at φ - 1200 ∧ 1200 ≤ (rates x lv).req.at φ := by
  simp only [rates, more_at]; omega
theorem Price.le_refl (p : Price) : p.Le p := by simp [Price.Le]
theorem opening_le : (opening lv).at φ ≤ (heavy x lv).at φ := by unfold heavy; split_ifs; exacts [le_rfl, (le_sup ..).1, (le_sup ..).1]
theorem rest_le (h : lv ≠ 13) : (loaded x).at φ ≤ (heavy x lv).at φ ∧ (asked x lv).at φ ≤ (heavy x lv).at φ ∧ (lv = 3 → (drawn x).at φ ≤ (heavy x lv).at φ) := by
  rw [heavy, if_neg h]
  exact ⟨(le_sup ..).1.trans (le_sup ..).2, ((le_sup ..).1.trans (le_sup ..).2).trans (le_sup ..).2,
    fun e => by rw [if_pos e]; exact ((le_sup ..).2.trans (le_sup ..).2).trans (le_sup ..).2⟩
theorem answering_made (x : Caps) (lv : ℕ) [L : Level lv] : Made (pick3 lv 750000 640000 145000) fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j
    (s : Box' x.T) z w t, j < 2 ^ 290 → ¬ z.isOra → Served lv z → (opPort θ φ).call z (.inl w) → boxAt a j s t → _root_.Cost.Ex E δ (lowPort θ φ) (pair w t)
      (Keygen.answer (T := x.T) x.U x.dl lv z s) (both ((opPort θ φ).reply z) (boxAt a (j + 1))) c ((opPort θ ((rates x lv).at φ)).fee z) := by
  refine ⟨pick (.comp .fst .fst) (answers x lv) 0, fun E φ _ θ δ a j s z w t hj o sv hc g => ?_,
    Sized.out.trans (by rcases L.out with rfl | rfl | rfl <;> decide +kernel)⟩
  obtain ⟨_, e, h, -⟩ := hc
  cases e
  have lt {p : Price} (h : ∀ lv ∈ [3, 10, 13], p.Le (light lv) := by simp [Price.Le, light, pick3]) :
      p.at φ ≤ (rates x lv).op.at φ - 1200 ∧ 1200 ≤ (rates x lv).op.at φ := le_light (h lv (by simpa using L.out))
  have op {p : Price} (h : ∀ lv ∈ [3, 10, 13], p.Le (opening lv) := by simp [Price.Le, opening, pick3]) :
      p.at φ ≤ (rates x lv).req.at φ - 1200 ∧ 1200 ≤ (rates x lv).req.at φ := le_heavy (((h lv (by simpa using L.out)).at φ).trans opening_le)
  have same := le_light (x := x) (φ := φ) (Price.le_refl (light lv)); have big := le_heavy (x := x) (φ := φ) (lv := lv) opening_le
  have high (h : lv ≠ 3) : lv = 10 ∨ lv = 13 := L.out.resolve_left h
  cases z
  case pub => exact absurd rfl o
  all_goals obtain ⟨⟨rfl, l⟩, ok⟩ := h
  case own i y => exact at_op 1 rfl g ((own_made x).spec lv E φ θ δ a j s (i, y) t hj ok g) lt
  case make m i d b => exact at_op 2 rfl g ((make_made x lv).spec E φ θ δ a j s (m, i, d, b) t hj ok g) lt
  case watch k => exact at_op 3 rfl g ((watch_made x).spec lv E φ θ δ a j s k t hj trivial g) lt
  case draw m V y => exact at_op 4 rfl g ((draw_made x).spec lv E φ θ δ a j s (m, V, y) t hj ok g) lt
  case deal m y => exact at_op 5 rfl g ((deal_made x).spec lv E φ θ δ a j s (m, y) t hj ok g) lt
  case dealt m i y => exact at_op 6 rfl g ((dealt_step x lv).spec E φ θ δ a j s (m, i, y) t hj ok g) same
  case ek m V => exact at_op 7 rfl g ((ek_step x).spec lv E φ θ δ a j s (m, V) t hj ok g) (le_light (by
    rcases high sv with rfl | rfl <;> simp [Price.Le, light, pick3]))
  case dec m y => exact at_op 8 rfl g ((dec_step x).spec lv E φ θ δ a j s (m, y) t hj ok g) (le_light (by
    rcases high sv with rfl | rfl <;> simp [Price.Le, light, pick3]))
  case coinDig => exact at_op 9 rfl g ((coinDig_step x lv).spec E φ θ δ a j s () t hj trivial g) same
  case star y => exact at_op 10 rfl g ((named_made x).spec lv E φ θ δ a j s y t hj ok g) lt
  case toss V y d => exact at_op 11 rfl g ((toss_step x lv).spec E φ θ δ a j s (V, y, d) t hj trivial g) same
  case seen y => exact at_op 12 rfl g ((seen_step x lv).spec E φ θ δ a j s y t hj trivial g) big
  case send i e V y =>
    exact at_op 13 rfl g ((only _ (send_step x lv)).spec (high sv) E φ θ δ a j s (i, e, V, y) t hj ok g) same fun _ _ => id
  case take e i V y => exact at_op 14 rfl g ((only _ (take_step x lv)).spec (high sv) E φ θ δ a j s (e, i, V, y) t hj trivial g) same
  case kid i => exact at_op 15 rfl g ((kid_step x lv).spec E φ θ δ a j s i t hj trivial g) same
  case ids i e => exact at_op 16 rfl g ((ids_step x lv).spec E φ θ δ a j s (i, e) t hj trivial g) same
  case vs => exact ok.elim
  case guessKid i d => exact at_op 18 rfl g ((guessKid_step x lv).spec E φ θ δ a j s (i, d) t hj trivial g) same
  case tries =>
    obtain rfl : lv = 3 := sv
    exact at_op 19 rfl g ((only (3 = 3) fun _ => tries_step x).spec rfl E φ θ δ a j s () t hj trivial g) (le_heavy ((rest_le (by decide)).2.2 rfl))
  case image V y => exact at_op 20 rfl g ((image_step x lv).spec E φ θ δ a j s (V, y) t hj ok g) big fun _ _ => id
  case guessSi y => exact at_op 21 rfl g ((guessSi_step x lv).spec E φ θ δ a j s y t hj trivial g) same
  case showSi y => exact at_op 22 rfl g ((only (lv ≠ 13) fun _ => showSi_step x).spec sv lv E φ θ δ a j s y t hj (le_pair l).2 g) op
  case opened y => exact at_op 23 rfl g ((opened_step x lv).spec E φ θ δ a j s y t hj trivial g) big
  case load i f k => exact at_op 24 rfl g ((only (lv ≠ 13) fun _ => load_step x).spec sv lv E φ θ δ a j s (i, f, k) t hj ok g) (le_heavy (rest_le sv).1)
  case close i d k f => exact at_op 25 rfl g ((close_step x).spec lv E φ θ δ a j s (i, d, k, f) t hj trivial g) lt fun _ _ => id
  case name d y => exact at_op 26 rfl g ((only (lv ≠ 13) fun _ => name_step x).spec sv lv E φ θ δ a j s (d, y) t hj trivial g) op
  case request i y b r =>
    exact at_op 27 rfl g ((only (lv ≠ 13) fun _ => request_step x lv).spec sv E φ θ δ a j s (i, y, b, r) t hj (le_pair l).2 g) (le_heavy (rest_le sv).2.1)
      fun _ _ => id
  case quit => exact at_op 28 (P := fun _ => True) (n := Price.at { a := 1 } φ) rfl g ⟨.ret ⟨rfl, by simp [Price.at]⟩⟩ lt
end Rime.Counted.KeyBox
