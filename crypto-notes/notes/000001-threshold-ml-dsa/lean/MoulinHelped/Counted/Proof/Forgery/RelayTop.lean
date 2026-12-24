import MoulinHelped.Counted.Proof.Forgery.RelayHost
import MoulinHelped.Counted.Proof.Forgery.RelayPrices
open Cost MoulinHelped.Counted.Forgery
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
open scoped ENNReal
variable {G : Setup} {α Q Z : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' : Code} {a : Past} {j n m m' β π : ℕ}
  {t : Shelf G} (k : Kit G)

open MoulinHelped.Counted.Forgery (Since Tab namesAt streamsAt)
variable {φ φ' : Fees} (l₁ : 2 ^ 46 + 2 ^ 5 * β + φ.move + 2000 ≤ φ'.move) (l₂ : 2 ^ 29 + 2 ^ 3 * β + φ.ora + 2000 ≤ φ'.ora)
include l₁ l₂ in
theorem bare_host [Fair G] {W : Port _ Even} {x : StepCall G} (hv : bareCall β true x v)
    (o : v.fst = num 0 ↔ Beneath.isOra (.inl x : StepCall G ⊕ SecretCall G)) (h : shelf a j n t w) :
    Cost.Ex E δ (asking (movePort β φ) W) (pair (pair v.fst (pair (num 0) v)) w) ((relay' k α).host (.inl x) t)
           (Cost.both (bareReply true x) (shelf a.next j (n + 160))) (hostCode k) ((beneathPort β φ' true).fee (.inl x)) := by
  rcases x with x | ⟨c, r, p, d, y⟩ | ⟨c, r, p⟩ | ⟨c, ts, y, p⟩ | ⟨c, r, p⟩
  · obtain ⟨i, l, e⟩ := move_tag hv
    have := fee_le l₁ l₂ x
    refine (picked k i (c := sendCode .fst) (f := moveFee φ' x) (l.elim (fun l => by interval_cases i <;> rfl) fun l => by subst l; rfl) e
      (ex_keep (ex_move (m := 1) ⟨_, _, rfl, ⟨hv.1, o⟩, le_rfl⟩) h) (by omega)).mono (fun y u g => ⟨?_, g.2⟩) le_rfl
    rcases x with _ | _ | _ | _ | _ <;> exact g.1
  · obtain ⟨_, _, _, _, _, rfl, h₁, h₂, h₃, -⟩ := hv
    have := fee_le l₁ l₂ (.reply c r p)
    exact picked k 8 (f := moveFee φ' (.reply c r p)) rfl rfl (ex_keep (ex_move (x := .reply c r p)
      (ev_retag 2 ⟨⟨_, _, _, rfl, h₁, h₂, h₃⟩, fun e => (nomatch e), fun e => (nomatch e)⟩)) h) (by omega)
  · obtain ⟨_, _, _, rfl, h₁, h₂, h₃⟩ := hv
    have := fee_le l₁ l₂ (.online (.next c r p))
    exact picked k 9 (f := moveFee φ' (.online (.next c r p))) rfl rfl (ex_keep (ex_move (x := .online (.next c r p))
      (ev_retag 6 ⟨⟨_, _, _, rfl, h₁, h₂, h₃⟩, fun e => (nomatch e), fun e => (nomatch e)⟩)) h) (by omega)
  · have := fee_le l₁ l₂ (.online (.fastSign c ts y p) : Move G)
    exact picked k 28 (f := moveFee φ' (.online (.fastSign c ts y p) : Move G)) rfl (let ⟨_, _, _, _, e, _⟩ := hv; e ▸ rfl)
      (ex_keep (ex_move (x := .online (.fastSign c ts y p)) (m := 1) ⟨_, _, rfl, ⟨hv, o⟩, le_rfl⟩) h) (by omega)
  · have := fee_le l₁ l₂ (.online (.fastNext c r p))
    exact picked k 29 (f := moveFee φ' (.online (.fastNext c r p))) rfl (let ⟨_, _, _, e, _⟩ := hv; e ▸ rfl)
      (ex_keep (ex_move (x := .online (.fastNext c r p)) (m := 1) ⟨_, _, rfl, ⟨hv, o⟩, le_rfl⟩) h) (by omega)
abbrev ansCode : Code := Cost.pick (.comp .fst (.comp .snd .fst)) [.comp .ask (.pair (.num 0) (.comp .snd (.comp .snd .fst))),
  .comp ask_made.code (.pair (.comp .snd (.comp .snd (.comp .snd .fst))) .snd)] 0
include l₁ l₂ in
theorem cert_at [L : Lends E G k β π] {N u : ℕ} (hN : N < 2 ^ 290) (r : Cost.Rep α) (x₀ y₀ : Val) (l₃ : 5916000000000 + 152 * φ.sec ≤ φ'.show)
    (l₄ : 39171000000 + φ.sec ≤ φ'.sec) (l₅ : 33 * big β + 3 * π + 2 * φ.ora ≤ φ'.ora) :
    CertTo' E δ ⟨(start_made k).code, ansCode, hostCode k, .fst⟩ Beneath.isOra N (marked (relay' k α) heavier) (beneathPort β φ' true)
      (asking (movePort β φ) (evenPort β φ.sec φ.ora)) (fun j _ => shelf ⟨j, x₀, y₀⟩ j (160 * j)) never r never r
      (2 ^ 96 + 2 ^ 94 + 4 * π + (2 ^ 16 + 4 * π) * G.n) (fun _ => u + 16) fun _ => u := by
  refine ⟨fun _ _ h => h.elim, ?_, ?_, fun _ _ a w s t _ h _ => ?_⟩
  · rintro j - (x | x) _ s t - ho ⟨_, ⟨⟩, ⟨v, hv, rfl⟩, o⟩ hs
    · rcases x with (_ | _ | _ | _ | z | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> try cases ho
      have := fee_le l₁ l₂ (.online (.ora z) : Move G)
      have K := exLe (n' := moveFee φ' (.online (.ora z) : Move G)) (Ex.pick (k := 0) (m := 5) (tag := .comp .fst (.comp .snd .fst))
        (cs := [_, .comp ask_made.code (.pair (.comp .snd (.comp .snd (.comp .snd .fst))) .snd)]) rfl rfl
        (ex_move (E := E) (δ := 0) (φ := φ) (W := side (evenPort β φ.sec φ.ora) true) (v := pair (pair v.fst (pair (num 0) v)) t)
        (c := .comp .snd (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, ⟨hv.1, o⟩, le_rfl⟩)) (by simp only [Nat.size_zero]; omega)
      exact Sim.marks (K.out.left (·, s) fun _ _ _ g => ⟨g.1, rfl, g.2⟩)
    · cases x <;> try cases ho
      rename_i f
      have e : run E (.pair (.comp .snd (.comp .snd (.comp .snd .fst))) .snd) (pair (pair v.fst (pair (num 1) v)) t) = pure (pair v.snd t, 9) := rfl
      have K := exLe (n' := φ'.sec) (Ex.pick (k := 1) (m := 5) (tag := .comp .fst (.comp .snd .fst))
        (cs := [.comp .ask (.pair (.num 0) (.comp .snd (.comp .snd .fst))), _]) rfl rfl
        ((ask_made.spec G E 0 φ.sec _ j _ s f _ t hv.2 hs).after e)) (by
        simp only [Nat.size_one]
        omega)
      have K' : Cost.Ex E 0 _ _ (s.answer k (.ask f)) (fun y w => funReply f y.1 w ∧ y.2 = s) _ _ :=
        ⟨K.out.left (·, s) fun _ _ _ g => ⟨⟨g.1, rfl⟩, g.2⟩⟩
      exact (ex_lift _ true K' (if_pos rfl).symm (if_pos rfl).symm).out.mono fun _ _ _ g => ⟨g.1.1, g.1.2, g.2⟩
  · rintro j hj (x | x) _ s t _ ho ⟨_, ⟨⟩, ⟨v, hv, rfl⟩, o⟩ hs
    all_goals have hs' := hs.mono le_rfl (Nat.le_succ j) le_rfl (by omega)
    · exact (Sim.marks (bare_host k l₁ l₂ (α := α) hv o hs').out).mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, g.2.trans (Nat.le_add_right _ _)⟩
    · have := hs.counts
      have K : Cost.Ex E δ (asking (movePort (G := G) β φ) (evenPort β φ.sec φ.ora)) (pair (pair v.fst (pair (num 1) v)) t) (((s.answer k x).via (R' := Two Move.Reply Even) fun z =>
          .ask (.inr z) .ret).via (marks (heavier (.inr x)))) (Cost.both (secReply x) (shelf ⟨j + 1, x₀, y₀⟩ (j + 1) (160 * j + 160))) (hostCode k) (secFee φ' x) := by
        cases e : heavier (.inr x)
        · exact ex_lift _ false (light_host k e hv hs' ⟨by omega, by omega, by omega, by omega⟩ l₅) (if_neg Bool.false_ne_true).symm
            (if_neg Bool.false_ne_true).symm
        · exact ex_lift _ true (heavy_host k ho e hv hs' l₄ l₃) (if_pos rfl).symm (if_pos rfl).symm
      exact K.out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, g.2.trans (Nat.le_add_right _ _)⟩
  · exact (passed (E := E) (δ := δ) (t := t) h).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; omega⟩
theorem shelf.tabs {x y : Val} (h : shelf ⟨j, x, y⟩ j (160 * j) t w) :
    (Forgery.Tab 520 j.size j (Forgery.names w) ∧ Since 520 x (Forgery.names w)) ∧
      Forgery.Tab 25600 (2 ^ 28 + 1) t.count (Forgery.streams w) ∧ Since 25600 y (Forgery.streams w) :=
  have := h.2.2.1; have := h.2.2.2.1
  ⟨(h.2.2.2.2 15).1.2 (show j < _ by omega), (h.2.2.2.2 16).1.2 (by omega)⟩
theorem shelf.past {x y : Val} (h : shelf a j n t w) (g : Since 520 x (Forgery.names w) ∨ x = num 0)
    (g' : Since 25600 y (Forgery.streams w) ∨ y = num 0) : shelf ⟨a.n, x, y⟩ j n t w := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i => ?_⟩
  have := h.2.2.2.2 i
  unfold field at *; split at this
  case h_16 => exact ⟨⟨this.1.1, fun l => ⟨(this.1.2 l).1, g.elim id fun e => e ▸ (this.1.2 l).1.2.2.2⟩⟩, this.2⟩
  case h_17 => exact ⟨⟨this.1.1, fun l => ⟨(this.1.2 l).1, g'.elim id fun e => e ▸ (this.1.2 l).1.2.2.2⟩⟩, this.2⟩
  all_goals exact this
theorem since_iff (x y : Val) : (fun (j _ : ℕ) (s : Shelf G) w => shelf ⟨j, num 0, num 0⟩ j (160 * j) s w ∧ Since 520 x (Forgery.names w) ∧
    Since 25600 y (Forgery.streams w)) = fun j _ => shelf ⟨j, x, y⟩ j (160 * j) := by
  funext j _ s w
  exact propext ⟨fun h => h.1.past (.inl h.2.1) (.inl h.2.2), fun h => ⟨h.past (.inr rfl) (.inr rfl), h.tabs.1.2, h.tabs.2.2⟩⟩
theorem cert : RelayCert k (2 ^ 21) relayPrices relayStart relaySeat := by
  refine ⟨⟨(start_made k).code, ansCode, hostCode k, .fst⟩, ?_, fun E β π L δ _ φ N u hN α r => ?_⟩
  · simp only [Reduction.size, hostCode, codes, List.replicate, List.cons_append, List.nil_append]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := L.large
  have K (x y : Val) := cert_at k (E := E) (δ := δ) (φ := φ) (φ' := relayPrices.at π φ) (u := u) (L := L) ?_ ?_ hN r x y ?_ ?_ ?_
  rotate_left
  iterate 5 norm_num [relayPrices, Prices4.at, Price.at, big] <;> omega
  simp only [relayStart, relaySeat, Price.at, zero_mul, add_zero]
  refine ⟨fun j _ => shelf ⟨j, num 0, num 0⟩ j (160 * j), ⟨fun _ w _ => ?_, (K _ _).ans, (K _ _).host, (K _ _).last⟩,
    fun j _ s w l g => ⟨⟨?_, (g.2.2.2.2 15).2.1⟩, ?_, (g.2.2.2.2 16).2⟩, fun x y => ?_⟩
  · exact (Sim.marks ((start_made k).spec E β π δ _ _ _ w).out).mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, g.2⟩
  · exact ((Grown.mono (w₀ := num 0) ⟨(g.2.2.2.2 15).1.1, fun _ => g.tabs.1⟩ (Nat.size_le_size (by omega)) le_rfl).2 (by omega)).1
  · exact g.tabs.2.1
  · exact (since_iff x y).symm ▸ K x y
end MoulinHelped.Counted.Programs.Relay.Whole
