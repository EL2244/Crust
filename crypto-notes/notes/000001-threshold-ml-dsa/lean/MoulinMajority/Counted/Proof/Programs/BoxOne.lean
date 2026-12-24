import MoulinMajority.Counted.Proof.Programs.BoxRing
open Cost Moulin.Proof.Box
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

open MoulinMajority.Reduction (below)
open MoulinMajority.IdealSigner (Call)
variable {π : ℕ} {φ : Fees} (C : Caps) (r : ℕ)

theorem host_one : Made (2 ^ 21 + 2 ^ 14) fun c => ∀ [Bounded C] [Fact (r ≤ 2 ^ 260)] (E : Library) [Dice E] [Flips E] δ π [Gauss E δ π]
    b φ φ' x l u t, ¬ x.isOra → (boxPort b φ').call x (.inl u) → ring l t →
    Cost.Ex E δ (onePort E b φ) (pair u t) ((Reduction.oneKey C r).host x l) (Cost.both ((boxPort b φ').reply x) ring) c
           (2 ^ 43 + 2 ^ 34 + 2 ^ 7 + 2 ^ 9 * b + 11264 * π + 34 * φ.ora + φ.move) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.num 0, (key_one r C).code, .comp (under_one r C).code
    (.pair (.pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd .fst)))) .snd)] 0, ?_,
    Sized.out.trans (by decide +kernel)⟩
  rintro _ _ E _ _ δ π _ b φ φ' x l _ t hx ⟨u, ⟨⟩, p, -⟩ p'
  cases x with
  | ora z => exact absurd rfl hx
  | key cls =>
    obtain rfl := p
    refine (Ex.pick (k := 1) rfl rfl ((key_one r C).spec E δ b φ cls l t p')).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega
  | under κ x =>
    obtain ⟨a, w, rfl, p₁, p₂⟩ := p
    refine (Ex.pick (k := 2) rfl rfl (((under_one r C).spec E δ π b φ κ x l a w t p₁ p₂ p').after rfl)).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega
theorem last_one : Made (2 ^ 11) fun c => ∀ [Fact (r ≤ 2 ^ 260)] E b (x : Box.Output) w, output b x w → Ev E w
    (⟨x.forgery.bind fun f => if f.1 = r then some (0, f.2) else none, (x.guesses.filter (·.1 = r)).map fun g => (0, g.2)⟩ : Box.Output)
    (output b) c (2 ^ 19) :=
  ⟨_, fun E b x w p => by
    have : Has (Cost.both _ _) (x.forgery, x.guesses) w := ⟨p⟩
    generalize e : (x.forgery, x.guesses) = y at this
    have h : Ev E w (y.1.bind fun f => if f.1 = lim r then some (0, f.2) else none, (y.2.filter (·.1 = lim r)).map fun g => (0, g.2))
      (Cost.both (maybe (Cost.both (sized (2 ^ 16)) (Cost.both (sized b) (sized b)))) (many (Cost.both (sized (2 ^ 16)) (pairs b)) 1)) _ _ :=
      Ev.into' inferInstance
    subst e
    exact Ev.le (h.as fun _ g => g) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
omit C r in
theorem bounded {G : Setup} {k : Kit G} (E : Library) {β π : ℕ} [L : Lends E G k β π] : Bounded G.caps :=
  have := L.caps; ⟨by change G.maxKeys ≤ _; omega, rfl, by change 8 * G.maxBatches ≤ _; omega, by change G.maxAttempts ≤ _; omega⟩

abbrev onePrices : Prices4 :=
  ⟨⟨2 ^ 43 + 2 ^ 34 + 2 ^ 7, 11776, 1, 0, 0, 34⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨2 ^ 29, 8, 0, 0, 0, 1⟩⟩
abbrev oneLast : Price := ⟨2 ^ 20, 0, 0, 0, 0, 0⟩
omit C r in
theorem oneCert {G : Setup} (k : Kit G) : OneCert k (2 ^ 22) onePrices oneLast := by
  refine fun r hr => ⟨⟨.num 0, .comp (.comp .ask (.pair (.num 0) .snd)) (.pair .snd (.comp .snd .fst)), (host_one G.caps r).code,
    .comp (last_one r).code .fst⟩, ?_, fun E β π L δ hG φ N u _ => ⟨fun _ _ => ring, fun _ w _ => ?_, ?_, ?_, ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · exact .ret ⟨trivial, 0, ⟨⟨rfl, by simp [ringParts]⟩, fun _ => get_zero _⟩, by simp [Price.at]⟩
  · rintro _ _ (z | _ | _) s y t _ ho ⟨_, e, p, -⟩ p' <;> try cases ho
    obtain rfl := Sum.inl.inj e
    have := L.large
    refine ((askBelow (E := E) (δ := 0) (φ := φ) (t := t) p.2).after (v := pair s t) (c' := .pair .snd (.comp .snd .fst)) rfl).out.left
      (·, y) fun _ _ _ g => ⟨g.1, rfl, g.2.trans ?_⟩
    change _ ≤ Price.at _ π φ; simp only [Price.at, big]; omega
  · intro _ _ x v y t k ho p p'
    have := hG rfl; have := L.large; have := bounded E; have : Fact (r ≤ 2 ^ 260) := ⟨by have := L.caps; omega⟩
    refine ((host_one G.caps r).spec E δ π β φ _ x y v t ho p p').out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, ?_⟩
    have := g.2
    simp only [boxPort, port, if_neg ho, Prices4.at, Price.at]; omega
  · intro _ _ x w y t k p _
    have : Fact (r ≤ 2 ^ 260) := ⟨by have := L.caps; omega⟩
    exact (Chain.Ex.done (J := onePort E β φ) (δ := δ) ((last_one r).spec E β x w p).inRound).out.mono fun _ _ _ g =>
      ⟨g.1, by have := g.2; simp only [Price.at]; omega⟩
end MoulinMajority.Counted.Programs.Box
