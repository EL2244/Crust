import Glaze.Lasting.Names.Proof.Worlds
import Glaze.Lasting.Witness.Primes

/-! # The worlds at 17 of 25, a judge that names `i` in each, and controls -/

noncomputable section

namespace Glaze.Lasting.Names.Witness

open Finset Polynomial
open scoped Classical

theorem chance_one {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (h : ∀ a, E a) : chance E = 1 := by
  unfold chance
  rw [filter_true_of_mem fun a _ => h a, card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem chance_zero {α : Type} [Fintype α] {E : α → Prop} (h : ∀ a, ¬E a) : chance E = 0 := by
  unfold chance
  rw [filter_false_of_mem fun a _ => h a, card_empty, Nat.cast_zero, zero_div]

section
variable {Ω F Place : Type} [Field F] {N T : ℕ} (L : Layout F Place N) (o : Ω → Place → F) (w : Ω → Place → Fin N → F)

/-- The judge that reads all shares in use and the dealt value. It names `i` if, at some place, a polynomial of degree below
`T` with the dealt value at 0 fits the shares of all others and misses that of `i`. -/
def Accuses (T : ℕ) (i : Fin N) (v : View Ω F Place N) : Prop :=
  ∃ (p : Place) (f : F[X]), f.degree < T ∧ f.eval 0 = o v.rest p - ∑ d ∈ L.dealers p, w v.rest p d ∧
    (∀ k, k ≠ i → f.eval (L.x k) = v.used p k) ∧ f.eval (L.x i) ≠ v.used p i

variable {L o w} {K : Finset (Fin N)}

theorem accuses_A (h : L.Fits T K) (i : Fin N) {ζ : Place → F} (hζ : ζ ≠ 0) (a : Ω × Streams F Place N) :
    Accuses L o w T i (L.view K o w 0 (moveA i ζ) a) := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hζ
  obtain ⟨f, hf, f0, hs⟩ := share_poly h (o a.1) (w a.1) a.2 p
  rw [view_zero h]
  exact ⟨p, f, hf, f0, fun k hk => by simp [moveA, hk, hs], by simpa [moveA, hs] using hp⟩

theorem not_accuses (h : L.Fits T K) {i : Fin N} {M : Finset (Fin N)} (hi : i ∉ M) (hM : M.card + T ≤ N)
    {move : Place → Fin N → F} (hm : ∀ p, ∀ k ∉ M, move p k = 0) (a : Ω × Streams F Place N) :
    ¬Accuses L o w T i (L.view K o w 0 move a) := by
  rw [view_zero h]
  rintro ⟨p, f, hf, f0, fit, miss⟩
  obtain ⟨f', hf', f0', hs⟩ := share_poly h (o a.1) (w a.1) a.2 p
  have c := card_erase_add_one (mem_compl.2 hi)
  rw [card_compl, Fintype.card_fin] at c
  have := eq_zero_of_zeros h (g := f - f') ((degree_sub_le _ _).trans_lt (max_lt hf hf'))
    (by rw [eval_sub, f0, f0']; exact sub_self _) (Mᶜ.erase i) (by omega) fun k hk => by
      rw [eval_sub, fit k (mem_erase.1 hk).1]
      simp [hs, hm p k (mem_compl.1 (mem_erase.1 hk).2)]
  exact miss (by rw [sub_eq_zero.1 this]; simp [hs, hm p i hi])

end

/-- The modulus of the late form. -/
abbrev Q : ℕ := 2 ^ 132 - 10239

instance : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩

/-- The first 17 of 25 parties. -/
def signers : Finset (Fin 25) := univ.filter fun k => k.val < 17

theorem fits {Place : Type} (number : Place → ℕ) {K : Finset (Fin 25)} (hK : K.card < 17) :
    (cyclic Q 25 17 number).Fits 17 K :=
  (layoutClaim Q 25 17 Place number K hK (by norm_num) (by norm_num)).1

/-- The layout of the set-up at 17 of 25 meets the premises with fifteen helpers, and world B has nine cheaters, of the
sixteen that are borne. -/
theorem premises (Place : Type) (number : Place → ℕ) :
    (cyclic Q 25 17 number).Fits 17 (signers \ {0, 1}) ∧ (signers \ {0, 1}).card = 15 ∧ signers.card = 17 ∧
      0 ∈ signers ∧ 1 ∈ signers ∧ (insert 1 signersᶜ).card = 9 :=
  ⟨fits number (by decide), by decide, by decide, by decide, by decide, by decide⟩

/-- At 17 of 25 one judge never names party 0 in an honest run, always names it where it alone moves its share, and always
names it where it is honest beside nine parties that move theirs. -/
theorem named_in_both (Ω Place : Type) [Fintype Ω] [Nonempty Ω] [Fintype Place] (number : Place → ℕ)
    (o : Ω → Place → ZMod Q) (w : Ω → Place → Fin 25 → ZMod Q) (ζ : Place → ZMod Q) (hζ : ζ ≠ 0) :
    let L := cyclic Q 25 17 number
    ∃ g, L.Shift 17 signers 0 1 ζ g ∧
      chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 0 a)) = 0 ∧
      chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 (moveA 0 ζ) a)) = 1 ∧
      chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 (L.moveB (insert 1 signersᶜ) g) a)) = 1 := by
  intro L
  have h := fits number (K := ∅) (by decide)
  obtain ⟨-, -, ⟨g, hg⟩, all⟩ := worldsClaim Ω _ Place 25 17 L o w signers ∅ 0 1 ζ h (by decide) (by decide)
    (by decide) (by decide) (empty_subset _)
  have A := chance_one (accuses_A (o := o) (w := w) h 0 hζ)
  exact ⟨g, hg, chance_zero (not_accuses (M := ∅) h (by simp) (by simp) fun _ _ _ => rfl), A, ((all g hg).2 _).trans A⟩

/-- The same judge always names the honest party 0 beside one false dealer, party 1 with a cover or party 16 with a point,
if `ζ` lies on values whose number is 1 modulo 25. -/
theorem named_by_dealer (Ω Place : Type) [Fintype Ω] [Nonempty Ω] [Fintype Place] (number : Place → ℕ)
    (o : Ω → Place → ZMod Q) (w : Ω → Place → Fin 25 → ZMod Q) (ζ : Place → ZMod Q) (hζ : ζ ≠ 0)
    (hn : ∀ p, ζ p ≠ 0 → number p % 25 = 1) :
    let L := cyclic Q 25 17 number
    0 ∉ L.after 1 ∧ chance (fun a => Accuses L o w 17 0 (L.view ∅ o w (L.slipC 1 0 ζ) 0 a)) = 1 ∧
      0 ∈ L.after 16 ∧ chance (fun a => Accuses L o w 17 0 (L.view ∅ o w (L.slipC 16 0 ζ) 0 a)) = 1 := by
  intro L
  have h := fits number (K := ∅) (by decide)
  have A := chance_one (accuses_A (o := o) (w := w) h 0 hζ)
  refine ⟨by simp only [L, cyclic]; decide, (dealerClaim Ω _ Place 25 17 L o w ∅ 1 0 ζ h (by decide) (by simp) (by simp)
    (fun p hp => mem_image.2 ⟨0, by decide, Fin.ext ?_⟩) _).trans A, mem_image.2 ⟨9, by decide, rfl⟩,
    (dealerClaim Ω _ Place 25 17 L o w ∅ 16 0 ζ h (by decide) (by simp) (by simp)
    (fun p hp => mem_image.2 ⟨15, by decide, Fin.ext ?_⟩) _).trans A⟩
  · exact hn p hp
  · have := hn p hp
    change (number p + 15) % 25 = 16
    omega

/-- Eight parties that follow the set-up do not serve at 17 of 25. Let party 0 be honest, and let eight others move their
shares after the set-up in any way, with all streams in view. The judge never names party 0, which it always names in
world A. -/
theorem movers_needed (Ω Place : Type) [Fintype Ω] [Nonempty Ω] [Fintype Place] (number : Place → ℕ)
    (o : Ω → Place → ZMod Q) (w : Ω → Place → Fin 25 → ZMod Q) (ζ : Place → ZMod Q) (hζ : ζ ≠ 0)
    (M : Finset (Fin 25)) (h0 : 0 ∉ M) (hM : M.card ≤ 8)
    (move : Ω × Streams (ZMod Q) Place 25 → Place → Fin 25 → ZMod Q) (hm : ∀ a p, ∀ k ∉ M, move a p k = 0) :
    let L := cyclic Q 25 17 number
    chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 (move a) a)) = 0 ∧
      chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 (moveA 0 ζ) a)) = 1 :=
  ⟨chance_zero fun a => not_accuses (fits number (by decide)) h0 (by omega) (hm a) a,
    chance_one (accuses_A (fits number (by decide)) 0 hζ)⟩

/-- In the worlds of `PairClaim` party 1 moves its share, and they differ for a judge that also reads the shares outside the
set. -/
theorem outside_shows (Ω Place : Type) [Fintype Ω] [Nonempty Ω] [Fintype Place] (number : Place → ℕ)
    (o : Ω → Place → ZMod Q) (w : Ω → Place → Fin 25 → ZMod Q) (ζ : Place → ZMod Q) (hζ : ζ ≠ 0) :
    let L := cyclic Q 25 17 number
    ∃ g, L.Shift 17 signers 0 1 ζ g ∧ L.moveB {1} g ≠ 0 ∧
      chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 (L.moveB {1} g) a)) ≠
        chance (fun a => Accuses L o w 17 0 (L.view ∅ o w 0 (moveA 0 ζ) a)) := by
  intro L
  obtain ⟨-, -, ⟨g, hg⟩, all⟩ := worldsClaim Ω _ Place 25 17 L o w signers ∅ 0 1 ζ (fits number (by decide)) (by decide)
    (by decide) (by decide) (by decide) (empty_subset _)
  obtain ⟨a, b⟩ := movers_needed Ω Place number o w ζ hζ {1} (by decide) (by decide) (fun _ => L.moveB {1} g)
    fun _ p k hk => if_neg hk
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hζ
  refine ⟨g, hg, fun z => (all g hg).1 p hp 1 (mem_insert_self _ _) ?_, by rw [a, b]; exact zero_ne_one⟩
  simpa [Layout.moveB] using congrFun (congrFun z p) 1

/-- A judge that reads the points and covers of party 0 beside the view forms the share that this party formed, but for
its own value as a dealer. At a place that party 0 does not deal, the share in use differs from it always in world A and
never in world B. -/
theorem keys_show (Ω : Type) [Fintype Ω] [Nonempty Ω] (o : Ω → Unit → ZMod Q) (w : Ω → Unit → Fin 25 → ZMod Q)
    (ζ : Unit → ZMod Q) (hζ : ζ ≠ 0) (g : Unit → (ZMod Q)[X]) :
    let L := cyclic Q 25 17 fun _ : Unit => 1
    let E := fun v : View Ω (ZMod Q) Unit 25 => v.used () 0 ≠ o v.rest () + ∑ d ∈ L.dealers (),
      if 0 ∈ L.after d then (v.held () d 0).getD 0 else (v.sent () d 0).getD 0 - (v.held () d 0).getD 0
    chance (fun a => E (L.view {0} o w 0 (moveA 0 ζ) a)) = 1 ∧
      chance (fun a => E (L.view {0} o w 0 (L.moveB (insert 1 signersᶜ) g) a)) = 0 := by
  intro L E
  have h0 : (0 : Fin 25) ∉ insert 1 signersᶜ := by decide
  have hd : ∀ d ∈ L.dealers (), (0 : Fin 25) ≠ d := by simp only [L, cyclic]; decide
  have key : ∀ move a, E (L.view {0} o w 0 move a) ↔ move () 0 ≠ 0 := by
    intro move a
    simp only [E, Layout.view, Layout.formed, add_zero, mem_singleton, or_true, if_true, Option.getD_some]
    rw [sum_congr rfl fun d h => if_neg (hd d h)]
    simp
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hζ
  exact ⟨chance_one fun a => (key _ a).2 (by simpa [moveA] using hp),
    chance_zero fun a c => (key _ a).1 c (if_neg h0)⟩

end Glaze.Lasting.Names.Witness

end
