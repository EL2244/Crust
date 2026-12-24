import OneRound.SharingSteps2
import Mathlib.Data.Sym.Card

/-! Theorem 5(c), step 3: the keys that no corrupt server holds. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F]
  {π : Params Y Server F}

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key] {PRF : Key → Label π → Alg Y F}
  {M : Finset Server} {Cl D I : Type} [Fintype Cl] [Fintype D] {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}

variable {A : (game π V PRF M Cl word typed).Adversary} {star : Sets Server π.f₀}

/-- The same draw with other keys. -/
def rekey (d : (game π V PRF M Cl word typed).Draw) (key : Name π → Key) : (game π V PRF M Cl word typed).Draw := (d.1, d.2.1, (d.2.2.1.1, d.2.2.1.2.1, d.2.2.1.2.2.1, key), d.2.2.2)

theorem last_rekey {o o' : Calls π V Key} (cm : Strings π Cl) (d : (game π V PRF M Cl word typed).Draw) {key : Name π → Key} (pub : o'.pub = o.pub)
    (h₂ : ∀ p, o' (.h₂ p) = o (.h₂ p)) (tab : o'.tab key = o.tab d.2.2.1.2.2.2)
    (held : ∀ k ∈ M, ∀ n, Holds π k n → key n = d.2.2.1.2.2.2 n) :
    last qS qH qU o' cm (rekey d key) A = last qS qH qU o cm d A := by
  have view : A.at o' false (rekey d key) = A.at o false d := by
    rw [at_eq, at_eq, h₂]
    refine congrArg _ (funext fun k => congrArg (Stored.mk _ _ _) (funext fun n => ?_))
    split_ifs with h
    exacts [congrArg _ (held k k.2 n h), rfl]
  have step : (unread o' cm (rekey d key)).step = (unread o cm d).step := by
    funext s x
    have next : (unread o' cm (rekey d key)).next = (unread o cm d).next := by
      simp only [unread, rekey, pub, h₂, tab]; rfl
    refine Plain.step_congr _ _ _ _ ?_ (by simp only [unread, rekey, pub, h₂, tab]; rfl) fun c m now _ _ _ => ?_
    · rintro (y | y | y) h -
      exacts [congrFun pub y, h₂ y, h.elim]
    · rw [next, show (unread o' cm (rekey d key)).key = (unread o cm d).key from congrArg Prod.snd (h₂ _)]
      exact ⟨rfl, rfl⟩
  rw [last, view, step, last]

omit [Fintype F] [Field F] [Fintype X] [∀ x, Fintype (Y x)] in
theorem card_hidden : Fintype.card (Subtype (Hidden M star)) = 1 + (Fintype.card Server - #M).choose 2 := by
  rw [Fintype.card_subtype, ← card_compl, ← Sym2.card_image_offDiag, ← card_singleton star, ← card_disjSum]
  congr 1
  ext (A | e)
  · rw [mem_filter]; simp [Hidden]
  · induction e using Sym2.ind with
    | h i k =>
      rw [mem_filter]
      simp only [mem_univ, true_and, Hidden, inr_mem_disjSum, mem_image, mem_offDiag, mem_compl,
        Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      refine ⟨fun h => ⟨(i, k), ⟨h.2.1, h.2.2, h.1⟩, rfl⟩, fun ⟨⟨a, b⟩, h, e⟩ => ?_⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
      exacts [⟨h.2.2, h.1, h.2.1⟩, ⟨h.2.2.symm, h.2.1, h.1⟩]

/-- The strings of commitments to 0 for the names in `J`, and to the shares for the others. -/
noncomputable def mixed (J : Finset (Cl × Fin π.T)) (O : Oracle Y) (d : (game π V PRF M Cl word typed).Draw) : Strings π Cl := fun c S k x =>
  ((π.Com.commit (π.ctx S k) (if (c, S.1.equivFinOfCardEq S.2 k) ∈ J then 0 else x) ((d.2.2.2 c).2 k)).run O).1

variable (qS qH qU A star) in
/-- A hit in the game with uniform functions and commitments to 0 for the names in `J`. -/
def HitWith (J : Finset (Cl × Fin π.T)) (ω : Oracle Y × Coins star (game π V PRF M Cl word typed)) : Prop :=
  hit ω.2.2.2 (last qS qH qU (fun x => (ideal PRF M star ω.2.1 ω.2.2.1 x).run ω.1) (mixed J ω.1 ω.2.2.2) ω.2.2.2 A) = true

theorem Pr_hit_le (hM : M ⊆ star.1) {ε : ℝ} (prf : ∀ J n, prfAdv PRF (hybrid PRF (keys A qS qH qU star) J n) ≤ ε) :
    Pr (fun ω : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw => hit ω.2 (last qS qH qU (oracle π PRF ω.1) (real ω.1.1 ω.2) ω.2 A) = true) ≤
      (1 + (Fintype.card Server - #M).choose 2 : ℕ) * ε + Pr (HitWith qS qH qU A star ∅) := by
  have h := (abs_le.1 (abs_Pr_keys_le PRF (keys A qS qH qU star) (ε := ε) fun J n => by convert prf J n)).2
  rw [card_hidden] at h
  let mix (key : Subtype (Hidden M star) → Key) (key' : Name π → Key) (n : Name π) :=
    if h : Hidden M star n then key ⟨n, h⟩ else key' n
  let e : Oracle Y × (Subtype (Hidden M star) → Key) × (F × F → V × V) × (game π V PRF M Cl word typed).Draw ≃
      ((game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw) × (Subtype (Hidden M star) → Key) :=
    { toFun ω := (((ω.1, ω.2.2.1), rekey ω.2.2.2 (mix ω.2.1 ω.2.2.2.2.2.1.2.2.2)), fun n => ω.2.2.2.2.2.1.2.2.2 n)
      invFun ω := (ω.1.1.1, fun n => ω.1.2.2.2.1.2.2.2 n, ω.1.1.2, rekey ω.1.2 (mix ω.2 ω.1.2.2.2.1.2.2.2))
      left_inv ω := by
        refine Prod.ext rfl (Prod.ext (funext fun n => dite_eq_left n.2) (Prod.ext rfl (congrArg (rekey ω.2.2.2) ?_)))
        funext n
        by_cases h : Hidden M star n <;> simp [mix, rekey, h]
      right_inv ω := by
        refine Prod.ext (Prod.ext rfl (congrArg (rekey ω.1.2) ?_)) (funext fun n => dite_eq_left n.2)
        funext n
        by_cases h : Hidden M star n <;> simp [mix, rekey, h] }
  let e' : Oracle Y × (Subtype (Hidden M star) → Label π → F) × (F × F → V × V) × (game π V PRF M Cl word typed).Draw ≃ Oracle Y × Coins star (game π V PRF M Cl word typed) :=
    ⟨fun ω => (ω.1, ω.2.2.1, ω.2.1, ω.2.2.2), fun ω => (ω.1, ω.2.2.1, ω.2.1, ω.2.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [← Pr_marginal e, ← Pr_equiv e', ← sub_le_iff_le_add]
  refine (congrArg₂ _ (Pr_congr ?_) (Pr_congr ?_)).trans_le h
  · rintro ⟨O, key, H₂, d⟩
    simp only [keys, Alg.run_map, run_blind, Alg.run_left]
    refine iff_of_eq <| congrArg (hit d · = true) (last_rekey _ d rfl (fun _ => rfl) ?_ fun k hk n h => dite_eq_right fun hid => ?_)
    · funext ℓ n
      by_cases h : Hidden M star n <;> simp [Calls.tab, oracle, e, mix, h]
    · cases n with
      | inl B => exact h (hid ▸ hM hk)
      | inr p => exact hid.2 k h.1 hk
  · rintro ⟨O, f, H₂, d⟩
    simp only [keys, Alg.run_map, run_blind, Alg.run_left, HitWith]
    refine iff_of_eq <| congrArg (hit d · = true) (congrArg₂ (last qS qH qU · · d A) (funext fun x => ?_) ?_)
    · obtain x | x | ⟨n, key, ℓ⟩ := x
      exacts [rfl, rfl, by by_cases h : Hidden M star n <;> simp [ideal, e', h]]
    · funext c S k x
      simp [mixed, e']

end OneRound.Sharing
