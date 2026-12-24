import NistP.Protocol.Forking
import NistP.Protocol.Bytes

/-!
# Forgers of byte strings, and hidden points of a random function

The game of strong unforgeability under chosen messages for a scheme that is given by functions on byte
strings, with signers that are deterministic and keep no state, and one step of a proof in the
random-oracle model: values of a uniform function at points that depend on a secret may be replaced by
independent values, at the cost of the chance that the forger asks for one of these points. This is the
"fundamental lemma of game playing" (Bellare and Rogaway, ePrint 2004/331; the difference lemma of Shoup,
ePrint 2004/332) for functions that are drawn before the game.
-/
namespace NistP.ByteGame
open Finset
open scoped BigOperators

/-- A forger: it asks for hash values, asks users for signatures, and names a forgery. -/
inductive Forger (U M : Type) where
  | hash (x : Bytes) (next : Bytes → Forger U M)
  | sign (j : U) (m : M) (next : Bytes → Forger U M)
  | forge (j : U) (m : M) (sig : Bytes)

/-- What a forger plays against: the hash function, and for each user the public key, the signature of
a message, and the verdict on a signature. -/
@[ext] structure World (U M : Type) where
  hash : Bytes → Bytes
  pk : U → Bytes
  sign : U → M → Bytes
  accepts : U → M → Bytes → Prop

variable {U M : Type}

/-- The forger wins within the given number of steps, the forgery being one of them, and with at most
`qs` signatures; `given` lists key, message and signature of each answer of a signer. -/
def Wins (w : World U M) (qs : ℕ) : ℕ → Forger U M → (given : List (Bytes × M × Bytes)) → Prop
  | 0, _, _ => False
  | f + 1, .hash x next, l => Wins w qs f (next (w.hash x)) l
  | f + 1, .sign j m next, l =>
    l.length < qs ∧ Wins w qs f (next (w.sign j m)) ((w.pk j, m, w.sign j m) :: l)
  | _ + 1, .forge j m sig, l => w.accepts j m sig ∧ (w.pk j, m, sig) ∉ l

/-- A forger that is given the public keys wins within `q` steps. -/
def Forges (w : World U M) (qs q : ℕ) (forger : (U → Bytes) → Forger U M) : Prop :=
  Wins w qs q (forger w.pk) []

/-- The strings that the forger has hashed. -/
def asked (w : World U M) : ℕ → Forger U M → List Bytes
  | 0, _ => []
  | f + 1, .hash x next => x :: asked w f (next (w.hash x))
  | f + 1, .sign j m next => asked w f (next (w.sign j m))
  | _ + 1, .forge .. => []

theorem length_asked (w : World U M) (f : ℕ) (p : Forger U M) : (asked w f p).length ≤ f := by
  induction f generalizing p with
  | zero => simp [asked]
  | succ f ih =>
    cases p with
    | hash x next => simpa [asked] using ih _
    | sign j m next => exact (ih _).trans f.le_succ
    | forge => simp [asked]

/-- Another hash function changes nothing if it agrees on the strings that are asked for. -/
theorem wins_of_agree {w : World U M} {F : Bytes → Bytes} {qs f : ℕ} {p : Forger U M}
    {l : List (Bytes × M × Bytes)} (h : ∀ x ∈ asked w f p, F x = w.hash x)
    (hw : Wins { w with hash := F } qs f p l) : Wins w qs f p l := by
  induction f generalizing p l with
  | zero => exact hw
  | succ f ih =>
    cases p with
    | hash x next =>
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      simp only [Wins, h1] at hw
      exact ih h2 hw
    | sign j m next => exact ⟨hw.1, ih h hw.2⟩
    | forge => exact hw

/-! ## Uniform functions -/

variable {D R I T : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype I] [DecidableEq I]
  [Fintype T] [Nonempty T]

/-- The values of a uniform function at distinct points may be drawn apart and written in. -/
theorem expect_extend {ι : I → D} (hι : ι.Injective) (g : (D → R) → (I → R) → ℝ) :
    𝔼 O, g O (O ∘ ι) = 𝔼 O, 𝔼 N, g (ι.extend N O) N := by
  let σ : (D → R) × (I → R) → (D → R) × (I → R) := fun x => (ι.extend x.2 x.1, x.1 ∘ ι)
  have hσ : σ.Involutive := by
    rintro ⟨O, N⟩
    refine Prod.ext (funext fun d => ?_) (funext fun i => hι.extend_apply _ _ i)
    by_cases h : ∃ i, ι i = d
    · obtain ⟨i, rfl⟩ := h
      simp [σ, hι.extend_apply]
    · simp [σ, Function.extend_apply' _ _ _ h]
  rw [← expect_prod fun x : (D → R) × (I → R) => g (ι.extend x.2 x.1) x.2,
    ← Fintype.expect_equiv hσ.toPerm (fun x => g x.1 (x.1 ∘ ι)) _ fun x => ?_, expect_prod]
  · simp
  · have := congrArg Prod.fst (hσ x)
    simp only [σ] at this
    simp [σ, this]

omit [Fintype I] [DecidableEq I] in
/-- The same for one point. -/
theorem expect_update (d : D) (g : (D → R) → ℝ) :
    𝔼 O, g O = 𝔼 r, 𝔼 O, g (Function.update O d r) := by
  let σ : R × (D → R) → R × (D → R) := fun x => (x.2 d, Function.update x.2 d x.1)
  have hσ : σ.Involutive := by rintro ⟨r, O⟩; simp [σ]
  rw [← expect_prod fun x : R × (D → R) => g (Function.update x.2 d x.1),
    ← Fintype.expect_equiv hσ.toPerm (fun x => g x.2) _ fun x => by simp [σ], expect_prod]
  simp

theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_of hp]; linarith [ind_le_one (p ∨ q), ind_nonneg q]
  · rw [ind_of_not hp, zero_add]; exact ind_mono (·.resolve_left hp)

theorem pr_or_le {α : Type} [Fintype α] (p q : α → Prop) : pr (fun a => p a ∨ q a) ≤ pr p + pr q := by
  rw [pr, pr, pr, ← expect_add_distrib]
  exact expect_le_expect fun _ _ => ind_or_le _ _

theorem pr_exists_mem_le {α β : Type} [Fintype α] {p : β → α → Prop} {γ : ℝ} (h : ∀ b, pr (p b) ≤ γ)
    (l : List β) : pr (fun a => ∃ b ∈ l, p b a) ≤ l.length * γ := by
  induction l with
  | nil => simp [pr, ind]
  | cons b l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons]
    refine (pr_or_le _ _).trans ?_
    push_cast
    linarith [h b]

/-- STATUS: Let a world be made from a uniform function `O` and from its values at points `ι s i` that
depend on a uniform secret `s`, and let it read `O` at these points in no other way, but for the forger's
own questions, each answered from the values of `O` at the points that the string names. If the points are
distinct but with probability `κ` and a given string names one of them with probability at most `γ`, then
a forger of `q` steps wins more often than with independent values by at most `κ + q γ`. -/
theorem hidden_points (val : D → Bytes) (ans : (D → R) → Bytes → Bytes)
    (hans : ∀ O O' x, (∀ d, val d = x → O d = O' d) → ans O x = ans O' x) (ι : T → I → D)
    (w : (D → R) → (I → R) → World U M) (hw : ∀ O N, (w O N).hash = ans O)
    (hι : ∀ s O N, w ((ι s).extend N O) N = { w O N with hash := ans ((ι s).extend N O) })
    {κ γ : ℝ} (hκ : pr (fun s => ¬ (ι s).Injective) ≤ κ) (hγ : ∀ x, pr (fun s => ∃ i, val (ι s i) = x) ≤ γ)
    (qs q : ℕ) (forger : (U → Bytes) → Forger U M) :
    𝔼 s, 𝔼 O, ind (Forges (w O (O ∘ ι s)) qs q forger) ≤
      𝔼 O, 𝔼 N, ind (Forges (w O N) qs q forger) + κ + q * γ := by
  let hit : (D → R) → (I → R) → T → Prop := fun O N s =>
    ∃ x ∈ asked (w O N) q (forger (w O N).pk), ∃ i, val (ι s i) = x
  have h1 (s) : 𝔼 O, ind (Forges (w O (O ∘ ι s)) qs q forger) ≤
      𝔼 O, 𝔼 N, ind (Forges (w O N) qs q forger) + ind (¬ (ι s).Injective) +
        𝔼 O, 𝔼 N, ind (hit O N s) := by
    have p0 (p : (D → R) → (I → R) → Prop) : 0 ≤ 𝔼 O, 𝔼 N, ind (p O N) :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nonneg _
    by_cases hs : (ι s).Injective
    · rw [expect_extend hs fun O N => ind (Forges (w O N) qs q forger), ind_of_not (not_not.2 hs),
        add_zero, ← expect_add_distrib]
      refine expect_le_expect fun O _ => ?_
      rw [← expect_add_distrib]
      refine expect_le_expect fun N _ => le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
      rw [hι] at h
      refine or_iff_not_imp_right.2 fun hn => wins_of_agree (fun x hx => ?_) h
      rw [hw]
      exact hans _ _ _ fun d hd => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hn ⟨x, hx, i, hi ▸ hd⟩
    · rw [ind_of hs]
      linarith [p0 fun O N => hit O N s, p0 fun O N => Forges (w O N) qs q forger,
        show 𝔼 O, ind (Forges (w O (O ∘ ι s)) qs q forger) ≤ 1 from pr_le_one _]
  refine (expect_le_expect fun s _ => h1 s).trans ?_
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
  refine add_le_add (add_le_add_right hκ _) ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun O _ => ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun N _ => (pr_exists_mem_le hγ _).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (length_asked ..)) ((pr_nonneg _).trans (hγ []))

end NistP.ByteGame
