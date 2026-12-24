import Balance
import Primes
/-! The codes at the parameters of profiles P1 and P2, and a scheme at P1 that meets all the hypotheses of Theorem 1. -/
namespace MaskedSum
open Finset
set_option exponentiation.threshold 400

theorem Code.Sound.mono {A K M Γ : Type*} [AddCommGroup K] [AddCommGroup M] [Fintype Γ] {C : Code A K M Γ} {ε ε' : ℝ}
    (h : C.Sound ε) (e : ε ≤ ε') : C.Sound ε' := fun Δ a b μ => (h Δ a b μ).trans e

/-- The row of a table: the code is sound with an error within a factor 1 + 2^-56 of 2^-e, and it fits N terms of
bits bits. -/
def Code.Row {A K M Γ : Type*} [AddCommGroup K] [AddCommGroup M] [Fintype Γ] (C : Code A K M Γ) (e N bits : ℕ) : Prop :=
  C.Sound ((1 + 1 / 2 ^ 56) / 2 ^ e) ∧ C.Fits N (2 ^ bits - 1)

section
variable {F : Type*} [Fintype F] {n : ℕ} (e : F ≃ Fin n)

/-- Field elements are numbered by e. Challenges have numbers from t on, and assets have numbers below s. -/
def high (t : ℕ) : Finset F := {x | t ≤ e x}
def low (s : ℕ) : Set F := {x | e x < s}

theorem low_high {s t : ℕ} (h : s ≤ t) : Disjoint (low e s) (high e t) :=
  Set.disjoint_left.2 fun x (a : _ < s) b => by have := (mem_filter.1 b).2; omega

theorem card_high (t : ℕ) : (high e t).card = n - t := by
  rw [← Nat.card_Ico]
  refine card_bij (fun x _ => e x) (fun x h => mem_Ico.2 ⟨(mem_filter.1 h).2, (e x).2⟩)
    (fun x _ y _ h => e.injective (Fin.ext h)) fun k h =>
      ⟨e.symm ⟨k, (mem_Ico.1 h).2⟩, by simpa [high] using (mem_Ico.1 h).1, by simp⟩
end

theorem ring_P1 : (ringCode 192 64).Sound (1 / 2 ^ 129) ∧ (ringCode 192 64).Fits 4097 (2 ^ 51 - 1) :=
  ⟨(ring_sound _ _ (by norm_num)).mono (by norm_num), ring_fits (by norm_num)⟩
theorem ring_P2 : (ringCode 320 64).Sound (1 / 2 ^ 257) ∧ (ringCode 320 64).Fits 4097 (2 ^ 51 - 1) :=
  ⟨(ring_sound _ _ (by norm_num)).mono (by norm_num), ring_fits (by norm_num)⟩
theorem vector_P1 : (vectorCode (2 ^ 64 - 59) 2).Row 128 4097 51 :=
  ⟨(vector_sound _ _).mono (by norm_num), vector_fits (by norm_num)⟩
theorem vector_P2 : (vectorCode (2 ^ 64 - 59) 4).Row 256 4097 51 :=
  ⟨(vector_sound _ _).mono (by norm_num), vector_fits (by norm_num)⟩
theorem vector₂_P1 : (vectorCode₂ (2 ^ 68 - 23) 2).Row 134 4097 51 :=
  ⟨(vector₂_sound _ _).mono (by norm_num), vector₂_fits (by norm_num)⟩
theorem vector₂_P2 : (vectorCode₂ (2 ^ 66 - 5) 4).Row 260 4097 51 :=
  ⟨(vector₂_sound _ _).mono (by norm_num), vector₂_fits (by norm_num)⟩
theorem onePrime_P1 : (vectorCode₂ (2 ^ 130 - 5) 1).Row 129 4097 51 :=
  ⟨(vector₂_sound _ _).mono (by norm_num), vector₂_fits (by norm_num)⟩
theorem onePrime_P2 : (vectorCode₂ (2 ^ 258 - 87) 1).Row 257 4097 51 :=
  ⟨(vector₂_sound _ _).mono (by norm_num), vector₂_fits (by norm_num)⟩
theorem recip_P1 (e : ZMod (2 ^ 256 - 189) ≃ Fin (2 ^ 256 - 189)) :
    (recipCode _ (low e (2 ^ 254)) (high e (2 ^ 255)) (2 ^ 13)).Row 242 (2 ^ 13) 63 :=
  ⟨(recip_sound _ _ _ (low_high e (by norm_num)) _).mono (by rw [card_high]; norm_num), recip_fits _ _ _ _ (by norm_num)⟩
theorem recip_P2 (e : ZMod (2 ^ 384 - 317) ≃ Fin (2 ^ 384 - 317)) :
    (recipCode _ (low e (2 ^ 382)) (high e (2 ^ 383)) (2 ^ 13)).Row 370 (2 ^ 13) 63 :=
  ⟨(recip_sound _ _ _ (low_high e (by norm_num)) _).mono (by rw [card_high]; norm_num), recip_fits _ _ _ _ (by norm_num)⟩
theorem power_P1 {F : Type*} [Field F] [Fintype F] (e : F ≃ Fin (2 ^ 256)) :
    (powerCode _ _ (low_high e (s := 2 ^ 254) (t := 2 ^ 255) (by norm_num)) (2 ^ 78)).Row 177 (2 ^ 15) 63 :=
  ⟨(power_sound _ _ _ _).mono (by rw [card_high]; norm_num), power_fits _ _ _ (by norm_num)⟩
theorem power_P2 {F : Type*} [Field F] [Fintype F] (e : F ≃ Fin (2 ^ 384)) :
    (powerCode _ _ (low_high e (s := 2 ^ 382) (t := 2 ^ 383) (by norm_num)) (2 ^ 78)).Row 305 (2 ^ 15) 63 :=
  ⟨(power_sound _ _ _ _).mono (by rw [card_high]; norm_num), power_fits _ _ _ (by norm_num)⟩

/-- The binary fields of the power code exist. -/
theorem binary_field (n : ℕ) (h : n ≠ 0) : Nonempty (GaloisField 2 n ≃ Fin (2 ^ n)) :=
  ⟨Finite.equivFinOfCardEq (GaloisField.card 2 n h)⟩

/-! ### A scheme at P1

Digests have 256 bits, f = 3, and the code is the ring code. A block of the body holds a chaining value, the fee and two
descriptors. A descriptor holds a salt, a mask and the commitments of one spent and one created note. -/
namespace Sample

abbrev Dig := Fin (2 ^ 256)
abbrev Amount := Fin (2 ^ 51)
abbrev R := ZMod (2 ^ 192)
abbrev Input := (Option Dig × Amount × Dig × Dig) ⊕ (Dig × R × Dig × Dig) ⊕ (Dig × Amount)

instance : Fintype Input := inferInstance
instance : DecidableEq Input := inferInstance

inductive Tag | body | part | note
  deriving DecidableEq

def headers : List Input → List (Header Dig Tag)
  | .inl (_, _, d, d') :: xs => headers xs ++ [⟨d, [], 2⟩, ⟨d', [], 2⟩]
  | _ => []

def scheme : Scheme Input Dig Tag R 3 (fun _ : Unit => Unit) (fun _ => R) (fun _ => R) where
  tag | .inl _ => .body | .inr (.inl _) => .part | .inr (.inr _) => .note
  marked
    | .inl (c, _, d, d') => c.toList.map (·, .body) ++ [(d, .part), (d', .part)]
    | .inr (.inl (_, _, s, o)) => [(s, .note), (o, .note)]
    | .inr (.inr _) => []
  le := by rintro (⟨_ | _, _⟩ | _ | _) <;> simp
  body := .body
  part := .part
  code _ := ringCode 192 64
  N _ := 4097
  vmax _ := 2 ^ 51 - 1
  decode xs := ⟨(), match xs with | .inl (_, p, _) :: _ => [((), p.val)] | _ => [], headers xs⟩
  mask _ | .cons (.inr (.inl (_, w, _))) _ _ => w | _ => 0
  terms _
    | .cons _ (.cons (.inr (.inr (_, a))) _ (.cons (.inr (.inr (_, b))) _ _)) _ => [⟨true, (), a⟩, ⟨false, (), b⟩]
    | _ => []

variable (H : Input → Dig)

/-- The opening of a part with salt θ and mask w that spends the note s and creates the note o. -/
def part (θ : Dig) (w : R) (s o : Dig × Amount) : Forest Input :=
  .cons (.inr (.inl (θ, w, H (.inr (.inr s)), H (.inr (.inr o)))))
    (.cons (.inr (.inr s)) .nil (.cons (.inr (.inr o)) .nil .nil)) .nil

def desc (θ : Dig) (w : R) (s o : Dig × Amount) : Dig := H (.inr (.inl (θ, w, H (.inr (.inr s)), H (.inr (.inr o)))))

variable (θ θ' : Dig) (w w' γ : R) (s o s' o' : Dig × Amount) (p : Amount)

/-- The transaction of two such parts with fee p, under the challenge γ. -/
def tx : scheme.Tx Unit Unit :=
  ⟨H (.inl (none, p, desc H θ w s o, desc H θ' w' s' o')), [.inl (none, p, desc H θ w s o, desc H θ' w' s' o')],
    [w + ((s.2.val - o.2.val : ℤ) : R) * γ], [(), ()], [(), ()]⟩

/-- It passes the checks, and both parts have witnesses, when w + w' + γ Δ = 0. -/
theorem accepted (n : desc H θ w s o ≠ desc H θ' w' s' o')
    (h : w + w' + ((s.2.val - o.2.val + (s'.2.val - o'.2.val) - p.val : ℤ) : R) * γ = 0) :
    (tx H θ θ' w w' γ s o s' o' p).Checks H ∧ List.Forall₂ (scheme.Rel H fun _ _ _ => True)
      ((tx H θ θ' w w' γ s o s' o' p).stmts γ) [(part H θ w s o, ()), (part H θ' w' s' o', ())] := by
  have le : ∀ a : Amount, a.val ≤ 2 ^ 51 - 1 := fun a => Nat.le_sub_one_of_lt a.2
  have rel : ∀ θ w s o y z, z = w + ((s.2.val - o.2.val : ℤ) : R) * γ →
      scheme.Rel H (fun _ _ _ => True) ⟨(), y, γ, ⟨desc H θ w s o, [], 2⟩, z, ()⟩ (part H θ w s o, ()) :=
    fun θ w s o y z hz => ⟨⟨rfl, rfl, ⟨rfl, rfl, trivial, rfl, rfl, trivial, trivial⟩, trivial⟩, rfl, by
      rintro t (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact le _, by
      rw [hz, Code.phi_one]
      simp [scheme, part, ringCode, Scheme.net, total, Term.entry, sub_eq_add_neg], trivial⟩
  refine ⟨⟨rfl, ⟨rfl, rfl, trivial⟩, rfl, List.nodup_cons.2 ⟨fun m => n (List.mem_singleton.1 m), by simp⟩, ?_,
    (by decide : 5 ≤ 4097), rfl, rfl⟩, .cons (rel _ _ _ _ _ _ rfl) (.cons (rel _ _ _ _ _ _ ?_) .nil)⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact (Nat.abs_cast _).trans_le (Nat.cast_le.2 (le p))
  · rw [Code.phi_one]
    simp only [tx, Scheme.Tx.body, scheme, ringCode, total, List.map, List.sum_cons, List.sum_nil, add_zero,
      Finsupp.single_eq_same]
    push_cast at h ⊢
    linear_combination -h

theorem balanced_iff : (tx H θ θ' w w' γ s o s' o' p).Balanced [(part H θ w s o, ()), (part H θ' w' s' o', ())] ↔
    (s.2.val - o.2.val + (s'.2.val - o'.2.val) : ℤ) = p.val := by
  rw [Scheme.Tx.Balanced, Finsupp.unique_ext_iff]
  simp [tx, scheme, part, Scheme.net, total, Term.entry, sub_eq_add_neg]

/-- Honest parties pass under every challenge: Alice spends 10 and creates 3, Bob spends 2 and creates 8, the fee
is 1, and the masks cancel. -/
theorem honest (ρ : Dig) (n : desc H θ w (ρ, 10) (ρ, 3) ≠ desc H θ' (-w) (ρ, 2) (ρ, 8)) :
    let t := tx H θ θ' w (-w) γ (ρ, 10) (ρ, 3) (ρ, 2) (ρ, 8) 1
    let ws := [(part H θ w (ρ, 10) (ρ, 3), ()), (part H θ' (-w) (ρ, 2) (ρ, 8), ())]
    t.Checks H ∧ t.Extracted H (fun _ _ _ => True) (fun _ => γ) ws ∧ t.Balanced ws :=
  have := accepted H θ θ' w (-w) γ _ _ _ _ 1 n (by norm_num [Fin.coe_ofNat_eq_mod])
  ⟨this.1, this.2, (balanced_iff ..).2 (by norm_num [Fin.coe_ofNat_eq_mod])⟩

/-- A challenge that is known in advance breaks balance: Bob creates 9 and raises his mask by γ. -/
theorem known_challenge (ρ : Dig) (n : desc H θ w (ρ, 10) (ρ, 3) ≠ desc H θ' (γ - w) (ρ, 2) (ρ, 9)) :
    let t := tx H θ θ' w (γ - w) γ (ρ, 10) (ρ, 3) (ρ, 2) (ρ, 9) 1
    let ws := [(part H θ w (ρ, 10) (ρ, 3), ()), (part H θ' (γ - w) (ρ, 2) (ρ, 9), ())]
    t.Checks H ∧ t.Extracted H (fun _ _ _ => True) (fun _ => γ) ws ∧ ¬ t.Balanced ws :=
  have := accepted H θ θ' w (γ - w) γ _ _ _ _ 1 n (by norm_num [Fin.coe_ofNat_eq_mod])
  ⟨this.1, this.2, mt (balanced_iff ..).1 (by norm_num [Fin.coe_ofNat_eq_mod])⟩

/-- The game can be won within the rules: an adversary that guesses γ makes one query, to y, and wins if G(y) = γ. -/
theorem guess_wins (ρ : Dig) (n : desc H θ w (ρ, 10) (ρ, 3) ≠ desc H θ' (γ - w) (ρ, 2) (ρ, 9)) :
    let t := tx H θ θ' w (γ - w) γ (ρ, 10) (ρ, 3) (ρ, 2) (ρ, 9) 1
    let E : Alg Dig R _ := .ask t.y fun _ =>
      .out (t, [(part H θ w (ρ, 10) (ρ, 3), ()), (part H θ' (γ - w) (ρ, 2) (ρ, 9), ())])
    E.AtMost 1 ∧ ∀ G, (E.run G).1.y ∈ E.asked G ∧ (G t.y = γ →
      (E.run G).1.Extracted H (fun _ _ _ => True) G (E.run G).2 ∧
      (E.run G).1.Wins H (fun _ _ _ => True) G (fun _ _ => True) (E.run G).2) :=
  have := known_challenge H θ θ' w γ ρ n
  ⟨fun _ => trivial, fun G => ⟨List.mem_cons_self, fun e => ⟨(congrArg (fun c => List.Forall₂ _ (Scheme.Tx.stmts _ c) _) e).mpr this.2.1,
    ⟨this.1, .cons trivial (.cons trivial .nil)⟩, .inr this.2.2⟩⟩⟩

/-- A hash that reads only the salt of a descriptor. -/
def saltOnly : Input → Dig
  | .inr (.inl x) => x.1
  | _ => 0

/-- The term for collisions is needed: under this hash Bob picks his mask after γ, and wins for every G with valid
witnesses. -/
theorem late_mask (n : θ ≠ θ') (ρ : Dig) :
    let E : Alg Dig R _ := .ask 0 fun γ => .out (tx saltOnly θ θ' w (γ - w) γ (ρ, 10) (ρ, 3) (ρ, 2) (ρ, 9) 1,
      [(part saltOnly θ w (ρ, 10) (ρ, 3), ()), (part saltOnly θ' (γ - w) (ρ, 2) (ρ, 9), ())])
    E.AtMost 1 ∧ ∀ G, (E.run G).1.y ∈ E.asked G ∧
      (E.run G).1.Extracted saltOnly (fun _ _ _ => True) G (E.run G).2 ∧
      (E.run G).1.Wins saltOnly (fun _ _ _ => True) G (fun _ _ => True) (E.run G).2 :=
  ⟨fun _ => trivial, fun G => have := known_challenge saltOnly θ θ' w (G 0) ρ n
    ⟨List.mem_cons_self, this.2.1, ⟨this.1, .cons trivial (.cons trivial .nil)⟩, .inr this.2.2⟩⟩

/-- A body of two blocks and four parts passes the checks. -/
theorem two_blocks (a b c d : Dig) (n : [a, b, c, d].Nodup) (z₁ z₂ z₃ : R) :
    let x : Input := .inl (none, 0, a, b)
    let x' : Input := .inl (some (H x), p, c, d)
    Scheme.Tx.Checks H (S := scheme) (L := Unit) (Pf := Unit) ⟨H x', [x', x], [z₁, z₂, z₃], [(), (), (), ()], []⟩ := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, trivial⟩, rfl, n, ?_, (by decide : 9 ≤ 4097), rfl, rfl⟩
  rintro _ (_ | ⟨_, ⟨⟩⟩)
  exact (Nat.abs_cast _).trans_le (Nat.cast_le.2 (Nat.le_sub_one_of_lt p.2))

/-- The branch from y through the first descriptor to the note that it creates. -/
theorem walk : scheme.Walk (fun x => some (H x)) [0, 1] (tx H θ θ' w w' γ s o s' o' p).y
    [.inl (none, p, desc H θ w s o, desc H θ' w' s' o'), .inr (.inl (θ, w, H (.inr (.inr s)), H (.inr (.inr o))))]
    (.inr (.inr o)) := ⟨rfl, _, rfl, rfl, _, rfl, rfl⟩

/-- Theorem 1(a) and (d) for this scheme, with any ledger relation and any verifier. -/
theorem balance_P1 {L W Pf Ω : Type*} [Fintype Ω] [Nonempty Ω] (ledger : L → Forest Input → W → Prop)
    (Verify : Ω → Scheme.Stmt (fun _ : Unit => R) Dig Tag R L → Pf → Prop) (q : ℕ)
    (E : Ω → Alg Dig R (scheme.Tx L Pf × List (Forest Input × W))) (hq : ∀ ω, (E ω).AtMost q)
    (hask : ∀ ω G, ((E ω).run G).1.y ∈ (E ω).asked G) :
    pr (fun ((ω, G) : Ω × (Dig → R)) => ((E ω).run G).1.Wins H ledger G (Verify ω) ((E ω).run G).2) ≤
      pr (fun ((ω, G) : Ω × (Dig → R)) =>
        ((E ω).run G).1.Accepted H G (Verify ω) ∧ ¬ ((E ω).run G).1.Extracted H ledger G ((E ω).run G).2) +
      (q * (1 / 2 ^ 129) + √(q * pr fun ((ω, G, G') : Ω × (Dig → R) × (Dig → R)) =>
        Finds H (Scheme.solver (E ω)) G G')) :=
  Scheme.balance H ledger Verify (by positivity) (fun _ => ring_P1.1) (fun _ => ring_P1.2) q E hq hask

/-- The adversary that guesses γ, as a solver of the ideal puzzle: it hashes four notes, two descriptors and the body,
and asks for the challenge. -/
def guesser (ρ : Dig) : Alg (Input ⊕ Dig) (Dig × R) (Dig × Forest Input) :=
  let n : Amount → Input := fun a => .inr (.inr (ρ, a))
  let two := fun a b => Forest.cons (n a) .nil (.cons (n b) .nil .nil)
  .ask (.inl (n 10)) fun a => .ask (.inl (n 3)) fun b => .ask (.inl (n 2)) fun c => .ask (.inl (n 9)) fun d =>
  let x : Input := .inr (.inl (θ, w, a.1, b.1))
  let x' : Input := .inr (.inl (θ', γ - w, c.1, d.1))
  .ask (.inl x) fun e => .ask (.inl x') fun e' => .ask (.inl (.inl (none, 1, e.1, e'.1))) fun y =>
  .ask (.inr y.1) fun _ => .out (y.1, .cons (.inl (none, 1, e.1, e'.1)) (.cons x (two 10 3) (.cons x' (two 2 9) .nil)) .nil)

/-- It meets the hypotheses of Theorem 1(b) with q = 8, and solves the puzzle if its guess is right. -/
theorem guesser_wins (ρ : Dig) : let E := guesser θ θ' w γ ρ
    E.AtMost 8 ∧ ∀ O, (.inr (E.run O).1 ∈ E.asked O ∧ ∀ x ∈ (E.run O).2.inputs, .inl x ∈ E.asked O) ∧
      (desc (fun x => (O (.inl x)).1) θ w (ρ, 10) (ρ, 3) ≠ desc (fun x => (O (.inl x)).1) θ' (γ - w) (ρ, 2) (ρ, 9) →
      (O (.inr (E.run O).1)).2 = γ →
      Solution scheme.toParse .body scheme.Lucky (fun x => some (O (.inl x)).1) (fun y => some (O (.inr y)).2)
        (E.run O).1 (E.run O).2) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => trivial, fun O => ⟨?_, fun n e => ?_⟩⟩
  · simp [guesser, Alg.run, Alg.asked, Forest.inputs]
  · have k := known_challenge _ θ θ' w γ ρ n
    have := Scheme.solution_of_unbalanced _ _ (fun _ => ring_P1.2) _ γ _ k.1 k.2.1 k.2.2
    exact ⟨this.1, γ, congrArg some e, this.2⟩

/-- Theorem 1(b) for this scheme. -/
theorem ideal_P1 (q : ℕ) (E : Alg (Input ⊕ Dig) (Dig × R) (Dig × Forest Input)) (hq : E.AtMost q)
    (hask : ∀ O, .inr (E.run O).1 ∈ E.asked O ∧ ∀ x ∈ (E.run O).2.inputs, .inl x ∈ E.asked O) :
    pr (fun ((_, O) : Unit × (Input ⊕ Dig → Dig × R)) =>
      Solution scheme.toParse .body scheme.Lucky (fun x => some (O (.inl x)).1) (fun y => some (O (.inr y)).2)
        (E.run O).1 (E.run O).2) ≤ q / 2 ^ 129 + 4 * q ^ 2 / 2 ^ 256 :=
  (Scheme.balance_ideal (S := scheme) (by positivity) (fun _ => ring_P1.1) q (fun _ => E) (fun _ => hq)
    fun _ => hask).trans (le_of_eq (by rw [Fintype.card_fin]; push_cast; ring))
end Sample

#print axioms ring_P1
#print axioms ring_P2
#print axioms vector_P1
#print axioms vector_P2
#print axioms vector₂_P1
#print axioms vector₂_P2
#print axioms onePrime_P1
#print axioms onePrime_P2
#print axioms recip_P1
#print axioms recip_P2
#print axioms power_P1
#print axioms power_P2
#print axioms binary_field
#print axioms Sample.honest
#print axioms Sample.known_challenge
#print axioms Sample.guess_wins
#print axioms Sample.late_mask
#print axioms Sample.two_blocks
#print axioms Sample.walk
#print axioms Sample.guesser_wins
#print axioms Sample.balance_P1
#print axioms Sample.ideal_P1
end MaskedSum
