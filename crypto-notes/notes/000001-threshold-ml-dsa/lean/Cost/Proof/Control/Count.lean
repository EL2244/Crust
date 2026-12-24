import Cost.Statement.Terms
/-! # Control: few codes are short

At most 32^s codes have size s or less. So a table of N bits that no short code computes exists for each N above 5 s,
whatever the steps. A constant table or an advice string enters only at the price of its size. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)

def Op.idx : Op → Fin 32
  | add => 15 | sub => 16 | mul => 17 | div => 18 | mod => 19 | shl => 20 | shr => 21 | low => 22 | bits => 23
  | eq => 24 | get => 25 | put => 26
def Code.tag : Code → Fin 32
  | id => 2 | fst => 3 | snd => 4 | num _ => 5 | pair .. => 6 | comp .. => 7 | ite .. => 8 | loop _ => 9 | ask => 10
  | draw _ => 11 | keep _ => 12 | box _ => 13 | serve .. => 14 | op o => o.idx
def Code.arg : Code → ℕ | num n | draw n | keep n | box n => n | _ => 0
def digits (n : ℕ) : List (Fin 32) := n.bits.map fun b => if b then 1 else 0
/-- The bits of a number, a tag, and then the parts. -/
def Code.text : Code → List (Fin 32)
  | c@(pair f g) | c@(comp f g) | c@(serve f g) => c.tag :: (f.text ++ g.text)
  | ite c t e => 8 :: (c.text ++ (t.text ++ e.text))
  | loop b => 9 :: b.text
  | c => digits c.arg ++ [c.tag]
def Code.rest : Code → List (Fin 32)
  | pair f g | comp f g | serve f g => f.text ++ g.text | ite c t e => c.text ++ (t.text ++ e.text) | loop b => b.text
  | _ => []
theorem Code.text_eq (c : Code) : c.text = digits c.arg ++ c.tag :: c.rest := by
  cases c <;> simp [text, rest, arg, tag, digits]
theorem Code.two_le_tag (c : Code) : 2 ≤ c.tag := by
  cases c with
  | op o => cases o <;> decide
  | _ => simp only [tag]; decide
theorem Code.length_text (c : Code) : c.text.length = c.size := by
  induction c <;> simp_all [text, size, arg, digits, Nat.size_eq_bits_len] <;> omega
theorem split_at_tag {l l' x y : List (Fin 32)} {t t' : Fin 32} (hl : ∀ a ∈ l, a < 2) (hl' : ∀ a ∈ l', a < 2)
    (ht : 2 ≤ t) (ht' : 2 ≤ t') (e : l ++ t :: x = l' ++ t' :: y) : l = l' ∧ t = t' ∧ x = y := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => simpa using e
    | cons b l' => have := hl' b List.mem_cons_self; simp at e; omega
  | cons a l ih => cases l' with
    | nil => have := hl a List.mem_cons_self; simp at e; omega
    | cons b l' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨h1, h2⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) (fun z hz => hl' z (List.mem_cons_of_mem _ hz)) e.2
      exact ⟨by rw [e.1, h1], h2⟩
theorem digits_lt (n : ℕ) : ∀ a ∈ digits n, a < 2 := by
  intro a ha; obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; cases b <;> decide
theorem bits_apart {m n : ℕ} (e : m.bits = n.bits) : m = n := by
  have key : ∀ k : ℕ, Nat.ofDigits 2 (k.bits.map fun b => cond b 1 0) = k := fun k => by
    rw [← Nat.digits_two_eq_bits, Nat.ofDigits_digits]
  rw [← key m, e, key]
theorem digits_inj {m n : ℕ} (e : digits m = digits n) : m = n :=
  bits_apart (List.map_injective_iff.2 (fun a b => by cases a <;> cases b <;> decide) e)
theorem Op.idx_inj {o o' : Op} (e : o.idx = o'.idx) : o = o' := by cases o <;> cases o' <;> first | rfl | cases e
theorem Op.le_idx (o : Op) : 15 ≤ o.idx := by cases o <;> decide
/-- No code's text begins another's. -/
theorem Code.text_inj (a b : Code) (x y : List (Fin 32)) (e : a.text ++ x = b.text ++ y) : a = b ∧ x = y := by
  induction a generalizing b x y
  all_goals
    rw [text_eq, text_eq b, List.append_assoc, List.append_assoc, List.cons_append, List.cons_append] at e
    obtain ⟨h1, h2, h3⟩ := split_at_tag (digits_lt _) (digits_lt _) (two_le_tag _) (two_le_tag _) e
    have h1 := digits_inj h1
    cases b <;> simp only [tag, arg, rest, List.nil_append, List.append_assoc] at h1 h2 h3 <;>
      first
      | exact absurd h2 (by decide)
      | exact absurd (h2 ▸ Op.le_idx _) (by decide)
      | exact ⟨by rw [Op.idx_inj h2], h3⟩
      | exact ⟨by rw [h1], h3⟩
      | exact ⟨rfl, h3⟩
      | skip
  case pair.pair ihf ihg _ _ _ | comp.comp ihf ihg _ _ _ | serve.serve ihf ihg _ _ _ =>
    obtain ⟨rfl, h4⟩ := ihf _ _ _ h3; obtain ⟨rfl, h5⟩ := ihg _ _ _ h4; exact ⟨rfl, h5⟩
  case ite.ite ihc iht ihe _ _ _ _ =>
    obtain ⟨rfl, h4⟩ := ihc _ _ _ h3; obtain ⟨rfl, h5⟩ := iht _ _ _ h4; obtain ⟨rfl, h6⟩ := ihe _ _ _ h5; exact ⟨rfl, h6⟩
  case loop.loop ih _ _ => obtain ⟨rfl, h4⟩ := ih _ _ _ h3; exact ⟨rfl, h4⟩
def padded (s : ℕ) (c : {c : Code // c.size ≤ s}) : List.Vector (Fin 32) s :=
  ⟨c.1.text ++ List.replicate (s - c.1.size) 0, by have := c.2; simp [Code.length_text]; omega⟩
theorem padded_inj (s : ℕ) : Function.Injective (padded s) := fun _ _ e =>
  Subtype.ext (Code.text_inj _ _ _ _ (congrArg Subtype.val e)).1
instance (s : ℕ) : Finite {c : Code // c.size ≤ s} := .of_injective _ (padded_inj s)
theorem card_short (s : ℕ) : Nat.card {c : Code // c.size ≤ s} ≤ 2 ^ (5 * s) := by
  refine (Nat.card_le_card_of_injective _ (padded_inj s)).trans ?_
  rw [Nat.card_eq_fintype_card, card_vector, Fintype.card_fin, pow_mul]; norm_num
/-- For any reading under which a code gives one table at most, some table of N bits has no code of size s. -/
theorem no_short_code {N s : ℕ} (hs : 5 * s < N) (Gives : Code → (Fin N → Bool) → Prop)
    (one : ∀ c f f', Gives c f → Gives c f' → f = f') : ∃ f, ∀ c : Code, c.size ≤ s → ¬ Gives c f := by
  by_contra hall
  push Not at hall
  choose F hF hF' using hall
  have inj : Function.Injective fun f => (⟨F f, hF f⟩ : {c : Code // c.size ≤ s}) := fun f f' e =>
    one _ f f' (hF' f) (by rw [Subtype.ext_iff] at e; simp only at e; rw [e]; exact hF' f')
  have := (Nat.card_le_card_of_injective _ inj).trans (card_short s)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact absurd this (not_le.2 (Nat.pow_lt_pow_right (by decide) hs))
theorem no_short_table (E : Library) (g : Val ⊕ ℕ × Val → Val) {N s : ℕ} (hs : 5 * s < N) :
    ∃ f : Fin N → Bool, ∀ c : Code, c.size ≤ s → ¬ Mostly E g c f := by
  refine no_short_code hs _ fun c f f' h h' => funext fun i => by_contra fun ne => ?_
  let p := fixed g (run E c (code i))
  have dis : Disjoint {r : Val × ℕ | r.1 = code (f i)} {r | r.1 = code (f' i)} := Set.disjoint_left.2 fun r a b => ne (by
    have : (num (f i).toNat : Val) = num (f' i).toNat := a.symm.trans b
    revert this; cases f i <;> cases f' i <;> simp)
  have sum : p.toOuterMeasure {r | r.1 = code (f i)} + p.toOuterMeasure {r | r.1 = code (f' i)} ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
    exact ENNReal.tsum_le_tsum fun r => by
      rw [← congrFun (Set.indicator_union_of_disjoint dis p) r]; exact Set.indicator_le_self _ _ r
  have := ENNReal.add_lt_add (h i) (h' i)
  rw [ENNReal.add_halves] at this
  exact absurd sum (not_le.2 this)
end Cost
