import Refine.MoulinUnaided.Proof.Program.OrderMem
import Refine.MoulinBlock.Proof.Program.Rounds
/-! # Lists of labels whose places rise, and the sets of bits that joins make -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Ord
open Classical _root_.Block.Joined.Layout _root_.MoulinUnaided.Box
export Refine.MoulinUnaided.Prog.Ord (lt_append lt_at two_lt ofNat_val ofNat_eq exists_fin pairs_a pairs_b pairs_c pairs_rise)

/-- The place of a label in its round. -/
abbrev pl (k : Kind) (x : Lab) : List ℕ := x.place (placing k) k
variable {k : Kind} {p : List ℕ} {l l' : List Lab}
/-- Places rise along l, and each begins with p. -/
def Pre (k : Kind) (p : List ℕ) (l : List Lab) : Prop :=
  l.Pairwise (fun x y => pl k x < pl k y) ∧ ∀ x ∈ l, ∃ t, pl k x = p ++ t
/-- Places rise along l, and the first entry of each is below b. -/
def Under (k : Kind) (b : ℕ) (l : List Lab) : Prop :=
  l.Pairwise (fun x y => pl k x < pl k y) ∧ ∀ x ∈ l, ∃ c t, c < b ∧ pl k x = c :: t
theorem Pre.nil : Pre k p [] := ⟨.nil, fun _ h => absurd h List.not_mem_nil⟩
theorem Pre.under {c : ℕ} (h : Pre k [c] l) : Under k (c + 1) l :=
  ⟨h.1, fun x hx => let ⟨t, e⟩ := h.2 x hx; ⟨c, t, Nat.lt_succ_self c, e⟩⟩
theorem Under.add {b c : ℕ} (h : Under k b l) (h' : Pre k [c] l') (hc : b ≤ c := by decide) : Under k (c + 1) (l ++ l') := by
  refine ⟨List.pairwise_append.2 ⟨h.1, h'.1, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨a, t, ha, e⟩ := h.2 x hx
    obtain ⟨s, e'⟩ := h'.2 y hy
    rw [e, e']; exact lt_at [] _ _ (ha.trans_le hc)
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, t, ha, e⟩ := h.2 x hx; exact ⟨a, t, by omega, e⟩
    · obtain ⟨s, e⟩ := h'.2 x hx; exact ⟨c, s, by omega, e⟩
theorem Pre.map {γ : Type} {s : List γ} {f : γ → Lab} (key : γ → List ℕ) (hp : ∀ c ∈ s, pl k (f c) = p ++ key c)
    (hk : s.Pairwise fun a b => key a < key b) : Pre k p (s.map f) := by
  refine ⟨List.pairwise_map.2 (hk.imp_of_mem fun ha hb h => ?_), fun x hx => ?_⟩
  · rw [hp _ ha, hp _ hb]; exact lt_append p h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact ⟨_, hp c hc⟩
theorem Pre.range {n : ℕ} {f : ℕ → Lab} (key : ℕ → List ℕ) (hp : ∀ i < n, pl k (f i) = p ++ key i)
    (hk : ∀ i j, i < j → j < n → key i < key j) : Pre k p ((List.range n).map f) :=
  .map key (fun c hc => hp c (List.mem_range.1 hc))
    (List.pairwise_lt_range.imp_of_mem fun _ hb h => hk _ _ h (List.mem_range.1 hb))
theorem Pre.ties {n : ℕ} {m : ℕ → Mask} (key : ℕ → List ℕ) (hp : ∀ i < n, pl k (.tie (m i)) = p ++ key i)
    (hk : ∀ i j, i < j → j < n → key i < key j) : Pre k p (ties n m) := .range key hp hk
/-- One tie for each number, whose place ends with c plus that number. -/
theorem Pre.run {n : ℕ} {m : ℕ → Mask} (c : ℕ) (hp : ∀ i < n, pl k (.tie (m i)) = p ++ [c + i]) : Pre k p (Prog.ties n m) :=
  .ties (fun i => [c + i]) hp fun _ _ h _ => lt_at [] _ _ (by omega)
theorem Pre.flat {γ : Type} {s : List γ} {f : γ → List Lab} (g : γ → List ℕ) (hp : ∀ c ∈ s, Pre k (p ++ g c) (f c))
    (hg : s.Pairwise fun a b => ∀ t t', g a ++ t < g b ++ t') : Pre k p (s.flatMap f) := by
  refine ⟨List.pairwise_flatMap.2 ⟨fun c hc => (hp c hc).1, hg.imp_of_mem fun ha hb h x hx y hy => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨t, e⟩ := (hp _ ha).2 x hx
    obtain ⟨t', e'⟩ := (hp _ hb).2 y hy
    rw [e, e', List.append_assoc, List.append_assoc]; exact lt_append p (h t t')
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, e⟩ := (hp c hc).2 x hx
    exact ⟨g c ++ t, by rw [e, List.append_assoc]⟩
theorem Pre.flat₁ {γ : Type} {s : List γ} {f : γ → List Lab} (g : γ → ℕ) (hp : ∀ c ∈ s, Pre k (p ++ [g c]) (f c))
    (hg : s.Pairwise fun a b => g a < g b) : Pre k p (s.flatMap f) :=
  .flat (fun c => [g c]) hp (hg.imp fun h t t' => lt_at [] t t' h)
theorem Pre.each {n : ℕ} {f : ℕ → List Lab} (hp : ∀ a < n, Pre k (p ++ [a]) (f a)) : Pre k p (each n f) :=
  .flat₁ id (fun c hc => hp c (List.mem_range.1 hc)) List.pairwise_lt_range

/-! ## Numbers -/
theorem tn_no {a : ℕ} (h : a < 238) : (tn a).val = a := Nat.mod_eq_of_lt h
theorem tn_of (t : Tn) : tn t.val = t := ofNat_val t

/-! ## Joins -/
theorem joinOf_eq : joinOf = _root_.MoulinUnaided.Layout.joinOf := rfl
/-- The pair x of subsets of A and B makes a set that joinOf splits into them again. -/
def Splits (A B : Finset (Fin 7)) (x : ℕ × ℕ) : Prop := joinOf (setOf (x.1 ||| x.2)) = some (A, B) ∧
  bitsOf (setOf (x.1 ||| x.2) ∩ A) = x.1 ∧ bitsOf (setOf (x.1 ||| x.2) ∩ B) = x.2
theorem splits_a : ∀ x ∈ joinPairs 96 24, Splits {5, 6} {3, 4} x := Refine.MoulinUnaided.Prog.Ord.splits_a
theorem splits_b : ∀ x ∈ joinPairs 6 1, Splits {1, 2} {0} x := Refine.MoulinUnaided.Prog.Ord.splits_b
theorem splits_c : ∀ x ∈ joinPairs 120 7, Splits {3, 4, 5, 6} {0, 1, 2} x := Refine.MoulinUnaided.Prog.Ord.splits_c
/-- Each set that a join makes comes from one of the listed pairs. -/
theorem joined : ∀ T : Finset (Fin 7), (joinOf T).isSome → if Joins {3, 4, 5, 6} {0, 1, 2} T then
    ∃ x ∈ joinPairs 120 7, setOf (x.1 ||| x.2) = T
    else (∃ x ∈ joinPairs 96 24, setOf (x.1 ||| x.2) = T) ∨ ∃ x ∈ joinPairs 6 1, setOf (x.1 ||| x.2) = T :=
  Refine.MoulinUnaided.Prog.Ord.joined
theorem join_level : ∀ T : Finset (Fin 7), Joins {3, 4, 5, 6} {0, 1, 2} T ↔ joinOf T = some ({3, 4, 5, 6}, {0, 1, 2}) :=
  Refine.MoulinUnaided.Prog.Ord.join_level
end Refine.MoulinBlock.Prog.Ord
