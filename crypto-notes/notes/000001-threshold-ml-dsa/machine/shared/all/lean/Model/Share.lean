import Model.Model
import Model.Fields
set_option linter.unusedSectionVars false
namespace MM.Share
open Lean.Grind MM

theorem honest_ge {ι : Type} [DecidableEq ι] {S C : List ι} {f : Nat} (hS : S.Nodup) (hC : C.length ≤ f)
    (hm : 2 * f + 1 ≤ S.length) : f + 1 ≤ (S.filter fun i => decide (i ∉ C)).length := by
  have h1 : (S.filter fun i => decide (i ∈ C)).length ≤ C.length :=
    (hS.sublist List.filter_sublist).length_le_of_subset fun a ha => by simpa using (List.mem_filter.1 ha).2
  have h2 := List.length_eq_countP_add_countP (fun i => decide (i ∈ C)) (l := S)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h2
  have h3 : (S.filter fun a => decide ¬ (decide (a ∈ C) = true)) = S.filter fun i => decide (i ∉ C) := by
    congr 1; funext a; simp
  rw [h3] at h2
  omega

variable {F : Type} [Field F] {ι : Type}

section Reveal
variable [DecidableEq ι]

def wt (pt : ι → F) (D : List ι) (i : ι) : F := lag pt D i 0

theorem wt_fit {pt : ι → F} {D : List ι} (hD : Distinct pt D) {d : Nat} {t : ι → F} {v : F} (h : Fit pt d D t v)
    (hn : d + 1 ≤ D.length) : lsum D (fun i => wt pt D i * t i) = v := (h.eq_interp hD hn).symm

end Reveal

section Open

theorem fit_sound {pt : ι → F} {f : Nat} {S H : List ι} (hH : Distinct pt H) (hs : H ⊆ S) (hl : f + 1 ≤ H.length)
    {own : ι → F} {x : F} (hx : Fit pt f H own x) (lst : ι → F) (v : F)
    (hown : ∀ i ∈ H, lst i = own i) (hfit : Fit pt f S lst v) : v = x :=
  Fit.unique hH hl ((hfit.subset hs).congr fun i hi => (hown i hi).symm) hx

theorem opens_sound {pt : ι → F} {f : Nat} {S H : List ι} (hH : Distinct pt H) (hs : H ⊆ S) (hl : f + 1 ≤ H.length)
    {own : ι → F} {x v : F} (hx : Fit pt f H own x) (h : Opens pt f S H own v) : v = x :=
  let ⟨lst, h1, h2⟩ := h; fit_sound hH hs hl hx lst v h1 h2

/-- specs/moulin-majority.md, section 2: Pad the vector with zeros. -/
def padv (n : Nat) (x : Nat → F) (t : Nat) : F := if t < n then x t else 0

/-- specs/moulin-majority-bytes.md, section 3: symbols: pad the vector with zeros to groups of f + 1 consecutive values. Symbol g for j is
∑_r x_{(f+1)g+r} j^r at j's index. -/
def sym (f n : Nat) (x : Nat → F) (g : Nat) (y : F) : F :=
  lsum (List.range (f + 1)) fun r => padv n x ((f + 1) * g + r) * y ^ r

/-- The party's ⌈n/(f + 1)⌉ symbols (specs/moulin-majority-bytes.md, section 4.5). -/
def groups (f n : Nat) : Nat := (n + f) / (f + 1)

theorem div_lt_groups {f n t : Nat} (h : t < n) : t / (f + 1) < groups f n := by
  unfold groups
  have h1 : t / (f + 1) + 1 = (t + (f + 1)) / (f + 1) := (Nat.add_div_right t (by omega)).symm
  have h2 : (t + (f + 1)) / (f + 1) ≤ (n + f) / (f + 1) := Nat.div_le_div_right (by omega)
  omega

theorem sym_fit {pt : ι → F} {f n : Nat} {S : List ι} {sh : Nat → ι → F} {x : Nat → F}
    (hx : ∀ t, t < n → Fit pt f S (sh t) (x t)) (g : Nat) (y : F) :
    Fit pt f S (fun i => sym f n (fun t => sh t i) g y) (sym f n x g y) := by
  apply Fit.lsum (sh := fun r i => padv n (fun t => sh t i) ((f + 1) * g + r) * y ^ r)
  intro r _
  by_cases h : (f + 1) * g + r < n
  · have := (hx _ h).smul (y ^ r)
    simp only [padv, h, if_true]
    have e : x ((f + 1) * g + r) * y ^ r = y ^ r * x ((f + 1) * g + r) := by grind
    rw [e]
    exact this.congr fun i _ => by grind
  · simp only [padv, h, if_false]
    exact Fit.const pt f S _

/-- First round at the honest party j, for group g (specs/moulin-majority.md, section 2): Party j takes its own share of Q(j)
from its memory, never from the reply. It tests Form, Auth on all other parties of S, and Fit over all of S, and interpolates
Q(j) for each group.
So the entries of all honest parties B = H are bound, its own included. -/
def FirstRound (pt : ι → F) (f n : Nat) (S B : List ι) (sh : Nat → ι → F) (g : Nat) (j : ι) (Q : F) : Prop :=
  Opens pt f S B (fun i => sym f n (fun t => sh t i) g (pt j)) Q

/-- Second round, for one group (specs/moulin-majority.md, section 2): An echo whose entry is the values Q(j). Test Form,
Own, Auth and Fit at degree f on each group, and read the coefficients. -/
def SecondRound (pt : ι → F) (f : Nat) (S H : List ι) (Q : ι → F) (c : Nat → F) : Prop :=
  ∃ lst : ι → F, (∀ j ∈ H, lst j = Q j) ∧ ∀ j ∈ S, lst j = lsum (List.range (f + 1)) fun r => c r * pt j ^ r

/-- Both rounds pass and out is read (specs/moulin-majority-bytes.md, section 4.5): The values are the coefficients of the
fitted polynomials, the constant first and group after group, cut to n. B j lists the entries that are bound for party j in
the first round. -/
def LongOpens (pt : ι → F) (f n : Nat) (S H : List ι) (B : ι → List ι) (sh : Nat → ι → F) (out : Nat → F) : Prop :=
  ∃ (Q : Nat → ι → F) (c : Nat → Nat → F),
    (∀ g, g < groups f n → (∀ j ∈ H, FirstRound pt f n S (B j) sh g j (Q g j)) ∧ SecondRound pt f S H (Q g) (c g)) ∧
    ∀ t, t < n → out t = c (t / (f + 1)) (t % (f + 1))

theorem secondRound_coeffs {pt : ι → F} {f : Nat} {S H : List ι} (hH : Distinct pt H) (hs : H ⊆ S)
    (hl : f + 1 ≤ H.length) {Q : ι → F} {c d : Nat → F} (h : SecondRound pt f S H Q c)
    (hQ : ∀ j ∈ H, Q j = lsum (List.range (f + 1)) fun r => d r * pt j ^ r) : ∀ r, r < f + 1 → c r = d r := by
  obtain ⟨lst, h1, h2⟩ := h
  apply coeffs_eq_of_agree (xs := H.map pt) hH (by simpa using hl)
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  rw [← h2 j (hs hj), h1 j hj, hQ j hj]

/-- **OpenLong** (specs/moulin-majority.md, section 2): with at least f + 1 honest parties in S, whose shares are consistent,
both rounds can pass with the shared vector, and with no other. -/
theorem openLong {pt : ι → F} {f n : Nat} {S H : List ι} (hH : Distinct pt H) (hs : H ⊆ S) (hl : f + 1 ≤ H.length)
    {sh : Nat → ι → F} {x : Nat → F} (hx : ∀ t, t < n → Fit pt f H (sh t) (x t)) (out : Nat → F) :
    LongOpens pt f n S H (fun _ => H) sh out ↔ ∀ t, t < n → out t = x t := by
  constructor
  · rintro ⟨Q, c, h1, h2⟩ t ht
    have hg := h1 _ (div_lt_groups (f := f) ht)
    have hr : t % (f + 1) < f + 1 := Nat.mod_lt _ (by omega)
    rw [h2 t ht, secondRound_coeffs hH hs hl hg.2 (d := fun r => padv n x ((f + 1) * (t / (f + 1)) + r))
      (fun j hj => opens_sound hH hs hl (sym_fit hx _ _) (hg.1 j hj)) _ hr, Nat.div_add_mod]
    simp only [padv, ht, if_true]
  · intro h
    refine ⟨fun g j => sym f n x g (pt j), fun g r => padv n x ((f + 1) * g + r), fun g _ => ⟨fun j _ => ?_, ?_⟩, ?_⟩
    · obtain ⟨G, g1, g2, g3⟩ := sym_fit hx g (pt j)
      exact ⟨fun i => G (pt i), fun i hi => (g2 i hi).symm, G, g1, fun _ _ => rfl, g3⟩
    · exact ⟨fun j => sym f n x g (pt j), fun _ _ => rfl, fun _ _ => rfl⟩
    · intro t ht
      simp only [Nat.div_add_mod, padv, ht, if_true, h t ht]

end Open

end MM.Share
