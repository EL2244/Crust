import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.At228.Proof.Argument.RareWork
/-! # The board rarely differs: a new entry seldom changes what is spoilt or unlucky -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (tight_map)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
namespace Luck
open At228.Argument (mean_narrow mean_seed)
variable {Γ : Setting} {D D' : DB (Cell Γ) Dig} {c : Cell Γ} {y : Dig}

/-- The first 64 bytes of the digest in a tag, the children in a cell for a node of a block, and the root that a challenge names. -/
def tagKey : Tag Γ → Dig | .leaf _ _ d | .entries _ _ d | .node d | .block _ d => d | .tree d => narrow d
def kids : Cell Γ → Finset Dig | .inr (.inr (.inl z)) => {z.1, z.2} | _ => ∅
def rootOf : Ora₃ Γ → Dig | .degree _ root => root | .mix t | .points t _ | .finish t .. => t.2.2.2.2.1 | _ => 0
theorem key_mark (c : Cell Γ) (y : Dig) : tagKey (mark c y) = narrow y := by rcases c with x | x | x | x | x <;> rfl
theorem card_kids (c : Cell Γ) : #(kids c) ≤ 2 := by
  rcases c with x | x | x | x | x <;> first | exact card_le_two | exact Nat.zero_le _
theorem first_mem {τ : Tag Γ} (h : first mark τ D = some c) : ∃ y, D c = some y ∧ mark c y = τ := (mem_filter.1 (mem_of_min h)).2
theorem unlucky_leaves {lv lv' : Name Γ → Dig → Leaves'} {γ : Tables Γ} {z : Ora₃ Γ} {w} (h : ∀ b, lv b (rootOf z) = lv' b (rootOf z)) :
    Unlucky lv γ z w ↔ Unlucky lv' γ z w := by
  cases z <;> simp only [rootOf] at h <;> simp only [Unlucky, h]

/-- `D'` is `D` with the value `y` in the empty cell `c`. -/
structure Adds (D D' : DB (Cell Γ) Dig) (c : Cell Γ) (y : Dig) : Prop where
  (was : D c = none) (now : D' c = some y) (rest : ∀ c', c' ≠ c → D' c' = D c')
namespace Adds
variable (h : Adds D D' c y)
include h
theorem old {c' y'} (k : D c' = some y') : D' c' = some y' := (h.rest c' fun e => by rw [e, h.was] at k; cases k).trans k
theorem new {c' y'} (k : D' c' = some y') : D c' = some y' ∨ y' = y := by
  by_cases e : c' = c
  · exact .inr (Option.some.inj ((e ▸ k).symm.trans h.now))
  · exact .inl ((h.rest c' e).symm.trans k)
theorem first_eq {τ : Tag Γ} (ne : narrow y ≠ tagKey τ) : first mark τ D' = first mark τ D := by
  refine congrArg Finset.min (filter_congr fun c' _ => ⟨fun ⟨y', k, e⟩ => ?_, fun ⟨y', k, e⟩ => ⟨y', h.old k, e⟩⟩)
  rcases h.new k with k | rfl
  · exact ⟨y', k, e⟩
  · exact (ne (by rw [← e, key_mark])).elim
theorem walk_eq (far : ∀ c', D c' ≠ none → narrow y ∉ kids c') {kid : Cell Γ → Option (Dig × Dig)}
    (hk : ∀ c z, kid c = some z → z.1 ∈ kids c ∧ z.2 ∈ kids c) (d p : ℕ) {x : Dig} (ne : narrow y ≠ x) :
    HashTree.walk (fun x => (first mark (.node x) D').bind kid) d p x = HashTree.walk (fun x => (first mark (.node x) D).bind kid) d p x ∧
      ∀ u ∈ HashTree.walk (fun x => (first mark (.node x) D).bind kid) d p x, narrow y ≠ u := by
  induction d generalizing p x with
  | zero => exact ⟨rfl, fun u e => Option.some.inj e ▸ ne⟩
  | succ d ih =>
    simp only [HashTree.walk, h.first_eq (τ := .node x) ne]
    rcases e : (first mark (.node x) D).bind kid with _ | z
    · exact ⟨rfl, nofun⟩
    obtain ⟨c', a, b⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y', k, -⟩ := first_mem a
    have far := far c' (by rw [k]; nofun)
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · exact ih _ fun e => far (e ▸ (hk _ _ b).1)
    · exact ih _ fun e => far (e ▸ (hk _ _ b).2)
theorem leaves_eq (far : ∀ c', D c' ≠ none → narrow y ∉ kids c') (b : Name Γ) {root : Dig} (ne : narrow y ≠ root) :
    leavesAt D' b root = leavesAt D b root := by
  funext p
  unfold leavesAt
  rcases short b with _ | a
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hk : ∀ (c : Cell Γ) (z : Dig × Dig), (match c with | .inr (.inr (.inl z)) => some z | _ => none) = some z →
      z.1 ∈ kids c ∧ z.2 ∈ kids c := fun c z e => by
    rcases c with x | x | x | x | x <;> cases e
    exact ⟨mem_insert_self .., mem_insert_of_mem (mem_singleton_self _)⟩
  obtain ⟨e, k⟩ := h.walk_eq far hk 13 p ne
  refine (congrArg (Option.bind · _) e).trans (Option.bind_congr fun u hu => ?_)
  rw [h.first_eq (τ := .leaf a p u) (k u hu)]
theorem spoilt_iff {ω : List Dig} {E : List (Tag Γ × Option (Cell Γ))} (tags : ∀ e ∈ E, narrow y ≠ tagKey e.1)
    (keys : ∀ c' y', D c' = some y' → narrow y ≠ narrow y') (zero : narrow y ≠ 0) (tape : ∀ l ∈ ω, narrow y ≠ narrow l) :
    Spoilt ω E D' ↔ Spoilt ω E D := by
  refine or_congr (exists_congr fun e => and_congr_right fun k => by rw [h.first_eq (tags e k)]) (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨c₁, c₂, y₁, y₂, k₁, k₂, e, ne⟩
    by_cases e₁ : c₁ = c
    · obtain rfl : y₁ = y := Option.some.inj ((e₁ ▸ k₁).symm.trans h.now)
      exact (keys c₂ y₂ ((h.rest c₂ fun e₂ => ne (e₁.trans e₂.symm)).symm.trans k₂) e).elim
    have k₁ := (h.rest c₁ e₁).symm.trans k₁
    rcases h.new k₂ with k₂ | rfl
    · exact ⟨c₁, c₂, y₁, y₂, k₁, k₂, e, ne⟩
    · exact (keys c₁ y₁ k₁ e.symm).elim
  · exact fun ⟨c₁, c₂, y₁, y₂, k₁, k₂, e⟩ => ⟨c₁, c₂, y₁, y₂, h.old k₁, h.old k₂, e⟩
  · rintro ⟨c', y', k, e⟩
    rcases h.new k with k | rfl
    · exact ⟨c', y', k, e⟩
    · exact (e.elim zero fun ⟨l, a, b⟩ => tape l a b).elim
  · exact fun ⟨c', y', k, e⟩ => ⟨c', y', h.old k, e⟩
end Adds

theorem pr_keys (S : Finset Dig) : Textbook.pr (Common.unif Dig) (fun y => narrow y ∈ S) ≤ #S / 2 ^ 512 := by
  rw [Textbook.pr, ← mean_ind]
  refine (ENNReal.toReal_mono (by finiteness) ((mean_narrow fun u => ind (u ∈ S)).le.trans (mean_seed S))).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv]
theorem hits_rare (δ : Dare Γ) (g z) (D : DB (Cell Γ) Dig) : Textbook.pr (Common.unif δ.W) (δ.Hits g z · D) ≤ δ.ε := by
  rw [Textbook.pr, ← mean_ind]
  refine ENNReal.toReal_le_of_le_ofReal δ.sign ?_
  rcases e : δ.pick z with _ | f
  · exact mean_le _ fun w _ => (ind_neg fun ⟨_, k, _⟩ => nomatch e.symm.trans k).le.trans zero_le
  refine le_trans ?_ (δ.rare z (by rw [e]; nofun) (leavesAt D) fun y => (g y).1)
  have law : ((Common.unif δ.W).map f).map Subtype.val = z.law := by rw [δ.law z f e]; exact tight_map _
  rw [← law, mean_map, mean_map]
  exact mean_ind_mono _ fun w _ ⟨_, k, u⟩ => Option.some.inj (e.symm.trans k) ▸ u

end Luck
open Luck

theorem slow : Slow := by
  intro Γ δ g ω n k l
  refine ⟨⟨by positivity, δ.sign⟩, ?_, fun τ E D => Or.imp_left ?_, hits_rare δ g, fun E c D N hE hc hn hN => ?_⟩
  · rintro (⟨_, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) <;> cases h
  · rintro ⟨e, h, ne⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact (ne rfl).elim
    · exact ⟨e, h, ne⟩
  generalize hA : (univ.filter fun c => D c ≠ none) = A at hn
  have mem {c'} (h : D c' ≠ none) : c' ∈ A := hA ▸ mem_filter.2 ⟨mem_univ _, h⟩
  let S : Finset Dig := insert 0 (A.image (fun c => narrow ((D c).getD 0)) ∪ A.biUnion kids ∪ N.image rootOf ∪
    (E.map fun e => tagKey e.1).toFinset ∪ (ω.map narrow).toFinset)
  have card : #S ≤ 3 * n + k + l + ω.length + 1 := by
    have a := card_image_le (s := A) (f := fun c => narrow ((D c).getD 0))
    have b := card_biUnion_le_card_mul A kids 2 fun c _ => card_kids c
    have c := card_image_le (s := N) (f := rootOf)
    have d := (List.toFinset_card_le (E.map fun e => tagKey e.1)).trans_eq (List.length_map _)
    have e := (List.toFinset_card_le (ω.map narrow)).trans_eq (List.length_map _)
    refine (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans ?_) ?_)) ?_)) e)) 1) <;> omega
  refine ⟨fun y => narrow y ∈ S, (pr_keys S).trans (div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)), fun y out => ?_⟩
  simp only [S, mem_insert, mem_union, mem_image, mem_biUnion, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and] at out
  obtain ⟨zero, ⟨⟨⟨keys, far⟩, roots⟩, tags⟩, tape⟩ := out
  have h : Adds D (update D c (some y)) c y := ⟨hc, update_self .., fun _ e => update_of_ne e ..⟩
  refine ⟨h.spoilt_iff (fun e k => Ne.symm (tags e k)) (fun c' y' k e => keys c' (mem (by rw [k]; nofun)) (by rw [k, e]; rfl)) zero
    fun l k => Ne.symm (tape l k), fun x hx w => exists_congr fun f => and_congr_right' (unlucky_leaves fun b => ?_)⟩
  exact h.leaves_eq (fun c' k => far c' (mem k)) b (Ne.symm (roots x hx))

end Glaze.Game.At228.Quantum.Argument.Agree
