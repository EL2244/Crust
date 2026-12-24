import LowerBounds.Common.Average
import LowerBounds.Copies.Statement.PathsAsked
import LowerBounds.Copies.Proof.Paths
/-! # Proof: exchange the values of the oracle at the point of the signature and at the forger's point -/
noncomputable section
namespace LowerBounds.Copies
open Classical Function Finset LowerBounds.Oracle LowerBounds.Rounds
namespace Omit
variable {L M W Y O α : Type}

/-- The point and the tag of the attacker's query after its first `t`. -/
def spot (H : M × W → Y) : ℕ → Tree (Option L) (M × W) Y O → Option ((M × W) × L)
  | _, .ret _ => none
  | t, .ask none x k => spot H t (k (H x))
  | 0, .ask (some κ) x _ => some (x, κ)
  | t + 1, .ask (some _) x k => spot H t (k (H x))

theorem pinned_run {L X : Type} (hon : L → Prop) (H H₁ : X → Y) (p : X) : ∀ P : Tree L X Y O,
    (∀ l, hon l → (p, l) ∉ P.tr H) → (∀ e ∈ P.tr H, e.1 ≠ p → H₁ e.1 = H e.1) → pinned hon H₁ p (H p) P = P.run H
  | .ret _, _, _ => rfl
  | .ask l x k, h, h1 => by
    have hx : (if ¬hon l ∧ x = p then H p else H₁ x) = H x := by
      split_ifs with hc
      · rw [hc.2]
      · refine h1 (x, l) (by simp [Tree.tr]) fun e => hc ⟨fun hl => h l hl ?_, e⟩
        simp [Tree.tr, ← e]
    rw [pinned, hx, Tree.run]
    exact pinned_run hon H H₁ p _ (fun l' hl hm => h l' hl (by simp [Tree.tr, hm])) fun e he => h1 e (by simp [Tree.tr, he])

theorem reroute_run (H : M × W → Y) (p : M × W) (κ : L) : ∀ (P : Tree (Option L) (M × W) Y O) (q : ℕ),
    (P.tr H).countP (·.2 ≠ none) ≤ q → (p, none) ∉ P.tr H → (P.tr H).find? (·.1 = p) = some (p, some κ) →
    ∃ t < q, ∀ (H₁ : M × W → Y) (alt : L → M), (∀ e ∈ P.tr H, e.1 ≠ p → H₁ e.1 = H e.1) → H₁ (alt κ, p.2) = H p →
      reroute H₁ alt t P = P.run H ∧ spot H₁ t P = some (p, κ)
  | .ret _, _, _, _, h => by simp [Tree.tr] at h
  | .ask l x k, q, hq, h, hf => by
    have hk : (p, none) ∉ (k (H x)).tr H := fun hm => h (by simp [Tree.tr, hm])
    by_cases hx : x = p
    · subst hx
      obtain rfl : l = some κ := by simpa [Tree.tr] using hf
      refine ⟨0, by simp [Tree.tr] at hq; omega, fun H₁ alt h1 h2 => ⟨?_, rfl⟩⟩
      rw [reroute, h2, Tree.run]
      exact pinned_run _ H H₁ x _ (fun l hl => hl ▸ hk) fun e he => h1 e (by simp [Tree.tr, he])
    · have hf' : ((k (H x)).tr H).find? (·.1 = p) = some (p, some κ) := by simpa [Tree.tr, hx] using hf
      have here : ∀ H₁ : M × W → Y, (∀ e ∈ (Tree.ask l x k).tr H, e.1 ≠ p → H₁ e.1 = H e.1) →
          H₁ x = H x ∧ ∀ e ∈ (k (H x)).tr H, e.1 ≠ p → H₁ e.1 = H e.1 :=
        fun H₁ h1 => ⟨h1 (x, l) (by simp [Tree.tr]) hx, fun e he => h1 e (by simp [Tree.tr, he])⟩
      cases l with
      | none =>
        obtain ⟨t, ht, ih⟩ := reroute_run H p κ (k (H x)) q (by simpa [Tree.tr] using hq) hk hf'
        refine ⟨t, ht, fun H₁ alt h1 h2 => ?_⟩
        rw [reroute, spot, (here H₁ h1).1, Tree.run]; exact ih H₁ alt (here H₁ h1).2 h2
      | some l =>
        have hq' : ((k (H x)).tr H).countP (·.2 ≠ none) + 1 ≤ q := by simpa [Tree.tr] using hq
        obtain ⟨t, ht, ih⟩ := reroute_run H p κ (k (H x)) (q - 1) (by omega) hk hf'
        refine ⟨t + 1, by omega, fun H₁ alt h1 h2 => ?_⟩
        rw [reroute, spot, (here H₁ h1).1, Tree.run]; exact ih H₁ alt (here H₁ h1).2 h2

theorem pr_mem_le {R : Type} [Fintype R] {δ : ℝ} {f : R → α} (h : ∀ a, pr (f · = a) ≤ δ) (h0 : 0 ≤ δ) (l : List α) {k : ℕ}
    (hl : l.length ≤ k) : pr (f · ∈ l) ≤ k * δ :=
  calc pr (f · ∈ l) ≤ pr fun r => ∃ a ∈ l.toFinset, f r = a := pr_mono fun r hr => ⟨_, by simpa using hr, rfl⟩
    _ ≤ ∑ a ∈ l.toFinset, pr (f · = a) := pr_exists_le _ _
    _ ≤ #l.toFinset • δ := sum_le_card_nsmul _ _ _ fun a _ => h a
    _ ≤ k * δ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((List.toFinset_card_le l).trans hl)) h0

theorem pr_or_le {α : Type} [Fintype α] (E F : α → Prop) : pr (fun x => E x ∨ F x) ≤ pr E + pr F := by
  simp only [pr_eq, ← avg_add]
  refine avg_mono fun x => ?_
  by_cases h : E x
  · rw [Oracle.ind_pos (.inl h), Oracle.ind_pos h]; linarith [ind_nonneg (p := F x)]
  · rw [Oracle.ind_neg h, zero_add]; exact Oracle.ind_mono fun h' => h'.resolve_left h

theorem length_issued {Fld PK Sig Ans : Type} (a : PK) (l : List (Cert Fld PK Sig Ans)) : (issued a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [issued, ih]

theorem forged_passes {Fld K Str C Z R : Type} {S : PathFormat Fld K Str M W Y C Z} (A : S.Own R) (r : R) (H : M × W → Y)
    (o : InHand Fld K Str (Y × Z)) {n : ℕ} (ht : S.tests (o.above.map (·.fields) ++ o.planned))
    (hn : (o.above.map fun c => (c.fields, c.key)).Nodup)
    (up : ∀ p ∈ issued o.anchor o.above, (S.paths H).verify p.1 (S.signed p.2.fields p.2.key) p.2.sig)
    (new : (S.fmt o.known.1).Valid (fun w => H (A.alt r o.known, w)) (some o.sig)) (hd : Set.InjOn (A.key r) (Set.Iic n))
    (hl : o.planned.length ≤ n + 1) (hf : ∀ j ≤ n, A.key r j ∉ o.above.map (·.key)) :
    (S.paths H).Passes o.anchor (A.forged r H o).1 ∧
      (S.paths H).verify (lastKey o.anchor (A.forged r H o).1) (A.message r) (A.forged r H o).2 := by
  obtain ⟨anchor, above, string, sig, _ | ⟨x, lower⟩, approved⟩ := o
  · exact ⟨⟨(by simpa [InHand.planned] using ht : S.tests (above.map (·.fields))), hn, fun p h => ⟨up p h, trivial⟩⟩, new⟩
  · have hl : lower.length ≤ n := by simpa [InHand.planned] using hl
    obtain ⟨p1, -, p3⟩ := twins_pass (V := S.paths H) ⟨A.key r, A.sign r H, A.valid r H⟩ (anchor := anchor)
      (above := above) (c := ⟨x, anchor, sig, ()⟩) (rest := lower.map fun x => ⟨x, anchor, sig, ()⟩) (σ := sig)
      (by simpa [PathFormat.paths, comp_def, InHand.planned] using ht) hn (fun p h => ⟨up p h, trivial⟩) trivial new
      (hd.mono (Set.Iic_subset_Iic.2 (by simpa using hl)))
      (fun j hj d hd e => hf j (by simp at hj; omega) (List.mem_map.2 ⟨d, hd, e.symm⟩))
    refine ⟨p1, ?_⟩
    rw [List.length_map] at p3
    exact p3 ▸ A.valid ..

section Main
variable {Fld K Str C Z R : Type} {S : PathFormat Fld K Str M W Y C Z} (A : S.Own R)
  (P : Tree (Option (K × Option Fld)) (M × W) Y (InHand Fld K Str (Y × Z))) {q Q n : ℕ}

/-- The digests of the certificates above the held signature. -/
def upper (S : PathFormat Fld K Str M W Y C Z) (o : InHand Fld K Str (Y × Z)) : List M :=
  (issued o.anchor o.above).map fun p => S.digest p.1 (S.signed p.2.fields p.2.key)

/-- The forger's material meets something of the run. -/
def Meets (n : ℕ) (H : M × W → Y) (r : R) : Prop :=
  A.alt r (P.run H).known ∈ (P.tr H).map (·.1.1) ++ upper S (P.run H) ∨
    A.message r ∈ (P.run H).approved ∨ ∃ j ∈ range (n + 1), A.key r j ∈ (P.run H).above.map (·.key)

theorem meets_le [Fintype R] [Nonempty R] {δ : ℝ} (hA : A.Fresh δ n) (H : M × W → Y) (h1 : (P.tr H).length ≤ Q)
    (h2 : (P.run H).approved.length ≤ Q) (h3 : (P.run H).above.length ≤ n) :
    pr (Meets A P n H) ≤ (2 * Q + n * (n + 2)) * δ := by
  have h0 : 0 ≤ δ := (pr_nonneg _).trans (hA.message (A.message (Classical.arbitrary R)))
  unfold Meets
  generalize P.run H = o at *
  have b1 : pr (fun r => A.alt r o.known ∈ (P.tr H).map (·.1.1) ++ upper S o) ≤ (Q + n : ℕ) * δ :=
    pr_mem_le (hA.digest o.known) h0 _ (by simp [upper, length_issued]; omega)
  have b2 : pr (fun r => A.message r ∈ o.approved) ≤ Q * δ := pr_mem_le hA.message h0 _ h2
  have b3 : pr (fun r => ∃ j ∈ range (n + 1), A.key r j ∈ o.above.map (·.key)) ≤ #(range (n + 1)) • (n * δ) :=
    (pr_exists_le _ _).trans (sum_le_card_nsmul _ _ _ fun j _ => pr_mem_le (hA.key j) h0 _ (by simpa using h3))
  have c1 := pr_or_le (fun r => A.message r ∈ o.approved) fun r => ∃ j ∈ range (n + 1), A.key r j ∈ o.above.map (·.key)
  have c2 := pr_or_le (fun r => A.alt r o.known ∈ (P.tr H).map (·.1.1) ++ upper S o)
    fun r => A.message r ∈ o.approved ∨ ∃ j ∈ range (n + 1), A.key r j ∈ o.above.map (·.key)
  rw [card_range, nsmul_eq_mul] at b3
  push_cast at b1 b3
  linarith

/-- The oracle with its values exchanged at two points that share the commitment. -/
def exchange (p : (M × W) × M) (z : R × (M × W → Y)) : R × (M × W → Y) := (z.1, z.2 ∘ Equiv.swap p.1 (p.2, p.1.2))

/-- The forger wins, and these are its two points. -/
def WinsAt (t : ℕ) (p : (M × W) × M) (z : R × (M × W → Y)) : Prop :=
  A.Wins P t z ∧ ∃ κ, spot z.2 t P = some (p.1, κ) ∧ p.2 = A.alt z.1 κ

theorem wins_of_omitted (r : R) (H : M × W → Y) (hd' : Set.InjOn (A.key r) (Set.Iic n))
    (hq : (P.tr H).countP (·.2 ≠ none) ≤ q) (hl : (P.run H).planned.length ≤ n + 1) (h : S.Omitted P H)
    (hb : ¬ Meets A P n H r) : ∃ t < q, ∃ p, WinsAt A P t p (exchange p (r, H)) := by
  obtain ⟨w, ⟨z, ho, hc⟩, ⟨ht, hn, hv⟩, hh, hf, hd⟩ := h
  simp only [Meets, not_or, List.mem_append, not_exists, not_and] at hb
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  obtain ⟨t, ht', hr⟩ := reroute_run H _ _ P q hq hh hf
  generalize P.run H = o at *
  generalize S.digest o.known.1 o.string = μ at *
  refine ⟨t, ht', ((μ, w), A.alt r o.known), ?_⟩
  obtain ⟨H₁, eH⟩ : ∃ H₁, H₁ = H ∘ Equiv.swap (μ, w) (A.alt r o.known, w) := ⟨_, rfl⟩
  have off : ∀ x : M × W, x ≠ (μ, w) → x.1 ≠ A.alt r o.known → H₁ x = H x := fun x h h' => by
    rw [eH, comp_apply, Equiv.swap_apply_of_ne_of_ne h fun e => h' (by rw [e])]
  have there : H₁ (A.alt r o.known, w) = H (μ, w) := by simp [eH]
  obtain ⟨e1, e2⟩ := hr H₁ (A.alt r) (fun e he hne => off _ hne fun e' => b1 (List.mem_map.2 ⟨e, he, e'⟩)) there
  have up : ∀ p ∈ issued o.anchor o.above, (S.paths H₁).verify p.1 (S.signed p.2.fields p.2.key) p.2.sig := by
    intro p hp
    have := hv p hp
    simp only [PathFormat.paths] at this ⊢
    rwa [funext fun w' => off (_, w') (fun e => hd p hp (congrArg Prod.fst e)) fun e => b2 (List.mem_map.2 ⟨p, hp, e⟩)]
  have := forged_passes A r H₁ o ht hn up ⟨w, z, by simpa only [there] using ho, by simpa only [there] using hc⟩ hd' hl
    fun j hj => b4 j (mem_range.2 (by omega))
  rw [show exchange ((μ, w), A.alt r o.known) (r, H) = (r, H₁) by rw [eH]; rfl]
  refine ⟨?_, _, e2, rfl⟩
  simp only [PathFormat.Own.Wins, e1]
  exact ⟨this.1, this.2, b3⟩
end Main
end Omit
open Omit

theorem honestAsks : HonestAsks := by
  intro Fld K Str M W Y C Z R _ _ _ _ _ _ S A P q Q n δ hA hq hQ
  have hsw : ∀ p : (M × W) × M, Involutive (exchange (R := R) (Y := Y) p) :=
    fun p z => Prod.ext rfl (funext fun x => by simp [exchange])
  calc pr (S.Omitted P) = pr fun z : R × (M × W → Y) => S.Omitted P z.2 := by
        rw [pr_eq, pr_eq, avg_prod]; simp only [avg_const]
    _ ≤ pr (fun z => ∃ t ∈ range q, ∃ p ∈ (univ : Finset ((M × W) × M)), WinsAt A P t p (exchange p z)) +
        pr fun z : R × (M × W → Y) => Meets A P n z.2 z.1 := by
        refine (pr_mono fun z h => or_iff_not_imp_right.2 fun hb => ?_).trans (pr_or_le _ _)
        obtain ⟨t, ht, p, hp⟩ := wins_of_omitted A P z.1 z.2 (hA.distinct _) (hq _) (hQ _).2.2.2 h hb
        exact ⟨t, mem_range.2 ht, p, mem_univ _, hp⟩
    _ ≤ _ := by
        refine add_le_add ((pr_exists_le _ _).trans (sum_le_sum fun t _ => (pr_exists_le _ _).trans ?_)) ?_
        · have : ∀ p, pr (fun z => WinsAt A P t p (exchange p z)) = avg fun z => Oracle.ind (WinsAt A P t p z) := fun p => by
            rw [pr_eq]; exact avg_bij (hsw p).bijective fun z => Oracle.ind (WinsAt A P t p z)
          simp only [this]
          rw [← avg_sum, pr_eq]
          refine avg_mono fun z => sum_ind_le _ _ (fun p _ h => h.1) ?_
          rintro p - p' - ⟨-, κ, a, b⟩ ⟨-, κ', a', b'⟩
          obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans a'))
          exact Prod.ext e (b.trans b'.symm)
        · rw [pr_eq, avg_prod, avg_comm]
          exact avg_le fun H => (pr_eq (Meets A P n H)).ge.trans (meets_le A P hA H (hQ H).1 (hQ H).2.1 (hQ H).2.2.1)
end LowerBounds.Copies
