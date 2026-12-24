import Gyre.Reshare.Proof.Quorum
import Gyre.Engine.Proof.Agree
/-! # Honest members agree -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- Two echoes that passed, at any members, lie on the transcript of one honest member. -/
theorem Basic.echoes (B : Basic Γ H E ω s) {sid : Sid p} (fit : sid.1.Fit) {j j' x x' U U'} (hx : s.member sid j = some x)
    (hx' : s.member sid j' = some x') (h : U ++ [.echoed] <+: x.view) (h' : U' ++ [.echoed] <+: x'.view) :
    ∃ X : View p, U <+: X ∧ U' <+: X := by
  obtain ⟨a, ha, ha'⟩ := quorum (B.listed hx).1 fit (B.listed hx).2.1 (B.listed hx).2.2.1 (B.echoed sid j x U hx h) (B.echoed sid j' x' U' hx' h')
  obtain ⟨y, hy, h₁, -⟩ := B.said a sid _ ha
  obtain ⟨y', hy', h₂, -⟩ := B.said a sid _ ha'
  rw [hy] at hy'
  cases hy'
  exact ⟨y.view, h₁, h₂⟩

section
variable (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
include G B hL
/-- At an echo, a show or a tell, two members take the same event. -/
theorem Basic.same_event {sid : Sid p} (fit : sid.1.Fit) {j j' x x' W e e'} (hx : s.member sid j = some x) (hx' : s.member sid j' = some x')
    (h : W ++ [e] <+: x.view) (h' : W ++ [e'] <+: x'.view) (hk : (skeleton Γ H E sid W).1.front.1 ∈ ({2, 3, 4} : Set ℕ)) :
    e = e' := by
  have h₀ : W ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
  have k₁ := B.fits sid j x W e hx h₀ h
  have k₂ := B.fits sid j' x' W e' hx' h₀ h'
  rw [k₁] at hk k₂
  cases e <;> cases e' <;> simp [Event.kind] at hk k₂ <;> try rfl
  rw [B.shown_true G hL fit hx h, B.shown_true G hL fit hx' h']

theorem Basic.agree {sid : Sid p} (fit : sid.1.Fit) {j j' x x' V V'} (hx : s.member sid j = some x) (hx' : s.member sid j' = some x')
    (h : V <+: x.view) (h' : V' <+: x'.view) (hk : (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4, 7} : Set ℕ))
    (hk' : (skeleton Γ H E sid V').1.front.1 ∈ ({3, 4, 7} : Set ℕ)) : V <+: V' ∨ V' <+: V := by
  rcases Engine.prefix_or_fork V V' with a | a | ⟨W, e, e', a, a', hne⟩
  · exact .inl a
  · exact .inr a
  exfalso
  by_cases hW : (skeleton Γ H E sid W).1.front.1 ∈ ({2, 3, 4} : Set ℕ)
  · exact hne (B.same_event G hL fit hx hx' (a.trans h) (a'.trans h') hW)
  have find : ∀ {V : View p} {e}, W ++ [e] <+: V → (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4, 7} : Set ℕ) →
      ∃ U, W ++ [e] <+: U ∧ U ++ [.echoed] <+: V := by
    intro V e a hk
    obtain ⟨D, h, V, rfl⟩ := ne_nil_of_kind (sid := sid) (V := V) (by intro h; rw [h] at hk; simp at hk)
    rw [skeleton_dealt] at hk
    cases W with
    | nil =>
      obtain ⟨U, hU, -⟩ := echo_before (guarded_bare sid D) hk
      obtain rfl : e = .dealt D h := by simpa using a
      exact ⟨_ :: U, by simp, List.cons_prefix_cons.2 ⟨rfl, hU⟩⟩
    | cons e₀ W =>
      obtain ⟨rfl, a₂⟩ := List.cons_prefix_cons.1 a
      rw [skeleton_dealt] at hW
      obtain ⟨U, h₁, h₂⟩ := echo_between (guarded_bare sid D) hW a₂ hk
      exact ⟨_ :: U, List.cons_prefix_cons.2 ⟨rfl, h₁⟩, List.cons_prefix_cons.2 ⟨rfl, h₂⟩⟩
  obtain ⟨U, b, c⟩ := find a hk
  obtain ⟨U', b', c'⟩ := find a' hk'
  obtain ⟨X, d, d'⟩ := B.echoes fit hx hx' (c.trans h) (c'.trans h')
  exact hne (Engine.fork_eq b b' d d')
end

/-- `L` is the shortest transcript at which the batch is locked. -/
def LockedAt (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (sid : Sid p) (L : View p) : Prop :=
  (skeleton Γ H E sid L).2 = true ∧ (skeleton Γ H E sid L.dropLast).2 = false
theorem skeleton_mono {sid : Sid p} {V W : View p} (h : V <+: W) (hV : (skeleton Γ H E sid V).2 = true) :
    (skeleton Γ H E sid W).2 = true := by
  obtain ⟨U, rfl⟩ := h
  cases V with
  | nil => cases hV
  | cons e V =>
    cases e <;> first | cases hV | skip
    exact Plan.locked_mono _ (List.prefix_append V U) hV
theorem exists_lockedAt {sid : Sid p} {V : View p} (hV : (skeleton Γ H E sid V).2 = true) :
    ∃ L, L <+: V ∧ LockedAt Γ H E sid L := by
  induction V using List.reverseRecOn with
  | nil => cases hV
  | append_singleton V e ih =>
    cases h : (skeleton Γ H E sid V).2
    · exact ⟨_, List.prefix_rfl, hV, by simpa using h⟩
    · obtain ⟨L, h₁, h₂⟩ := ih h
      exact ⟨L, h₁.trans (List.prefix_append _ _), h₂⟩
theorem LockedAt.shape {sid : Sid p} {L : View p} (h : LockedAt Γ H E sid L) : ∃ D hd V e, L = .dealt D hd :: (V ++ [e]) ∧
    ((bare Γ H E sid D).run V).2 = false ∧ ((bare Γ H E sid D).run (V ++ [e])).2 = true ∧
    ((((bare Γ H E sid D).run V).1.front.1 = 3 ∧ ∃ o, e = .shown o) ∨ (V = [] ∧ e = .echoed ∧ (bare Γ H E sid D).front.1 = 2)) := by
  obtain ⟨h₁, h₂⟩ := h
  cases L with
  | nil => cases h₁
  | cons e L =>
    cases e <;> first | cases h₁ | skip
    rename_i D hd
    induction L using List.reverseRecOn with
    | nil => cases h₁
    | append_singleton V e _ =>
      rw [← List.cons_append, List.dropLast_concat] at h₂
      exact ⟨D, hd, V, e, rfl, h₂, h₁, (lock_step (guarded_bare sid D) h₂ h₁).imp (fun h => ⟨h.1, h.2.2⟩) id⟩
theorem LockedAt.prefix {sid : Sid p} {L V X : View p} (h : LockedAt Γ H E sid L) (hV : (skeleton Γ H E sid V).2 = true)
    (hL : L <+: X) (hX : V <+: X) : L <+: V := by
  rcases List.prefix_or_prefix_of_prefix hL hX with a | a
  · exact a
  · by_cases e : V = L
    · exact e ▸ List.prefix_rfl
    · have : V <+: L.dropLast := by
        obtain ⟨U, rfl⟩ := a
        rw [List.dropLast_append_of_ne_nil (by rintro rfl; simp at e)]
        exact List.prefix_append _ _
      have := skeleton_mono this hV
      rw [h.2] at this; cases this

/-- All members that lock do so at one transcript. -/
theorem Basic.one_lock (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid : Sid p} (fit : sid.1.Fit)
    {j j' x x' L L'} (hx : s.member sid j = some x) (hx' : s.member sid j' = some x') (h : L <+: x.view)
    (h' : L' <+: x'.view) (a : LockedAt Γ H E sid L) (a' : LockedAt Γ H E sid L') : L = L' := by
  have echo : ∀ {L : View p}, LockedAt Γ H E sid L → ∃ U, U ++ [.echoed] <+: L ∧ U ≠ [] ∧
      (skeleton Γ H E sid L.dropLast).1.front.1 ∈ ({2, 3, 4} : Set ℕ) ∧
      (L = U ++ [.echoed] ∨ (skeleton Γ H E sid L.dropLast).1.front.1 = 3) := by
    intro L a
    obtain ⟨D, hd, V, e, rfl, -, -, ⟨hk, -⟩ | ⟨rfl, rfl, hk⟩⟩ := a.shape
    · obtain ⟨U, hU, -⟩ := echo_before (guarded_bare (Γ := Γ) (H := H) (E := E) sid D) (V := V) (by simp [hk])
      have e : (skeleton Γ H E sid (Event.dealt D hd :: (V ++ [e])).dropLast).1.front.1 = 3 := by
        rw [← List.cons_append, List.dropLast_concat]; exact hk
      exact ⟨.dealt D hd :: U, List.cons_prefix_cons.2 ⟨rfl, hU.trans (List.prefix_append _ _)⟩, by simp, by simp [e], .inr e⟩
    · exact ⟨[.dealt D hd], List.prefix_rfl, by simp, .inl hk, .inl rfl⟩
  have half : ∀ {j j' x x' L L'}, s.member sid j = some x → s.member sid j' = some x' → L <+: x.view → L' <+: x'.view →
      LockedAt Γ H E sid L → LockedAt Γ H E sid L' → L.dropLast <+: L'.dropLast → L = L' := by
    intro j j' x x' L L' hx hx' h h' a a' hle
    obtain ⟨-, -, -, hk, -⟩ := echo a
    obtain ⟨D, hd, V, e₀, rfl, -⟩ := a.shape
    obtain ⟨D', hd', V', e₀', rfl, -⟩ := a'.shape
    simp only [← List.cons_append] at *
    rw [List.dropLast_concat] at hk
    rw [List.dropLast_concat, List.dropLast_concat] at hle
    obtain ⟨U, hU⟩ := hle.trans (List.prefix_append _ [e₀'])
    have hlen := hle.length_le
    cases U with
    | nil => have := congrArg List.length hU; simp at this hlen; omega
    | cons e U =>
      have b : Event.dealt D hd :: V ++ [e] <+: Event.dealt D' hd' :: V' ++ [e₀'] := ⟨U, by rw [← hU]; simp⟩
      have := B.same_event G hL fit hx hx' h (b.trans h') hk
      subst this
      exact b.eq_of_length (le_antisymm b.length_le (a'.prefix a.1 List.prefix_rfl b).length_le)
  obtain ⟨U, hU, u₀, -, c⟩ := echo a
  obtain ⟨U', hU', u₀', -, c'⟩ := echo a'
  obtain ⟨X, d, d'⟩ := B.echoes fit hx hx' (hU.trans h) (hU'.trans h')
  have drop : ∀ {U L : View p}, U ++ [.echoed] <+: L → U <+: L.dropLast := by
    rintro U L ⟨W, rfl⟩
    rw [List.append_assoc, List.dropLast_append_of_ne_nil (by simp)]
    exact List.prefix_append _ _
  have quick : ∀ {L L' U U' : View p}, LockedAt Γ H E sid L → L = U ++ [.echoed] → U' ++ [.echoed] <+: L' → U' ≠ [] →
      U <+: X → U' <+: X → (skeleton Γ H E sid L.dropLast).1.front.1 ≠ 3 → L.dropLast <+: L'.dropLast := by
    intro L L' U U' a e hU' u₀' d d' hne
    obtain ⟨D, hd, V, e₀, e₁, -, -, ⟨hk, -⟩ | ⟨rfl, rfl, -⟩⟩ := a.shape
    · rw [e₁, ← List.cons_append, List.dropLast_concat] at hne; exact (hne hk).elim
    · obtain rfl : U = [.dealt D hd] := by
        have := congrArg List.dropLast (e.symm.trans e₁); simpa using this
      rw [e₁]
      refine List.IsPrefix.trans (List.prefix_of_prefix_length_le d d' ?_) (drop hU')
      cases U' <;> simp_all
  by_cases k : (skeleton Γ H E sid L.dropLast).1.front.1 = 3
  · by_cases k' : (skeleton Γ H E sid L'.dropLast).1.front.1 = 3
    · rcases B.agree G hL fit hx hx' ((List.dropLast_prefix L).trans h) ((List.dropLast_prefix L').trans h')
        (by simp [k]) (by simp [k']) with c | c
      · exact half hx hx' h h' a a' c
      · exact (half hx' hx h' h a' a c).symm
    · exact (half hx' hx h' h a' a (quick a' (c'.resolve_right k') hU u₀ d' d k')).symm
  · exact half hx hx' h h' a a' (quick a (c.resolve_right k) hU' u₀' d d' k)
end Gyre.Reshare
