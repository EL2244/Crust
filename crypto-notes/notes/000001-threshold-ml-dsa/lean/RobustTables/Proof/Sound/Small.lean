import RobustTables.Proof.Sound.Values

/-! # Progress: small moves -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
namespace Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed}

variable {s t : X.State}
theorem plays_ask {z : X.Early} {r} : Plays C C' Q key g (play (.ask z)) s r t ↔ r = g.early z ∧ t = s := by
  rw [plays_play]
  show (r, t) ∈ (fixed g ((·, s) <$> early z)).support ↔ _
  simp only [mem_fixed_map, mem_early, exists_eq_left, Prod.mk.injEq]
theorem plays_keys {a : Name} {r} (h : Plays C C' Q key g (play (.keys a)) s r t) : t = s := by
  obtain ⟨_, -, e⟩ := mem_fixed_map.1 (plays_play.1 h)
  exact (Prod.mk.inj e).2
theorem plays_shown {y : Item} {r} (h : Plays C C' Q key g (play (.shown y)) s r t) : t = s := by
  obtain ⟨F, W, V⟩ := s
  exact (Prod.mk.inj (mem_fixed_pure.1 (plays_play.1 h))).2
theorem plays_late' {x : X.Step} (hx : ∀ j y n, x ≠ .call (.hold j y) n) (hx' : ∀ j n, x ≠ .call (.restart j) n) {r : x.Reply} :
    Plays C C' Q key g (play (.late x)) s r t ↔ t.1 = s.1 ∧ (r, t.2) ∈ (fixed g.rear (step C C' Q key x s.2)).support := plays_late hx hx'
theorem plays_asked {z : X.Late} {r} (h : Plays C C' Q key g (play (.late (.ask z))) s r t) : r = g.late z ∧ t = s := by
  obtain ⟨e, h⟩ := (plays_late' (by simp) (by simp)).1 h
  obtain ⟨y, hy, e'⟩ := mem_fixed_map.1 h
  exact ⟨(Prod.mk.inj e').1.trans (mem_asked.1 hy), Prod.ext e (Prod.mk.inj e').2⟩
theorem plays_stream {z : Wire.Hash X.R} {r} (h : Plays C C' Q key g (play (.late (.hash z))) s r t) : r = g.stream z ∧ t = s := by
  obtain ⟨e, h⟩ := (plays_late' (by simp) (by simp)).1 h
  obtain ⟨y, hy, e'⟩ := mem_fixed_map.1 h
  rw [fixed_rear_lift] at hy
  exact ⟨(Prod.mk.inj e').1.trans (mem_look.1 hy), Prod.ext e (Prod.mk.inj e').2⟩
theorem plays_masks {d : X.Dispute} {r} (h : Plays C C' Q key g (play (.late (.masks d))) s r t) : t = s := by
  obtain ⟨e, h⟩ := (plays_late' (by simp) (by simp)).1 h
  obtain ⟨y, -, e'⟩ := mem_fixed_map.1 h
  exact Prod.ext e (Prod.mk.inj e').2
theorem plays_probe {v i j k r} (h : Plays C C' Q key g (play (.late (.probe v i j k))) s r t) : t = s := by
  obtain ⟨e, h⟩ := (plays_late' (by simp) (by simp)).1 h
  obtain ⟨y, -, e'⟩ := mem_fixed_map.1 h
  exact Prod.ext e (Prod.mk.inj e').2
theorem plays_pads {l : Label p} {e r} (h : Plays C C' Q key g (play (.late (.pads l e))) s r t) :
    t = s ∧ r = if e ∈ s.2.1.opened then some (g.pads C l e) else none := by
  obtain ⟨e₁, h⟩ := (plays_late' (by simp) (by simp)).1 h
  simp only [step] at h
  split at h
  · obtain ⟨y, hy, e'⟩ := mem_fixed_map.1 h
    rw [mem_padsAt.1 hy] at e'
    exact ⟨Prod.ext e₁ (Prod.mk.inj e').2, by rw [if_pos ‹_›]; exact (Prod.mk.inj e').1⟩
  · have e' := mem_fixed_pure.1 h
    exact ⟨Prod.ext e₁ (Prod.mk.inj e').2, by rw [if_neg ‹_›]; exact (Prod.mk.inj e').1⟩
theorem mem_lookUp {β : Type} {T T' : β → Option Plus} {x : β} {y : Plus} (h : (y, T') ∈ (lookUp T x).support) :
    T' x = some y ∧ ∀ a b, T a = some b → T' a = some b := by
  unfold lookUp at h
  cases e : T x with
  | some z =>
    rw [e] at h
    cases (PMF.mem_support_pure_iff _ _).1 h
    exact ⟨e, fun _ _ => id⟩
  | none =>
    rw [e] at h
    obtain ⟨z, -, e'⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    cases e'
    refine ⟨update_self .., fun a b k => ?_⟩
    rw [update_of_ne (by rintro rfl; simp [e] at k), k]
theorem plays_plus {κ l i r} (h : Plays C C' Q key g (signers (.plus κ l i)) s r t) : t.1 = s.1 ∧ t.2.1 = s.2.1 ∧
    (∃ T, t.2.2 = { s.2.2 with shifts := T } ∧ ∀ x y, s.2.2.shifts x = some y → T x = some y) ∧
    (s.2.1.desk.book.key ≠ none → t.2.2.shifts (κ, l, i) = some r.1) := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨e, h⟩ := (plays_late (by simp) (by simp)).1 h
  obtain ⟨a, B, V', h1, h2⟩ := (mem_step_call (x := .plus κ l i) (W := W) ⟨trivial, trivial⟩).1 h
  have hB : B = W.desk.book ∧ (∃ T, V' = { V with shifts := T } ∧ ∀ x y, V.shifts x = some y → T x = some y) ∧
      (W.desk.book.key ≠ none → V'.shifts (κ, l, i) = some a) := by
    unfold Book.step at h1
    split at h1
    · obtain ⟨y, h0, e⟩ := path_map.1 h1
      cases e
      have h1 : Vaults key g (.inr (.plus κ l i)) V a V' := (path_call (x := Sum.inr (Ask.plus κ l i))).1 h0
      have h1 : (a, V') ∈ (Vault.answer key (.plus κ l i) V).support := h1
      obtain ⟨⟨y, T⟩, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
      cases e
      exact ⟨rfl, ⟨T, rfl, (mem_lookUp hy).2⟩, fun _ => (mem_lookUp hy).1⟩
    · obtain ⟨e, rfl⟩ := h1
      cases e
      exact ⟨rfl, ⟨_, rfl, fun _ _ => id⟩, fun k => (k ‹_›).elim⟩
  obtain ⟨rfl, hV, hk⟩ := hB
  have h2 : (r, t.2) = ((a, none), { W with holds := {y ∈ W.holds | (Call.plus κ l i : Call p) ≠ .restart y.1} }, V') := by
    refine h2.trans ?_
    simp [Core.note, Desk.note]
  have e' : t.2 = (W, V') := by simpa using (Prod.mk.inj h2).2
  exact ⟨e, by rw [e'], by rw [e']; exact hV, fun k => by rw [e', (Prod.mk.inj h2).1]; exact hk k⟩
theorem plays_judge {j : p.Party} {c : X.Fore ⊕ X.Aft} {r : Prop} (h : Plays C C' Q key g (judged j c) s r t) :
    t = s ∧ (r ↔ True' C' key g s j c ∧ (j ∈ C ∨ Sent' s j c)) := by
  obtain ⟨F, W, V⟩ := s
  rcases c with y | y
  · obtain ⟨a, ha, e⟩ := mem_fixed_map.1 (plays_play.1 h)
    cases e
    refine ⟨rfl, and_congr_left' ?_⟩
    cases y with
    | sums a K s y => obtain ⟨b, hb, rfl⟩ := mem_fixed_map.1 ha; rw [mem_trueSums.1 hb]; rfl
    | keys a y => obtain ⟨b, hb, rfl⟩ := mem_fixed_map.1 ha; rw [mem_keysOf.1 hb]; rfl
  · obtain ⟨e, h⟩ := (plays_late (by simp) (by simp)).1 h
    obtain ⟨a, ha, e'⟩ := mem_fixed_map.1 h
    refine ⟨Prod.ext e (Prod.mk.inj e').2, ?_⟩
    rw [show r = _ from (Prod.mk.inj e').1]
    refine and_congr_left' ?_
    cases y with
    | lanes v i c s y => obtain ⟨b, hb, rfl⟩ := mem_fixed_map.1 ha; rw [mem_lanes.1 hb]; rfl
    | row d mine ψ =>
      simp only [Aft.holds, mem_fixed_bind, mem_secrets, mem_weights, mem_masksOf, mem_fixed_pure, exists_eq_left] at ha
      rw [ha]; rfl
end Firm
end RobustTables
