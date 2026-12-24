import Gyre.Keyed.Proof.RedrawBits
/-! # Game 2 and the game whose dealers draw polynomials -/
noncomputable section
namespace Gyre.Keyed.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {m m' : Mem p π} {T T' : Tables p π}

theorem Coupled.then {γ δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {a : PMF α} {b : PMF β} {f : α → PMF γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 a b) (c₂ : ∀ x y, Rel x y → Coupled Rel₂ 1 0 (f x) (g y)) : Coupled Rel₂ 1 0 (a.bind f) (b.bind g) := by
  simpa using c.bind c₂
def Hid (a : In p π ⊕ In p π) : Prop := ∃ k sid i l, a = .inr (.stream k sid i l)
/-- The tables agree, but that the first holds the streams `st` of the dealers `D`. -/
def Match (keys : ℕ → Party p → Key) (D : Batch p π → Party p → Option ℕ) (st : ℕ → Party p → Rows p Fq) (T T' : Tables p π) : Prop :=
  (∀ a, ¬ Hid a → T a = T' a) ∧ ∀ k sid i l, drawn keys sid i l = some k →
    (D sid i = none → T (.inr (.stream k sid i l)) = none ∧ T' (.inr (.stream k sid i l)) = none) ∧
    ∀ n ∈ D sid i, ∃ w, T' (.inr (.stream k sid i l)) = some w ∧ T (.inr (.stream k sid i l)) = some (inlay sid.rows (st n l) w)
def dealers (s : State p π) (sid : Batch p π) (i : Party p) : Option ℕ := (s.dealer sid i).map (·.1)
variable {D : Batch p π → Party p → Option ℕ} {st : ℕ → Party p → Rows p Fq}
theorem match_runs {c : Tabs p π α} (hc : Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) c) (h : Match keys D st T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match keys D st r.2 r'.2) 1 0 (runs c T) (runs c T') := by
  refine (Path.couples (Rel := Match keys D st) (fun a U U' ha h => ?_) hc h).mono (fun _ _ h => ⟨h.1, h.2.2⟩) le_rfl le_rfl
  cases e : U a with
  | some v => rw [ro_some _ e, ro_some _ ((h.1 a ha).symm.trans e)]; exact Coupled.pure ⟨rfl, trivial, h⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((h.1 a ha).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    refine ⟨rfl, trivial, fun b hb => ?_, fun k sid i l hk => ?_⟩
    · by_cases e : b = a
      · subst e; simp
      · exact (upd_ne e ..).trans ((h.1 b hb).trans (upd_ne e ..).symm)
    · have ne : (.inr (.stream k sid i l) : In p π ⊕ In p π) ≠ a := fun e => ha ⟨_, _, _, _, e.symm⟩
      simp only [upd_ne ne]; exact h.2 _ _ _ _ hk
theorem look_same {g : Stage} (hg : g ≠ 0) (hs : m.state = m'.state) (ho : m.opened = m'.opened) (honest : Prop) {x : In p π}
    (hx : ∀ k sid i l, x ≠ .stream k sid i l) : look g z keys honest m x = look 3 z keys honest m' x := by
  cases x <;> simp only [look, Mem.Shown, hs, ho, hg, show ((3 : Stage) = 0) = False by decide]
  exact (hx _ _ _ _ rfl).elim
theorem look_open (honest : Prop) {x : In p π} (hx : ∀ k sid i l, x ≠ .stream k sid i l) :
    Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (look 3 z keys honest m x) := by
  have no {β : Type} (c : In p π ⊕ In p π) (hc : ¬ Hid c) (f : _ → Tabs p π β)
      (hf : ∀ r, Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (f r)) :
      Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (Prog.ask c f) := ⟨hc, fun r _ => hf r⟩
  have one (c : In p π ⊕ In p π) (hc : ¬ Hid c) : Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (call c : Tabs p π _) :=
    no c hc _ fun _ => trivial
  have nh {c : In p π ⊕ In p π} (h : ∀ k sid i l, c ≠ .inr (.stream k sid i l)) : ¬ Hid c := fun ⟨_, _, _, _, e⟩ => h _ _ _ _ e
  cases x with
  | stream => exact (hx _ _ _ _ rfl).elim
  | tag k sid i l y =>
    unfold look; dsimp only
    cases drawn keys sid i l with
    | none => exact one _ (nh (by simp))
    | some a =>
      dsimp only; split
      · exact no _ (nh (by simp)) _ fun r => by show Path _ _ _ (ite _ _ _); split <;> exact one _ (nh (by simp))
      · exact one _ (nh (by simp))
  | pad =>
    unfold look; dsimp only
    split
    · exact one _ (nh (by simp))
    split
    · split
      · exact no _ (nh (by simp)) _ fun _ => no _ (nh (by simp)) _ fun _ => by
          show Path _ _ _ (ite _ _ _); split <;> exact one _ (nh (by simp))
      · exact one _ (nh (by simp))
    · exact one _ (nh (by simp))
  | deal => exact one _ (nh (by simp))
  | coin => exact one _ (nh (by simp))
  | _ => unfold look; dsimp only; split <;> exact one _ (nh (by simp))
theorem look_match (hs : m.state = m'.state) (ho : m.opened = m'.opened) (honest : Prop) (x : In p π)
    (hx : ∀ k sid i l, x = .stream k sid i l → honest → i ∈ p.C ∨ (m.state.dealer sid i).isSome)
    (h : Match keys (dealers m'.state) m'.streams T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match keys (dealers m'.state) m'.streams r.2 r'.2) 1 0
      (runs (look 2 z keys honest m x) T) (runs (look 3 z keys honest m' x) T') := by
  by_cases e : ∀ k sid i l, x ≠ .stream k sid i l
  · rw [look_same (by decide) hs ho honest e]; exact match_runs (look_open honest e) h
  push Not at e
  obtain ⟨k, sid, i, l, rfl⟩ := e
  simp only [look, Mem.Shown, hs, ho, show ((3 : Stage) = 0) = False by decide, show ((2 : Stage) = 0) = False by decide,
    show ((2 : Stage) = 3) = False by decide, if_true, if_false, false_or]
  split
  · next hm =>
    obtain ⟨w, hw⟩ : ∃ w, m'.state.dealer sid i = some w := by
      rcases hm.2 with hh | ⟨w, hw, -⟩
      · rcases hx _ _ _ _ rfl hh with hc | hc
        · simp [drawn, hc] at hm
        · exact Option.isSome_iff_exists.1 (hs ▸ hc)
      · exact ⟨w, hw⟩
    obtain ⟨v, h1, h2⟩ := (h.2 _ _ _ _ hm.1).2 w.1 (by simp [dealers, hw])
    rw [runs, runs, lawWith_map, lawWith_map, priv, lawWith_call, lawWith_call, ro_some _ h1, ro_some _ h2, (dealer_iff.1 hw).1]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  · exact match_runs ⟨fun ⟨_, _, _, _, e⟩ => (by cases e), fun _ _ => trivial⟩ h

def Signed (enc : Text p π → Bytes) (s : State p π) (b : Book p.N π) : Prop :=
  ∀ i sid h, (i, enc (.head sid h)) ∈ b.signed → (s.dealer sid i).isSome
structure Twin (enc : Text p π → Bytes) (keys : ℕ → Party p → Key) (u u' : Mem p π × Tables p π) : Prop where
  state : u.1.state = u'.1.state
  book : u.1.book = u'.1.book
  opened : u.1.opened = u'.1.opened
  fine : Fine keys u.1.state
  signed : Signed enc u.1.state u.1.book
  tables : Match keys (dealers u'.1.state) u'.1.streams u.2 u'.2
theorem Moved.dealers {s s' : State p π} {n Y} (h : Moved keys s n Y s') : dealers s' = dealers s := by
  funext sid i
  unfold Shape.dealers
  cases e : s.dealer sid i with
  | none =>
    cases e' : s'.dealer sid i with
    | none => rfl
    | some w => obtain ⟨x, hx⟩ := h.old _ _ _ e'; rw [e] at hx; cases hx
  | some w => obtain ⟨y, hy, -⟩ := h.grows.dealer e; rw [hy]; rfl
theorem twin_drive (inj : Injective enc) (h : Twin enc keys (m, T) (m', T')) (mv : Move p π)
    (hm : ∀ n M e a b, mv = .deal n M e a b → m.state.procs[n]? = none) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Signed enc r.1.1.2 r.1.2 ∧ Fine keys r.1.1.2 ∧ Match keys (dealers r.1.1.2) m'.streams r.2 r'.2) 1 0
      (runs (inside 2 z keys m (drive enc Γ H E (strict 2 m mv) m.state)) T)
      (runs (inside 3 z keys m' (drive enc Γ H E (strict 3 m' mv) m'.state)) T') := by
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  have e : strict 3 m' mv = strict 2 m mv := by simp [strict, hs, ho]
  let S (a : Party p × Bytes) : Prop := a ∈ m.book.signed ∨ ∃ t, a.2 = enc t ∧ ∀ b h, t ≠ .head b h
  have hS {i sid k} (a : S (i, enc (.head sid k))) : (m.state.dealer sid i).isSome :=
    a.elim (h.signed _ _ _) fun ⟨t, h1, h2⟩ => (h2 _ _ (inj h1).symm).elim
  obtain ⟨Y, hY⟩ := path_drive (enc := enc) (S := S) (Γ := Γ) (H := H) (E := E) h.fine (strict 2 m mv)
    fun n M e a b e' => hm n M e a b (by unfold strict at e'; split at e'; exact e'; exact sieve_deal e')
  rw [e, ← hs]
  refine (inside_couples hY (fun _ _ h => .inr h) (fun _ h => .inl h) h.book (fun x U U' hx hU => look_match hs ho True x
    (fun k sid i l e _ => ?_) hU) h.tables).mono ?_ le_rfl le_rfl
  · subst e; exact hx.imp id fun ⟨_, h⟩ => hS h
  · rintro r r' ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun i sid k hk => ?_, h2.fine, by rw [h2.dealers, hs]; exact h4⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hS (h3 _ hk))
    obtain ⟨y, hy, -⟩ := h2.grows.dealer hw
    rw [hy]; rfl
end Gyre.Keyed.Shape
