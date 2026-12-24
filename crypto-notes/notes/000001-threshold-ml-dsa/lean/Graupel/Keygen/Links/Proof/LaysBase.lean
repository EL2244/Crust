import Graupel.Keygen.Links.Proof.Plan
import Common.Channels.Proof.LayerBase
import Common.Channels.Proof.Joint
import MoulinUnaided.Proof.EngineWire.Tags
/-! # The calls of the six parts, and tables that show a part of a larger table -/
noncomputable section
namespace Graupel.Keygen.Links.Laying
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open Common.Channels (win Cp)
open scoped ENNReal

/-! ## One call of a part -/
section
variable {Λ : Tools} {σ₁ σ₂ σ₃ : Type} (tags vows : Bool)
  (pads : Hosting (fun _ : Named.Call Party (Λ.KeyName × Λ.Hist) Padded => Padded) σ₁)
  (prints : Hosting (Prints.Call.Ans (X := Digest) (Id := Party) (Rnd := Digest) (Fp := Digest) Bits) σ₂)
  (reads : Hosting (fun c : Read Λ => Tools.Secret.Ans Λ c.x) σ₃)
/-- The states of the six parts. -/
abbrev Six (Λ : Tools) (σ₁ σ₂ σ₃ : Type) :=
  Answers × (Λ.Paired Λ.Name Λ.Hist → Option Key) × σ₁ × Vows.State Digest Party Digest Digest Bits × σ₂ × σ₃
variable (o : Answers) (t : Λ.Paired Λ.Name Λ.Hist → Option Key) (a : σ₁) (g : Vows.State Digest Party Digest Digest Bits) (b : σ₂) (c : σ₃)
theorem law_tagging (x) : lawWith (parts tags vows pads prints reads) (tagging x) (o, t, a, g, b, c) =
    (MoulinUnaided.EngineWire.Tags.host tags x t).map fun r => (r.1, o, r.2, a, g, b, c) :=
  (lawWith_call ..).trans (PMF.map_comp ..)
theorem law_padding (x) : lawWith (parts tags vows pads prints reads) (padding x) (o, t, a, g, b, c) =
    (pads x a).map fun r => (r.1, o, t, r.2, g, b, c) :=
  (lawWith_call ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
theorem law_vowing (x) : lawWith (parts tags vows pads prints reads) (vowing x) (o, t, a, g, b, c) =
    (Vows.host vows x g).map fun r => (r.1, o, t, a, r.2, b, c) :=
  (lawWith_call ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..)))
theorem law_printing (x) : lawWith (parts tags vows pads prints reads) (printing x) (o, t, a, g, b, c) =
    (prints x b).map fun r => (r.1, o, t, a, g, r.2, c) :=
  (lawWith_call ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))))
theorem law_reading (x) : lawWith (parts tags vows pads prints reads) (readingAt x) (o, t, a, g, b, c) =
    (reads x c).map fun r => (r.1, o, t, a, g, b, r.2) :=
  (lawWith_call ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))))
variable {β : Type}
theorem map_tagging (x) (f : x.Ans → β) : lawWith (parts tags vows pads prints reads) (f <$> tagging x) (o, t, a, g, b, c) =
    (MoulinUnaided.EngineWire.Tags.host tags x t).map fun r => (f r.1, o, r.2, a, g, b, c) := by
  rw [lawWith_map, law_tagging, PMF.map_comp]; rfl
theorem map_vowing (x) (f : x.Ans Digest → β) : lawWith (parts tags vows pads prints reads) (f <$> vowing x) (o, t, a, g, b, c) =
    (Vows.host vows x g).map fun r => (f r.1, o, t, a, r.2, b, c) := by
  rw [lawWith_map, law_vowing, PMF.map_comp]; rfl
theorem map_printing (x) (f : x.Ans Bits → β) : lawWith (parts tags vows pads prints reads) (f <$> printing x) (o, t, a, g, b, c) =
    (prints x b).map fun r => (f r.1, o, t, a, g, r.2, c) := by
  rw [lawWith_map, law_printing, PMF.map_comp]; rfl
theorem map_reading (x) (f : _ → β) : lawWith (parts tags vows pads prints reads) (f <$> readingAt x) (o, t, a, g, b, c) =
    (reads x c).map fun r => (f r.1, o, t, a, g, b, r.2) := by
  rw [lawWith_map, law_reading, PMF.map_comp]; rfl
variable (N : ℕ) (C : Finset Party) (late : Bool)
theorem law_oracle (z) (w : Lay Λ) : lawWith (parts tags vows pads prints reads) (Lay.answer N C late (.inl z) w) (o, t, a, g, b, c) =
    (ro dist z o).map fun r => ((r.1, w), r.2, t, a, g, b, c) := PMF.bind_map ..
/-- The chance to win over the parts, for a part that reports the flag f at the last call. -/
theorem worth_laid (f : σ₂ → Prop) (hf : ∀ s, prints .lost s = .pure (f s, s)) (Z : Steps Λ Prop) :
    worth tags vows pads prints reads a b c (laid N C late Z) =
      mean (lawWith (under (parts tags vows pads prints reads) (Lay.answer N C late)) Z (⟨default, 0, fun _ => none⟩,
        fun _ => none, fun _ => none, a, (fun _ => none, fun _ => none), b, c)) fun r => ind (r.1 ∧ ¬ f r.2.2.2.2.2.2.1) := by
  rw [worth, win, laid, mean_lawWith_seq, mean_lawWith_serve]
  refine mean_congr _ ?_
  rintro ⟨y, w, o, t, a, g, b, c⟩ -
  rw [mean_lawWith_seq, law_printing, hf, PMF.pure_map, mean_pure, mean_lawWith_pure]
end

/-! ## Tables that show a part of a larger table -/
section
variable {Z X : Type} {V : Z → Type} {W : X → Type} (kind : Z → ℕ)
theorem value_eq {Y : Type} (μ : PMF Y) (t : X → Option Y) (x : X) : value μ t x = ro (V := fun _ => Y) (fun _ => μ) x t := by
  cases h : t x with
  | none => rw [value_none_r μ h, ro_none (V := fun _ => Y) _ h]
  | some y => rw [value_some_r μ h, ro_some (V := fun _ => Y) _ h]
/-- At the points of kind k, the table t holds the entries of T, read through π. -/
def Shows (k : ℕ) (e : X → Z) (π : (x : X) → V (e x) → W x) (T : Tab V) (t : Tab W) : Prop :=
  ∀ x, kind (e x) = k → t x = (T (e x)).map (π x)
/-- The tables agree outside the points of kind k. -/
def Off (k : ℕ) (T T' : Tab V) : Prop := ∀ z, kind z ≠ k → T' z = T z
variable {kind} {k k' : ℕ} {e : X → Z} {π : (x : X) → V (e x) → W x} {T T' T'' : Tab V} {t : Tab W}
theorem Off.refl : Off kind k T T := fun _ _ => rfl
theorem Off.trans (h : Off kind k T T') (h' : Off kind k T' T'') : Off kind k T T'' := fun z hz => (h' z hz).trans (h z hz)
theorem Shows.off (s : Shows kind k e π T t) (h : Off kind k' T T') (ne : k ≠ k' := by decide) : Shows kind k e π T' t :=
  fun x hx => by rw [h _ (hx ▸ ne), s x hx]
/-- A call at a point of kind k gives the same value in both tables. -/
theorem Shows.ro (s : Shows kind k e π T t) (inj : Injective e) (ν : (z : Z) → PMF (V z)) (ν' : (x : X) → PMF (W x)) (x : X)
    (hx : kind (e x) = k) (hν : (ν (e x)).map (π x) = ν' x) :
    Cp (fun r r' => r'.1 = π x r.1 ∧ Shows kind k e π r.2 r'.2 ∧ Off kind k T r.2) (ro ν (e x) T) (ro ν' x t) := by
  cases h : T (e x) with
  | some v => rw [ro_some ν h, ro_some ν' ((s x hx).trans (by rw [h]; rfl))]; exact Coupled.pure ⟨rfl, s, .refl⟩
  | none =>
    rw [ro_none ν h, ro_none ν' ((s x hx).trans (by rw [h]; rfl)), ← hν, PMF.map_comp]
    refine Cp.maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun z hz => update_of_ne (fun c : z = e x => hz (c ▸ hx)) ..⟩
    by_cases c : y = x
    · subst c; simp
    · simpa [update_of_ne c, update_of_ne (inj.ne c)] using s y hy
end
theorem unif_fst (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α :=
  ext_mean fun g => by rw [mean_map, mean_unif_prod]; simp only [mean_const]
theorem unif_snd (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β :=
  ext_mean fun g => by rw [mean_map, mean_unif_prod]; simp only [mean_const]
end Graupel.Keygen.Links.Laying
