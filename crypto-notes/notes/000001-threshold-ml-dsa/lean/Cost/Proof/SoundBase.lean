import Cost.Proof.Sound
/-! # Ports at the bottom of a chain, with replies by their codes

A call below is held without the tag of the sum, and so is a point of an own oracle. Replies names a plain relation
for what a call gives back, so that later rules can read it. -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Common Val Function
open Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {δ : ℝ≥0∞} {E : Library} {v : Val} {c : Code}
  {n s f j : ℕ}

/-- r holds each reply of the port to x. -/
class Replies (J : Port Q R) (x : Q) (r : outParam (Rep (R x))) : Prop where out : ∀ a w, J.reply x a w → r a w
instance (priority := 100) {J : Port Q R} {x : Q} : Replies J x (J.reply x) := ⟨fun _ _ => id⟩
/-- Each value in held is the call x, of at most s bits, charged at most f. -/
class AsksAt (J : Port Q R) (x : Q) (held : Val → Prop) (s f : outParam ℕ) : Prop where
  out : ∀ w, held w → J.call x (.inl w) ∧ w.size ≤ s ∧ J.fee x ≤ f
/-- Each value in held is the point of x in own oracle j, of at most s bits, for the price f. -/
class KeepsAt (E : Library) (J : Port Q R) (x : Q) (held : Val → Prop) (j s f : outParam ℕ) : Prop where
  out : ∀ w, held w → J.call x (.inr (j, w)) ∧ w.size ≤ s ∧ E.fee j w + J.fee x ≤ f
theorem Ex.askAt {J : Port Q R} {x : Q} {y : β} {r : Rep β} {r' : Rep (R x)} (h : Ev E v y r c n) (a : AsksAt J x (r y) s f)
    (b : Replies J x r') : Ex E δ J v (Common.call x) r' (.comp .ask c) (n + s + f + 1) :=
  (Ex.call (r := fun _ => r y) (h := ⟨h.out⟩) (a := ⟨a.out⟩)).mono b.out le_rfl
theorem Ex.keepAt {J : Port Q R} {x : Q} {y : β} {r : Rep β} {r' : Rep (R x)} (h : Ev E v y r c n)
    (a : KeepsAt E J x (r y) j s f) (b : Replies J x r') : Ex E δ J v (Common.call x) r' (.comp (.keep j) c) (n + 2 * s + f + 1) :=
  (Ex.keep (r := fun _ => r y) (h := ⟨h.out⟩) (a := ⟨a.out⟩)).mono b.out le_rfl
instance Ex.whole {J : Port Q R} {x : Q} {r : Rep Q} {r' : Rep (R x)} [h : Ev E v x r c n] [a : AsksAt J x (r x) s f]
    [b : Replies J x r'] : Ex E δ J v (Common.call x) r' (.comp .ask c) (n + s + f + 1) := Ex.askAt h a b
instance Ex.below {T : Q' ⊕ Z → Type} {J : Port (Q' ⊕ Z) T} {y : Q'} {r : Rep Q'} {r' : Rep (T (.inl y))} [h : Ev E v y r c n]
    [a : AsksAt J (.inl y) (r y) s f] [b : Replies J (.inl y) r'] :
    Ex E δ J v (Common.call (.inl y)) r' (.comp .ask c) (n + s + f + 1) := Ex.askAt h a b
instance Ex.own {T : Q' ⊕ Z → Type} {J : Port (Q' ⊕ Z) T} {z : Z} {r : Rep Z} {r' : Rep (T (.inr z))} [h : Ev E v z r c n]
    [a : KeepsAt E J (.inr z) (r z) j s f] [b : Replies J (.inr z) r'] :
    Ex E δ J v (Common.call (.inr z)) r' (.comp (.keep j) c) (n + 2 * s + f + 1) := Ex.keepAt h a b

variable [Data Q'] [∀ x, Data (R' x)] [∀ z, Data (V z)]
/-- Calls below and all replies go by their codes, and the own oracle z lies at the point e z. A call is charged
its toll. -/
def Port.base (E : Library) (R' : Q' → Type) [∀ x, Data (R' x)] (ν : (z : Z) → PMF (V z)) (ρ : ℕ) (e : Z → ℕ × Val) :
    Port (Q' ⊕ Z) (Two R' V) where
  call | .inl x, u => u = .inl (code x) | .inr z, u => u = .inr (e z)
  reply | .inl x, r, w => sized (α := R' x) ρ r w | .inr z, a, w => w = code (α := V z) a ∧ a ∈ (ν z).support
  fee | .inl x => E.toll (.inl (code x)) | .inr z => E.toll (.inr (e z))
/-- The toll of u is at most f. -/
class Toll (E : Library) (u : Val ⊕ ℕ × Val) (f : outParam ℕ) : Prop where out : E.toll u ≤ f
variable {ν : (z : Z) → PMF (V z)} {ρ b : ℕ} {e : Z → ℕ × Val}
instance {y : Q'} [t : Toll E (.inl (code y)) f] : AsksAt (Port.base E R' ν ρ e) (.inl y) (sized b y) b f :=
  ⟨fun _ h => ⟨congrArg _ h.1, h.2, t.out⟩⟩
instance (priority := 500) {y : Q'} : Replies (Port.base E R' ν ρ e) (.inl y) (sized (α := R' y) ρ) := ⟨fun _ _ => id⟩
/-- The reply of an own oracle has at most b bits. -/
theorem Replies.own {z : Z} (h : ∀ a ∈ (ν z).support, (code a).size ≤ b) :
    Replies (Port.base E R' ν ρ e) (.inr z) (sized (α := V z) b) := ⟨fun a _ u => ⟨u.1, u.1 ▸ h a u.2⟩⟩
theorem KeepsAt.base {z : Z} {held : Val → Prop} (h : ∀ w, held w → e z = (j, w) ∧ w.size ≤ s ∧ E.fee j w + E.toll (.inr (e z)) ≤ f) :
    KeepsAt E (Port.base E R' ν ρ e) (.inr z) held j s f := ⟨fun w u => ⟨congrArg _ (h w u).1.symm, (h w u).2.1, (h w u).2.2⟩⟩
variable [∀ z, Nonempty (V z)] [∀ z, Inj (V z)]
theorem base_law (h : ∀ z, E.law (e z).1 (e z).2 = (ν z).map code) (z : Z) :
    (E.law (e z).1 (e z).2).map decode = ν z := by
  rw [h, PMF.map_comp, show decode ∘ code = (id : V z → V z) from funext decode_code, PMF.map_id]
theorem base_lands (h : ∀ z, E.law (e z).1 (e z).2 = (ν z).map code) :
    Lands (Port.base E R' ν ρ e) (Port.low E R' ρ e fun _ => decode)
  | .inl _, _, u => ⟨u, fun _ _ => id, le_rfl⟩
  | .inr z, _, u => ⟨u, fun a w ⟨h1, h2⟩ => by
      rw [h] at h2
      obtain ⟨a', h3, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
      obtain rfl : a = a' := h1.trans (decode_code a')
      exact ⟨rfl, h3⟩, le_rfl⟩
theorem Lands.trans {J J' J'' : Port (Q' ⊕ Z) (Two R' V)} (h : Lands J J') (h' : Lands J' J'') : Lands J J'' := fun x u hc =>
  ⟨(h' x u (h x u hc).1).1, fun r w hr => (h x u hc).2.1 r w ((h' x u (h x u hc).1).2.1 r w hr),
    (h' x u (h x u hc).1).2.2.trans (h x u hc).2.2⟩
end Cost
namespace Cost
open Classical Common Val Function
open Data (code)
open scoped ENNReal
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {ρ : ℕ} [Data Q'] [∀ x, Data (R' x)]
  [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α'] [Nonempty α']
/-- Certified.sound, where each own oracle's law is a law of E on codes. -/
theorem Certified.coded [Inj I] [∀ x, Inj (R x)] [Inj Q'] [Inj α'] {M : Reduction} {o : Q → Bool}
    {L : Layer I R α I' R' α'} [∀ z, Data (L.V z)] [∀ z, Nonempty (L.V z)] [∀ z, Inj (L.V z)] {e : L.Z → ℕ × Val}
    {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {ι start b N : ℕ} {τ fee : Q → ℕ} {out : α → ℕ}
    (C : Certified E δ M o L J S ι start b τ fee out) (hJ : Lands J (Port.base E R' L.ν ρ e)) (he : Injective e)
    (h : ∀ z, E.law (e z).1 (e z).2 = (L.ν z).map code) {A : I → Prog Q R α} (hA : ∀ i, Charged o fee out (A i) N) :
    (∀ ok : Val → Prop, (∀ k s t, S k s t → M.Quick R R' E o ρ b τ t → ok t) →
      M.Costs I' α' R' E o ρ b A ι (start + N) ok) ∧
    ∀ i : I', (code i).size ≤ ι → Close ρ (δ * (start + N : ℕ)) (L.run A i) ((M.layer E o).run A i) :=
  C.sound (hJ.trans (base_lands h)) he (base_law h) hA
end Cost
