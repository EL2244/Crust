import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
-- A copy of `Moulin.Proof.Engine.RedrawPairBase`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
variable {w w' : World G} {c : ℕ} {a a' : Run G}
variable (ρ i u u') in
def Rel (c : ℕ) (a a' : Run G) : Prop :=
  (¬ Moved i c a → a' = a) ∧ (Moved i c a ∨ ¬ a.Leads ∧ a.dg.2.length ≤ 1 → Shifted ρ u u' a a')
theorem Rel.same (h : Rel ρ i u u' c a a') : a' = { a with given := a'.given, wait := a'.wait, kept := a'.kept } := by
  by_cases m : Moved i c a
  · exact (h.2 (.inl m)).same
  · rw [h.1 m]
theorem Rel.seat (h : Rel ρ i u u' c a a') : a'.party = a.party := by rw [h.same]
theorem Rel.dg (h : Rel ρ i u u' c a a') : a'.dg = a.dg := by rw [h.same]
theorem Rel.leads (h : Rel ρ i u u' c a a') : a'.Leads ↔ a.Leads := by rw [h.same]; rfl
theorem Rel.echo (h : Rel ρ i u u' c a a') : a'.wait.map (·.1) = a.wait.map (·.1) := by
  by_cases m : Moved i c a
  · have := (h.2 (.inl m)).wait
    generalize a.wait = o at this; generalize a'.wait = o' at this
    cases this with
    | none => rfl
    | some t => exact congrArg some t.1.symm
  · rw [h.1 m]
theorem Rel.kept (h : Rel ρ i u u' c a a') : a'.kept.isSome = a.kept.isSome := by
  by_cases m : Moved i c a
  · rw [(h.2 (.inl m)).kept.1, Option.isSome_map]
  · rw [h.1 m]
theorem Rel.drop (h : Rel ρ i u u' c a a') : Rel ρ i u u' c { a with wait := none } { a' with wait := none } :=
  ⟨fun m => by rw [h.1 m], fun m => let t := h.2 m; ⟨by rw [t.same], t.given, .none, t.kept, t.static⟩⟩
theorem retag_eq (τ : Tag G) : retag ρ i u u' τ = { τ with dealing := (retag ρ i u u' τ).dealing } := by
  unfold retag; split <;> rfl
theorem under_of_near {d d' : Digest G} (h : d.near = d'.near) : Under i d ↔ Under i d' := by
  have one {d d' : Digest G} (h : d.near = d'.near) : Under i d → Under i d' := fun ⟨r, hr, k, hk, e⟩ =>
    let ⟨r', hr', hn, _⟩ := Digest.first_of_near h hr
    ⟨r', hr', k, by rw [← Digest.fst_of_near h]; exact hk, by rw [hn, e]⟩
  exact ⟨one h, one h.symm⟩
variable (hl : Linked ρ i u u' w w')
section
include hl
theorem Linked.none (h : w.runs[c]? = Option.none) : w'.runs[c]? = Option.none := by
  rw [List.getElem?_eq_none_iff] at h ⊢; rw [hl.length]; exact h
theorem Linked.rel (h : w.runs[c]? = some a) (h' : w'.runs[c]? = some a') : Rel ρ i u u' c a a' := by
  obtain ⟨b, hb, t⟩ := hl.runs c a h
  cases h'.symm.trans hb; exact t
theorem Linked.map {β : Type} (f : Run G → β) (hf : ∀ c a a', Rel ρ i u u' c a a' → f a' = f a) :
    w'.runs.map f = w.runs.map f := by
  refine List.ext_getElem? fun c => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases h : w.runs[c]? with
  | none => rw [hl.none h]
  | some a => obtain ⟨b, hb, t⟩ := hl.runs c a h; rw [hb]; exact congrArg some (hf c a b t)
theorem Linked.tag (e : Echo) (d : Digest G) (j : Party G) : w'.tag e d j = (w.tag e d j).map (retag ρ i u u') := by
  rw [World.tag, World.tag, hl.tags, List.find?_map]
  congr 2; funext τ; rw [Function.comp, retag_eq]
theorem Linked.tagged (e : Echo) (d : Digest G) : w'.Tagged e d ↔ w.Tagged e d := by
  simp only [World.Tagged, hl.tag, Option.isSome_map]
theorem Linked.nearTag (e : Echo) (d : Digest G) (j : Party G) :
    w'.nearTag e d j = (w.nearTag e d j).map (retag ρ i u u') := by
  rw [World.nearTag, World.nearTag, hl.tags, List.find?_map]
  congr 2; funext τ; rw [Function.comp, retag_eq]
theorem Linked.nearTagged (e : Echo) (d : Digest G) : w'.NearTagged e d ↔ w.NearTagged e d := by
  simp only [World.NearTagged, hl.nearTag, Option.isSome_map]
theorem Linked.tests (j : Party G) (e : Echo) (d : Digest G) : w'.Tests j e d ↔ w.Tests j e d := by
  simp only [World.Tests, hl.tagged, hl.nearTagged]
theorem Linked.coin (e : Echo) (d : Digest G) : w'.coin e d = w.coin e d := by
  unfold World.coin; congr 1
  cases (honest d.1.old).head? with
  | none => rfl
  | some h =>
    simp only [Option.bind_some, hl.tag]
    cases w.tag e d h with
    | none => rfl
    | some τ => rw [Option.map_some, retag_eq]; rfl
theorem Linked.read (r : Common G) (h : Rel ρ i u u' c a a') : w'.read π a' r = w.read π a r := by
  have key (n : ℕ) : (w'.runs[n]?).map (fun b => (b.party, b.dg.1, b.first, b.x)) =
      (w.runs[n]?).map fun b => (b.party, b.dg.1, b.first, b.x) := by
    rw [← List.getElem?_map, ← List.getElem?_map, hl.map _ fun c a a' t => by rw [t.same]]
  have run {β : Type} (f : Party G × Task G × (Field G → O) × FirstDraws G → β) (z : β) (o : Option ℕ) :
      (o.bind (w'.runs[·]?)).elim z (fun b => f (b.party, b.dg.1, b.first, b.x)) =
      (o.bind (w.runs[·]?)).elim z fun b => f (b.party, b.dg.1, b.first, b.x) := by
    cases o with
    | none => rfl
    | some n =>
      have := key n
      simp only [Option.bind_some]
      cases h1 : w.runs[n]? <;> cases h2 : w'.runs[n]? <;> simp_all
  have ex (P : Party G × Task G × (Field G → O) × FirstDraws G → Prop) (o : Option ℕ) :
      (∃ b ∈ o.bind (w'.runs[·]?), P (b.party, b.dg.1, b.first, b.x)) ↔
      ∃ b ∈ o.bind (w.runs[·]?), P (b.party, b.dg.1, b.first, b.x) := by
    have := run P False o
    cases h1 : o.bind (w.runs[·]?) <;> cases h2 : o.bind (w'.runs[·]?) <;> simp_all
  rw [h.same]
  unfold World.read
  refine if_congr (and_congr Iff.rfl (forall₂_congr fun j _ =>
    ex (fun y => y.1 = j ∧ y.2.1 = a.dg.1 ∧ ∀ e, r.body.ring (.line (.ua j e)) = y.2.2.1 (.line (.ua j e))) _)) ?_ rfl
  congr 2 <;> funext j
  · exact run (·.2.2.1) 0 _
  · exact run (·.2.2.2.w) 0 _
theorem Linked.admits {e r} (h : Rel ρ i u u' c a a') : w'.Admits c a' e r ↔ w.Admits c a e r := by
  simp only [World.Admits, h.seat, h.dg, hl.length, hl.tests]
theorem Linked.starts {j t} : w'.Starts ρ j t ↔ w.Starts ρ j t := by
  have := hl.map (fun a => decide (a.Leads ∧ a.dg.1.to.isSome)) fun c a a' t => by simp only [t.leads, t.dg]
  have e (l : List (Run G)) : l.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) =
    (l.map fun a => decide (a.Leads ∧ a.dg.1.to.isSome)).countP id := by rw [List.countP_map]; rfl
  simp only [World.Starts, hl.length, e, this]
end

variable (ρ i u u' U base coins) in
def Onward {β : Type} (r r' : β × World G × U.σ) : Prop :=
  r.1 = r'.1 ∧ Sim ρ i u u' U base coins r.2 r'.2 ∨ Lost ρ i u u' r.2.1 ∧ Lost ρ i u' u r'.2.1

variable (ρ i u u') in
structure Almost (c : ℕ) (w w' : World G) : Prop where
  (fours : w'.fours = w.fours) (passed : w'.passed = w.passed) (tags : w'.tags = w.tags.map (retag ρ i u u'))
  (length : w'.runs.length = w.runs.length) (there : c < w.runs.length)
  runs : ∀ n a, n ≠ c → w.runs[n]? = some a → ∃ a', w'.runs[n]? = some a' ∧ Rel ρ i u u' n a a'
theorem Linked.almost (hl : Linked ρ i u u' w w') (h : w.runs[c]? = some a) : Almost ρ i u u' c w w' :=
  ⟨hl.fours, hl.passed, hl.tags, hl.length, (List.getElem?_eq_some_iff.1 h).1, fun n a _ => hl.runs n a⟩
theorem Linked.push (hl : Linked ρ i u u' w w') (a : Run G) : Almost ρ i u u' w.runs.length (w.push a) (w'.push a) := by
  refine ⟨hl.fours, hl.passed, hl.tags, by simp [World.push, hl.length], by simp [World.push], fun n b hn h => ?_⟩
  have lt : n < w.runs.length := by
    have := (List.getElem?_eq_some_iff.1 h).1; simp [World.push] at this; omega
  simp only [World.push] at h ⊢
  rw [List.getElem?_append_left lt] at h
  rw [List.getElem?_append_left (hl.length ▸ lt)]
  exact hl.runs n b h
theorem Almost.put (h : Almost ρ i u u' c w w') (t : Rel ρ i u u' c a a') {τ τ' : List (Tag G)}
    (e : τ' = τ.map (retag ρ i u u')) : Linked ρ i u u' { w with runs := w.runs.set c a, tags := τ ++ w.tags }
      { w' with runs := w'.runs.set c a', tags := τ' ++ w'.tags } := by
  refine ⟨h.fours, h.passed, by simp only [e, h.tags, List.map_append], by simp [h.length], fun n b hb => ?_⟩
  by_cases hn : n = c
  · subst hn
    simp only [List.getElem?_set_self h.there, Option.some.injEq] at hb
    exact ⟨a', List.getElem?_set_self (h.length ▸ h.there), hb ▸ t⟩
  · simp only [List.getElem?_set_ne (Ne.symm hn)] at hb ⊢
    exact h.runs n b hn hb
theorem Linked.drop (hl : Linked ρ i u u' w w') (h : w.runs[c]? = some a) (h' : w'.runs[c]? = some a') :
    Linked ρ i u u' (w.drop c a) (w'.drop c a') := (hl.almost h).put (hl.rel h h').drop (τ := []) rfl
end Moulin.Engine.Redraw
