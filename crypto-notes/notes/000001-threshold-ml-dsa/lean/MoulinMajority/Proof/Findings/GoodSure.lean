import MoulinMajority.Proof.Findings.Plan
noncomputable section
namespace MoulinMajority.Find
open Classical Finset
open Moulin (Fp)
variable {α β γ : Type} {v : Dealt}

def SureW (v : Dealt) (Q : β → Prop) : Program Affine β → Prop
  | .done b => Q b
  | .fail => False
  | .step c k => ∀ r : List (Fp × Affine), List.Forall₂ (MeetsAt v) c r →
      (∀ z ∈ c.zip r, z.1.mask = none → z.2.1 = z.1.truth v) → SureW v Q (k r)

theorem sure_of_sureW {Q : β → Prop} : ∀ {p : Program Affine β}, SureW v Q p → Sure v p
  | .done _, _ => trivial
  | .fail, h => h.elim
  | .step _ k, h => fun r h1 h2 => sure_of_sureW (p := k r) (h r h1 h2)

theorem SureW.mono {Q Q' : β → Prop} (hq : ∀ b, Q b → Q' b) : ∀ {p : Program Affine β}, SureW v Q p → SureW v Q' p
  | .done b, h => hq b h
  | .fail, h => h.elim
  | .step _ k, h => fun r h1 h2 => SureW.mono hq (p := k r) (h r h1 h2)

theorem SureW.bind {Q : α → Prop} {R : β → Prop} {f : α → Program Affine β} (hf : ∀ a, Q a → SureW v R (f a)) :
    ∀ {p : Program Affine α}, SureW v Q p → SureW v R (p >>= f)
  | .done a, h => hf a h
  | .fail, h => h.elim
  | .step _ k, h => fun r h1 h2 => SureW.bind hf (p := k r) (h r h1 h2)

theorem SureW.map {Q : α → Prop} {R : β → Prop} {f : α → β} (hf : ∀ a, Q a → R (f a)) {p : Program Affine α}
    (h : SureW v Q p) : SureW v R (f <$> p) :=
  SureW.bind (f := fun a => pure (f a)) (fun a ha => hf a ha) h

theorem SureW.pure' {R : β → Prop} {b : β} (h : R b) : SureW v R (pure b : Program Affine β) := h

theorem forall₂_append_split {R : α → β → Prop} : ∀ {l₁ l₂ : List α} {r : List β}, List.Forall₂ R (l₁ ++ l₂) r →
    List.Forall₂ R l₁ (r.take l₁.length) ∧ List.Forall₂ R l₂ (r.drop l₁.length)
  | [], _, _, h => ⟨by simp, by simpa using h⟩
  | _ :: _, _, _ :: _, .cons h hs => by
    obtain ⟨a, b⟩ := forall₂_append_split hs
    exact ⟨by simpa using List.Forall₂.cons h a, by simpa using b⟩

theorem zip_append_split {l₁ l₂ : List α} {r : List β} (hl : l₁.length ≤ r.length) {z : α × β}
    (hz : z ∈ l₁.zip (r.take l₁.length) ∨ z ∈ l₂.zip (r.drop l₁.length)) : z ∈ (l₁ ++ l₂).zip r := by
  have e : (l₁ ++ l₂).zip r = l₁.zip (r.take l₁.length) ++ l₂.zip (r.drop l₁.length) := by
    conv_lhs => rw [← List.take_append_drop l₁.length r]
    rw [List.zip_append (by simp; omega)]
  rw [e, List.mem_append]; exact hz

theorem SureW.par {Q : α → Prop} {Q' : β → Prop} : ∀ {p : Program Affine α} {q : Program Affine β}, SureW v Q p → SureW v Q' q →
    SureW v (fun ab => Q ab.1 ∧ Q' ab.2) (p.par q)
  | .done a, q, hp, hq => SureW.map (fun b hb => ⟨hp, hb⟩) hq
  | .fail, _, hp, _ => hp.elim
  | .step c k, .done b, hp, hq => SureW.map (Q := Q) (fun a ha => ⟨ha, hq⟩) (p := .step c k) hp
  | .step _ _, .fail, _, hq => hq.elim
  | .step c k, .step c' k', hp, hq => fun r h1 h2 => by
    obtain ⟨a1, a2⟩ := forall₂_append_split h1
    have hl : c.length ≤ r.length := by have := h1.length_eq; simp at this; omega
    exact SureW.par (hp _ a1 fun z hz => h2 z (zip_append_split hl (.inl hz)))
      (hq _ a2 fun z hz => h2 z (zip_append_split hl (.inr hz)))

theorem SureW.foldr : ∀ {ps : List (Program Affine α)} {Qs : List (α → Prop)}, List.Forall₂ (fun p Q => SureW v Q p) ps Qs →
    SureW v (fun l => List.Forall₂ (fun (Q : α → Prop) a => Q a) Qs l)
      (ps.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure []))
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, .cons h hs => SureW.map (fun _ hab => List.Forall₂.cons hab.1 hab.2) (SureW.par h (SureW.foldr hs))

theorem SureW.all [Zero α] {n : ℕ} {p : ℕ → Program Affine α} {Q : ℕ → α → Prop} (h : ∀ i < n, SureW v (Q i) (p i)) :
    SureW v (fun f => ∀ i < n, Q i (f i)) (MoulinMajority.all n p) := by
  unfold MoulinMajority.all
  refine SureW.map (Q := fun l => List.Forall₂ (fun (Q : α → Prop) a => Q a) ((List.range n).map Q) l) (fun l hl i hi => ?_)
    (SureW.foldr ?_)
  · have hlen := hl.length_eq
    simp only [List.length_map, List.length_range] at hlen
    have := List.forall₂_iff_get.1 hl
    have e := this.2 i (by simpa using hi) (by omega)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at e
    dsimp only
    rw [List.getD_eq_getElem _ _ (by omega)]; exact e
  · exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by simp at h1; simpa using h i h1⟩

def claimOf (mask : Option Bool) (p : Pairs Affine) (w : ℕ → Affine) (i : ℕ) : Relation Affine := ⟨p.map fun x => (x.1 i, x.2 i), w i, mask⟩

theorem sureW_claims {mask : Option Bool} {n : ℕ} {p : Pairs Affine} {w : ℕ → Affine} :
    SureW v (fun r : ℕ → Fp × Affine => ∀ i < n, MeetsAt v (claimOf mask p w i) (r i) ∧
      (mask = none → (r i).1 = (claimOf mask p w i).truth v)) (openRelations mask n p w) := by
  intro r h1 h2 i hi
  have hlen := h1.length_eq
  simp only [List.length_map, List.length_range] at hlen
  have e := (List.forall₂_iff_get.1 h1).2 i (by simpa using hi) (by omega)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at e
  dsimp only
  rw [List.getD_eq_getElem _ _ (by omega)]
  refine ⟨e, fun hm => ?_⟩
  set L := (List.range n).map (fun i => (⟨p.map fun x => (x.1 i, x.2 i), w i, mask⟩ : Relation Affine)) with hL
  have hi' : i < (L.zip r).length := by simp [hL]; omega
  have := h2 _ (List.mem_iff_getElem.2 ⟨i, hi', rfl⟩)
  simp only [hL, List.getElem_zip, List.getElem_map, List.getElem_range] at this
  exact this hm

theorem sureW_tell {n : ℕ} {p : Pairs Affine} {w : ℕ → Affine} :
    SureW v (fun y : ℕ → Fp => ∀ i < n, y i = (claimOf none p w i).truth v) (reveal n p w) :=
  SureW.map (fun _ hr i hi => (hr i hi).2 rfl) sureW_claims

theorem sureW_masked {kept : Bool} {n : ℕ} {p : Pairs Affine} {w : ℕ → Affine} :
    SureW v (fun y : ℕ → Affine => ∀ i < n, read v (y i) = (claimOf (some kept) p w i).truth v) (maskedOpen kept n p w) :=
  SureW.map (fun _ hr i hi => (hr i hi).1.2 (by simp [claimOf])) sureW_claims

theorem sureW_times {n : ℕ} {x y : ℕ → Affine} :
    SureW v (fun z : ℕ → Affine => ∀ i < n, read v (z i) = read v (x i) * read v (y i)) (mulShared n x y) :=
  SureW.mono (fun z hz i hi => by rw [hz i hi]; simp [claimOf, Relation.truth, onPoints, read]) sureW_masked

end MoulinMajority.Find
