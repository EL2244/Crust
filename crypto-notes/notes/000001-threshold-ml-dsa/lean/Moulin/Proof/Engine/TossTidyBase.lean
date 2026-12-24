import Moulin.Proof.Engine.RunCap
import Moulin.Proof.Engine.TossFix
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ : Rules G} {w w' : World G} {e e' : Echo} {d d' : Digest G} {a : Run G}

@[simp] theorem Digest.rid_fst (d : Digest G) : d.rid.1 = d.1 := rfl
@[simp] theorem Digest.getLast_rid (d : Digest G) : d.rid.2.getLast? = d.2.getLast? := by
  cases h : d.2.getLast? <;> simp [Digest.rid, h]
@[simp] theorem Digest.rid_rid (d : Digest G) : d.rid.rid = d.rid := by
  simp only [Digest.rid, Option.toList]; cases d.2.getLast? <;> rfl
theorem Digest.rid_eq_iff : d.rid = d'.rid ↔ d.1 = d'.1 ∧ d.2.getLast? = d'.2.getLast? := by
  constructor
  · intro h; exact ⟨by simpa using congrArg Prod.fst h, by rw [← Digest.getLast_rid d, h, Digest.getLast_rid]⟩
  · rintro ⟨h1, h2⟩; simp only [Digest.rid, h1, h2]
theorem Digest.rid_cons (t : Task G) (r : Common G) (l : List (Common G)) (hl : l ≠ []) :
    Digest.rid (t, r :: l) = Digest.rid (t, l) := by
  simp only [Digest.rid, List.getLast?_cons, Option.getD]
  cases h : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) hl
  | some x => rfl
theorem Digest.rid_one {d : Digest G} (h : d.2.length = 1) : d.rid = d := by
  obtain ⟨t, l⟩ := d
  match l, h with
  | [x], _ => rfl
theorem getLast_of_suffix {α : Type} {l l' : List α} (h : l <:+ l') (hl : l ≠ []) : l'.getLast? = l.getLast? := by
  obtain ⟨pre, rfl⟩ := h
  exact List.getLast?_append_of_ne_nil pre hl

theorem honest_of_card {P Q : Finset (Party G)} {n : ℕ} (hP : P ⊆ Q) (hc : #(Q ∩ G.C) < n) (hn : n ≤ #P) :
    (P \ G.C).Nonempty := by
  rw [← Finset.card_pos]
  have h1 := Finset.card_sdiff_add_card_inter P G.C
  have h2 : #(P ∩ G.C) ≤ #(Q ∩ G.C) := Finset.card_le_card (Finset.inter_subset_inter_right hP)
  omega
theorem Task.old_honest (hG : G.Ok) {t : Task G} (ht : t.Ok) : (t.old \ G.C).Nonempty := honest_old hG ht
theorem Task.new_honest (hG : G.Ok) {t : Task G} (ht : t.Ok) (hs : t.to.isSome) : (t.new \ G.C).Nonempty := by
  obtain ⟨ρ', hρ⟩ := Option.isSome_iff_exists.1 hs
  have := ht.1 ρ' (by simp [hρ])
  simp only [Task.new, hρ, Option.elim]
  exact honest_of_card (subset_refl _) (hG.2 ρ').2.2.2.1 this
theorem Echo.pieces_subset (he : e ≠ .final) (t : Task G) : e.pieces t ⊆ e.senders t := by
  cases e <;> simp [Echo.pieces, Echo.senders] at he ⊢

theorem World.Sane.of_tags {ρ : Rules G} (h : w.Sane ρ) (hr : w'.runs = w.runs) (hp : w'.passed = w.passed)
    (ht : ∀ τ ∈ w'.tags, ∃ τ₀ ∈ w.tags, τ₀.party = τ.party ∧ τ₀.dg = τ.dg) : w'.Sane ρ where
  length := hr ▸ h.length
  seat := hr ▸ h.seat
  cap := hr ▸ h.cap
  nonce := hr ▸ h.nonce
  kept := hr ▸ h.kept
  passed := by rw [hp, hr]; exact h.passed
  tags τ hτ := by
    obtain ⟨τ₀, h0, hs, hd⟩ := ht τ hτ
    obtain ⟨b, hb, h1⟩ := h.tags τ₀ h0
    exact ⟨b, hr ▸ hb, hs ▸ hd ▸ h1⟩
theorem World.Tidy.of_map {f : Tag G → Tag G} (h : w.Tidy ρ) (hr : w'.runs = w.runs) (hS : w'.Sane ρ)
    (ht : w'.tags = w.tags.map f) (hf : ∀ τ, (f τ).party = τ.party ∧ (f τ).echo = τ.echo ∧ (f τ).dg = τ.dg) : w'.Tidy ρ := by
  have tag : ∀ e d j, (w'.tag e d j).isSome = (w.tag e d j).isSome := fun e d j => by
    rw [World.tag_map ht hf, Option.isSome_map]
  have near : ∀ e d j, (w'.nearTag e d j).isSome = (w.nearTag e d j).isSome := fun e d j => by
    rw [World.nearTag_map ht hf, Option.isSome_map]
  have tagged : ∀ i e d, w'.Tests i e d ↔ w.Tests i e d := fun i e d => by
    simp only [World.Tests, World.Tagged, World.NearTagged, tag, near]
  have mem : ∀ τ ∈ w'.tags, ∃ τ₀ ∈ w.tags, τ₀.party = τ.party ∧ τ₀.echo = τ.echo ∧ τ₀.dg = τ.dg := fun τ hτ => by
    rw [ht, List.mem_map] at hτ
    obtain ⟨τ₀, h0, rfl⟩ := hτ
    exact ⟨τ₀, h0, (hf τ₀).1.symm, (hf τ₀).2.1.symm, (hf τ₀).2.2.symm⟩
  refine ⟨h.ok, hS, fun a ha e k hw => ?_, fun a ha hl => ?_, fun τ hτ he => ?_, fun τ hτ τ' hτ' he hs hec hd => ?_⟩
  · obtain ⟨left, hl, hW, h4, hT, hS⟩ := h.waits a (hr ▸ ha) e k hw
    refine ⟨left, hl, hW, h4, fun τ hτ hs hd => ?_, fun e' he' hs => (tag _ _ _).trans (hS e' he' hs)⟩
    obtain ⟨τ₀, h0, h1, h2, h3⟩ := mem τ hτ
    rw [← h2]; exact hT τ₀ h0 (h1.trans hs) (h3 ▸ hd)
  · exact (tagged _ _ _).2 (h.late a (hr ▸ ha) hl)
  · obtain ⟨τ₀, h0, -, h2, h3⟩ := mem τ hτ
    rw [← h2, ← h3]; exact h.length τ₀ h0 (h2 ▸ he)
  · obtain ⟨τ₀, h0, h1, h2, h3⟩ := mem τ hτ
    obtain ⟨τ₀', h0', h1', h2', h3'⟩ := mem τ' hτ'
    rw [← h3, ← h3']
    exact h.once τ₀ h0 τ₀' h0' (h2 ▸ he) (h1.trans (hs.trans h1'.symm)) (h2.trans (hec.trans h2'.symm))
      (h3 ▸ h3' ▸ hd)
theorem World.Tidy.fix (h : w.Tidy ρ) (e : Echo) (d : Digest G) (v : Val G) : (w.fix e d v).Tidy ρ :=
  h.of_map (f := fun τ => if τ.echo = e ∧ τ.dg = d then { τ with coin := v.1 } else τ) rfl
    (h.sane.of_tags rfl rfl fun τ hτ => by
      obtain ⟨τ₀, h0, rfl⟩ := List.mem_map.1 hτ
      exact ⟨τ₀, h0, by split <;> rfl, by split <;> rfl⟩) rfl
    fun τ => by split <;> exact ⟨rfl, rfl, rfl⟩
theorem tidy_empty (h : ρ.Ok) : (World.empty : World G).Tidy ρ where
  ok := h
  sane := sane_empty
  waits a ha := by simp [World.empty] at ha
  late a ha := by simp [World.empty] at ha
  length τ hτ := by simp [World.empty] at hτ
  once τ hτ := by simp [World.empty] at hτ
end Moulin.Engine
