import MoulinHelped.Witness.PackedControls.Spec
noncomputable section
namespace MoulinHelped.Packed.Ablation
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup}

theorem showsF_true {β : Type} (t : Task G) (i : Party G) (r₃ : Broadcast G) (F : Program Affine β) :
    ∀ n seen u, showsF t i true r₃ F n seen u = openings t i r₃ F n seen u := by
  induction F with
  | step cl k ih => intro n seen u; simp only [showsF, openings, ih]; rfl
  | done b => intro n seen u; rfl
  | fail => intro n seen u; rfl

theorem engineF_true (t : Task G) (i : Party G) : engineF t i true true = engine t i := by
  simp only [engineF, engine, lastF, showsF_true]
  rfl

theorem take_none (a : PrepRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G)
    (hk : a.wait = some k) (hb : ∃ s b, a.log.head? = some (s, b) ∧ s.echo = ∅ ∧ s.lists = false ∧ s.spread = false) :
    a.take tags apart r p = some (.inr (k r r.list)) := by
  obtain ⟨s, b, hb, he, hl, hs⟩ := hb
  simp [Run.take, hk, hb, he, hl, hs]
  rfl

theorem elim_min' {α β : Type} [LinearOrder α] {S : Finset α} {j : α} (h : j ∈ S) (x : β) (f : α → β) :
    ∃ m, Option.elim S.min x f = f m := by
  obtain ⟨m, hm⟩ := Finset.min_of_mem h
  exact ⟨m, by rw [hm]; rfl⟩

theorem take_holder (a : PrepRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G)
    (j : Party G) (hk : a.wait = some k) (hb : ∃ s b, a.log.head? = some (s, b) ∧ s.echo = a.transcript.task.parties ∧ s.lists = false)
    (hj : j ∈ a.transcript.task.parties \ G.corrupt) (hja : j ≠ a.party) (ht : ∀ τ ∈ tags, τ.1 = j → τ.2.1 ≠ a.transcript) :
    ∃ j', a.take tags apart r p = some (.inl (.complaint j')) := by
  obtain ⟨s, b, hb, he, hl⟩ := hb
  rw [mem_sdiff] at hj
  simp [Run.take, hk, hb, he, hl]
  refine elim_min' (j := j) ?_ _ _
  simp only [mem_filter, mem_erase]
  exact ⟨⟨hja, hj.1⟩, .inr ⟨hj.2, .inr fun a1 a2 b h1 h2 h3 _ => ht (a1, a2, b) h1 h2 h3⟩⟩

theorem showsF_last (t : Task G) (i : Party G) (echoed : Bool) (r₃ : Broadcast G) (cl : List (Relation Affine))
    (k : List (Moulin.Fp × Affine) → Program Affine Coins) (n : ℕ) (seen : List SlotRelation) (u : MoulinMajority.Vals) (hn : 11 ≤ n) :
    ∃ m k', showsF t i echoed r₃ (.step cl k) n seen u = .send m k' ∧
      m.echo = (if echoed then echo t i else ∅) ∧ m.lists = false ∧ m.spread = false := by
  rw [showsF, if_neg (by omega)]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem heldEcho : HeldEcho := ⟨fun _ => engineF_true, fun _ => showsF_last, fun _ => take_none, fun _ => take_holder⟩

theorem lastF_leaver (t : Task G) (i : Party G) (κ : PrepResult G) (hi : i ∉ t.holders) :
    lastF t i true κ = .send { echo := echo t i, step := .commit } (fun _ _ => .fail) ∧
    lastF t i false κ = .send { echo := echo t i, step := .commit } (fun _ _ => .done κ) := by
  refine ⟨?_, rfl⟩
  show PartySteps.bind (.send _ fun r l => .done (r, l)) _ = _
  simp only [PartySteps.bind]
  congr
  funext r l
  show PartySteps.bind (require (i ∈ t.holders)) _ = _
  simp [require, hi, PartySteps.bind]

theorem leaverPass : LeaverPass := fun _ t i κ hi => lastF_leaver t i κ hi
end MoulinHelped.Packed.Ablation
