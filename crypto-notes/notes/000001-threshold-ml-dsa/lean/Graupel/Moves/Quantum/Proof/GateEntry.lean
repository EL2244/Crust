import Graupel.Moves.Quantum.Proof.GateCalm
import Graupel.Moves.Quantum.Proof.ToolServed
/-! # Across resharing: into the games with calls that keep the state, and from the gate to the box on commitments -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Entry
open scoped ENNReal
variable {Q μ α : Type} {R : Q → Type} {E : Evaluator} {L : Line}

theorem sim_same {H : (x : Q) → μ → PMF (R x × μ)} (p : Prog Q R α) : (simJudge H H).Still (fun _ w => w.1 = w.2) 0 p p := by
  rintro _ ⟨t, _⟩ ⟨⟩
  exact Sim.same _ fun _ _ => ⟨rfl, rfl⟩
theorem wins_ne_top (p : PMF α) (f : α → Bool) : avg p (fun a => indB (f a)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans (Hops.Tool.Hyb.avg_const _ 1).le)
theorem marking_hasty {m : Memory E L} {x : Call E L} (h : Hasty m x) (r a) : marking r x a = r := by
  obtain ⟨_, _, _, _, _, rfl, -⟩ := h; rfl
/-- A read of coins that comes too early loses the classical game. -/
theorem calmed : Calmed := fun L S E F rel B _ => by
  show Gates.real.chance ((Wide.gated L S F rel).run B) ≤ _
  let ν := laws (fun _ : Gate.Edge => unif Key) fun _ : Digest × Party × Key × Attempt => unif Opener
  let h := Gates.realHost (V := Two (fun _ : Gate.Edge => Key) fun _ : Digest × Party × Key × Attempt => Opener)
    (fun e => call (Sum.inl e)) fun z => call (Sum.inr z)
  let fin (b : Bool) (s : Gate.Record × (Gate.Edge → Option Key)) := b && @decide (¬ s.1.bad) (propDecidable _)
  rw [Wide.gated, gated, Served.vault_ruled, Served.vault_steady, Gates.real, Hop.box, chance_joint ν _ h _ fin, chance_joint ν _ h _ fin]
  refine ENNReal.toReal_mono (wins_ne_top _ _) ?_
  let H := joint (Table'.law (L := L)) ν h
  refine Served.vault_sim S rel (H := H) (H' := H) (fin := fun b t => indB (fin b t.2.1)) (fin' := fun b t => indB (fin b t.2.1))
    (Rel := fun _ _ _ _ U U' w => U = U' ∧ w.1 = w.2) (Lost := fun m _ _ => m.bad) ?_
    ⟨fun _ x m s t d r q => step_bad (lawWith_leaves (serve_step _ _ x m s) t r q) d, fun _ _ _ _ d _ _ => d, fun _ _ _ _ d _ _ => d,
      fun _ _ _ _ => id, fun o m _ _ d => by simp [fin, Memory.Clean, d, indB]⟩
    (I := fun w => w.1 = w.2) (fun _ => sim_same _) (fun _ _ _ e => ⟨rfl, e⟩) B rfl
  have same {α : Type} (p : Prog _ (RL L) α) (U U' : Given L) : (simJudge H H).Still (fun _ w => U = U' ∧ w.1 = w.2) 0 p p :=
    fun k w r => Judge.mono _ (sim_same p k w r.2) fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ _ => same _ _ _, fun _ _ _ _ _ _ => same _ _ _, ?_, fun _ _ _ _ _ _ _ _ _ _ => id,
    fun _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ _ _ w r => by simp only [Ordered, r.2, le_refl]⟩
  rintro x - b κ ρ m U _ w - - ⟨rfl, e⟩
  by_cases c : Hasty m x
  · exact Sim.all fun a q _ _ => .inl (lawWith_leaves (hasty_bad _ _ U c) _ a q)
  · rw [ruled, serve_calm _ _ U (fun _ _ _ => rfl) c]
    exact Judge.mono _ (sim_same _ 0 w e) fun _ _ _ q => .inr ⟨q.1 ▸ rfl, q.1 ▸ rfl, q.1 ▸ rfl, q.2⟩
variable (S : Source) (F : Primitives E) (rel : Bool)
theorem entry_steps : Served.Steps F j (fun z => table (.top z)) (fun z => table (.deal z)) (ruled plain fun _ => plainly) (fun _ => True)
    (fun z => box (.ora (.inl z))) (fun z => table (.deal z)) (ruled sealing fun _ => plainly) (fun _ => True) (fun _ => Entry.Joint (L := L) F)
    (fun _ _ _ => False) (Ordered (fun b _ => indB b) fun b _ => indB b) 0 fun _ => 0 := by
  have old := Entry.steps (L := L) F
  refine ⟨old.less, old.up, old.cell, ?_, old.stored, old.put, old.change, old.fin⟩
  rintro x - b κ ρ m U ⟨s, _⟩ w e - ⟨rfl, t, early, l⟩
  by_cases c : Hasty m x
  · obtain ⟨a, q⟩ := serve_hasty (setting F κ) c
    rw [ruled, ruled, q, q]
    exact j.ret (.inr ⟨rfl, rfl, rfl, by rwa [marking_hasty c], early, l⟩)
  rw [ruled, ruled, serve_calm _ _ U (fun _ _ _ => rfl) c, serve_calm _ _ (s, U) (fun _ _ _ => rfl) c]
  have early' : Leaves (fun a => ¬ b → Early a.2.1) ((plain (setting F κ) (κ, ρ.2.share)).serve (setting F κ) x (m, U)) := by
    cases b
    exacts [leaves_weak (serve_early _ _ (e.resolve_left nofun) (early nofun) U) fun _ h _ => h,
      leaves_weak (leaves_true _) fun _ _ c => absurd rfl c]
  exact j.mono (leaves_post (j_serve (κ, ρ.2.share) x (fun _ _ _ _ _ q => by_contra fun n => c ⟨_, _, _, _, _, q, fun a => n a.2⟩) l)
      (leaves_and (serve_step _ _ x m U) (leaves_and (t.serve _ _ x U) early')))
    fun _ _ _ r => .inr ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.1.2.1, r.1.2.2, r.2.2.2.2 r.1.1⟩
theorem gate_entry (n : ∀ c : L.Place, 0 < L.t c) (B : Asker L S E) :
    Gates.late.chance ((gated L S F rel).run B) ≤ (Commit.real _).chance ((committed L S F rel).run B) := by
  rw [gated, committed, Served.vault_steady, Served.vault_steady, Gates.late, Hop.box,
    chance_joint (fun _ : Gate.Cell => unif Opener) _ (Gates.lateHost call) .start fun b _ => b && @decide True (propDecidable _), Commit.real,
    chance_joint (laws Falls.Wide.Entry.S.νO fun _ => unif (Commit.Value Falls.Wide.Entry.S)) _ (Commit.realHost Falls.Wide.Entry.S)
      (fun _ => .new) fun b _ => b]
  refine ENNReal.toReal_mono (wins_ne_top _ _) ?_
  let P₀ : Setting E := ⟨F, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩
  have := Served.vault_sim S rel (ν := Table'.law) (ν' := Table'.law) (s₀ := fun _ => none) (s₀' := (.start, fun _ => none))
    (entry_steps F) .never (I := Link P₀ .start .start) st_up (fun _ _ _ l => ⟨rfl, tied_start, fun _ => early_start n, l.early (early_start n)⟩) B
    (t := (fun _ => none, .start, fun _ => none)) (t' := (fun _ => none, fun _ => .new, fun _ => none))
    ⟨good_start n, rfl, fun z _ => by cases z <;> rfl, fun p k o => (unowned (early_start n) p k o).elim, fun _ c => absurd rfl c,
      fun _ _ _ _ => rfl⟩
  simp only [decide_true, Bool.and_true]
  exact this
end Graupel.Reshare.Moves.Wide.Steady
