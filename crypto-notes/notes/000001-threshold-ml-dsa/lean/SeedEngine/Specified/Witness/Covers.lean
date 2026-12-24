import SeedEngine.Specified.Proof.ClockCovers
import SeedEngine.Specified.Witness.RealSalts
/-! # The engine as specified: the call for time needs both stages

A start reads its MACs under the name that it forms, so they are due only after the step. A test of Verdict ends the run, so its streams are due
only before the step. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Setting Keyed.Proof

section General
variable {Q α : Type} {R : Q → Type}

theorem logged_keeps (inh : ∀ x, Nonempty (R x)) {P : α × List Q → Prop} (p : Prog Q R α) (l : List Q)
    (h : Common.Leaves P (p.serve (fun y l => (·, y :: l) <$> (call y : Prog Q R _)) l)) : ∃ r, P r ∧ l ⊆ r.2 := by
  induction p generalizing l with
  | ret a => exact ⟨_, h, List.Subset.refl _⟩
  | draw d k ih => obtain ⟨b, -⟩ := d.support_nonempty; exact ih b l (h b)
  | ask x k ih =>
    obtain ⟨b⟩ := inh x
    obtain ⟨r, a, e⟩ := ih b (x :: l) (h b)
    exact ⟨r, a, fun _ m => e (List.mem_cons_of_mem _ m)⟩

/-- A mark that no list of calls holds marks no call. -/
theorem logged_none (inh : ∀ x, Nonempty (R x)) {o : Q → Bool} (p : Prog Q R α) (l : List Q)
    (h : Common.Leaves (fun r => ∀ y ∈ r.2, o y = false) (p.serve (fun y l => (·, y :: l) <$> (call y : Prog Q R _)) l)) :
    p.Calls o 0 := by
  induction p generalizing l with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b l (h b)
  | ask x k ih =>
    obtain ⟨b⟩ := inh x
    obtain ⟨r, a, e⟩ := logged_keeps inh (k b) (x :: l) (h b)
    have n : o x = false := a x (e List.mem_cons_self)
    exact ⟨by simp [n], fun b => by simpa using ih b (x :: l) (h b)⟩
end General

variable {G : Setting} [G.Chosen]

theorem ask_inh : ∀ y : G.Ask, Nonempty (Ask.Ans G y)
  | .inl z => hash_inh z
  | .inr y => Use.some G y.2.2

omit [G.Chosen] in
/-- A holder that has a key under a wanted label reads. -/
theorem reading_reads {β : Type} {j : G.H} {P : G.Program} {p : G.Use → Prop} {u : G.Use} (a : Has j u.key) (b : p u)
    (f : G.Table → G.Asking β) : ¬ (reading j P p >>= f).Calls Sum.isRight 0 := by
  unfold reading
  cases e : (univ.filter fun u => Has j u.key ∧ p u).toList with
  | nil => exact absurd (mem_toList.2 (mem_filter.2 ⟨mem_univ u, a, b⟩)) (e ▸ List.not_mem_nil)
  | cons v l => exact fun h => absurd h.1 (show ¬ 1 ≤ 0 by decide)

/-- The claim `TimeCovers` on reads with one stage only: the stage after the step if `after` is true, and else the stage before it. -/
def CoversAt (after : Bool) : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (I : Intake G) (c : G.Call) (s : G.Real),
  Common.Leaves (fun r => ∀ j P u, .inr (j, P, u) ∈ r.2 →
      (∃ n t, realStage (if after then r.1.2 else s) j n = some t ∧ t.prog = P ∧ t.Due j u) ∨
      ∃ n late rid U, c = .peek j n late ∧ s.joined j n = some (P, rid) ∧ u = .seed rid U ∧ Has j u.key)
    ((taking X I c s).serve (fun y l => (·, y :: l) <$> (call y : G.Asking _)) [])

/-- **Control: the stage before a step does not suffice.** A start reads MACs, and no run goes on before it. -/
theorem coversBefore_fails : ¬ CoversAt false := fun h => by
  let a : realG.Dg := Classical.arbitrary _
  let s : realG.Real := { Real.first (Classical.arbitrary _) with salt := fun _ => some a }
  have z := logged_none ask_inh (o := Sum.isRight) _ _ (Ends.mono
    (h realG realX ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ (.start (1 : Fin 3) a ()) s) fun r e y hy => by
      rcases y with z | ⟨j, P, u⟩
      · rfl
      · rcases e j P u hy with ⟨n, t, k, -⟩ | ⟨n, late, rid, U, k, -⟩ <;> cases k)
  have fit : Request.Fits (G := realG) ⟨realProg, fun _ => a, fun _ c => c.elim⟩ (1 : Fin 3) (s.salt (1 : Fin 3)) ()
      (fun g k o => (s.memory (1 : Fin 3) g k o).bind (·.address)) (s.stood (1 : Fin 3)) :=
    ⟨mem_univ _, rfl, trivial, fun _ l => Empty.elim l, fun _ c => Empty.elim c, fun _ c => Empty.elim c⟩
  have px : realX.parse a = some ⟨realProg, fun _ => a, fun _ c => c.elim⟩ := rfl
  simp only [taking, asks, engine, px, if_pos fit] at z
  exact reading_reads (G := realG) (u := .join a (1 : Fin 3) (2 : Fin 3)) ⟨by simp, by simp⟩ ⟨_, rfl⟩ _ (z.2 a)

/-- **Control: the stage after a step does not suffice.** A test of Verdict reads seeds, and no run goes on after it. -/
theorem coversAfter_fails : ¬ CoversAt true := fun h => by
  let a : realG.Dg := Classical.arbitrary _
  let L : realG.Live := ⟨⟨realProg, fun _ => a, fun _ c => c.elim⟩, (), fun _ c => c.elim, fun _ c => c.elim, fun _ c => c.elim,
    ⟨a, []⟩, 0, fun p => p.elim⟩
  let s : realG.Real := { Real.first (Classical.arbitrary _) with runs := put (fun _ _ => .unused) (1 : Fin 3) 0 (.live L) }
  have hL : s.runs (1 : Fin 3) 0 = .live L := by simp only [s, put_apply, and_self, if_true]
  have ended : Common.Leaves (fun r => ∀ j n, realStage r.2 j n = none)
      (taking realX ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ (.verdict (1 : Fin 3) 0 0) s) := by
    simp only [taking, asks, hL]
    refine Ends.seq _ fun t => Ends.via ?_ _
    have hL' : (s.on t).runs (1 : Fin 3) 0 = .live L := hL
    simp only [engine, hL']
    split_ifs <;> refine Ends.pure fun j n => ?_ <;> simp only [realStage, Real.on, s, put_apply] <;> split_ifs <;> rfl
  have z := logged_none ask_inh (o := Sum.isRight) _ _ (Ends.mono (Ends.and
    (h realG realX ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ (.verdict (1 : Fin 3) 0 0) s) (Proof.noted_served ended _ _)) fun r e y hy => by
      rcases y with z | ⟨j, P, u⟩
      · rfl
      · rcases e.1 j P u hy with ⟨n, t, k, -⟩ | ⟨n, late, rid, U, k, -⟩
        · cases (e.2 j n).symm.trans k
        · cases k)
  simp only [taking, asks, hL] at z
  have w : L.Wants (.seed a realG.plus) := Eq.refl a
  exact reading_reads (G := realG) (u := .seed a realG.plus) (show (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) by decide) w _ z

end SeedEngine.Specified.Witness
