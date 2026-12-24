import PackedResponses.Witness.Rows
/-! # Runs of the game with seeds and openings -/
set_option synthInstance.maxSize 2048
set_option linter.unusedSimpArgs false
noncomputable section
namespace PackedResponses.Witness
open Classical Finset Common
open scoped ENNReal

section
variable {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L) {m : ℕ} (st : Fin m ≃ G.St) (y : Fin m → Pair)
theorem serve_open (t : Fin m) (k) (O) : (Prog.ask (Sum.inr t) k : Opener L m α).serve (opening G st y) O =
    (k (y t)).serve (opening G st y) (insert t O) := rfl
theorem serve_resp (x i k O) (h : ∃ t ∈ O, (st t).1 = (i, L.cls x i)) :
    (Prog.ask (Sum.inl (Sum.inl (Call.respond x i))) k : Opener L m α).serve (opening G st y) O =
    Prog.ask (Sum.inl (Call.respond x i)) fun r => (k r).serve (opening G st y) O := by
  simp only [Prog.serve, opening, if_pos h]; rfl
theorem serve_shut (x i k O) (h : ¬ ∃ t ∈ O, (st t).1 = (i, L.cls x i)) :
    (Prog.ask (Sum.inl (Sum.inl (Call.respond x i))) k : Opener L m α).serve (opening G st y) O =
    (k none).serve (opening G st y) O := by
  simp only [Prog.serve, opening, if_neg h]; rfl
end
variable {m : ℕ} (st : Fin m ≃ set7.St)
def no (i : Fin 7) (h : (i, ()) ∈ set7.St) : Fin m := st.symm ⟨(i, ()), h⟩
/-- Four responses, after the given openings. -/
def four : Opener lab7 m (List Bool) :=
  .ask (.inl (.inl (.respond () 3))) fun a => .ask (.inl (.inl (.respond () 4))) fun b =>
  .ask (.inl (.inl (.respond () 5))) fun c => .ask (.inl (.inl (.respond () 6))) fun d =>
  .ret [Option.isSome a, Option.isSome b, Option.isSome c, Option.isSome d]
def run : Opener lab7 m (List Bool) :=
  .ask (.inr (no st 3 (by decide))) fun _ => .ask (.inr (no st 4 (by decide))) fun _ =>
  .ask (.inr (no st 5 (by decide))) fun _ => .ask (.inr (no st 6 (by decide))) fun _ => four
theorem counts : (run st).Calls (Sum.elim Sum.isRight fun _ => false) 0 ∧ (run st).Calls Sum.isRight 4 := by
  simp [run, four, Prog.Calls]
theorem has (i h) (O : Finset (Fin m)) (hO : no st i h ∈ O) : ∃ t ∈ O, (st t).1 = (i, lab7.cls () i) :=
  ⟨_, hO, by simp [no]⟩
/-- **The protocol of Joined runs.** Four openings and four responses, with no call of the oracle, all pass. -/
theorem joinedRuns (s share d) : ((run st).Calls (Sum.elim Sum.isRight fun _ => false) 0 ∧ (run st).Calls Sum.isRight 4) ∧
    protocol set7 s share st d (run st) = pure [true, true, true, true] := by
  refine ⟨counts st, ?_⟩
  have p : set7.Passes [] (.respond () 3) ∧ set7.Passes [((), 3)] (.respond () 4) ∧ set7.Passes [((), 4), ((), 3)] (.respond () 5) ∧
      set7.Passes [((), 5), ((), 4), ((), 3)] (.respond () 6) := by
    simp only [Setting.Passes, Labels.Ok]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  refine (congrArg _ (funext fun z => ?_)).trans (PMF.bind_const _ _)
  rw [opened, run, serve_open, serve_open, serve_open, serve_open, four,
    serve_resp _ _ _ _ _ _ _ (has st 3 (by decide) _ (by simp))]
  simp only [serve_resp _ _ _ _ _ _ _ (has st 4 (by decide) _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))),
    serve_resp _ _ _ _ _ _ _ (has st 5 (by decide) _ (mem_insert_of_mem (mem_insert_self _ _))),
    serve_resp _ _ _ _ _ _ _ (has st 6 (by decide) _ (mem_insert_self _ _))]
  simp only [lawWith_map, lawWith, Setting.seededHost, if_pos p.1, if_pos p.2.1, if_pos p.2.2.1, if_pos p.2.2.2, Proof.pure_eq,
    PMF.pure_bind, Prog.serve, PMF.pure_map, PMF.monad_map_eq_map, Option.isSome_some]
/-- **Control:** with no opening no state responds. -/
theorem unopened (s share d) : protocol set7 s share st d four = pure [false, false, false, false] := by
  refine (congrArg _ (funext fun z => ?_)).trans (PMF.bind_const _ _)
  rw [opened, four]
  simp only [serve_shut _ _ _ _ _ _ (∅ : Finset (Fin m)) (by simp)]
  simp only [lawWith_map, lawWith, Proof.pure_eq, Prog.serve, PMF.pure_map, PMF.monad_map_eq_map, Option.isSome_none]
section
variable {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L)
/-- **The oracle is the one under the honest streams:** a call on a true seed returns the piece, the lasting mask or the cover. -/
theorem tied (K : Secrets L) (w : Streams L × Tables L) (log : Log L) (U : ρ.Sets) (hU : G.C ⊆ U.1) (i l g : P) (n : L.Cls) (ν : L.Mask) (x : L.Lab)
    (hl : l ∉ G.C) (hg : g ∉ G.C) :
    G.seededHost K w (.inr (.inr (w.2.1 (.inr U), U, .inl (i, n)))) log = pure ((G.mix (w.2.streams w.1)).piece i n U, log) ∧
    G.seededHost K w (.inr (.inr (w.2.1 (.inr U), U, .inr ν))) log = pure ((G.mix (w.2.streams w.1)).lasting ν U, log) ∧
    G.seededHost K w (.inr (.inl (w.2.1 (.inl (x, l, g)), x, l, g))) log = pure ((G.mix (w.2.streams w.1)).cover x l g, log) := by
  simp only [Setting.seededHost, Setting.mix, Streams.piece, Streams.lasting, Streams.cover, if_pos hU, if_pos (And.intro hl hg), Tables.streams,
    and_self]
/-- **An opening shows the nonce** with the law of the kept draw. -/
theorem sees (s share) {m : ℕ} (st : Fin m ≃ G.St) (d : Fin m → Draw) (t : Fin m) (ν : Draw → PMF Pair) :
    simulation G s share st d (.ask (.inr t) .ret) ν = (each m fun t => kept (ν (d t)) (d t).g).map (· t) := by
  rw [Proof.simulation_eq]
  refine (congrArg _ (funext fun φ => (congrArg _ (funext fun r => ?_)).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  rw [PMF.map_bind, PMF.map]
  refine congrArg _ (funext fun y => ?_)
  simp only [lawWith, Proof.whole, under, opening, lawWith_pure, PMF.pure_map, PMF.pure_bind, Function.comp]
end
/-- **All premises of Joined are met together** at the row for 7 of 10. -/
theorem joinedMet (s : Vec 5 ℤ) : ∃ (m : ℕ) (_ : Fin m ≃ set7.St) (d : Fin m → Draw) (share : _), m = 4 ∧ (∀ t, (d t).Fits row7.p₁ 1) ∧
    set7.Shares ⟨s, share, 0⟩ :=
  ⟨_, (Fintype.equivFin _).symm, fun _ => _, _, by decide, fun _ => rowsFit.2.2.1, (release s 0).1⟩
end PackedResponses.Witness
