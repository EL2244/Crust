import Refine.SeedEngine.Statement.Apart
import Refine.SeedEngine.Proof.Honest
/-! # The blinds of a ring hold one value in all slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LinkRun
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Proof.Whole
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {x : ℕ → Party} {c : Coordinator}

/-- All targets of a run hold one name. -/
theorem one_name (h : Going aes P k T x c) : ∃ id, ∀ j ∈ allTargets P, (x j).rid = id := by
  induction h with
  | join s q held x m y u h _ => exact ⟨rid q held, fun j hj => (joined (h j hj).1 (h j hj).2).2.2.2.1⟩
  | gift x c j b _ e ih =>
    refine ih.imp fun id h i hi => ?_
    by_cases c : i = j
    · subst c; rw [Function.update_self]; cases e <;> exact h i hi
    · rw [Function.update_of_ne c]; exact h i hi
  | settle x c j _ e ih =>
    have : (x j).settle.2 = (x j).form := by
      unfold Party.settle at e ⊢
      split
      · rfl
      · rename_i d; rw [if_neg d] at e; cases e
    rw [this]
    refine ih.imp fun id h i hi => ?_
    by_cases c : i = j
    · subst c; rw [Function.update_self]; exact h i hi
    · rw [Function.update_of_ne c]; exact h i hi
  | round x c z x' y m reply c' r _ e S hr _ took ih =>
    refine ih.imp fun id h j hj => ?_
    obtain ⟨b, a1, a2⟩ := S.round hj hr
    obtain ⟨-, -, -, parts, -, -, a3⟩ := Party.round_ok ((S.state j hj).1 ▸ S.plain) (by have := S.state j hj; rw [this.1]; omega) a1
    have t : (x' j).stage = .Sent ∧ (x' j).rid = id ∧ (x' j).plan = P := by
      rw [a2, a3]; exact ⟨rfl, (prepare_alike (e j hj).1).rid.trans (h j hj), (S.state j hj).1⟩
    obtain ⟨-, link, cs, i, -, -, e2⟩ := took_facts (t.2.2 ▸ S.plain.unguarded) t.1 (took j hj).1
    rw [e2]
    exact t.2.1

theorem _root_.Refine.SeedEngine.Batch.Proof.oneBlind_holds : OneBlind := by
  intro aes P k T c z x' m ok pl ap wi ⟨⟨x, go, e⟩, S⟩ cov f hf w hw
  have hP := S.plain
  obtain ⟨setup, seed, A⟩ := S.keys
  obtain ⟨id, hid⟩ := one_name go
  have card : P.terms.f.val < (members (preparers P)).card := by have := hP.parties.2.2.1; omega
  have val (v : ℕ) (hv : v < P.nodes.val.length) (r a) (o : (node P v).op = .Drawn r a) (u : (region P r.val).stream = .Blind) :
      T.values v = pieceSum aes P.terms setup seed id (region P r.val) (node P v) a.val := by
    have d := (drawShares_holds aes P setup seed k .Blind id (fun j => (z j).mem) hP A v hv r a o u).1 _ hP.preparers_lt
    have s := wi.shared v hv fun c => by have := (pl.sums v hv).2.2.1 c; rw [o] at this; cases this
    refine shares_unique hP card s (d.congr (fun j hj => ?_) rfl)
    have t := target_of hj
    have := (cov j t).points v
    rw [Party.withBlinds, (S.state j t).1, (prepare_alike (e j t).1).rid, hid j t] at this
    exact this (d.2.1 j hj).there
  obtain ⟨⟨lt, i', a', o', -, u, -⟩, i, o, more⟩ := ap.blinds f hf
  obtain ⟨r, o1, cp⟩ := more w hw
  rw [o] at o'
  cases o'
  obtain ⟨w1, w2, w3⟩ := (ok.blinds f hf).2.2 w (List.mem_cons_of_mem _ hw)
  obtain ⟨-, b2, b3⟩ := (ok.blinds f hf).2.2 f.blinds List.mem_cons_self
  obtain ⟨-, -, -, -, g1, g2, g3, -, g4, -⟩ := (ap.copies r.val (ap.wires _ w1 r _ o1).1 _ cp).1
  rw [val _ w1 r _ o1 (g3.trans u), val _ lt _ _ o u]
  simp only [pieceSum, overAll, w2, w3, b2, b3, g1, g2, g3, g4]

theorem _root_.Refine.SeedEngine.Batch.Proof.builtPasses_of (h : Build.LaidApart) : BuiltPasses := by
  intro b n hb P hP aes k T c z x' m wi be cov cl ti
  obtain ⟨ok, F, -⟩ := Build.finish_ok hb hP
  have pl := builtPlaced_holds b n hb P hP
  exact honestBatch_holds aes P k T c z x' m ok be.2.plain F pl (builtPanels_holds b n hb P hP) (builtDealing_holds b n hb P hP) wi
    (oneBlind_holds aes P k T c z x' m ok pl (h b n hb P hP) wi be cov) be cov cl ti

end Refine.SeedEngine.Batch.Proof.LinkRun
