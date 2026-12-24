import Refine.SeedEngineFirm.Proof.HonestSearch.Start
import Refine.SeedEngineFirm.Proof.HonestSearch.Row
import Refine.SeedEngineFirm.Proof.HonestSearch.Ties
import Refine.SeedEngineFirm.Proof.Dispute
/-! # True answers break no identity of the search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

theorem Spares.mono {E E' : ℕ → Prop} {y} (h : Spares C v o log E y) (k : ∀ U, E U → E' U) : Spares C v o log E' y :=
  ⟨h.1, h.2.1, fun V e b => k V (h.2.2.1 V e b), h.2.2.2⟩
theorem take_spared (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) {board} {U : ℕ} {answers : List (Option Bytes)}
    (nk : ∀ q a b, W.wait ≠ .key q a b) (ha : o.me ∈ members U → ∃ x, answers[(listed U).idxOf o.me]? = some (some x) ∧ TrueAnswer C v o W board x) :
    Spares C v o log (Excused C v o W answers.reduceOption) (take C v W log board o.setup U answers) := by
  have w := ok.wait
  unfold take
  dsimp only at w ⊢
  split
  · exact spares_order
  next k =>
  have lu : answers.length = (members U).card := by by_contra c; exact k (.inl c)
  split
  · next e => exact absurd e (nk _ _ _)
  split
  · exact spares_order
  next eU =>
  obtain rfl := not_not.1 eU
  split
  · refine spares_stop (fun V e b => ?_) nofun nofun
    obtain rfl := Next.late.inj e
    obtain ⟨m, z⟩ := names_bit b
    obtain ⟨x, ex, -⟩ := ha (mem_members.2 (mem_listed.1 m))
    simp [ex] at z
  next nn =>
  have e : answers = answers.reduceOption.map some := by
    clear ha lu k
    induction answers with
    | nil => rfl
    | cons a l ih => cases a with
      | none => exact absurd (.head _) nn
      | some a => rw [List.reduceOption_cons_of_some, List.map_cons, ← ih fun m => nn (.tail _ m)]
  have got : o.me ∈ members W.asked → TrueAnswer C v o W board answers.reduceOption[(listed W.asked).idxOf o.me]! := fun m => by
    obtain ⟨x, ex, t⟩ := ha m
    rw [e, List.getElem?_map] at ex
    obtain ⟨_, ex, ⟨⟩⟩ := Option.map_eq_some_iff.1 ex
    rwa [List.getElem!_eq_getElem?_getD, ex]
  have ly : answers.reduceOption.length = (members W.asked).card := by rw [← lu]; conv_rhs => rw [e, List.length_map]
  split <;> rename_i hw
  · exact start_spared h ok tr hw ⟨ly, by simpa only [TrueAnswer, hw] using got⟩
  · exact levels_spared h ok tr hw ⟨ly, by simpa only [TrueAnswer, hw] using got⟩
  · exact parts_spared h ok tr hw ⟨ly, by simpa only [TrueAnswer, hw] using got⟩
  · simp only [Truthful, hw] at tr w
    exact (row_spared h w.1 tr.1 (List.mem_of_getElem? w.2.2.1) w.2.2.2 ⟨ly, by simpa only [TrueAnswer, hw] using got⟩ (by simpa using tr.2)).mono
      fun _ k => by simpa only [Excused, hw] using k
  · simp only [Truthful, hw] at tr w
    exact (row_spared h w.1 tr.1 tr.2.1 w.2.2.2.2 ⟨ly, by simpa only [TrueAnswer, hw] using got⟩ (by simpa using tr.2.2)).mono
      fun _ k => by simpa only [Excused, hw] using k
  · exact pads_spared h ok tr hw ⟨ly, by simpa only [TrueAnswer, hw] using got⟩
  · exact ties_spared h ok tr hw ⟨ly, by simpa only [TrueAnswer, hw] using got⟩
  · simp only [hw] at w
    exact sworn_spared w.1 hw tr (by simpa only [TrueAnswer, hw] using got)
  · exact spares_order
theorem spared_on (M : Words64) {D : ℕ → Dead R T} (L : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I) :
    SparedOn D := fun v len o log r s t f => by
  have h : Honestly (D (deg v.P)) I v len o log := ⟨M, L v len r t, r.facts s, t.facts (L v len r t) r, f⟩
  refine ⟨⟨rfl, ?_⟩, fun W ok tr => ⟨answered h ok tr, fun _ _ _ nk ha => take_spared h ok tr nk ha⟩⟩
  show ((listed (preparers v.P)).map _).getD (place v o) [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using place_lt h), List.getElem_map, ← getElem!_pos (listed (preparers v.P)) _ (place_lt h), place_at h]
theorem _root_.Refine.SeedEngineFirm.Proof.spared_holds : Spared := fun M =>
  ⟨spared_on M fun _ _ h _ => lawsK M h.valid, spared_on M fun _ _ h _ => lawsF M h.valid, spared_on M fun _ _ h _ => lawsP M h.valid,
    spared_on M fun _ _ h t => lawsL M h.valid (h.test t)⟩

end Refine.SeedEngineFirm.Dispute
