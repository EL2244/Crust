import RobustTables.Proof.Coded.GameRest

/-! # Accounts on finite data: step 4 in the game -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
set_option linter.unusedSectionVars false
namespace Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
variable (T t : Y.Streams C) (C' : Finset p.Party) (key : Key) (s : X.State) (O : Oath Y C)

theorem bind_congr' {Z α β : Type} {V : Z → Type} {x y : Prog Z V α} {f g : α → Prog Z V β} (e : x = y) (h : ∀ a, f a = g a) : x >>= f = y >>= g := by
  rw [e, funext h]
theorem left_answer (j sm l L y) : left T t (act (.answer j sm l L y)) = pure fun c => y (readOf (G := Y.accounting C) (fun z => t.1 z.1 z.2) L) l c +
    veil ((Y.accounting C).pts c) ((Y.accounting C).emb c ((Y.accounting C).slot c)) j (only (Y.accounting C).hidden (t.2 j sm c)) l := by
  have e : (reads (G := Y.accounting C) (fun z => lift (V := Scheme.Call.Reply Y.Γ p.N) (inside (.inr (.inr (.inl z))))) L).via (tabled T t) =
      pure (readOf (G := Y.accounting C) (fun z => t.1 z.1 z.2) L) := by
    rw [reads_via, ← reads_pure]; rfl
  simp only [left, steps, act, own, via_call, real, via_bind]
  erw [e]
  rfl
theorem left_answering (tests : CodedTests) (points : Points) (ok : Y.Ok C) (l z σ) : left T t (answering C' (truePorts key s) s.1 O l z σ) =
    right t (Ledger.answering C' (Ledger.truePorts key s) s.1 (O.read T) l z.read σ) := by
  rcases O with ⟨_ | n, _⟩
  · rfl
  have e := admits_iff tests ok z
  simp only [answering, Ledger.answering, Oath.read, Option.map_some, Option.elim_some, left_ite, right_ite]
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => e.symm) ?_ rfl
  simp only [left_bind, right_bind, left_port, right_port, left_ite, right_ite]
  refine bind_congr' (port_summary T t key s z) fun sm => bind_congr' (left_service ..) fun b => if_congr Iff.rfl ?_ rfl
  refine bind_congr' (port_world T t key s _ _) fun W => ?_
  rw [reads_masksAt _ (port_known T t key s), veilAt_via _ (port_known T t key s), pure_bind, pure_bind, left_map, right_map]
  erw [left_answer]
  rw [← points p X Y C C' z (n.streams T) W sm t.1 _ _ fun y hy => ⟨readOf_mem _ hy, readOf_mem _ hy⟩]
  rfl

theorem gameAnswer_of (tests : CodedTests) (points : Points) : GameAnswer := by
  rintro p X _ Y _ C C' Q key T t _ s O ok ⟨l, z, σ, rfl⟩ good
  change OneCall T t C' Q key s O _
  simp only [OneCall, host, deed, decoding]
  erw [serve_go]
  simp only [Ledger.host, Ledger.deed]
  exact still T t s O (left_answering T t C' key s O tests points ok l z σ) good
end Sworn
end RobustTables.Coded
