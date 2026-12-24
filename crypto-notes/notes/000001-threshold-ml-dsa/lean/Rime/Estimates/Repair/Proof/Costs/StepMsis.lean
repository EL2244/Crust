import Rime.Estimates.Proof.Costs.StepBase
import Rime.Estimates.Repair.Proof.Costs.Plan
import Rime.Estimates.Repair.Proof.MsisShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}
def stock (b w : ℕ) (rank : T.Link → ℕ) (s : Dealt.State T) : ℕ :=
  purse b w rank s.log s.links + if s.group = none then G.n * (G.n + 1) else 0
theorem dealt_funded (C' : PieceSet G) {b w : ℕ} {rank : T.Link → ℕ}
    (h : ∀ g a room x l, Settles (fun _ => true) room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2))
    (x : Dealt.Call T) (s : Dealt.State T) (m : ℕ) (hx : ¬ x.isOra) (i : Few rank s.links) :
    Law.Spends (fun _ => true) (Dealt.answer C' x s) (stock b w rank s + m) fun y r =>
      Few rank y.2.links ∧ stock b w rank y.2 + m ≤ r := by
  cases x with
  | s x => exact absurd rfl hx
  | f y => exact absurd rfl hx
  | tries =>
    rw [Dealt.answer]; split_ifs
    · exact Law.spends_map.2 fun _ _ => ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | deal img => rw [Dealt.answer]; show _ ∧ _; split <;> exact ⟨i, le_rfl⟩
  | load j E k =>
    rw [Dealt.answer]; show _ ∧ _; split
    · dsimp only; split_ifs <;> exact ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | name gid vs =>
    rw [Dealt.answer]; split
    · split_ifs with e
      · have v : stock b w rank s = purse b w rank s.log s.links + G.n * (G.n + 1) := by simp [stock, e.1]
        refine Law.spends_map.2 (Law.spends_of_calls (k := G.n * (G.n + 1))
          (Law.calls_mono (Sess.calls_mapM (n := G.n + 1) fun j => ?_) (by simp [parties])) (by omega) fun _ _ l => ⟨i, ?_⟩)
        · cases s.shares j with
          | none => trivial
          | some a => exact Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (noise_calls ..) (Sess.serves_calls j a.2)) (by omega))
        · show purse b w rank s.log s.links + 0 + m ≤ _
          omega
      · exact ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | request j l free y =>
    rw [Dealt.answer]; split
    · rename_i g E k e _
      have v (s' : Dealt.State T) (e' : s'.group = s.group) : stock b w rank s' = purse b w rank s'.log s'.links := by simp [stock, e', e]
      rw [v s rfl]
      exact Law.spends_map.2 ((settle (c := fun _ => true) (link := fun z : Option (T.Rep y) × T.Link × List (Note G) => z.2.1) (notes := (·.2.2))
        (log := s.log) (gid := g.gid) (free := free) (k := (j, l)) (i := j) (fun _ => 0) i m
        (Settles.via (r := Dealt.serves j k) (Sess.serves_calls j k) (h g ⟨j, s.ks j, E⟩ _ y _))).imp fun _ _ u => by
          rw [Nat.add_zero] at u; rw [v]; exacts [by convert u, rfl])
    · exact ⟨i, le_rfl⟩
theorem msisFree : MsisFree := fun G T C' b w rank e h => by
  refine ⟨fun s : Dealt.State T => Few rank s.links, stock b w rank,
    fun i _ _ _ _ => ⟨(few_start e).1, by simp [stock, purse_start e]⟩, fun x s m hx i => ?_, fun _ _ _ => trivial⟩
  refine (spends_via (fun z => ?_) (dealt_funded C' h x s m hx i) le_rfl).imp fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.trans l⟩
  cases z <;> exact calls_one _
end Rime.Estimates.Repair.Costs
