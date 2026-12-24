import MoulinMajority.Witness.SigningOnBytes.Script
open Moulin.Proof
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Witness
open MoulinMajority.Approvals (coeffs rhoIn)
open MoulinMajority.Linking (passAt)

section
variable {G : Setup} (g : Oracles) (t : Task G) (i : Party G) (rid : Dig) (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals))
def stores' (l : List Ask) : List (KeyInfo × (OutputShares → Vals)) := stores l
abbrev kq : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> keygenFinish t i rid 0 0
theorem plain1 {m k} (e : (walkLog g (kq t i rid) [γ0]).2 = .send m k) : m.spread = false := by
  simp only [walkLog, servedLog, kq, keygenFinish, openChecked, listing, exchange, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp, keyLate_pure] at e
  cases e; rfl
theorem plain3 {m k} (e : (walkLog g (kq t i rid) [γ0, γ1, γ2]).2 = .send m k) : m.spread = false := by
  rcases h1 : fit G.point t.parties t.f γ1.2 with _ | c1 <;> rcases h2 : fit G.point t.parties t.f γ2.2 with _ | c2 <;>
    simp only [walkLog, servedLog, kq, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, h2, Option.elim, keyLate_pure] at e <;> cases e
  rfl
theorem keyed {key sh} (e : stores' (walkLog g (kq t i rid) [γ0, γ1, γ2, γ3]).1 = [(key, sh)]) :
    key.rho = rhoIn t γ1.2 ∧ key.t = Moulin.Proof.reduced fun c => (coeffs t γ3.2 (c % (t.f + 1)) (c / (t.f + 1))).1 := by
  rcases h1 : fit G.point t.parties t.f γ1.2 with _ | c1 <;> rcases h2 : fit G.point t.parties t.f γ2.2 with _ | c2 <;>
    rcases h3 : fit G.point t.parties t.f γ3.2 with _ | c3 <;>
    simp only [walkLog, servedLog, kq, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, h2, h3, Option.elim, keyLate_pure] at e <;> try cases e
  simp only [require] at e
  split_ifs at e
  · simp only [PartySteps.bind_eq, PartySteps.bind, storing, ask, exchange, servedLog] at e
    cases e
    refine ⟨by simp only [rhoIn, coeffs, h1]; rfl, congrArg Moulin.Proof.reduced (funext fun c => ?_)⟩
    simp only [coeffs, h3, cut, Option.getD_some]
    exact if_pos c.2
  all_goals simp only [PartySteps.bind, servedLog] at e; cases e
end
theorem Full.keyed {S : Sc} {rid} (F : Full S fun j => kq (.keygen 0) j rid) (ht : S.t = .keygen 0) (hN : S.N = 5) (hs : S.sto = some 4) :
    S.key.rho = rhoIn S.t (listOf S.t (at' S.t 24) (S.B 24)) ∧
      S.key.t = Moulin.Proof.reduced fun c => (coeffs S.t (listOf S.t (at' S.t 26) (S.B 26)) (c % 2) (c / 2)).1 := by
  obtain ⟨l0, e', ll⟩ := F.late
  let j : Sit := ⟨0, by decide⟩
  have pa : passAt S.t = 23 := by rw [ht]; rfl
  let r (n) := heard S.t (at' S.t n) (S.B n) (fun _ => []) [] none
  choose m k a _ b using fun n : Fin 4 => ll n (by omega) j
  let γ (n : Fin 4) : Broadcast Tri × (Sit → Vals) := (r (passAt S.t + n), if (m n).spread then handOf S.t (at' S.t (passAt S.t + n)) (S.B (passAt S.t + n)) j false
    else listOf S.t (at' S.t (passAt S.t + n)) (S.B (passAt S.t + n)))
  have st (n : Fin 4) (l) (u : walkLog S.g (kq (.keygen 0) j rid) l = (S.A n j, S.q n j)) :
      walkLog S.g (kq (.keygen 0) j rid) (l ++ [γ n]) = (S.A (n + 1) j, S.q (n + 1) j) := by
    rw [walkLog_append, u]; dsimp only; rw [a n]; exact (b n).2 _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have w1 := st 0 [] (l0 j)
  have w2 := st 1 _ w1
  have w3 := st 2 _ w2
  have w4 := st 3 _ w3
  have := F.stores j 4 (by omega)
  rw [if_pos hs] at this
  obtain ⟨sh, e, -⟩ := this
  have ky := Sign.keyed S.g (.keygen 0) j rid (γ 0) (γ 1) (γ 2) (γ 3) ((congrArg (fun x : List Ask × PostCommit Tri (Option ReadyBatch) => stores' x.1) w4).trans e)
  have p1 := plain1 S.g _ j rid _ ((congrArg Prod.snd w1).trans (a 1))
  have p3 := plain3 S.g _ j rid _ _ _ ((congrArg Prod.snd w3).trans (a 3))
  simp only [γ, p1, p3, pa, Bool.false_eq_true, if_false] at ky
  rw [← ht, F.kind.f] at ky
  exact ky
end MoulinMajority.ByteMove.Run.Sign
