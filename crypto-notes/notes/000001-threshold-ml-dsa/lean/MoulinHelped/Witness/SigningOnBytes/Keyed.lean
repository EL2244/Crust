import MoulinHelped.Witness.SigningOnBytes.Script
open Moulin.Proof MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Witness
open MoulinHelped.Approvals (coeffs rhoIn)
open MoulinHelped.Linking (passAt)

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
def Only {β : Type} (P : KeyInfo → Prop) : PostCommit G β → Prop
  | .ask x k => (∀ key sh, x = .store key sh → P key) ∧ ∀ y, Only P (k y)
  | .send _ k => ∀ r l, Only P (k r l)
  | _ => True
theorem Only.bind {α β : Type} {P} {p : PostCommit G α} {f : α → PostCommit G β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p.bind f) := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Only.served {β : Type} {P} {p : PostCommit G β} (h : Only P p) : Only P (servedLog g p).2 ∧ ∀ x ∈ stores' (servedLog g p).1, P x.1 := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => exact ⟨(ih _ (h.2 _)).1, fun x m => (List.mem_cons.1 m).elim (· ▸ h.1 _ _ rfl) ((ih _ (h.2 _)).2 x)⟩
    | spend => exact ⟨h, nofun⟩
    | offsets => exact ⟨h, nofun⟩
    | _ => exact ih _ (h.2 _)
  | _ => exact ⟨h, nofun⟩
theorem only_require {P} (c : Prop) : Only P (require c : PostCommit G Unit) := by unfold require; split_ifs <;> trivial
theorem only_fitted {P} (s f l) : Only P (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem only_tag {P} (of n x s more) : Only P (tagTest t i of n x s more) := by
  have l (k y) : Only P (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    fun _ _ => (only_fitted ..).bind fun _ => trivial
  exact (l _ _).bind fun _ => (l _ _).bind fun _ => (l _ _).bind fun _ => (l _ _).bind fun _ => only_require _
theorem keyed : Only (fun key => key.rho = rhoIn t γ1.2 ∧ key.t = Moulin.Proof.reduced fun c => (coeffs t γ3.2 (c % (t.f + 1)) (c / (t.f + 1))).1)
    (walkLog g (kq t i rid) [γ0, γ1, γ2, γ3]).2 := by
  rcases h1 : fit G.point t.parties t.f γ1.2 with _ | c1 <;> rcases h2 : fit G.point t.parties t.f γ2.2 with _ | c2 <;>
    rcases h3 : fit G.point t.parties t.f γ3.2 with _ | c3 <;>
    simp only [walkLog, servedLog, kq, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, h2, h3, Option.elim, keyLate_pure] <;> try trivial
  refine (Only.served g ?_).1
  refine Only.bind ?_ fun _ => trivial
  refine Only.bind (only_require _) fun _ => Only.bind (only_require _) fun _ => Only.bind (only_tag t i _ _ _ _ _) fun _ => ?_
  refine ⟨fun _ _ e => ?_, fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
  cases e
  refine ⟨by simp only [rhoIn, coeffs, h1]; rfl, congrArg Moulin.Proof.reduced (funext fun c => ?_)⟩
  simp only [coeffs, h3, cut, Option.getD_some]
  exact if_pos c.2
end
theorem Full.keyed {S : Sc} {rid} (F : Full S fun j => kq (.keygen 0) j rid) (ht : S.t = .keygen 0) (hN : S.N = 9) (hs : S.sto = some 8) :
    S.key.rho = rhoIn S.t (listOf S.t (at' S.t 24) (S.B 24)) ∧
      S.key.t = Moulin.Proof.reduced fun c => (coeffs S.t (listOf S.t (at' S.t 26) (S.B 26)) (c % 2) (c / 2)).1 := by
  obtain ⟨l0, e', ll⟩ := F.late
  let j : Sit := ⟨0, by decide⟩
  have pa : passAt S.t = 23 := by rw [ht]; rfl
  let r (n) := heard S.t (at' S.t n) (S.B n) (fun _ => []) [] none
  choose m k a _ b using fun n : Fin 8 => ll n (by omega) j
  let γ (n : Fin 8) : Broadcast Tri × (Sit → Vals) := (r (passAt S.t + n), if (m n).spread then handOf S.t (at' S.t (passAt S.t + n)) (S.B (passAt S.t + n)) j false
    else listOf S.t (at' S.t (passAt S.t + n)) (S.B (passAt S.t + n)))
  have st (n : Fin 8) (l) (u : walkLog S.g (kq (.keygen 0) j rid) l = (S.A n j, S.q n j)) :
      walkLog S.g (kq (.keygen 0) j rid) (l ++ [γ n]) = (S.A (n + 1) j, S.q (n + 1) j) := by
    rw [walkLog_append, u]; dsimp only; rw [a n]; exact (b n).2 _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have w1 := st 0 [] (l0 j)
  have w2 := st 1 _ w1
  have w3 := st 2 _ w2
  have w4 := st 3 _ w3
  have := F.stores j 8 (by omega)
  rw [if_pos hs] at this
  obtain ⟨sh, e, -⟩ := this
  have go {P} (n : Fin 8) (u : Only P (S.q n j)) : Only P (S.q (n + 1) j) ∧ ∀ x ∈ stores' (S.A (n + 1) j), P x.1 := by
    rw [a n] at u
    have := Only.served S.g (u (γ n).1 (γ n).2)
    rwa [(b n).2 _ ⟨rfl, rfl, rfl, rfl, rfl⟩] at this
  have k4 := Sign.keyed S.g (.keygen 0) j rid (γ 0) (γ 1) (γ 2) (γ 3)
  rw [show [γ 0, γ 1, γ 2, γ 3] = [] ++ [γ 0] ++ [γ 1] ++ [γ 2] ++ [γ 3] from rfl, w4] at k4
  have ky := (go 7 (go 6 (go 5 (go 4 k4).1).1).1).2 (S.key, sh) (by show _ ∈ Run.stores (S.A 8 j); rw [e]; exact List.mem_singleton.2 rfl)
  have p1 := plain1 S.g _ j rid _ ((congrArg Prod.snd w1).trans (a 1))
  have p3 := plain3 S.g _ j rid _ _ _ ((congrArg Prod.snd w3).trans (a 3))
  simp only [γ, p1, p3, pa, Bool.false_eq_true, if_false] at ky
  rw [← ht, F.kind.f] at ky
  exact ky
end MoulinHelped.ByteMove.Run.Sign
