import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.KeyDefs
import Sylvanite.Proof.Math.Leak.Kept
import Sylvanite.Proof.Math.Leak.PlusCoins
/-! The rejection pattern of a KeyGen attempt that succeeds is independent of its key. -/
open ENNReal
namespace Sylvanite.Nizk.Iop
open Sylvanite.Comp hiding pure bind
variable {St Wit Coins Msg Part Leaf X : Type} (P : Iop St Wit Coins Msg Part Leaf X)
  (shown : St → List Msg → List X → Words) (tried : X → Words)

theorem det_replayRounds (st : St) (rest h ms xs) :
    (replayRounds shown (romOracle (Leaf := Leaf)) st rest h ms xs).Det := by
  induction rest generalizing h ms xs with
  | nil => exact .pure _
  | cons mi rest ih =>
    exact (Det.ask _).bind fun _ => (Det.ask _).bind fun _ => (ih ..).bind fun _ => .pure _

theorem det_replayShown (st : St) (π) : (P.replayShown shown tried romOracle st π).Det :=
  (Det.ask _).bind fun _ => (Det.ask _).bind fun _ => (det_replayRounds shown st ..).bind fun _ =>
    (Det.ask _).bind fun _ => .pure _

end Sylvanite.Nizk.Iop

namespace Sylvanite.Leak
open Suite Seeding Privacy Nizk
open Sylvanite.Comp hiding pure bind

theorem indep_of_product {κ : Type} {q : PMF (Words × Option (κ × Words))} (π : PMF (Words × Bool))
    (K : PMF (Option κ)) (h : ∀ f : κ × Words → ℝ≥0∞, onOk q (fun _ => f) =
      Ex π fun x => if x.2 then Ex K fun o => o.elim 0 fun k => f (k, x.1) else 0)
    (g : κ → Words → ℝ≥0∞) : onOk q (fun _ a => onOk q fun _ b => g b.1 a.2) =
      onOk q (fun _ _ => 1) * onOk q fun _ b => g b.1 b.2 := by
  have one (c : ℝ≥0∞) : (Ex K fun o => o.elim 0 fun _ => c) = (Ex K fun o => o.elim 0 fun _ => 1) * c := by
    rw [← ex_mul_const]; congr 1; funext o; cases o <;> simp
  have ite (c : ℝ≥0∞) : (Ex π fun x => if x.2 then c else 0) = (Ex π fun x => if x.2 then 1 else 0) * c := by
    rw [← ex_mul_const]; congr 1; funext x; split <;> simp
  rw [h fun a => onOk q fun _ b => g b.1 a.2, h fun _ => 1, h fun b => g b.1 b.2, mul_comm,
    ← ex_mul_const]
  congr 1; funext x
  split
  · dsimp only
    rw [one (onOk q _), h fun b => g b.1 x.1]
    dsimp only
    rw [ite, ite (Ex K fun o => o.elim 0 fun _ => 1)]; ring
  · simp

section
variable {S : Suite} (Z : Seeding S)

open Classical in
/-- An attempt on given secrets. -/
noncomputable def attemptOn (x : S.H.Seed × S.P.KeyCoins × S.pk.Mask × Option Z.CPk) :
    S.M (Option S.ServerKey) := do
  let some A := S.H.toA (← hash (.expA x.1)) | pure none
  if ¬ (S.cert x.2.1.wit ∧ x.2.1.K2) then pure none else
  let some r := x.2.2.2 | pure none
  let some π ← liftPk (Z.provePk ⟨x.1, x.2.1.pub A⟩ A x.2.1.wit x.2.2.1 r) | pure none
  let kid ← hash (.kid ⟨x.1, x.2.1.pub A⟩ π)
  pure (some ⟨⟨x.1, x.2.1.pub A⟩, π, kid, A, x.2.1⟩)

theorem attemptOn_none (H s c m) : (attemptOn Z (s, c, m, none)).eval H = PMF.pure none := by
  unfold attemptOn
  erw [Comp.eval_bind, eval_ask, PMF.pure_bind]
  split
  · split_ifs <;> rfl
  · rfl

theorem ex_attemptOn (H) {p : PMF Z.KT} {pat : Z.KT → Words} {π : PMF (Words × Bool)} {ν : PMF Z.CPk}
    {D₁ D₂ D₃} (law : (p.map fun t => (Z.rho t, Z.keyCoins t, Z.keyMask t, pat t, Z.keyProver t)) =
      PMF.bind D₁ fun s => PMF.bind D₂ fun c => PMF.bind D₃ fun m => (π.bind fun x =>
        if x.2 then ν.map fun a => (x.1, some a) else PMF.pure (x.1, none)).map fun r => (s, c, m, r))
    (f : S.ServerKey × Words → ℝ≥0∞) :
    (Ex p fun t => Ex ((Z.keyAttempt t).eval H) fun o => o.elim 0 fun k => f (k, pat t)) =
      Ex π fun x => if x.2 then Ex (D₁.bind fun s => D₂.bind fun c => D₃.bind fun m => ν.bind fun r =>
        (attemptOn Z (s, c, m, some r)).eval H) fun o => o.elim 0 fun k => f (k, x.1) else 0 := by
  let Φ : S.H.Seed × S.P.KeyCoins × S.pk.Mask × Words × Option Z.CPk → ℝ≥0∞ := fun x =>
    Ex ((attemptOn Z (x.1, x.2.1, x.2.2.1, x.2.2.2.2)).eval H) fun o =>
      o.elim 0 fun k => f (k, x.2.2.2.1)
  refine ((ex_map _ _ Φ).symm.trans (congrArg (Ex · Φ) law)).trans ?_
  simp only [ex_bind, ex_map]
  simp only [← ex_comm_kg π]
  congr 1; funext x
  split
  · simp only [ex_map]; rfl
  · simp [ex_pure, Φ, attemptOn_none, ex_const]
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows}

theorem apart_held (hL : L.Ok) {n n'} (hl : C.Long n n') {ν : PMF N.CPk}
    (hi : Sampler.Indep (Strm.law C.B fun s => (L.coinsPk s.word, (N.coinsPk.run s.word).1)) ν) (H) :
    Apart (heldLaw L H) where
  quiet x hx hs := by
    simp only [heldLaw, held, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨t, -, ⟨l, _ | k⟩, -, rfl⟩ := hx
    · cases hs
    · rfl
  indep := by
    obtain ⟨π, e⟩ := hi
    have law := Consts.key_law_with N hl fun s => (L.coinsPk s.word, (N.coinsPk.run s.word).1)
    rw [e] at law
    refine indep_of_product π _ fun f => Eq.trans ?_
      (ex_attemptOn (C.seeding N) H (pat := pattern L) law f)
    rw [onOk, heldLaw, ex_bind]
    congr 1; funext t
    rw [← snd_keyAttempt hL t]
    simp only [held, eval_map, ex_map]
    congr 1; funext ⟨l, o⟩; cases o <;> rfl

variable (C) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] (c : ClientCfg P K)
  {k : KeyCfg P} {lam a : ℕ}

theorem keyShows (hk : k.Ok lam a) {n} (hl : C.Long n (k.nCoins * 256)) :
    KeyShows (shows C.hashes c k) (keptShown C c k) 10 where
  ok := shows_ok ..
  det _ _ _ _ _ := det_prove ..
  replay H t _ _ e := val_keptShown C c k H t e
  cost := qbound_keptShown C c k
  detKept _ _ _ := (Det.ask _).bind fun _ => Det.bind (Det.subst (Iop.det_replayShown ..)
    fun q => Det.ask (R := (C.suite (proofs C.hashes c k)).R) (.inr (.inr q))) fun _ => .pure _
  noKid pk π p := .bind0 (quiet_hash _ rfl) fun _ => .bind0
    (Cost.subst (fun q => Cost.ask (w := wKid) (.inr (.inr q))) (Cost.zero _)) fun _ => .pure ..
  apart := apart_held (shows_ok ..) hl (ν := (PMF.uniformOfFintype _).map k.coinsOf) (by
    have e := Consts.run_patPk_law (C := C) (c := c) hl
    simp only [Consts.run_patPk] at e
    exact e ▸ Sampler.indep_vecL hk.num.q_le hk.num.bits_le _ k.coinsOf)

end Sylvanite.Leak

namespace Sylvanite.Suites
open Leak Nizk

protected theorem _root_.Sylvanite.SuiteId.keyShows (s : SuiteId) : KeyShows (shows s.C.hashes s.cl s.key)
    (keptShown s.C s.cl s.key) 10 :=
  keyShows s.C s.cl s.keyOk s.long

end Sylvanite.Suites
