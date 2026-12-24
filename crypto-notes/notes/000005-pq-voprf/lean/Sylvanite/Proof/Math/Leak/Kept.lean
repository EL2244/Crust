import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Spec.Leak.Kept
/-! What the attempt that is kept shows can be computed from the proof that it publishes. -/
namespace Sylvanite
open Sylvanite.Comp hiding pure bind

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X : Type}
  (P : Iop St Wit Coins Msg Part Leaf X) (shown : St → List Msg → List X → Words)
  (tried : X → Words)

theorem qbound_replayRounds (st : St) (rest h ms xs) :
    (replayRounds shown (romOracle (Leaf := Leaf)) st rest h ms xs).QBound (2 * rest.length) := by
  induction rest generalizing h ms xs with
  | nil => exact .pure _ _
  | cons mi rest ih =>
    exact (Cost.ask _).bind' (fun _ => (Cost.ask _).bind fun _ =>
      (ih ..).bind (m := 0) fun _ => .pure _ _) (by simp; omega)

theorem qbound_replayShown (st : St) (π) :
    (P.replayShown shown tried romOracle st π).QBound (2 * P.n + 3) :=
  (Cost.ask _).bind' (fun _ => (Cost.ask _).bind fun _ =>
    (qbound_replayRounds shown st ..).bind fun _ => (Cost.ask _).bind (m := 0) fun _ => .pure _ _)
    (by simp; omega)

variable (H : ∀ q, Ans St Msg Leaf Digest X q)

theorem val_replayRounds (st w c) (r h ms xs) {l o}
    (e : (P.roundsL shown romOracle st w c r h ms xs).val H = some (l, some o)) :
    ∃ rest, o.2.1 = ms ++ rest ∧ rest.length = r ∧
      (replayRounds shown romOracle st rest h ms xs).val H = some (l, o.1) := by
  induction r generalizing h ms xs l with
  | zero => cases e; exact ⟨[], by simp, rfl, rfl⟩
  | succ r ih =>
    rw [roundsL] at e
    erw [val_bind, val_ask, Option.bind_some] at e
    dsimp only at e
    split_ifs at e
    · erw [val_bind, val_ask, Option.bind_some, val_bind] at e
      obtain ⟨⟨l', o'⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2
      obtain ⟨rest, h1, h2, h3⟩ := ih _ _ _ e1
      refine ⟨_ :: rest, by simpa using h1, by simp [h2], ?_⟩
      rw [replayRounds]
      erw [val_bind, val_ask, Option.bind_some, val_bind, val_ask, Option.bind_some, val_bind, h3]
      rfl
    · cases e

theorem val_findNonceL (h : Digest) (r s : ℕ) {l n x}
    (e : (P.findNonceL romOracle h r s).val H = some (l, some (n, x))) :
    ∃ d, n = s + d ∧ l = List.replicate d [0] ++ [[1]] ∧ x = H (.inr (.query h n)) := by
  induction r generalizing s l with
  | zero => cases e
  | succ r ih =>
    rw [findNonceL] at e
    erw [val_bind, val_ask, Option.bind_some] at e
    split_ifs at e
    · cases e; exact ⟨0, rfl, rfl, rfl⟩
    · erw [val_bind] at e
      obtain ⟨⟨l', o'⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2
      obtain ⟨d, h1, rfl, h3⟩ := ih _ e1
      exact ⟨d + 1, by omega, rfl, h3⟩

theorem val_replayShown (st w c) {l π}
    (e : (P.proveL shown tried romOracle st w c).val H = some (l, some π)) :
    (P.replayShown shown tried romOracle st π).val H = some l := by
  rw [proveL] at e
  erw [val_bind, val_ask, Option.bind_some] at e
  simp only [val_bind, Option.bind_eq_some_iff] at e
  obtain ⟨ds, -, t, -, h₁, e₁, ⟨l', o⟩, e₂, e⟩ := e
  rcases o with _ | ⟨h, ms, xs⟩
  · cases e
  obtain ⟨rest, h1, h2, h3⟩ := P.val_replayRounds shown H st w c _ _ _ _ e₂
  simp only [val_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨g, _ | ⟨nonce, x⟩⟩, e₃, e⟩ := e
  · cases e
  obtain ⟨d, hd, rfl, rfl⟩ := P.val_findNonceL H _ _ _ e₃
  obtain rfl : nonce = d := by omega
  obtain ⟨rfl, e'⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨S, -, rfl⟩ := Option.map_eq_some_iff.1 e'
  obtain rfl : ms = rest := by simpa using h1
  rw [replayShown]
  erw [val_bind, val_ask, Option.bind_some, val_bind, e₁, Option.bind_some, val_bind]
  dsimp only
  rw [← h2, List.take_length, h3]; rfl

end Nizk.Iop

namespace Leak
open Suite Nizk
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

theorem qbound_keptShown (pk π pattern) : (keptShown C c k pk π pattern).QBound 10 := by
  refine (Cost.ask _).bind' (m := 9) (fun raw => Cost.bind (n := 9) (m := 0) ?_ fun _ => .pure _ _) le_rfl
  exact Cost.subst (w := fun _ => 1) (w' := fun _ => 1)
    (fun q => Cost.ask (R := (C.suite (proofs C.hashes c k)).R) (w := fun _ => 1) (.inr (.inr q)))
    (Iop.qbound_replayShown ((k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)) k.shown _ pk π)

theorem val_keptShown (H) (t) {l sk}
    (e : (keyAttempt (shows C.hashes c k) t).val H = some (l, some sk)) :
    (keptShown C c k sk.pk sk.π
      ((shows C.hashes c k).coinsPk (t.2 (.inr (.inr (.inr ())))).word)).val H = some l := by
  classical
  unfold keyAttempt at e
  erw [val_bind, val_hash, Option.bind_some] at e
  dsimp only at e
  split at e
  swap; · cases e
  rename_i A hA
  by_cases h2 : (C.keyCoins t.2).K2
  swap; · rw [if_pos h2] at e; cases e
  rw [if_neg (not_not.2 h2)] at e
  split at e
  swap; · cases e
  by_cases h1 : (proofs C.hashes c k).cert (C.keyCoins t.2).wit
  swap; · rw [if_pos h1] at e; cases e
  rw [if_neg (not_not.2 h1)] at e
  erw [val_bind, val_liftPk] at e
  obtain ⟨⟨l', o⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases o with _ | π
  · cases e
  erw [val_bind, val_hash, Option.bind_some] at e
  obtain ⟨rfl, e'⟩ := Prod.mk.inj (Option.some.inj e)
  cases e'
  have := Iop.val_replayShown _ _ _ _ _ _ _ e1
  unfold keptShown
  erw [val_bind, val_hash, Option.bind_some, val_bind, val_liftPk, hA, this]
  simp [Words.bit, h1, h2]

end Leak
end Sylvanite
