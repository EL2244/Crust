import Refine.Mqom.Proof.Tagged
import Selection.Proof.Threshold.Basic
/-! The replies of the honest parties of the game -/
namespace Refine.Mqom
open Faest hiding Params PK
open Faest.Prog hiding pure bind
open Selection.Protocol hiding K Rule
open Selection Selection.Mqom Selection.Eval
variable {P : Params} {seeded : Bool} [DecidableEq (PK P)] {n t : Nat} {corrupt : List (Fin n)} {D : K → K → K} {α β : Type}
variable {ring : (protocol P seeded n t corrupt).Keyring}

attribute [local irreducible] sampleChallenge

/-- The program gives `a` and draws no key. -/
def Runs (D : K → K → K) (ring : (protocol P seeded n t corrupt).Keyring) (p : Prog (protocol P seeded n t corrupt).PrfSig α)
    (a : α) : Prop :=
  (p.simulate (realPrf _ prf) ring).lift (S' := Sig.empty) (fun q => .pure (functions D q)) = .pure (a, ring)

theorem Runs.pure (a : α) : Runs D ring (pure a) a := rfl
theorem Runs.bind {p : Prog _ α} {k : α → Prog _ β} {a b} (h : Runs D ring p a) (h' : Runs D ring (k a) b) :
    Runs D ring (p >>= k) b := by
  unfold Runs at *
  rw [bind_eq, simulate_bind, lift_bind, h]; exact h'

theorem Runs.call {p : Prog _ α} (hp : Deterministic p) : Runs D ring (call _ p) (ev (functions D) p) := by
  induction p with
  | pure a => rfl
  | unif => exact hp.elim
  | query q k ih => exact ih _ (hp _)

theorem ev_others' (p : Prog (O P) α) : ev (functions (seeded := seeded) D) (Scheme.others _ p) = ev (fns P D) p :=
  ev_lift ..

theorem Runs.others {p : Prog (O P) α} (hp : Deterministic p) :
    Runs D ring (Protocol.call _ (Scheme.others _ p)) (ev (fns P D) p) :=
  ev_others' (seeded := seeded) p ▸ Runs.call (det_lift (fun q => det_ask (S := (withOwner P seeded).All) (.other q)) hp)

theorem ev_challenge' (pub a μ) : (ev (functions (seeded := seeded) D) ((withOwner P seeded).challenge pub a μ)).2 =
    ev (fns P D) (sampleChallenge (lastOf (standard P D) (presigId (standard P D) pub a) μ)) := by
  have row (ι) : (ev (functions (seeded := seeded) D) ((withOwner P seeded).row ι μ))[0] = lastOf (standard P D) ι μ := rfl
  have inp : ev (functions (seeded := seeded) D) ((withOwner P seeded).inp pub a) = presigId (standard P D) pub a := rfl
  simp only [Scheme.challenge, ev_bind, ev_pure, ev_others', row, inp]

theorem Runs.masks (key : Fin n → BitVec 256) (i x) (l : List (Fin n))
    (h : ∀ j ∈ l, ring.lookup (.pair (Protocol.pair _ i j)) = some (key j)) :
    Runs D ring (mapList (β := Word _) (fun j => ask (S := PrfSig _) (.mask (.pair (Protocol.pair _ i j)) x)) l)
      (l.map fun j => prf.mask (key j) x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    refine Runs.bind (a := prf.mask (key j) x) ?_ (Runs.bind (ih fun j hj => h j (by simp [hj])) (.pure _))
    have := h j (by simp)
    unfold Runs
    erw [simulate_ask]
    simp only [realPrf, Group.lazily, this]
    rfl

variable {pk : PK P} {w} {s : State (protocol P seeded n t corrupt)} {sid pub rest}
  {coins : Vector (Coins (protocol P seeded n t corrupt)) n} (hs : s.sessions.lookup sid = some ((pub, rest), coins))
include hs

theorem replies_round1 (key : Fin n → BitVec 256) {i : Fin n} {Q : Vector Bool n} (msg known) (hi : i ∉ corrupt)
    (h : ∀ j ∈ sid.signers, j ∉ corrupt → j ≠ i → ring.lookup (.pair (Protocol.pair _ i j)) = some (key j)) :
    let Y := ev (fns P D) (bound pk msg)
    Replies D pk w ring s (.round1 sid i Q msg known) (if Q[i] ∧ isQuorum _ sid Q then
      some (answer _ coins[i] i Q Y (known :: (peers (protocol P seeded n t corrupt) Q i).map fun j => prf.mask (key j) (pk, sid, Q, Y))) else none) := by
  intro Y
  unfold Replies
  simp only [oracles, hs]
  by_cases c : Q[i] ∧ isQuorum _ sid Q
  · rw [ite_eq_left c, ite_eq_right (by simp [hi, c])]
    exact ⟨_, ring, Runs.bind (.others (det_bound pk msg)) (Runs.bind (.masks key i _ _ fun j hj =>
      have := Thr.mem_peers.1 hj; h j ((Thr.quorum_iff.1 c.2).2 j this.1) this.2.1 this.2.2) (.pure _))⟩
  · rw [ite_eq_right c, ite_eq_left (by grind)]
    exact ⟨_, ring, rfl⟩

theorem replies_round2 {i : Fin n} (msg a m) (hi : i ∉ corrupt) (hi' : i ∈ sid.signers) :
    Replies D pk w ring s (.round2 sid i msg a m) (if m = mac _ coins[i] a (ev (fns P D) (bound pk msg)) then
      some ((scheme P).phi (ev (fns P D) (sampleChallenge (lastOf (standard P D) (presigId (standard P D) pub a)
        (toBits (xof 3 msg 256))))) coins[i].p) else none) := by
  unfold Replies
  simp only [oracles, hs]
  rw [ite_eq_right (by simp [hi, hi'])]
  split
  · refine ⟨{ s with hashed := msg :: s.hashed }, ring, Runs.bind (.others (det_bound pk msg)) ?_⟩
    rw [ite_eq_right (not_not_intro ‹_›)]
    refine Runs.bind (.others fun _ => trivial) (Runs.bind (.call (Thr.det_challenge ..)) ?_)
    rw [← ev_mu (P := P) (D := D), ← ev_challenge' (seeded := seeded)]
    exact .pure _
  · refine ⟨{ s with hashed := msg :: s.hashed }, ring, Runs.bind (.others (det_bound pk msg)) ?_⟩
    rw [ite_eq_left ‹_›]
    exact .pure _

end Refine.Mqom
