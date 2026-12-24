import LowerBounds.Rounds.Witness.OneOracleKey
import LowerBounds.Rounds.Proof.OneOracleBase
import LowerBounds.Rounds.Proof.OneOracleTies
/-! # One round under a stock key in two shares

Hosts 1 and 2 hold uniform additive shares of $\mathbf{s}_1$. Host 0 passes the request on. Each signer hashes the key,
the message, the point at the commitment zero and the hash value, and answers with the hash value and the challenge
times its share. Host 0 adds the answers, if both name one hash value. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges Key.pk restOf times wZero
variable {ℓ nb : ℕ} (hℓ : 1952 ≤ ℓ) (pk : Pk) (w : W1)

/-- The four inputs that a signer hashes: the key, the message after the key's hash, the point and the hash value. -/
def inKey : Input ℓ := ⟨pk.1, by rw [pk.2]; exact hℓ⟩
def inDigest (M : Str 64) (a : Answer nb) : Input ℓ := ⟨dInB (a.first 64) M, by rw [dInB_length]; omega⟩
def inPoint (e : Answer nb) : Input ℓ :=
  ⟨(e.first 64).1 ++ w.1, by rw [List.length_append, (e.first 64).2, w.2, w1Len65]; omega⟩
def inStream (y : Answer nb) : Input ℓ := ⟨(y.first 48).1, by rw [(y.first 48).2]; omega⟩

theorem point_key : asPoint (inKey hℓ pk) = none := asPoint_none (by change pk.1.length ≠ _; rw [pk.2, w1Len65]; decide)
theorem point_digest (M : Str 64) (a : Answer nb) : asPoint (inDigest hℓ M a) = none :=
  asPoint_none (by change (dInB _ M).length ≠ _; rw [dInB_length, w1Len65]; decide)
theorem point_point (e : Answer nb) : asPoint (inPoint hℓ w e) = some (e.first 64, w) := asPoint_pt _ _ _
theorem point_stream (y : Answer nb) : asPoint (inStream hℓ y) = none :=
  asPoint_none (by change (y.first 48).1.length ≠ _; rw [(y.first 48).2, w1Len65]; decide)

/-- A signer's second answer gives the digest, and its third the hash value at the point. -/
theorem digest_eq (X₀ : Xof) (O : Input ℓ → Answer nb) (M : Str 64) :
    digest (shake X₀ O) pk M = (O (inDigest hℓ M (O (inKey hℓ pk)))).first 64 := by
  have h1 : trOf O pk = (O (inKey hℓ pk)).first 64 := congrArg (·.first 64) (run_call O _ (inKey hℓ pk).2)
  rw [digest_shake hℓ, h1]
  exact congrArg (·.first 64) (run_call O _ (inDigest hℓ M (O (inKey hℓ pk))).2)
theorem points_eq (O : Input ℓ → Answer nb) (e : Answer nb) :
    points O (e.first 64) w = (O (inPoint hℓ w e)).first 48 :=
  congrArg (·.first 48) (run_call O _ (inPoint hℓ w e).2)

variable (k : Key) (X₀ : Xof) (b : Bound) (c₀ : Chal)
/-- The challenge of the hash value in `y`, from its stream `u`. -/
def chalAt (y u : Answer nb) : Chal := chalOf ⟨fun _ => stream u, X₀.G⟩ b c₀ (y.first 48)
theorem chalAt_eq (O : Input ℓ → Answer nb) (y : Answer nb) :
    chalAt X₀ b c₀ y (O (inStream hℓ y)) = chalOf (shake X₀ O) b c₀ (y.first 48) := by
  unfold chalAt chalOf
  rw [sib_congr (X := ⟨fun _ => stream (O (inStream hℓ y)), X₀.G⟩) (X' := shake X₀ O) b (y.first 48).1 fun n =>
    (shake_h X₀ O _ (inStream hℓ y).2 n).symm]

/-- The word that wakes a signer. -/
def request : Str 48 × Vector Rq 5 := (List.Vector.replicate 48 0, zeroQ 5)
/-- The share of host 1. Host 2 holds the rest. -/
def share (ω : Fin 5 → Fin 256 → Common.Fq) : Vector Rq 5 := Vector.ofFn fun i => Vector.ofFn (ω i)
theorem share_add (a s : Vector Rq 5) : add a (sub s a) = s :=
  Vector.ext fun i hi => Vector.ext fun j hj => by simp [add, sub]
instance : Inhabited (Vector Rq 5 × Option (Str 48 × Bytes)) := ⟨(zeroQ 5, none)⟩

/-- One round at the public commitment zero. -/
def shares (nb : ℕ) : Signer 3 ℓ nb (Fin 5 → Fin 256 → Common.Fq) (Vector Rq 5 × Option (Str 48 × Bytes))
    (Str 48 × Vector Rq 5) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  setup ω := .ret ((k.pk, fun h => (if h = 1 then share ω else if h = 2 then sub (modq k.s1) (share ω) else zeroQ 5,
    none)), [])
  step M h s box :=
    if h = 0 then .ret ((s.1, (box 1).bind fun a => (box 2).bind fun a' =>
      if a.1 = a'.1 then some (a.1, restOf (add a.2 a'.2)) else none), fun _ => some request)
    else .ask () (inKey hℓ k.pk) fun a => .ask () (inDigest hℓ M a) fun e => .ask () (inPoint hℓ wZero e) fun y =>
      .ask () (inStream hℓ y) fun u =>
      .ret (s, fun g => if g = 0 then some (y.first 48, times (chalAt X₀ b c₀ y u) s.1) else none)
  out s := s.2

attribute [local irreducible] inKey inDigest inPoint inStream Answer.first request chalAt add

theorem shares_useful (M : Str 64) (st : Fin 3 → Vector Rq 5 × Option (Str 48 × Bytes)) :
    (shares hℓ k X₀ b c₀ nb).session M ((shares hℓ k X₀ b c₀ nb).net.Useful 2) st 2 =
      .ask 1 (inKey hℓ k.pk) fun a => .ask 1 (inDigest hℓ M a) fun e => .ask 1 (inPoint hℓ wZero e) fun y =>
      .ask 1 (inStream hℓ y) fun u =>
      .ask 2 (inKey hℓ k.pk) fun a' => .ask 2 (inDigest hℓ M a') fun e' => .ask 2 (inPoint hℓ wZero e') fun y' =>
      .ask 2 (inStream hℓ y') fun u' =>
        .ret (if y.first 48 = y'.first 48 then some (y.first 48,
          restOf (add (times (chalAt X₀ b c₀ y u) (st 1).1) (times (chalAt X₀ b c₀ y' u') (st 2).1))) else none) := by
  simp [Signer.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, shares,
    Signer.net, Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ]
  rfl

/-- The signature on a message under the table `O`. -/
def sigOf (O : Input ℓ → Answer nb) (M : Str 64) : Str 48 × Bytes :=
  let y := points O (digest (shake X₀ O) k.pk M) wZero
  (y, restOf (times (chalOf (shake X₀ O) b c₀ y) (modq k.s1)))

theorem shares_full (M : Str 64) (st : Fin 3 → Vector Rq 5 × Option (Str 48 × Bytes)) (O : Input ℓ → Answer nb) :
    (((shares hℓ k X₀ b c₀ nb).session M (fun _ _ => True) st 2).tr O).length = 16 ∧
    ((shares hℓ k X₀ b c₀ nb).session M (fun _ _ => True) st 2).run O =
      ((shares hℓ k X₀ b c₀ nb).session M ((shares hℓ k X₀ b c₀ nb).net.Useful 2) st 2).run O := by
  rw [shares_useful]
  simp [Signer.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, shares,
    Signer.net, Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, Fin.exists_fin_succ, Tree.tr, Tree.run]
  exact if_pos rfl

/-- From the states of the set-up, the two answers add up to the challenge times $\mathbf{s}_1$. -/
theorem shares_run (M : Str 64) (ω) (O : Input ℓ → Answer nb) :
    ((shares hℓ k X₀ b c₀ nb).session M ((shares hℓ k X₀ b c₀ nb).net.Useful 2)
      (((shares hℓ k X₀ b c₀ nb).setup ω).run O).1.2 2).run O = some (sigOf k X₀ b c₀ O M) := by
  rw [shares_useful, sigOf, digest_eq hℓ, points_eq hℓ, ← chalAt_eq hℓ, ← share_add (share ω) (modq k.s1), ← times_add]
  exact if_pos rfl

/-- The plain conversion: the commitment `w` is the one class, and nothing changes. -/
def plain (V : Type) : Move V Unit where
  cls _ x := if x = w then some () else none
  target _ _ := w
  φ _ _ := 1
  conv _ σ := σ.2

/-- No call in the set-up, sixteen in a session, eight in its useful steps, and one point for each signer. -/
theorem shares_bounded : (shares hℓ k X₀ b c₀ nb).Bounded X₀ (plain wZero _) 2 1 16 8 1 := by
  refine ⟨fun _ _ => ⟨by simp [shares, Tree.tr], by simp [shares, Tree.run]⟩, fun s M O =>
    ⟨(shares_full hℓ k X₀ b c₀ M _ O).1.le, by rw [shares_useful]; simp [Tree.tr], fun F hF => ?_⟩⟩
  obtain ⟨g, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hF).2
  refine (List.countP_mono_left (q := fun e => decide (e.2 = g ∧ asPoint e.1 ≠ none)) fun e _ he => ?_).trans ?_
  · simp only [decide_eq_true_eq, mem_singleton] at he ⊢
    obtain ⟨h1, x, h2, -⟩ := he
    exact ⟨h1, by rw [h2]; simp⟩
  · rw [shares_useful]
    fin_cases g <;> simp [Tree.tr, point_key, point_digest, point_point, point_stream]

end LowerBounds.Rounds.Witness
