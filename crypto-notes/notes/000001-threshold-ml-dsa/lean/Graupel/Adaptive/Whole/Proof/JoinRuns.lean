import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Adaptive.Whole.Proof.Sim
/-! # Values of code with no draw, on fixed tables -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {Z α β : Type} {R : Z → Type} {E : Evaluator}

/-- A way to say that a program gives a value. -/
structure Runs (R : Z → Type) where
  run : ∀ {α : Type}, Prog Z R α → α → Prop
  ret : ∀ {α : Type} (a : α), run (pure a) a
  seq : ∀ {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {a b}, run p a → run (f a) b → run (p >>= f) b
/-- On a fixed table, and under a host that keeps its state. -/
def onTable (g : (z : Z) → R z) : Runs R := ⟨fun p a => fixed g p = .pure a, fun _ => rfl, fun h h' => by rw [fixed_bind, h, PMF.pure_bind, h']⟩
def onHost {τ : Type} (H : (z : Z) → τ → PMF (R z × τ)) (t : τ) : Runs R :=
  ⟨fun p a => lawWith H p t = .pure (a, t), fun _ => rfl, fun h h' => by rw [lawWith_seq, h, PMF.pure_bind, h']⟩
namespace Runs
variable (r : Runs R)
theorem map {p : Prog Z R α} {a} (f : α → β) (h : r.run p a) : r.run (f <$> p) (f a) := r.seq h (r.ret _)
theorem same {p : Prog Z R α} {a b} (h : r.run p a) (e : a = b) : r.run p b := e ▸ h
theorem each : ∀ {n : ℕ} {f : Fin n → Prog Z R α} {v : Fin n → α}, (∀ i, r.run (f i) (v i)) → r.run (each n f) v
  | 0, _, _, _ => r.same (r.ret _) (funext fun i => i.elim0)
  | _ + 1, _, v, h => r.seq (h 0) (r.seq (Runs.each fun i => h i.succ) (r.same (r.ret _) (Fin.cons_self_tail v)))
theorem ite {b : Prop} [Decidable b] {p q : Prog Z R α} {x y} (h : b → r.run p x) (h' : ¬ b → r.run q y) :
    r.run (if b then p else q) (if b then x else y) := by split_ifs with c; exacts [h c, h' c]
theorem among {V M : Type} [AddCommGroup V] {read : M × Party × Party → Prog Z R V} {e : M × Party × Party → V}
    (h : ∀ z, r.run (read z) (e z)) (n : M) (D : Finset Party) (j : Party) :
    r.run (Up.among read n (insert j D) j) (∑ k ∈ D.erase j, Up.signed j k (e (n, min j k, max j k))) := by
  refine r.same (r.map _ (r.each fun k => r.ite (fun _ => h _) fun _ => r.ret 0)) ?_
  rw [← sum_filter_add_sum_filter_not univ (· ∈ D.erase j), sum_eq_zero (s := filter (· ∉ D.erase j) _), add_zero]
  · refine sum_congr (by ext; simp) fun k l => ?_
    rw [if_pos ⟨mem_insert_self .., by simpa [erase_insert_eq_erase] using l⟩]
  · intro k l
    rw [if_neg fun c => (mem_filter.1 l).2 (by simpa [erase_insert_eq_erase] using c.2)]; simp [Up.signed]
end Runs

namespace Wide
/-- The oracles below, apart from the coin's. -/
def Plain : Top → Prop | .inl (.inr (.tau _)) => False | _ => True
variable (t : (z : Top) → z.Ans engine) (c : (z : Place) → z.Ans) (P : Setting E)
def hashV (y : Bytes) : Out := t (.inl (.inl (.inl (.h y))))
def digestV (pk : PK) (m : Bytes) : Bytes := take 64 (hashV t (take 64 (hashV t pk.encode) ++ m))
def streamsV (tau : Digest) (b : Fin 8) : Streams := t (.inl (.inr (.gen (t (.inl (.inr (.name tau b)))))))
def steerV (A : Mat) (mu : Bytes) (w : Rounded) : Option Pick :=
  let o j := hashV t (Proof.Signer.points Sign.row A mu w j); let c j := sampleInBall (hashV t (take 48 (o j)))
  (firstGood c).map fun j => (Sign.short (o j), c j)
def matricesV (τ : Name) (n : Seed) (l' : Fin P4) (k : Fin 5) : LockMatrix := t (.inl (.inl (.inr ⟨(τ, n), lockTag k l'⟩)))
def maskV (τ : Name) (j : Party) (sd : Key) : Sign.Fine := t (.inl (.inl (.inl (.hide τ j sd))))
def forgesV (T : Up.Table engine) (o : Output) (mus : List Bytes) : Bool := eval t (Up.forges T call o mus)
variable (v : RQ)
def At.nonceV (u : At E) : Pair :=
  let x := Sums.nonceShare E P.T u.B.t.signers u.b u.a u.j v; let at' : Context := ⟨u.B.rid P, u.a, 0⟩
  (fun i => smudge E .wide q (x (i.castAdd _)) (c ⟨u.j, u.s, .wideNoise, at'⟩ i),
    fun i => smudge E .narrow q (x (i.natAdd _)) (c ⟨u.j, u.s, .narrowNoise, at'⟩ i))
def Live.valueV (y : Live E) : ValueShare := smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare (Sums.holding P.T y.j v)
  y.B.t.signers (E.valueAt y.j P.T y.b y.a.position y.pick.2)) 0) (c ⟨y.j, y.s, .valueNoise, (y.onValue P).context P⟩ (0 : Fin 1))
def Live.lockV (y : Live E) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : LockShare := fun π =>
  let S := y.B.t.signers; let x := (y.onLock P v' l').context P
  if π.val < lockPlaces #S then smudge E .lock (2 ^ 11) (lockValues (Sums.holding P.T y.j v) S
    (matricesV t (y.B.rid P, y.a) y.pick.1 l') (y.products P l') π) (c ⟨y.j, y.s, .lockNoise, x⟩ π) +
    encodeString S y.j (c ⟨y.j, y.s, .unlock, x⟩) π else 0
def Live.responseV (y : Live E) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : ResponseShare :=
  raised (modq (y.toAt.nonceV c P v).1) + (fun i => (smudge E .flood (2 ^ 8 * q) (coefficients
    (phaseShare (Sums.holding P.T y.j v) y.B.t.signers (P.T.ctResponse y.pick.2)) (i.castLE (by decide)))
    (c ⟨y.j, y.s, .responseNoise, (y.onResponse P v').context P⟩ i) : ZMod _)) +
    maskV t (y.B.rid P, y.a) y.j (c ⟨y.j, y.s, .unlock, (y.onLock P v' l').context P⟩)
def Memory.worthV (m : Memory E) (x : Input E) (i : Party) : Pads := let y := m.live i x.batch x.attempt
  match x with
  | .w B a => (m.at' i B a).elim 0 fun u => (Common.image P.T.A (u.1.nonceV c P v), 0)
  | .value .. => y.elim 0 fun y => (0, y.valueV c P v, 0)
  | .lock _ _ v' a .. => y.elim 0 fun y => (0, 0, y.lockV t c P v v' ((v' a).getD 0), 0)
  | .response _ _ v' a _ => y.elim 0 fun y => (0, 0, 0, y.responseV t c P v v' ((v' a).getD 0))
variable {t c P v} {r : Runs R} {up : (z : Top) → Prog Z R (z.Ans engine)} (h : ∀ z, Plain z → r.run (up z) (t z))
section
include h
theorem run_hash (y) : r.run (Up.hashing up y) (hashV t y) := h _ trivial
theorem run_digest (pk m) : r.run (digest (Up.hashing up) pk m) (digestV t pk m) := r.seq (run_hash h _) (r.seq (run_hash h _) (r.ret _))
theorem run_streams (tau) (nb : Fin 8) : r.run (Up.streams up tau nb) fun b => streamsV t tau (b.castLE nb.2) :=
  r.each fun _ => r.seq (h _ trivial) (h _ trivial)
theorem run_steer (A mu w) : r.run (Up.steer up A mu w) (steerV t A mu w) :=
  r.seq (r.each fun _ => run_hash h _) (r.map _ (r.each fun _ => r.map _ (run_hash h _)))
theorem run_matrices (τ n l') : r.run (Up.multipliers up τ n l') (matricesV t τ n l') := r.each fun _ => h _ trivial
theorem run_mask (τ j sd) : r.run (Up.masking up τ j sd) (maskV t τ j sd) := h _ trivial
theorem run_forges (T o mus) : r.run (Up.forges T up o mus) (forgesV t T o mus) := by
  cases o with
  | none => exact r.ret _
  | some f =>
    refine r.seq (r.seq (r.seq (run_digest h ..) (r.seq (run_hash h _) (r.ret _))) (r.seq (run_hash h _) (r.ret _)))
      (r.seq (run_digest h ..) (r.same (r.ret _) ?_))
    rfl
end
variable {read : (z : Place) → Prog Z R z.Ans} {j : Party} (h' : ∀ z : Place, z.j = j → r.run (read z) (c z))
include h'
theorem run_nonce {u : At E} (e : u.j = j) : r.run (u.nonce P read v) (u.nonceV c P v) := r.seq (h' _ e) (r.seq (h' _ e) (r.ret _))
theorem run_value {y : Live E} (e : y.j = j) : r.run (y.value P read v) (y.valueV c P v) := r.map _ (h' _ e)
include h
theorem run_lock {y : Live E} (e : y.j = j) (v' l') : r.run (y.lock P read up v v' l') (y.lockV t c P v v' l') :=
  r.seq (run_matrices h ..) (r.seq (h' _ e) (r.seq (h' _ e) (r.ret _)))
theorem run_response {y : Live E} (e : y.j = j) (v' l') : r.run (y.response P read up v v' l') (y.responseV t c P v v' l') :=
  r.seq (run_nonce h' e) (r.seq (h' _ e) (r.seq (h' _ e) (r.seq (run_mask h ..) (r.ret _))))
theorem run_worth (m : Memory E) (x) (at' : ∀ B a, ∀ u ∈ m.at' j B a, u.1.j = j) (live : ∀ B a, ∀ y ∈ m.live j B a, y.j = j) :
    r.run (m.worth P read up v x j) (m.worthV t c P v x j) := by
  cases x <;> simp only [Memory.worth, Memory.worthV]
  · rename_i B a; cases e : m.at' j B a; exacts [r.ret _, r.map _ (run_nonce h' (at' _ _ _ e))]
  all_goals
    generalize e : m.live j _ _ = o
    cases o
    · exact r.ret _
  exacts [r.map _ (run_value h' (live _ _ _ e)), r.map _ (run_lock h h' (live _ _ _ e) ..), r.map _ (run_response h h' (live _ _ _ e) ..)]
end Wide
end Graupel.Falls
