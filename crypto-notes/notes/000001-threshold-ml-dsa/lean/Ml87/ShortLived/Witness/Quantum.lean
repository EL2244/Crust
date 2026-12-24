import Ml87.ShortLived.Proof.QuantumLayer
import Ml87.ShortLived.Witness.Sure
import Ml87.Common.Hops.Proof.Basic
-- A copy of `ShortLived.Witness.Quantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The quantum claims: a witness for the premises, and two controls for `Solves` -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Function
variable (S : Signer)

/-! ## An adversary with one call in superposition -/
/-- One slot over two points of `H`, which adds a bit of the answer. -/
def probing : Quantum.Attacker (Rho × Mat) (Move S.X S.Off) Move.Reply (Bytes × List Sig) where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask (.hash [if x then 1 else 0]) fun o => .ret ((o 0).val : ZMod 2)) (.ret ([], []))
/-- It meets the premises of `BoundQuantum` with one quantum call, and not with none. -/
def Probes : Prop := ∀ S : Signer, (probing S).Caps Move.isHash 1 1 1 0 ∧
  (∀ a, Leaves (fun r => r.2.length ≤ 0) ((probing S).shadow a)) ∧ ¬ (probing S).Caps Move.isHash 1 0 1 0
theorem probes : Probes := fun S =>
  ⟨⟨by simp [Quantum.mass, probing, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩,
  fun _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl, fun h => Nat.not_succ_le_zero 0 (h.2 0).2.1⟩

/-! ## A reduction that notes the adversary's calls is no solver -/
/-- Runs the adversary, refuses its other moves, and says whether it called `H`. -/
def noting (𝒜 : Adversary S) (_ : Unit) : Prg Bool :=
  Prod.snd <$> (𝒜 0).serve (fun x b => match x with
    | .hash y => (·, true) <$> call y
    | .key .. => pure (none, b) | .open .. => pure (none, b) | .answer _ => pure (none, b)) false
def NotingFails : Prop := ∀ (S : Signer) (m n : ℕ), ¬ Solves (noting S) m n
theorem fixed_aside {Q Z α : Type} {R : Q → Type} {V : Z → Type} [IsEmpty Z] (ν : (z : Z) → PMF (V z)) (g : (x : Q) → R x)
    (p : Prog (Q ⊕ Z) (Two R V) α) (T) : fixed g (Prod.fst <$> p.serve (keeps ν) T) =
      fixed (V := Two R V) (fun | .inl x => g x | .inr z => isEmptyElim z) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih =>
    rcases x with x | z
    · exact ih (g x)
    · exact (IsEmpty.false z).elim
theorem notingFails : NotingFails := fun S m n ⟨L, table, ans, _, hF, reads, _, u, _⟩ => by
  have : IsEmpty L.Z := ⟨fun z => nomatch u.2 z⟩
  let g : Bytes → Out := fun _ => 0
  have e : fixed g (L.run (fun _ => .ask (.hash []) fun _ => .ret ([], [])) ()) = fixed g (L.run (fun _ => .ret ([], [])) ()) := by
    refine (fixed_aside ..).trans (Eq.trans ?_ (fixed_aside ..).symm)
    rw [fixed_bind, fixed_bind]
    refine congrArg _ (funext fun y => ?_)
    show fixed _ (((L.host (.hash []) y.2).bind fun r => .ret (([], []), r.2)) >>= _) = _
    rw [reads y.2 (.hash []) rfl]
    exact (congrArg (fixed _) ((Law.bind_assoc ..).trans (Law.map_bind ..))).trans ((fixed_bind ..).trans (PMF.bind_const _ (fixed _ (L.last ([], []) y.2))))
  rw [← hF, ← hF] at e
  have : (PMF.pure true : PMF Bool) true = PMF.pure false true := congrArg (· true) e
  simp at this

/-! ## The size of the table binds -/
/-- Refuses all moves but the calls of `H`, which it answers from the fixed table `t`, or else passes on. -/
def fromTable (t : Bytes → Option Out) : (x : Move S.X S.Off) → Unit → Prg (x.Reply × Unit)
  | .hash y, u => (·, u) <$> look t y
  | .key .., u => pure (none, u) | .open .., u => pure (none, u) | .answer _, u => pure (none, u)
/-- Runs the adversary on that host, and passes its output on. -/
def onTable (t : Bytes → Option Out) (𝒜 : Adversary S) (_ : Unit) : Prg (Bytes × List Sig) :=
  Prod.fst <$> (𝒜 0).serve (fromTable S t) ()
/-- It is a solver at `m` exactly if `t` has at most `m` points. So no shorter code of a table meets the count. -/
def TableBinds : Prop := ∀ (S : Signer) (t : Bytes → Option Out) (m n : ℕ),
  Solves (onTable S t) m n ↔ {x | t x ≠ none}.encard ≤ m
open Hop Quantum Layers in
theorem solves_onTable (t : Bytes → Option Out) {m : ℕ} (n : ℕ) (h : {x | t x ≠ none}.encard ≤ m) : Solves (onTable S t) m n := by
  let L : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) Unit (fun _ : Bytes => Out) (Bytes × List Sig) :=
    ⟨Unit, Empty, Nothing, fun e => e.elim, fun _ => pure (0, ()), fun x u => up (fromTable S t x u), fun out _ => pure out⟩
  have host (y) (s : Unit) : L.host (.hash y) s = (·, s) <$> up (look t y) := up_map ..
  have r : L.Reads Move.isHash (fun _ => true) (fun _ => t) (reading S) id :=
    { host := fun s x hx => by
        cases x with
        | hash y => exact host y s
        | _ => cases hx
      weigh := (reads S (I' := Empty) (α' := Unit) (·.elim) (·.elim) (·.elim) fun _ => le_rfl).weigh }
  have sh : Shaped L Move.isHash (fun _ => true) (fun _ => t) (fun t => {x | t x ≠ none}.encard ≤ m) id n 1 False :=
    ⟨_, fun _ => True, r, ⟨fun _ => trivial, fun x _ hx _ => by
      cases x with
      | hash y => exact absurd rfl hx
      | _ => trivial, fun _ _ _ => trivial⟩, fun _ _ => h, nofun⟩
  have run (𝒜 : Adversary S) : onTable S t 𝒜 = L.run 𝒜 := funext fun _ =>
    ((congrArg (fun p => aside L.ν (Prog.bind p fun r : (Bytes × List Sig) × Unit => .ret r.1)) (serve_under (fromTable S t) (𝒜 0) ())).trans
      (aside_up_bind ..)).symm
  have fw : Forwards L Move.isHash fun _ => true := forwards_of_reads r fun t x hx => by
    cases x with
    | hash y =>
      show (∃ v, up (look t y) = _) ∨ ∃ z e, _ ∧ up (look t y) = _
      unfold look
      cases t y with
      | none => exact .inr ⟨.inl y, rfl, rfl, rfl⟩
      | some v => exact .inl ⟨v, rfl⟩
    | _ => cases hx
  obtain ⟨ans, red⟩ := sh.reduction run rfl (kinds := []) (m := 1) ⟨fun e => e.elim, fun e => e.elim⟩ small_hash (small_const _)
    (.inr (.inr ⟨fw, le_rfl⟩))
  exact ⟨L, fun _ => t, ans, fun y s => (host y s).trans (congrArg _ (up_look t y)), red⟩
theorem tableBinds : TableBinds := fun S t m n => by
  refine ⟨fun ⟨L, table, ans, looks, hF, _, _, u, _, _, all⟩ => ?_, solves_onTable S t n⟩
  let done : Prg (Bytes × List Sig) → Prop | .ret _ => True | _ => False
  obtain ⟨y, first⟩ : ∃ y, L.first () = .ret y := by
    have e := congrFun (hF fun _ => .ret ([], [])) ()
    unfold Layer.run at e
    rcases c : L.first () with y | ⟨p, k⟩ | ⟨x | z, k⟩ <;> rw [c] at e
    exacts [⟨y, rfl⟩, False.elim ((congrArg done e).mp trivial), False.elim ((congrArg done e).mp trivial), nomatch u.2 z]
  have fits : {x | table y.2 x ≠ none}.encard ≤ m := by
    have c := (((all ⟨(probing S).S, (probing S).start, fun _ => .ret ([], [])⟩ 0 0 0 0 fun _ => trivial).1
      ⟨(probes S).1.1, fun _ => trivial⟩).1 ()).2.2.1
    change Law.Spends _ (L.first ()) _ _ at c
    rw [first] at c
    exact c.1
  refine (Set.encard_le_encard fun x hx hs => ?_).trans fits
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
  have e := congrFun (hF fun _ => .ask (.hash x) fun _ => .ret ([], [])) ()
  unfold Layer.run at e
  rw [first] at e
  change Prod.fst <$> Prog.bind (_ <$> look t x) _ = aside _ (Prog.bind (Prog.bind (L.host (.hash x) y.2) _) _) at e
  rw [looks, look, lookBelow, hv, hs] at e
  exact (congrArg done e).mp trivial
end ShortLived.Witness
