import Adaptive.Statement.Openings

/-!
# Masked programs on values that the parties deal

Here the parties make the sharings themselves. Each dealt value has a dealer, which draws its secret and its coins, and a
matrix extracts from the dealt values the outputs on which a masked program runs. A corruption shows all shares that the
party got over private channels, all that it dealt, and its masks: its history, with nothing erased.

The functionality draws the secrets of the outputs uniformly, apart from all that the simulator holds, and tells the
simulator only the value of each list and the total of each label that closes. So the adversary's view and these secrets
have the joint distribution of the real run.

What the claim leaves out. Each dealer deals uniform values from the tape, also one that is corrupt when it deals. A
corrupt dealer that deals another sharing of the same scheme shifts the outputs by a sharing that the adversary knows; Lemma L3 of proofs/adaptive-tools.md
covers this case. Dealings outside the scheme, and tests on the values of one dealer,
are not simulated. Under late corruption such a test loses up to 14.7 bits of soundness at `f = 8` and 64.9 bits at
`f = 33` among `2 f + 1` parties, and 19.0 bits among 25 and 87.2 bits among 100 (`LateTestClaim`). The view holds no message of the dealing, so channels are ideal: they show nothing until an
end is corrupted. The step from a KEM and a random oracle to such channels is Lemma N0 with the tool N1, in section 5 of that file. The limits on terms and lists
are those of `Openings`.
-/

namespace Adaptive.Dealt

open Finset Classical Openings

/-- A masked program on the outputs `U`, the dealer of each value, the matrix of the extraction, and for each small set a right
inverse that uses values of other dealers alone. -/
structure Program (N : ℕ) (V U L R A B Y Γ : Type) [Fintype V] [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup Y] [Module R Y] [AddCommGroup Γ]
    extends Openings.Program N U L R A B Y Γ where
  dealer : V → Fin N
  matrix : U → V → R
  reach : Finset (Fin N) → V → U → R
  matrix_reach : ∀ C, Small C → ∀ u u', ∑ v, matrix u v * reach C v u' = if u = u' then 1 else 0
  reach_outside : ∀ C v, dealer v ∈ C → reach C v = 0

/-- All shares of a form, an output of the masks, or the history of a party. -/
inductive Out (N : ℕ) (V L A B Y Γ : Type)
  | nothing
  | shares (y : Fin N → Y)
  | padded (o : ZeroSum.Out N L Γ)
  | history (got : V → Y) (dealt : V → Option (A × B)) (o : ZeroSum.Out N L Γ)

/-- Secrets of dealt values, secrets of outputs (which only the functionality reads), coins and masks. -/
abbrev Tape (N : ℕ) (V U L A B Γ : Type) := ((V → A) × (U → A)) × (V → B) × ZeroSum.Tape N L Γ

variable {N : ℕ} {V U L R A B Y Γ : Type} [Fintype V] [Fintype U] [DecidableEq L] [CommRing R] [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup Y] [Module R Y] [AddCommGroup Γ]

/-- The extraction, on secrets, coins or shares. -/
def Program.extract (P : Program N V U L R A B Y Γ) {M : Type} [AddCommGroup M] [Module R M] (y : V → M) : U → M :=
  fun u => form (P.matrix u) y

/-- What party `i` dealt. -/
noncomputable def own (P : Program N V U L R A B Y Γ) (s : V → A) (c : V → B) (i : Fin N) : V → Option (A × B) :=
  fun v => if P.dealer v = i then some (s v, c v) else none

/-- The real system. -/
noncomputable def real (P : Program N V U L R A B Y Γ) :
    System (Act N U L R) (Out N V L A B Y Γ) (Tape N V U L A B Γ) :=
  fun as a t =>
    let got : Fin N → V → Y := P.share t.1.1 t.2.1
    let val : L → Fin N → Γ := fun ℓ i => P.term ℓ i (P.extract (got i))
    match a with
    | .list a d => if Fresh (opened as) a d then .shares fun i => form a (P.extract (got i)) else .nothing
    | .send i ℓ => .padded (ZeroSum.real P.S 0 (padActs val as) (.send i ℓ (val ℓ i)) t.2.2)
    | .corrupt i => .history (got i) (own P t.1.1 t.2.1 i) (ZeroSum.real P.S 0 (padActs val as) (.corrupt i) t.2.2)

/-- The simulator's patches after a list of leaks, for dummy outputs that start at `start`. A list moves values of
dealers that are honest at that time. -/
noncomputable def dummy (P : Program N V U L R A B Y Γ) (start : U → A) : List (Leak N U L R A Γ) → Dummy N V A B
  | [] => ⟨∅, 0, 0⟩
  | .list a d value :: ls =>
    let s := dummy P start ls
    let gap := value - form a (start + P.extract s.secret)
    let move : V → A := fun v => form (P.reach s.corrupt v) fun u => d u • gap
    ⟨s.corrupt, fun v => s.secret v + move v, fun v => s.patch v + P.cancel s.corrupt (move v)⟩
  | .corrupt i _ _ _ :: ls => let s := dummy P start ls; ⟨insert i s.corrupt, s.secret, s.patch⟩
  | _ :: ls => dummy P start ls

/-- The dummy secrets and coins with their patches. -/
noncomputable def patched (P : Program N V U L R A B Y Γ) (s : V → A) (c : V → B) (ls : List (Leak N U L R A Γ)) :
    (V → A) × (V → B) :=
  (s + (dummy P (P.extract s) ls).secret, c + (dummy P (P.extract s) ls).patch)

/-- The dummy shares of party `i`. -/
noncomputable def shown (P : Program N V U L R A B Y Γ) (s : V → A) (c : V → B) (ls : List (Leak N U L R A Γ))
    (i : Fin N) : V → Y :=
  P.share (patched P s c ls).1 (patched P s c ls).2 i

/-- A total less the terms of the corrupt parties of the set, on dummy shares. -/
noncomputable def honestPart (P : Program N V U L R A B Y Γ) (s : V → A) (c : V → B) (ls : List (Leak N U L R A Γ))
    (ℓ : L) (total : Γ) : Γ :=
  total - ∑ j ∈ P.S ℓ ∩ (dummy P (P.extract s) ls).corrupt, P.term ℓ j (P.extract (shown P s c ls j))

/-- What the simulator of the masks is told for one leak. -/
noncomputable def padLeak (P : Program N V U L R A B Y Γ) (s : V → A) (c : V → B) (ls : List (Leak N U L R A Γ)) :
    Leak N U L R A Γ → ZeroSum.Leak N L Γ
  | .send i ℓ taken total => if taken then .send i ℓ (total.map (honestPart P s c ls ℓ)) else .nothing
  | .corrupt i taken totals sent =>
    if taken then
      .corrupt i (fun ℓ => (totals ℓ).map (honestPart P s c (.corrupt i taken totals sent :: ls) ℓ))
        (fun ℓ => if sent ℓ then some (P.term ℓ i (P.extract (shown P s c ls i))) else none)
    else .nothing
  | _ => .nothing

/-- What the simulator of the masks was told so far. -/
noncomputable def padLeaks (P : Program N V U L R A B Y Γ) (s : V → A) (c : V → B) :
    List (Leak N U L R A Γ) → List (ZeroSum.Leak N L Γ)
  | [] => []
  | .refused :: ls => padLeaks P s c ls
  | .list _ _ _ :: ls => padLeaks P s c ls
  | l :: ls => padLeak P s c ls l :: padLeaks P s c ls

/-- The simulator. Its tape holds a dummy dealing and masks, and no secret of an output. -/
noncomputable def simulator (P : Program N V U L R A B Y Γ) :
    System (Leak N U L R A Γ) (Out N V L A B Y Γ) ((V → A) × (V → B) × ZeroSum.Tape N L Γ) :=
  fun ls l t =>
    let o := ZeroSum.simulator P.S (padLeaks P t.1 t.2.1 ls) (padLeak P t.1 t.2.1 ls l) t.2.2
    match l with
    | .refused => .nothing
    | .list a d value => .shares fun i => form a (P.extract (shown P t.1 t.2.1 (.list a d value :: ls) i))
    | .send _ _ _ _ => .padded o
    | .corrupt i _ _ _ =>
      .history (shown P t.1 t.2.1 ls i) (own P (patched P t.1 t.2.1 ls).1 (patched P t.1 t.2.1 ls).2 i) o

/-- The ideal system: the functionality reads uniform secrets of the outputs, and the simulator the rest of the tape. -/
noncomputable def ideal (P : Program N V U L R A B Y Γ) :
    System (Act N U L R) (Out N V L A B Y Γ) (Tape N V U L A B Γ) :=
  fun as a t => simulator P (leaks P.toProgram t.1.2 as) (leak P.toProgram t.1.2 as a) (t.1.1, t.2)

/-- The chance of an event on the view and on a function of the tape. -/
noncomputable def joint {Act Out Tape Sec : Type} [Fintype Tape] (sys : System Act Out Tape) (secret : Tape → Sec)
    (env : Env Act Out) (n : ℕ) (W : List (Act × Out) → Sec → Prop) : ℝ :=
  (Nat.card {t : Tape // W (view sys env t n) (secret t)} : ℝ) / Fintype.card Tape

/-- **Dealt programs.** An event on the view and the secrets of the outputs, whose views have a small corrupt set that leaves
an honest party in each set, has the same chance in the real system and in the ideal one, for each environment. -/
def Claim : Prop :=
  ∀ (N : ℕ) (V U L R A B Y Γ : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L]
    [CommRing R] [AddCommGroup A] [Module R A] [Fintype A] [AddCommGroup B] [Module R B] [Fintype B] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Γ] [Fintype Γ] (P : Program N V U L R A B Y Γ)
    (env : Env (Act N U L R) (Out N V L A B Y Γ)) (n : ℕ)
    (W : List (Act N U L R × Out N V L A B Y Γ) → (U → A) → Prop),
    (∀ v σ, W v σ → P.Small (corrupted (v.map Prod.fst)) ∧ ∀ ℓ, ∃ j ∈ P.S ℓ, j ∉ corrupted (v.map Prod.fst)) →
    joint (real P) (fun t => P.extract t.1.1) env n W = joint (ideal P) (fun t => t.1.2) env n W

end Adaptive.Dealt
