import Adaptive.Statement.ZeroSum

/-!
# Masked programs on linear sharings

Secrets are shared by a linear scheme in which the points of a small set of parties can be cancelled: Shamir sharing of
degree `f` with sets of at most `f` parties is the main case. The ring of coefficients may be a product, with one factor for
each modulus, degree or committee. A program opens values in two ways. A *list* shows all shares of a linear form. It
needs a *direction*: a change of the secrets that reaches each value of this form and moves no earlier list, which a fresh
mask gives. A *padded sum* shows each party's local term under zero-sum masks, and the terms of a label add up to a
function of the secrets, as weighted products of two Shamir sharings do among more than `2 f` parties. A corruption shows
all shares and masks of a party.

The environment chooses each form, label and corruption after all that it has seen, so it stands for the coordinator
and the corrupt parties. The terms of a label are fixed by the label, so all parties that send under one label hold the
same opened values. Parties with unlike views send under unlike labels, or open two lists. The simulator below
reads the secrets only through the value of each list and the total of each label that closes. It holds a dummy
sharing, patches it at each list by a change that vanishes at the parties that are corrupt by then, and shows
dummy shares at a corruption. It needs no guess of who is corrupted later.

What the claim leaves out. A direction says that a form is independent of the earlier ones, and not that its value hides
anything: the key itself is a form with a direction. That the values and totals hide the key is the matter of the game on
secrets. A list opens whole, and a list of which only some honest parties send has no claim. Terms read shares alone, so
rounding, conversion between moduli, local coins, short keys and resharing are outside, and so is the joint
distribution with a pool of local values.
-/

namespace Adaptive.Openings

open Finset Classical

/-- A linear sharing with secrets in `A`, coins in `B` and shares in `Y`. For a small set of parties each change of the secret
comes with a change of the coins that keeps their shares. -/
structure Sharing (N : ℕ) (R A B Y : Type) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Y] [Module R Y] where
  plain : Fin N → A →ₗ[R] Y
  noise : Fin N → B →ₗ[R] Y
  Small : Finset (Fin N) → Prop
  small_of_subset : ∀ C D, C ⊆ D → Small D → Small C
  cancel : Finset (Fin N) → A →ₗ[R] B
  cancels : ∀ C, Small C → ∀ i ∈ C, ∀ e, plain i e + noise i (cancel C e) = 0

variable {N : ℕ} {V L R A B Y Γ : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Γ]

/-- The shares of party `i` of all values, for secrets `σ` and coins `c`. -/
def Sharing.share (D : Sharing N R A B Y) (σ : V → A) (c : V → B) (i : Fin N) : V → Y :=
  fun v => D.plain i (σ v) + D.noise i (c v)

/-- The public part of a program: the sharing, and for each label its set, the local term of each party and the total. -/
structure Program (N : ℕ) (V L R A B Y Γ : Type) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Γ] extends Sharing N R A B Y where
  S : L → Finset (Fin N)
  term : L → Fin N → (V → Y) → Γ
  total : L → (V → A) → Γ
  adds : ∀ ℓ (σ : V → A) (c : V → B), ∑ i ∈ S ℓ, term ℓ i (toSharing.share σ c i) = total ℓ σ

/-- Open the form `a` with the direction `d`, let party `i` send under a label, or corrupt party `i`. -/
inductive Act (N : ℕ) (V L R : Type)
  | list (a d : V → R)
  | send (i : Fin N) (ℓ : L)
  | corrupt (i : Fin N)

/-- All shares of a form, an output of the masks, or the shares of a party beside its masks. -/
inductive Out (N : ℕ) (V L Y Γ : Type)
  | nothing
  | shares (y : Fin N → Y)
  | padded (o : ZeroSum.Out N L Γ)
  | state (y : V → Y) (o : ZeroSum.Out N L Γ)

/-- The coins of all sharings, and the masks. -/
abbrev Tape (N : ℕ) (V L B Γ : Type) := (V → B) × ZeroSum.Tape N L Γ

variable [Fintype V] [DecidableEq L]

/-- A linear form on a vector of secrets, coins, shares or coefficients. -/
def form {M : Type} [AddCommGroup M] [Module R M] (a : V → R) (u : V → M) : M := ∑ v, a v • u v

/-- The direction reaches each value of the new form and moves no earlier form. Over a field the first condition says
that the form takes the value 1 on the direction, or is zero. -/
def Fresh (earlier : List (V → R)) (a d : V → R) : Prop := (∀ v, form a d * a v = a v) ∧ ∀ b ∈ earlier, form b d = 0

/-- The forms that were opened. A list with no fresh direction is refused. -/
noncomputable def opened : List (Act N V L R) → List (V → R)
  | [] => []
  | .list a d :: as => if Fresh (opened as) a d then a :: opened as else opened as
  | _ :: as => opened as

/-- The acts that the masks see, where `val ℓ i` is the value that party `i` sends under `ℓ`. -/
def padActs (val : L → Fin N → Γ) : List (Act N V L R) → List (ZeroSum.Act N L Γ)
  | [] => []
  | .list _ _ :: as => padActs val as
  | .send i ℓ :: as => .send i ℓ (val ℓ i) :: padActs val as
  | .corrupt i :: as => .corrupt i :: padActs val as

/-- The real system under the secrets `σ`. -/
noncomputable def real (P : Program N V L R A B Y Γ) (σ : V → A) :
    System (Act N V L R) (Out N V L Y Γ) (Tape N V L B Γ) :=
  fun as a t =>
    let val : L → Fin N → Γ := fun ℓ i => P.term ℓ i (P.share σ t.1 i)
    match a with
    | .list a d => if Fresh (opened as) a d then .shares fun i => form a (P.share σ t.1 i) else .nothing
    | .send i ℓ => .padded (ZeroSum.real P.S 0 (padActs val as) (.send i ℓ (val ℓ i)) t.2)
    | .corrupt i => .state (P.share σ t.1 i) (ZeroSum.real P.S 0 (padActs val as) (.corrupt i) t.2)

/-- What the simulator is told: the value of a list, who acts, whether the masks take the act, the totals of labels
that close, and under which labels a corrupted party has sent. -/
inductive Leak (N : ℕ) (V L R A Γ : Type)
  | refused
  | list (a d : V → R) (value : A)
  | send (i : Fin N) (ℓ : L) (taken : Prop) (total : Option Γ)
  | corrupt (i : Fin N) (taken : Prop) (totals : L → Option Γ) (sent : L → Bool)

/-- The ideal functionality, the only reader of the secrets. -/
noncomputable def leak (P : Program N V L R A B Y Γ) (σ : V → A) (as : List (Act N V L R)) :
    Act N V L R → Leak N V L R A Γ
  | .list a d => if Fresh (opened as) a d then .list a d (form a σ) else .refused
  | .send i ℓ =>
    let b := ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)
    .send i ℓ (b.MaySend P.S i ℓ) (if (b.step P.S (.send i ℓ 0)).Closed P.S ℓ then some (P.total ℓ σ) else none)
  | .corrupt i =>
    let b := ZeroSum.book P.S (padActs (0 : L → Fin N → Γ) as)
    .corrupt i (i ∉ b.corrupt)
      (fun ℓ => if b.MaySend P.S i ℓ ∧ (b.step P.S (.corrupt i)).Closed P.S ℓ then some (P.total ℓ σ) else none)
      (fun ℓ => (b.sent ℓ i).isSome)

/-- All leaks of a list of acts. -/
noncomputable def leaks (P : Program N V L R A B Y Γ) (σ : V → A) : List (Act N V L R) → List (Leak N V L R A Γ)
  | [] => []
  | a :: as => leak P σ as a :: leaks P σ as

/-- The simulator's state: who is corrupt, the dummy secrets, and the patches on the coins. -/
structure Dummy (N : ℕ) (V A B : Type) where
  corrupt : Finset (Fin N)
  secret : V → A
  patch : V → B

/-- The state after a list of leaks. A list moves the dummy secrets along its direction, by what is missing to the value,
and the coins so that the shares of corrupt parties stay. -/
noncomputable def dummy (D : Sharing N R A B Y) : List (Leak N V L R A Γ) → Dummy N V A B
  | [] => ⟨∅, 0, 0⟩
  | .list a d value :: ls =>
    let s := dummy D ls
    let gap := value - form a s.secret
    ⟨s.corrupt, fun v => s.secret v + d v • gap, fun v => s.patch v + D.cancel s.corrupt (d v • gap)⟩
  | .corrupt i _ _ _ :: ls => let s := dummy D ls; ⟨insert i s.corrupt, s.secret, s.patch⟩
  | _ :: ls => dummy D ls

/-- The dummy shares of party `i`. -/
noncomputable def shown (D : Sharing N R A B Y) (c : V → B) (ls : List (Leak N V L R A Γ)) (i : Fin N) : V → Y :=
  D.share (dummy D ls).secret (c + (dummy D ls).patch) i

/-- A total less the terms of the corrupt parties of the set, on dummy shares. -/
noncomputable def honestPart (P : Program N V L R A B Y Γ) (c : V → B) (ls : List (Leak N V L R A Γ)) (ℓ : L)
    (total : Γ) : Γ :=
  total - ∑ j ∈ P.S ℓ ∩ (dummy P.toSharing ls).corrupt, P.term ℓ j (shown P.toSharing c ls j)

/-- What the simulator of the masks is told for one leak. -/
noncomputable def padLeak (P : Program N V L R A B Y Γ) (c : V → B) (ls : List (Leak N V L R A Γ)) :
    Leak N V L R A Γ → ZeroSum.Leak N L Γ
  | .send i ℓ taken total => if taken then .send i ℓ (total.map (honestPart P c ls ℓ)) else .nothing
  | .corrupt i taken totals sent =>
    if taken then
      .corrupt i (fun ℓ => (totals ℓ).map (honestPart P c (.corrupt i taken totals sent :: ls) ℓ))
        (fun ℓ => if sent ℓ then some (P.term ℓ i (shown P.toSharing c ls i)) else none)
    else .nothing
  | _ => .nothing

/-- What the simulator of the masks was told so far. -/
noncomputable def padLeaks (P : Program N V L R A B Y Γ) (c : V → B) :
    List (Leak N V L R A Γ) → List (ZeroSum.Leak N L Γ)
  | [] => []
  | .refused :: ls => padLeaks P c ls
  | .list _ _ _ :: ls => padLeaks P c ls
  | l :: ls => padLeak P c ls l :: padLeaks P c ls

/-- The simulator: a system whose acts are leaks. -/
noncomputable def simulator (P : Program N V L R A B Y Γ) :
    System (Leak N V L R A Γ) (Out N V L Y Γ) (Tape N V L B Γ) :=
  fun ls l t =>
    let o := ZeroSum.simulator P.S (padLeaks P t.1 ls) (padLeak P t.1 ls l) t.2
    match l with
    | .refused => .nothing
    | .list a d value => .shares fun i => form a (shown P.toSharing t.1 (.list a d value :: ls) i)
    | .send _ _ _ _ => .padded o
    | .corrupt i _ _ _ => .state (shown P.toSharing t.1 ls i) o

/-- The ideal system: the simulator behind the functionality. -/
noncomputable def ideal (P : Program N V L R A B Y Γ) (σ : V → A) :
    System (Act N V L R) (Out N V L Y Γ) (Tape N V L B Γ) :=
  fun as a t => simulator P (leaks P σ as) (leak P σ as a) t

/-- The parties that a list of acts corrupts. -/
def corrupted : List (Act N V L R) → Finset (Fin N)
  | [] => ∅
  | .corrupt i :: as => insert i (corrupted as)
  | _ :: as => corrupted as

/-- **Masked programs.** An event on views whose corrupt set is small and leaves an honest party in each set has the same
chance in the real system and with the simulator, for all secrets and each environment. -/
def Claim : Prop :=
  ∀ (N : ℕ) (V L R A B Y Γ : Type) [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Fintype B] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Γ] [Fintype Γ] (P : Program N V L R A B Y Γ) (σ : V → A)
    (env : Env (Act N V L R) (Out N V L Y Γ)) (n : ℕ) (W : List (Act N V L R × Out N V L Y Γ) → Prop),
    (∀ v, W v → P.Small (corrupted (v.map Prod.fst)) ∧ ∀ ℓ, ∃ j ∈ P.S ℓ, j ∉ corrupted (v.map Prod.fst)) →
    chance (real P σ) env n W = chance (ideal P σ) env n W

end Adaptive.Openings
