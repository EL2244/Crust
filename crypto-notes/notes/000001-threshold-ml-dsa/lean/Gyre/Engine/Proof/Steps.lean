import Gyre.Engine.Proof.Defs
/-! # The steps of the proof, as statements -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S α : Type}

/-! ## One batch: a circuit by sums, the check, and a rest -/
def batch [CommRing S] [Algebra Fq S] (τ : ℕ → S) (c : Circ S α) (k : α → Plan S) : Plan S :=
  bySums (fun a cs => check τ cs (k a)) c []
/-- The result of a circuit on the sums at the head of a transcript. -/
def walk : Circ S α → View p → Option α
  | .ret a, _ => some a
  | .ask _ k, .sums o :: V => walk (k o) V
  | _, _ => none
/-- `V` ends with the event at which the program locks. -/
def Plan.LocksAt (c : Plan S) (V : View p) : Prop := (c.run V).2 = true ∧ (c.run V.dropLast).2 = false
/-- Before the lock a batch does not read its rest. It locks at one kind of place: after its only echo and the ends. -/
def Shape : Prop := ∀ (p : Setup) (S α : Type) [CommRing S] [Algebra Fq S] (τ : ℕ → S) (c : Circ S α) (k k' : α → Plan S) (V : View p),
  (((batch τ c k).run V).2 = false → ((batch τ c k').run V).2 = false ∧
    ((batch τ c k).run V).1.front = ((batch τ c k').run V).1.front ∧ ((batch τ c k).run V).1.front.1 ∈ ({0, 1, 2, 3, 8} : Set ℕ)) ∧
  ((batch τ c k).LocksAt V → ∃ a V₀ o, walk c V = some a ∧ ((batch τ c k).run V).1 = k a ∧ V = V₀ ++ [.echoed, .shown o] ∧
    ((batch τ c k).run V₀).1.front.1 = 2) ∧
  (∀ V', V <+: V' → ((batch τ c k).run V').2 = false → ((batch τ c k).run V).1.front.1 = 2 →
    ((batch τ c k).run V').1.front.1 = 2 → V = V') ∧
  (((batch τ c k).run V).2 = false → ((batch τ c k).run V).1.front.1 = 3 →
    ∃ V₀, V = V₀ ++ [.echoed] ∧ ((batch τ c k).run V₀).1.front.1 = 2)
/-- Programs commute with maps of algebras, and on sharings of degree `f` they keep their degrees. -/
def Natural : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) H E n (task : Task p),
  (∀ (S S' : Type) [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] (φ : S →ₐ[Fq] S') s1 τ,
    programIn Γ H E n (φ ∘ s1) (φ ∘ τ) task = (programIn Γ H E n s1 τ task).map φ) ∧
  (∀ f (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]), (∀ i, (s1 i).natDegree ≤ f) → (∀ x, (τ x).natDegree ≤ f) →
    (programIn Γ H E n s1 τ task).Low f) ∧
  ∀ (S S' : Type) (φ : S → S') (c : Plan S) (V : View p), (c.map φ).run V = ((c.run V).1.map φ, (c.run V).2)

/-! ## Soundness -/
/-- Each vector of sums has the length that the program asks for, as the rule for `sums` checks. -/
def Plan.Sized (c : Plan S) (V : View p) : Prop := ∀ V₀ o, V₀ ++ [.sums o] <+: V → o.length = (c.run V₀).1.front.2.1.length
/-- At each transcript few challenges are bad. If a batch locks with no bad challenge and with true ends, all its sums are true. -/
def CheckSound : Prop := ∀ (p : Setup) (α : Type) (τ : ℕ → Fq) (c : Circ Fq α), ∃ bad : View p → Finset (Ext Fq),
  (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ (k : α → Plan Fq) V, (batch τ c k).LocksAt V → (batch τ c k).Sized V →
    (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
    (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((batch τ c k).run V₀).1.front.2.1) → (batch τ c k).True V
/-- Few values of `γ` are bad for a header, and at any other value the passing points lie on the rows' polynomials. -/
def DealSound : Prop := ∀ p : Setup, p.Ok →
  (∀ (M : Members p) v, (badDeal M v).ncard ≤ (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows) ∧
  ∀ (ω : Coins p) M h i k v, h i = some k → k.points = some v → #{i | (M i).isSome} ≤ p.T + p.f → k.gamma ∉ badDeal M v →
    ∀ t, (rowPoly ω M h i t).natDegree ≤ p.f ∧ ∀ j ∈ passing M k v, (rowPoly ω M h i t).eval (point j) = v j t

/-! ## Redrawing hidden values -/
/-- In the clear. `c` reads the tape from place 2,944 on. If a bijection `Φ` on tapes and draws leaves the first 2,944 places alone,
it extends to one that moves these masks too and keeps true every transcript on which `Φ` keeps the openings of `c`. -/
def RedrawCheck : Prop := ∀ (p : Setup) (α Δ : Type) (n : ℕ) (_ : 2944 ≤ n) (c : (ℕ → Fq) → Circ Fq α)
  (_ : ∀ τ τ', (∀ x, 2944 ≤ x → τ x = τ' x) → c τ = c τ') (Φ : (Fin n → Fq) × Δ ≃ (Fin n → Fq) × Δ)
  (_ : ∀ τ δ (x : Fin n), x.val < 2944 → (Φ (τ, δ)).1 x = τ x)
  (_ : ∀ τ τ' δ, (∀ x : Fin n, 2944 ≤ x.val → τ x = τ' x) →
    (Φ (τ, δ)).2 = (Φ (τ', δ)).2 ∧ ∀ x : Fin n, 2944 ≤ x.val → (Φ (τ, δ)).1 x = (Φ (τ', δ)).1 x) (V : View p),
  ∃ Θ : (Fin n → Fq) × Δ ≃ (Fin n → Fq) × Δ, ∀ τ δ,
    ((Θ (τ, δ)).2 = (Φ (τ, δ)).2 ∧ ∀ x : Fin n, 2944 ≤ x.val → (Θ (τ, δ)).1 x = (Φ (τ, δ)).1 x) ∧
    ((c (nth (Φ (τ, δ)).1)).run.1 = (c (nth τ)).run.1 → ∀ k k', (batch (nth (Θ (τ, δ)).1) (c (nth (Θ (τ, δ)).1)) k).LocksAt V →
      (batch (nth (Θ (τ, δ)).1) (c (nth (Θ (τ, δ)).1)) k).True V →
      (batch (nth τ) (c (nth τ)) k').LocksAt V ∧ (batch (nth τ) (c (nth τ)) k').True V)
/-- On coins. A bijection on the extracted values of one batch lifts to the coins of its honest dealers. It keeps their headers,
their points at a set `C'` of `f` parties that holds the corrupt ones, and the coins of all other processes. -/
def Lift : Prop := ∀ (p : Setup) (_ : p.Ok) (Δ : Type) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p))
  (_ : p.T ≤ #D) (_ : ∀ i ∈ D, i ∉ p.C → (h i).bind (·.points) = none ∧ ∃ m ∈ M i, m < p.procs)
  (_ : ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome) (_ : ∀ i ∈ D, ∀ j ∈ D, i ∉ p.C → j ∉ p.C → M i = M j → i = j)
  (r : ℕ) (_ : r ≤ p.rows) (_ : ∀ i ∈ D, i ∉ p.C → ∃ k ∈ h i, k.rows = r)
  (γ : Party p → Ext Fq) (Θ : (Fin (r * (#D - p.f)) → Fq) × Δ ≃ (Fin (r * (#D - p.f)) → Fq) × Δ),
  ∃ Λ : Coins p × Δ ≃ Coins p × Δ, ∀ ω δ,
    ((fun x => tapeClear (Λ (ω, δ)).1 M D h x.val), (Λ (ω, δ)).2) = Θ (fun x => tapeClear ω M D h x.val, δ) ∧
    (∀ m : Fin p.procs, (∀ i ∈ D, i ∉ p.C → M i ≠ some m.val) → (Λ (ω, δ)).1 m = ω m) ∧
    (∀ m t, ∀ c ∈ p.padded, (Coins.of (Λ (ω, δ)).1 m t).at c = (ω.of m t).at c) ∧
    ∀ i ∈ D, i ∉ p.C → ∀ m ∈ M i, header r (Coins.of (Λ (ω, δ)).1 m) (γ i) = header r (ω.of m) (γ i)

/-! ## Private random oracles -/
section Oracles
variable {Z Z' β σ σ' : Type} {V : Z → Type} {V' : Z' → Type}
/-- A bijection of the answers at each input changes nothing. -/
def Shift : Prop := ∀ (Z' β : Type) (V' : Z' → Type) [∀ z, Fintype (V' z)] [∀ z, Nonempty (V' z)] (θ : (z : Z') → V' z ≃ V' z)
  (c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') β),
  Env.closed.law (aside (fun z => unif (V' z)) c) = Env.closed.law (aside (fun z => unif (V' z)) (c.via fun
    | .inl e => e.elim
    | .inr z => θ z <$> call (R := Two (fun _ : Empty => Unit) V') (.inr z)))
end Oracles

/-! ## The game with fresh draws -/
/-- The real game on given coins. -/
def real (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (ω : Coins p) :
    Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × State p × Unit) :=
  aside Ask.law (𝒜.serve (answer Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
/-! ## Luck, reachable states and the record of a run -/
section Run
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The program in the clear, on the true extracted values. -/
def clear (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s1 : Vec 5 Fq) : Plan Fq :=
  programIn Γ H E (size sid D) s1 (tapeClear ω sid.2 D h) sid.1
/-- The bad challenges that `CheckSound` gives for this batch. -/
def badCoin (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) : View p → Finset (Ext Fq) :=
  epsilon fun bad => (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ s1 V, (clear Γ H E ω sid D h s1).LocksAt V → (clear Γ H E ω sid D h s1).Sized V →
    (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
    (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) → (clear Γ H E ω sid D h s1).True V
/-- Some process accepted a header with a bad `γ`, or read a bad challenge and locked. -/
def Lucky (ω : Coins p) (s : State p) : Prop := ∃ x ∈ s.procs, ∃ M ∈ x.members, ∃ D h V, x.view = .dealt D h :: V ∧
  ((∃ i, ∃ k ∈ h i, ∃ v ∈ k.points, k.gamma ∈ badDeal M v ∧ ¬ Fit (passing M k v) v) ∨
    ∃ V₀ r, V₀ ++ [.coin r] <+: V ∧ r ∈ badCoin Γ H E ω (x.task, M) D h V₀ ∧
      (skeleton Γ H E (x.task, M) x.view).2 = true)
/-- One move of the real game, on any answers of the oracles, and any number of such moves. -/
def Next (ω : Coins p) (s s' : State p) : Prop := ∃ mv r, ¬ Leaves (· ≠ (r, s', ()))
  (answer (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω mv (s, ()))
abbrev Later (ω : Coins p) : State p → State p → Prop := Relation.ReflTransGen (Next Γ H E ω)
abbrev Reached (ω : Coins p) (s : State p) : Prop := Later Γ H E ω ⟨[], [], [], [], []⟩ s
/-- The chance of luck in the real game. -/
def LuckBound : Prop := ∀ (p : Setup) (Γ : Suite) H E (𝒜 : Adversary p) (qG a : ℕ) (ω : Coins p), p.Ok → Bounded 𝒜 qG a →
  Env.closed.Pr ((fun y => Lucky Γ H E ω y.2.1) <$> real Γ H E 𝒜 ω) ≤ (qG + p.N * a) * luck p
/-- The process of member `j` in the batch `sid`, if it has joined. -/
def State.member (s : State p) (sid : Sid p) (j : Party p) : Option (Proc p) :=
  ((sid.2 j).bind (s.procs[·]?)).filter fun y => y.party = j ∧ y.task = sid.1 ∧ y.members = some sid.2
/-- The transcript at which the first locked member of the batch locked. -/
def lockView (s : State p) (sid : Sid p) : View p :=
  ((List.finRange p.N).findSome? fun j => (s.member sid j).bind fun y =>
    y.view.inits.find? fun V => (skeleton Γ H E sid V).2).getD []
/-- A batch that was used: its transcript up to the lock, and the members that locked there. -/
structure Used (p : Setup) where (sid : Sid p) (view : View p) (lockers : Finset (Party p))
def used (s : State p) (sid : Sid p) : Used p :=
  let V := lockView Γ H E s sid
  ⟨sid, V, {j | ∃ y ∈ s.member sid j, V <+: y.view}⟩
/-- The batch signs under key generation number `g`. -/
def Signs (g : ℕ) (s : State p) (sid : Sid p) : Prop := ∃ name w B, sid.1 = .sign name w B ∧ s.born[g]? = some name.members
/-- The attempts opened under key number `g`, in order: the batch, and the place among its prepared attempts. -/
def calls (g : ℕ) (s : State p) : List (Sid p × ℕ) :=
  (s.first.reverse.filter fun x => Signs g s x.1).foldl
    (fun l x => l ++ (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)) []
structure Record (p : Setup) where (key : Used p) (uses : List (Used p)) (calls : List (Sid p × ℕ))
def record (g : ℕ) (s : State p) : Record p :=
  ⟨used Γ H E s (.keygen, s.born.getD g fun _ => none),
    (((s.first.reverse.filter fun x => Signs g s x.1).map (·.1)).eraseDups).map (used Γ H E s), calls g s⟩
/-- The real game is won without luck, under key number `g`. -/
def Won (g N : ℕ) (ω : Coins p) (y : (Name p × Bytes × Sig) × State p × Unit) : Prop :=
  Valid H (y.1.1.rho, E y.1.1.rho) y.1.1.t y.1.2.1 y.1.2.2 ∧ (∃ i, (y.2.1.stored i y.1.1).isSome) ∧
    ¬ y.2.1.Excused y.1.1 y.1.2.1 ∧ y.2.1.born[g]? = some y.1.1.members ∧ (y.2.1.first.map (·.2.2)).sum ≤ N ∧
    ¬ Lucky Γ H E ω y.2.1
end Run

/-! ## Simulation -/
/-- Two programs make the same calls and no draw, and their results on the same answers are related. -/
inductive Twin {Z β β' : Type} {V : Z → Type} (P : β → β' → Prop) : Prog Z V β → Prog Z V β' → Prop
  | ret {a b} : P a b → Twin P (.ret a) (.ret b)
  | ask {x : Z} {k : V x → Prog Z V β} {k' : V x → Prog Z V β'} : (∀ r, Twin P (k r) (k' r)) → Twin P (.ask x k) (.ask x k')
/-- One-sided simulation. While the first host stays in `Good`, which no later state regains, both give the same replies. -/
def OneSided : Prop := ∀ (X Y Z' β σ σ' : Type) (V' : Z' → Type) (ν : (z : Z') → PMF (V' z))
  (h : X → σ → Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') (Y × σ)) (h' : X → σ' → Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') (Y × σ'))
  (Rel : σ → σ' → Prop) (Good : σ → Prop) (φ : β × σ → Prop) (φ' : β × σ' → Prop),
  (∀ x s, ¬ Good s → Leaves (fun y => ¬ Good y.2) (h x s)) →
  (∀ x s s', Good s → Rel s s' → Twin (fun y y' => Good y.2 → y.1 = y'.1 ∧ Rel y.2 y'.2) (h x s) (h' x s')) →
  (∀ b s, φ (b, s) → Good s ∧ ∀ s', Rel s s' → φ' (b, s')) →
  ∀ (𝒜 : Prog X (fun _ => Y) β) s s', Rel s s' →
    Env.closed.Pr (φ <$> aside ν (𝒜.serve h s)) ≤ Env.closed.Pr (φ' <$> aside ν (𝒜.serve h' s'))
/-- The heart of the proof: for each record, a bijection carries wins of the real game to wins of the middle game. -/
def Carries : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (𝒜 : Adversary p) (g N : ℕ) (π : Record p), p.Ok →
  ∃ Θ : Coins p × KeyDraw × (Fin N → G.Draw) ≃ Coins p × KeyDraw × (Fin N → G.Draw), ∀ x,
    Env.closed.Pr ((fun y => Won Γ H E g N (Θ x).1 y ∧ record Γ H E g y.2.1 = π) <$> real Γ H E 𝒜 (Θ x).1) ≤
    Env.closed.Pr ((fun y => (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.2.1 y.1.2.2 ∧
      y.1.2.1 ∉ y.2.2.2.2) ∧ record Γ H E g y.2.1 = π) <$> middle G H E g N 𝒜 x.1 x.2.1 x.2.2)
/-- The chance of luck, over the coins. -/
def luckChance (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) : ℝ := Env.closed.Pr do
  let ω ← sample (unif (Coins p)); (fun y => Lucky Γ H E ω y.2.1) <$> real Γ H E 𝒜 ω
/-- For every adversary, with no count of its calls. -/
def ToMiddleAll : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (𝒜 : Adversary p) (NG N : ℕ), p.Ok →
  (World.plain H E).Pr (game Γ H E NG N 𝒜) ≤ ∑ g ∈ range NG, middleWins G H E g N 𝒜 + luckChance Γ H E 𝒜
end Gyre.Engine
