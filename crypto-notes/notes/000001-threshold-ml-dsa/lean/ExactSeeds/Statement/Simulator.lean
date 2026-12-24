import ExactSeeds.Statement.Protocol
/-! # From the protocol to the online game, and to the stock signer

The reduction runs the same parties and the same rules, and takes the values behind the engine from the online game. It draws
each value of Shift uniformly. At Mark it tells the online game whether a reply or an error so far was false, and computes the
marks from the leak that it gets. It loses nothing. Its cost is that of the forger, of the host's tests on finite replies, of the
sampler of the rule and the draws of all parts and gates of a batch at each spoil (no bound on the size of a batch is stated), and of the hash calls that `Statement.Approvals` counts. The engine, Join, Verdict, checks and
approval are ideal, and their terms are outside the claims, as `Statement.Protocol` lists. -/
noncomputable section
namespace ExactSeeds.Protocol
open Classical Finset Function Common Common.Regularity
open scoped BigOperators

/-- The mark of slot `j` from the leak of its part, the errors `δ` of this slot, and the gap `d` between the reply to Shift and
its value. -/
def markOf {n : ℕ} (σ : Sorting n) (width : ℕ) (l : Leak n) (j : ℕ) (δ : ℕ → Fp) (d : Fp) : ZMod 2 :=
  if σ.Over (near l) then (if j = 0 then 1 else 0) else
    match ((near l).sort (· ≤ ·))[j]? with
    | none => 0
    | some i => if (l i).1 = .lone ∨ ((l i).1 = .live ∧ Table ((l i).2 + δ (i.val / width) + d)) then 1 else 0
/-- The state of the simulator: the index of each attempt in the online game, the last attempt there on each kept part, the count
of attempts, the adversary's values for batches and gates, and what it has shown so far. -/
structure Sim (ρ : Rule) where
  (index : Name → ℕ) (owner : Name → Option ℕ) (next : ℕ) (z : ℕ → Option ρ.Z) (named : Name → Vec 6 ℤ)
  (w1 : Name → Tops) (shifted : Name → Bool → Option (PerSlot Fp × PerSlot (ℕ → Fp)))
  (marked : Name → Bool → Option (PerSlot (ZMod 2))) (opened : Name → Option (Vec 6 ℤ × Option Online.Band))
  (response : Name → Option (Vec 5 Fq))
def Sim.empty (ρ : Rule) : Sim ρ :=
  ⟨0, fun _ => none, 0, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none⟩

section Reduction
variable (W : World)
/-- A program of the online forger. -/
abbrev Asker := Prog (W.Q ⊕ Online.Ask) (Two W.R Online.Ask.Reply)
/-- One ask to the online game. -/
def ask (x : Online.Ask) : Asker W x.Reply := call (R := Two W.R Online.Ask.Reply) (Sum.inr x)
/-- The values, from the online game and with no key. -/
def simValues (N : ℕ) (ρ : Rule) (σ : Slots) : Values (W.Q ⊕ Online.Ask) (Two W.R Online.Ask.Reply) N ρ (Sim ρ) where
  go b r z named x :=
    r.attempts.zipIdx.foldlM (fun x (p, i) => do
      let _ ← ask W (.attempt (x.owner p.1))
      pure { x with index := update x.index (b, i) x.next, owner := update x.owner p.1 (some x.next), next := x.next + 1 })
    { x with z := update x.z b (some z), named := fun g => if g.1 = b then named g.2 else x.named g }
  spoil b r x := match x.z b with
    | none => pure (none, x)
    | some z => do
      let y ← each r.attempts.length fun i => ask W (.spoil (x.index (b, i)))
      let nonces (i : ℕ) : Vec 5 ℤ := if h : i < r.attempts.length then (y ⟨i, h⟩).getD 0 else 0
      let k ← several r.kept (nonce 3) 0; let f ← several r.fresh (nonce 2) 0; let g ← several r.gates (unif Gate) 0
      let used (kind : Item) (i : ℕ) := i < newOf r kind ∧ (b, i) ∈ partsOf r kind
      let made : Made := ⟨fun i => if used .kept i then keptOf (nonces ((partsOf r .kept).idxOf (b, i))) else k i,
        fun i => if used .fresh i then freshOf (nonces ((partsOf r .fresh).idxOf (b, i))) else f i, nonces, g⟩
      let ω ← sample (ρ.coins z made)
      pure (some (made, ← masks σ r, ω), x)
  settle a msg x := do pure { x with w1 := update x.w1 a ((← ask W (.top (x.index a) msg)).getD 0) }
  top a x := x.w1 a
  shift a side _ δ x := match x.shifted a side with
    | some y => pure (y.1, x)
    | none => do
      let v ← uniformSlots σ (OnSide side)
      pure (v, { x with shifted := update x.shifted a (update (x.shifted a) side (some (v, δ))) })
  mark a side w1 c v' x := match x.marked a side, x.shifted a side with
    | some φ, _ => pure (φ, x)
    | none, none => pure (0, x)
    | none, some (v, δ) => do
      let lie : Option Chal := if w1 = x.w1 a ∧ δ = 0 ∧ v' = v then none else some c
      let φ : PerSlot (ZMod 2) ← if side then
          (fun o => o.join.elim 0 fun l => fun
            | .low, _ => 0
            | .kept, j => markOf σ.kept 32 (keptOf l) j (δ .kept j) (v' .kept j - v .kept j)
            | .fresh, j => markOf σ.fresh 32 (freshOf l) j (δ .fresh j) (v' .fresh j - v .fresh j)) <$>
            ask W (.nonce (x.index a) lie)
        else (fun o => o.join.elim 0 fun l _ j => markOf σ.low 64 l j (δ .low j) (v' .low j - v .low j)) <$>
          ask W (.low (x.index a) lie)
      let φ := onSlots σ side φ
      pure (φ, { x with marked := update x.marked a (update (x.marked a) side (some φ)) })
  low a g _ _ x := match x.opened a with
    | some o => pure (modq o.1, x)
    | none => do
      let o := (← ask W (.window (x.index a) (x.named g))).getD (0, none)
      pure (modq o.1, { x with opened := update x.opened a (some o) })
  band a g D x := fun k => if k ∈ D then
    (((((x.opened a).bind Prod.snd).bind (· k)).elim 0 Fin.val + x.named g k : ℤ) : Fq) else 0
  release a _ x := match x.response a with
    | some z => pure (z, x)
    | none => do
      let z := (← ask W (.release (x.index a))).join.elim 0 Sig.z
      pure (z, { x with response := update x.response a (some z) })
/-- The forger of the online game. It runs the forger of the protocol once, under the same parties and rules. -/
def toOnline (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (B : Forger W Γ ρ) : Online.Forger W := fun pk =>
  let up (y : W.Q) := call (R := Two W.R Online.Ask.Reply) (Sum.inl y)
  Prod.fst <$> (B pk).serve (host Γ ρ C cap up (fun x => (W.hash x).via up) pk (simValues W Γ.N ρ Γ.σ))
    (State.start (Sim.empty ρ))
end Reduction

/-! ## The claims -/

/-- With no error and on true replies, the marks that the wires of a part give are all 0 exactly if the part is clear. After any errors and
replies, each mark follows from the leak, the errors and the gap between the reply and its value. -/
def Marks : Prop := ∀ (n : ℕ) (σ : Sorting n) (P : Part) (x : Vec n (Kind × ℤ)) (e : Vec n ℤ) (ζ : ℕ → Fp) (o : ℕ → Choice),
  P.width * P.height = n * 256 →
  let l : Leak n := fun i => leakAt (x i).1 (x i).2 (e i)
  let slot (j : ℕ) := slotOf σ P.width x j (ζ j) (o j)
  (∀ j δ d, (slot j).mark ((slot j).shift P (entry e P.width) δ + d) = markOf σ P.width l j δ d) ∧
  ((∀ j < σ.slots, markOf σ P.width l j 0 0 = 0) ↔ σ.Clear l)
/-- **The protocol reduces to the online game,** with no loss, for every valid profile, rule and corrupt set. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (strong : Bool) (B : Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f →
  let W : World := .plain H expandA
  W.Pr (game W Γ ρ C cap strong B) ≤ W.Pr (Online.game W Γ.setting strong (toOnline W Γ ρ C cap B))
/-- The online forger starts one attempt for each attempt of a batch that goes on. -/
def Bounded : Prop := ∀ (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (B : Forger W Γ ρ),
  Online.Starts W (toOnline W Γ ρ C cap B) cap
/-- A signed message was approved by all honest members of a set of approvers, so by at least one honest party. -/
def Approved : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (α : Type) (B : Prog (Empty ⊕ Ask Γ.N ρ) (Two (fun _ => Unit) fun _ => Answer ρ) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × State Γ.N (Held ρ) => ∀ m ∈ r.2.signed, ∃ S : Finset (Fin Γ.N), #S = Γ.approvers ∧
      (∀ j ∈ S, j ∉ C → m ∈ (r.2.party j).approves) ∧ ∃ j ∈ S, j ∉ C)
    (B.serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (LowerBounds.Exact.fixedHash H) (a, image a.2 s)
      (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))
/-- **Unforgeability of the protocol over the ideal engine.** For every function in place of the hash and of ExpandA, a forger that
corrupts at most `f` holders and the coordinator, while `Q` attempts go on, gives a forger of the stock signer. `Q` counts
all attempts of batches that go on, also those that are spoiled or never run. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (Q L : ℕ)
    (B : Forger (.plain H expandA) Γ ρ), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ ρ C Q B)
  W.Pr (game W Γ ρ C Q false B) ≤ S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game W Γ ρ C Q true B) ≤ S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299)
end ExactSeeds.Protocol
