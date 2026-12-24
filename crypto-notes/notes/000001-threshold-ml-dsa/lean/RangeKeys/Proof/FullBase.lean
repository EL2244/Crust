import RangeKeys.Statement.Full
import RangeKeys.Proof.Cells
import RangeKeys.Proof.Frame
import RangeKeys.Proof.Through
import Common.Hops.Proof.Eval
/-! # The full game as one program on wants, and the layer on the box of hidden seeds -/
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {Ev : Ending G → Prop} {Q Q' Z Z' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- What the challenger wants from the hashes and from the dealers' coins. -/
inductive Want (G : Setting) (X : Dealing G)
  | pt (z : RangeKeys.Point G) | draw (e : Label G) (σ : Op) | seedPts (e : Label G) | maskPts (κ : Fin G.U) (i : Party G)
  | seedShare (e : Label G) (l : Party G) | score (κ : Fin G.U) (i : Party G) (φ : Weights G X)
abbrev Want.Ans : Want G X → Type
  | pt z => z.Ans | draw .. => X.Bits × Op | seedPts _ => Party G → Op | maskPts .. => Party G → Mask X
  | seedShare .. => Op | score .. => Party G → Mask X
abbrev Core (G : Setting) (X : Dealing G) := Prog (Want G X) Want.Ans
def want (y : Want G X) : Core G X y.Ans := call y
/-- A move of the first game, on its oracles. -/
def baseHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : RangeKeys.Move G) (s : RangeKeys.State G) :
    O G (x.Reply × RangeKeys.State G) := (RangeKeys.host a x s).via (below a.2 sk)
def coreHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G X) → State G → Core G X (x.Reply × State G)
  | .base x, s => (fun y => (y.1, y.2, s.2)) <$> (baseHost a sk x s.1).via fun z => want (.pt z)
  | .draw e σ, s => (·, s) <$> want (.draw e σ)
  | .points κ i, s => if s.1.dealt κ i then do
      let σ ← each G.Λ fun b => want (.seedPts (κ, i, b)); let m ← want (.maskPts κ i)
      pure (some fun j => (fun b => σ b j, m j), s)
    else pure (none, s)
  | .seeds κ l, s => match (s.1.proc κ l).deal with
    | some d => if l ∉ G.C ∧ s.1.HoldsDeal κ l d then (some ·, s) <$> each G.N fun i => each G.Λ fun b =>
        if i ∉ G.C ∧ d.Spare i b then want (.seedShare (κ, i, b) l) else pure 0
      else pure (none, s)
    | none => pure (none, s)
  | .scores κ i φ, s => if s.1.dealt κ i ∧ (κ, i) ∉ s.2 then (some ·, s.1, insert (κ, i) s.2) <$> want (.score κ i φ)
    else pure (none, s)
def wantH (x : Bytes) : Core G X Out := want (.pt (.h x))
def verdict (Ev : Ending G → Prop) (a : Rho × Mat) (pub : Keys G) (f : Forgery G) (s : RangeKeys.State G) : P Bool :=
  (fun ok => decide (Ev ⟨a, pub, f, ok, s⟩)) <$> passes a pub f
def core (Ev : Ending G → Prop) (𝒜 : Adversary G X) : Core G X Bool := do
  let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via wantH
  let y ← (𝒜 (a, fun i => (k i).1)).serve (coreHost a fun i => (k i).2) (.empty, ∅)
  (verdict Ev a (fun i => (k i).1) y.1 y.2.1).via wantH
/-- The values at corrupt parties alone. -/
def atC {M : Type} [Zero M] (v : Party G → M) : Party G → M := fun j => if j ∈ G.C then v j else 0
def real : (y : Want G X) → Code G X y.Ans
  | .pt z => route z
  | .draw e σ => read (.draw e σ)
  | .seedPts e => (fun v => atC (poly v)) <$> read (.seed e)
  | .maskPts κ i => (fun v => atC (poly v)) <$> read (.mask κ i)
  | .seedShare e l => (poly · l) <$> read (.seed e)
  | .score κ i φ => do
    let σ ← each G.Λ fun b => read (.seed (κ, i, b)); let c ← each G.Λ fun b => route (.coins (κ, i, b))
    let m ← read (.mask κ i); pure fun j => poly m j + φ fun b => (poly (σ b) j, (c b).share j)
theorem via_want (m : (y : Want G X) → Prog Z V y.Ans) (y : Want G X) : (want y).via m = m y := via_call ..
theorem host_real (a : Rho × Mat) (sk) (x : Move G X) (s : State G) : (coreHost a sk x s).via real = host a sk x s := by
  cases x with
  | base x => simp only [coreHost, host, Common.via_map, via_via, want, via_call, baseHost]; rfl
  | draw e σ => simp only [coreHost, host, Common.via_map, want, via_call]; rfl
  | points κ i =>
    simp only [coreHost, host, via_ite, Common.via_bind, via_each, want, via_call, Common.via_pure, real, each_map, bind_map_left]
    congr 1; refine congrArg _ (funext fun σ => congrArg _ (funext fun m => ?_))
    congr 3; funext j; simp only [atC]; split <;> rfl
  | seeds κ l =>
    simp only [coreHost, host]
    cases (s.1.proc κ l).deal
    · rfl
    · simp only [via_ite, Common.via_map, via_each, want, via_call, Common.via_pure, real]
  | scores κ i φ =>
    simp only [coreHost, host, via_ite, Common.via_map, want, via_call, Common.via_pure, real, _root_.map_bind, map_pure]
theorem map_decide (p : PMF α) (P : α → Prop) : p.map P True = p.map (fun a => decide (P a)) true := by
  rw [← mean_ind_true, mean_map, map_true]; congr 1; funext a; simp [indB, ind]
theorem chance_core (𝒜 : Adversary G X) :
    chance 𝒜 Ev = (lazy Point.law ((core Ev 𝒜).via real) (fun _ => none) true).toReal := by
  have e : (core Ev 𝒜).via real = (fun e => decide (Ev e)) <$> game 𝒜 := by
    have h : (fun x => (wantH x).via (real (G := G) (X := X))) = fun x => read (.h x) := funext fun x => via_want ..
    simp only [core, game, verdict, Common.via_bind, via_sample, via_each, via_via, Common.via_serve, host_real, h,
      Common.via_map, _root_.map_bind, bind_pure_comp, Functor.map_map]
  rw [chance, e, lazy_map, lazy_map, map_decide]

/-! ## The layer on the box of hidden seeds -/
abbrev Seeds (G : Setting) := Keyed.Call (H := Label G) (X := Label G) Op Eq
abbrev Seeds.Reply (X : Dealing G) : Seeds G → Type := Keyed.Call.Reply (fun _ => X.Bits × Op) Eq
abbrev drawLaw (X : Dealing G) : Label G → PMF (X.Bits × Op) := fun _ => unif _
inductive Side (G : Setting) (X : Dealing G)
  | h (x : Bytes) | g (e : Label G) (op : Op) | coef (e : Label G) | seed (e : Label G) | mask (κ : Fin G.U) (i : Party G)
abbrev Side.Ans : Side G X → Type
  | h _ => Out | g .. => Dig × Cover G | coef _ => Fin G.f → Dealt | seed _ => Fin G.f → Op | mask .. => Fin G.f → Mask X
def Side.law : (z : Side G X) → PMF z.Ans
  | h _ => unif _ | g .. => unif _ | coef _ => unif _ | seed _ => unif _ | mask .. => unif _
abbrev OnSeeds (G : Setting) (X : Dealing G) := Prog (Seeds G ⊕ Side G X) (Two (Seeds.Reply X) Side.Ans)
def side (z : Side G X) : OnSeeds G X z.Ans := call (Sum.inr z)
def box (x : Seeds G) : OnSeeds G X (Seeds.Reply X x) := call (Sum.inl x)
def seededPt : (z : RangeKeys.Point G) → OnSeeds G X z.Ans
  | .h x => side (.h x) | .g e op => side (.g e op)
  | .coins e => do let y : X.Bits × Op ← box (.eval e e rfl); pure ⟨X.shape e.2.2 y.1, y.2, ← side (.coef e)⟩
variable (E : Fin G.f ↪ Party G)
/-- The simulated scores, from uniform values `t`, the points `m` of the masks and the holdings `v` at `E`. -/
def scoreOf (φ : Weights G X) (m : Fin G.f → Mask X) (v : Fin G.f → Lot G → Op × Dealt) (t : Mask X × (Fin G.f → Mask X)) :
    Party G → Mask X := through E t.1 fun k => if E k ∈ G.C then m k + φ (v k) else t.2 k
def seeded : (y : Want G X) → OnSeeds G X y.Ans
  | .pt z => seededPt z
  | .draw e σ => box (.ask σ e)
  | .seedPts e => (fun u => atC (through E 0 u)) <$> side (.seed e)
  | .maskPts κ i => (fun u => atC (through E 0 u)) <$> side (.mask κ i)
  | .seedShare e l => do let σ : Op ← box (.show e); pure (through E σ (← side (.seed e)) l)
  | .score κ i φ => do
    let σ ← each G.Λ fun b => side (.seed (κ, i, b)); let c ← each G.Λ fun b => seededPt (.coins (κ, i, b))
    let m ← side (.mask κ i)
    scoreOf E φ m (fun k b => (σ b k, (c b).share (E k))) <$> sample (unif _)
def seeding (X : Dealing G) (Ev : Ending G → Prop) : Layer ((Rho × Mat) × Keys G) (Move.Reply (G := G) (X := X)) (Forgery G) Unit (Seeds.Reply X) Bool where
  σ := ((Rho × Mat) × Pairs G) × State G
  Z := Side G X
  V := Side.Ans
  ν := Side.law
  first _ := do
    let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via fun x => side (.h x)
    pure ((a, fun i => (k i).1), (a, k), .empty, ∅)
  host x u := (fun y => (y.1, u.1, y.2)) <$> (coreHost u.1.1 (fun i => (u.1.2 i).2) x u.2).via (seeded E)
  last f u := (verdict Ev u.1.1 (fun i => (u.1.2 i).1) f u.2.1).via fun x => side (.h x)
theorem seeding_run (𝒜 : Adversary G X) : (seeding E X Ev).run 𝒜 () = aside Side.law ((core Ev 𝒜).via (seeded E)) := by
  have h : (fun x => (wantH x).via (seeded (X := X) E)) = fun x => side (.h x) := funext fun x => via_want ..
  simp only [core, Common.via_bind, via_sample, via_each, via_via, Common.via_serve, h]
  unfold Layer.run
  congr 1
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun a => (Law.bind_assoc ..).trans (congrArg _ (funext fun k => ?_))))
  exact (congrArg (· >>= (fun y : Forgery G × (seeding E X Ev).σ => (seeding E X Ev).last y.1 y.2)) (Reshare.serve_const
    (fun c : (Rho × Mat) × Pairs G => fun x s => (coreHost c.1 (fun i => (c.2 i).2) x s).via (seeded E))
    (𝒜 (a, fun i => (k i).1)) (a, k) (.empty, ∅))).trans (bind_map_left ..)
abbrev SeedCell (G : Setting) := Keyed.Cell Op (Label G) (Label G)
abbrev SeedCell.Ans (X : Dealing G) : SeedCell G → Type := Keyed.Cell.Ans fun _ => X.Bits × Op
instance countableSeedCell : ∀ z, Countable (SeedCell.Ans X z)
  | .base .. | .own .. => inferInstanceAs (Countable (X.Bits × Op))
  | .name _ => inferInstanceAs (Countable Op)
instance countableSide (z : Side G X) : Countable z.Ans := by cases z <;> (dsimp only [Side.Ans]; infer_instance)
instance countableTwo [∀ z, Countable (V z)] [∀ z, Countable (V' z)] : ∀ z, Countable (Two V V' z)
  | .inl z => inferInstanceAs (Countable (V z))
  | .inr z => inferInstanceAs (Countable (V' z))
/-- A program on the first of two families of oracles. -/
def onLeft (p : Prog Z V α) : Prog (Z ⊕ Z') (Two V V') α := p.via fun z => call (Sum.inl z)
theorem keeps_onLeft (ν : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T) : (onLeft p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
end RangeKeys.Full
