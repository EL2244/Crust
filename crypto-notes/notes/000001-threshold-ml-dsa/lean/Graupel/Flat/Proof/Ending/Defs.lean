import Graupel.Flat.Proof.Ending.Base
/-! # Flat Graupel: the games of the last step -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields Valid ballsOf short yields_balls yields_digest yields_verify)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Rejection (Outcome Answer idealBlock valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
open Graupel.LastMessage.End (Won tested vis)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {Q Q' α δ X Y : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps)

/-! ## The hash at a fixed table -/
abbrev Plain := Given × (Fin 128 → ℝ)
abbrev Answers := (z : Inner) → z.Ans
abbrev Caller := Prog (Call Inner (Fin 8)) InReply Output
instance : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
def truth (G : Answers) (y : Bytes) : Out := G (.inl (.H y))
def seen (G : Answers) (set : Cover) (y : Bytes) : Out := (set y).getD (truth G y)
def look (G : Answers) (set : Cover) : Answers | .inl (.H y) => seen G set y | z => G z
def pickOf (v : Bytes → Out) (o : Fin 16 → Out) : Option Pick :=
  (firstGood (ballsOf v o)).map fun j => (short (o j), ballsOf v o j)
section
variable {ev : Prog Q R δ → X} {up : (z : Inner) → Prog Q R z.Ans} {G : Answers} {hash : Bytes → Prog Q R Out} {v : Bytes → Out}
theorem yields_read (h : ∀ z, Yields ev (up z) (G z)) (set y) : Yields ev (read up set y) (seen G set y) := by
  unfold read seen; cases set y; exacts [h _, .pure _]
theorem yields_reading (h : ∀ z, Yields ev (up z) (G z)) (set z) : Yields ev (reading up z set) (look G set z) := by
  rcases z with (y | _) | _
  exacts [yields_read h set y, h _, h _]
theorem yields_first (h : ∀ y, Yields ev (hash y) (v y)) (o) : Yields ev (firstPick hash o) (pickOf v o) :=
  (yields_balls h o).bind (.pure _)
theorem yields_pick (h : ∀ y, Yields ev (hash y) (v y)) (A μ w) :
    Yields ev (pick hash A μ w) (pickOf v fun j => v (rankedPoints A μ w j)) :=
  (Yields.each fun j => h (rankedPoints A μ w j)).bind (yields_first h _)
end
theorem yields_seen (G : Answers) (set y) :
    Yields (fixed G : Prog Inner Inner.Ans δ → _) (read call set y) (seen G set y) := yields_read (Yields.call G) set y
/-- Each written input is a value μ followed by an encoded w₁. -/
def Shaped (set : Cover) : Prop := ∀ y, set y ≠ none → y.length = 832
/-- The keys on which the argument runs. -/
def Fine (k : Plain) : Prop :=
  (Proof.Sign.Smooth k.1.A ∧ Proof.Sign.Apart k.1.A) ∧ Parting k.1.wMatrix ∧ ∀ i, |k.2 i| ≤ 64

/-! ## The advance coin, with all draws at fix -/
/-- The code of the game plain. -/
def simple (k : Plain) : InCode PlainBlock Cover := shooting C (Rejection.simulated valueDistribution acceptRate k.2) k.1
/-- Public data with t drawn from law A, and a Gaussian vector. -/
def plainsOn (law : Mat → PMF (Vec 6 Fq)) : PMF Plain := (unif (Key × Mat × WMatrix × ZMatrix)).bind fun x =>
  (law x.2.1).bind fun t => (Rejection.gridGaussian C.bits).map (⟨x.1, x.2.1, t, x.2.2.1, x.2.2.2⟩, ·)
/-- The game plain, with t drawn from law A. -/
def plainOn (law : Mat → PMF (Vec 6 Fq)) : Game Given InReply Output :=
  .on Inner.dist ((fun k => (k.1, k, Tries.start, fun _ => none)) <$> sample (plainsOn C law)) (hosting C (simple C) (·.1.pk))
    fun o s => (simple C s.1).forges s.1.1.pk o s.2
/-- The chance that the verifier accepts the output of F with at most 55 hints, for uniform ρ and A and t from law A. -/
def accepted (law : Mat → PMF (Vec 6 Fq)) (F : (Rho × Mat) × Vec 6 Fq → Common.P (Bytes × Sig)) : ℝ := World.rom.Pr do
  let a ← sample (unif (Rho × Mat)); let t ← sample (law a.2); let f ← F (a, t)
  accepts call 55 (PK.of a t) f.1 f.2
/-- The outcome of an attempt, given its advance coin. -/
def outcome (r : Fin 128 → ℝ) (d : Bool) : Answer := fun b k c dev u =>
  if d then kept r b k c dev u else valueDistribution.map (·, none)
/-- The same code, where fix tosses the coin first and notes it. -/
def marked (k : Plain) : InCode PlainBlock Cover := { simple C k with
  fixes x b set := sample (Rejection.coin most) >>= fun d =>
    (fun r => (r.1, { r.2 with written := d })) <$> (shooting C (outcome k.2 d) k.1).fixes x b set }
/-- What an attempt keeps of its pick and its outcome. -/
def heldOf (c : Pick) (v : Outcome) : Held := (c.1, ⟨0, v.1, fun _ => v.2.isSome⟩, modq (v.2.getD 0).1)
/-- The masked w, for the response Z or for a rejection. -/
def shown (G : Given) (gk : GateKey) (c : Challenge) (Z : Option Pair) : PMF (Vec 6 Fq) :=
  Z.elim (unif _) fun Z => pure (Common.image G.A Z - scale c G.t + wMask G.wMatrix gk)
def after (G : Given) (gk : GateKey) (p : Option Pick) (shot : Challenge → PMF Outcome) : PMF (Vec 6 Fq × Option Held) :=
  p.elim ((unif _).map (·, none)) fun c => (shot c.2).bind fun v => (shown G gk c.2 v.2).map (·, some (heldOf c v))
theorem fixed_fixes (G : Answers) (P : Given) (a : Answer) (x b set) : fixed G ((shooting C a P).fixes x b set) =
    gateKeys.bind fun gk => values.bind fun o => (after P gk (pickOf (seen G set) o) fun c =>
      a b x.k c x.dev (x.shift P gk)).map fun r => (r.1, { τ := x.τ, gk := gk, values := o, held := r.2 }) := by
  refine congrArg _ (funext fun gk => congrArg _ (funext fun o => (yields_first (yields_seen G set) o _).trans ?_))
  unfold after
  cases pickOf (seen G set) o with
  | none => simp only [Option.elim, fixed_map, fixed_sample, PMF.map_comp]; rfl
  | some c =>
    simp only [Option.elim, fixed_bind, fixed_map, fixed_sample, PMF.map_comp, PMF.map_bind, shown]; rfl
abbrev Board := Tries PlainBlock Try × Cover
def outset : Board := (.start, fun _ => none)
variable (G : Answers) (k : Plain)
/-- The answers of a code at the table G. -/
def answers (c : InCode PlainBlock Cover) (x : Call Inner (Fin 8)) (s : Board) : PMF (InReply x × Board) :=
  fixed G (c.serve C k.1.pk x s)
def stamp (w : Bytes → X) (y : Fin 16 → Bytes) (a : X) : Bytes → X := fun z => if ∃ j, y j = z then a else w z
/-- A note at each input of H on the attempt that wrote it last and on its coin. -/
def stamped (f : Name → Bool → X) (s : Board × (Bytes → X)) : Call Inner (Fin 8) → Bytes → X
  | .use (.opens τ msg W) => match s.1.1.stage τ with
    | .fixed d => stamp s.2 (points k.1 (muOf (seen G s.1.2) k.1.pk msg) W d.gk) (f τ d.written)
    | _ => s.2
  | _ => s.2
def ghost (f : Name → Bool → X) (x : Call Inner (Fin 8)) (s : Board × (Bytes → X)) : PMF (InReply x × Board × (Bytes → X)) :=
  (answers C G k (marked C k) x s.1).map fun r => (r.1, r.2, stamped G k f s x)
/-- The signature is valid under the written values, and P holds at its point. -/
def event (set : Cover) (P : Bytes → Prop) (o : Output) : ℝ≥0∞ := if Won (seen G set) k.1.pk [] P o then 1 else 0
def anywhere (o : Output) (s : Board) : ℝ≥0∞ := event G k s.2 (·.take 64 ∉ s.1.freed) o
def unwritten (o : Output) (s : Board × (Bytes → Bool)) : ℝ≥0∞ := event G k s.1.2 (s.2 · = false) o

/-! ## The forger's code, and the box that draws points and sets them anew -/
/-- The end of the opening of an attempt that was rejected ahead. -/
def unmarked (up : (z : Inner) → Prog Q R z.Ans) (d : Try) (μ : Bytes) (W : Rounded) (set : Cover) (gk : GateKey) :
    Prog Q R (GateKey × Try × Cover) := do
  let y := points k.1 μ W gk; let o ← each 16 fun j => up (.inl (.H (y j)))
  let h ← (← firstPick (read up set) o).elim (pure none) fun c =>
    (fun l => some (c.1, ⟨0, l, fun _ => false⟩, 0)) <$> sample valueDistribution
  pure (gk, { d with gk := gk, values := o, μ := μ, W := W, held := h }, erase set y)
/-- The forger's code, where gate draws the key of an attempt that was rejected ahead. -/
def spare (up : (z : Inner) → Prog Q R z.Ans) (gate : Bytes → Rounded → Prog Q R GateKey) :
    Code R Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try Cover := { sparing C k.1 up k.2 with
  opens d μ W set := if d.written then pure (d.gk, { d with μ := μ, W := W }, set.put (points k.1 μ W d.gk) d.values)
    else gate μ W >>= unmarked k up d μ W set }
theorem spare_eq (up : (z : Inner) → Prog Q R z.Ans) : spare C k up (fun _ _ => sample gateKeys) = sparing C k.1 up k.2 := rfl
/-- A bound on the chance that an input of H is a ranked point of a fresh gate key. -/
def eGate : ℝ := 2 ^ 13 * 2 ^ (-398.5 : ℝ)
abbrev Boxed := Redraw.Call Bytes GateKey
abbrev Below := Boxed ⊕ Inner
abbrev Below.Ans : Below → Type := Two (Redraw.Call.Reply Out) Inner.Ans
def asking : (z : Inner) → Prog Below Below.Ans z.Ans
  | .inl (.H y) => call (Sum.inl (Redraw.Call.ask y))
  | z => call (Sum.inr z)
def listed (P : Given) (μ : Bytes) (W : Rounded) : PMF (List Bytes × GateKey) :=
  gateKeys.map fun gk => ((List.finRange 16).map (points P μ W gk), gk)
def drawn (p : PMF (List Bytes × GateKey)) : Prog Below Below.Ans GateKey :=
  (fun z : Option (List Bytes × GateKey) => z.elim 0 Prod.snd) <$> call (Sum.inl (Redraw.Call.set p))
def boxing := spare C k asking fun μ W => drawn (listed k.1 μ W)
def toBox (law : Mat → PMF (Vec 6 Fq)) : Layer Given InReply Output Unit (Redraw.Call.Reply (X := Bytes) (S := GateKey) Out) Bool where
  σ := Plain × Board
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first _ := (fun k => (k.1, k, outset)) <$> sample (plainsOn C law)
  host := hosting C (boxing C) (·.1.pk)
  last o s := (· && decide (Fine s.1)) <$> tested (read asking s.2.2) s.1.1.pk [] (s.2.2 · = none) o
def boxed (law : Mat → PMF (Vec 6 Fq)) (new : Bool) (B : Given → Caller) : ℝ :=
  (Redraw.game Out new C.tries eGate).chance ((toBox C law).run B)
abbrev Both := Inner ⊕ Bytes
abbrev Both.Ans : Both → Type := Two Inner.Ans fun _ => Out
abbrev Tables := (z : Both) → z.Ans
def bothLaw : (z : Both) → PMF z.Ans := laws Inner.dist fun _ => unif Out
instance (z : Both) : Countable z.Ans := by cases z <;> infer_instance
def place : Inner → Both | .inl (.H y) => .inr y | z => .inl z
def back : (z : Inner) → (place z).Ans → z.Ans | .inl (.H _) => id | .inl (.last ..) => id | .inr _ => id
def merged (g : Tables) : Answers := fun z => back z (g (place z))
def route (z : Inner) : Prog Both Both.Ans z.Ans := back z <$> call (place z)
theorem fixed_route (g : Tables) (p : Prog Inner Inner.Ans α) : fixed g (p.via route) = fixed (merged g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem lazy_route (p : Prog Inner Inner.Ans α) :
    lazy bothLaw (p.via route) (fun _ => none) = lazy Inner.dist p fun _ => none :=
  Moment.tables.1 _ _ _ _ Both.Ans Inner.dist bothLaw place back p
    (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _)
variable (g : Tables) (new : Bool)
/-- The box at the table g, on its count of draws and its written values. -/
def low : (y : Below) → ℕ × Cover → PMF (y.Ans × ℕ × Cover)
  | .inr z, t => .pure (g (.inl z), t)
  | .inl (.ask y), t => .pure (seen (merged g) t.2 y, t)
  | .inl (.set p), t => if t.1 < C.tries ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal eGate then
      p.bind fun z => (unif (Fin z.1.length → Out)).map fun y => (some z, t.1 + 1, if new then write t.2 z.1 y else t.2)
    else .pure (none, t)
abbrev down (t : ℕ × Cover) (p : Prog Below Below.Ans α) : PMF (α × ℕ × Cover) := lawWith (low C g new) p t
abbrev Late := Board × ℕ × Cover
def onset : Late := (outset, 0, fun _ => none)
/-- The forger's code over the box. -/
def late (k : Plain) (x : Call Inner (Fin 8)) (s : Late) : PMF (InReply x × Late) :=
  (down C g new s.2 ((boxing C k).serve C k.1.pk x s.1)).map fun r => (r.1.1, r.1.2, r.2)
def ends (k : Plain) (o : Output) (s : Late) : ℝ≥0∞ :=
  if Fine k then event (merged g) k (vis (s.1.2, s.2.2)) (s.1.2 · = none) o else 0
def isFixed : Stage Try → ℕ | .fixed _ => 1 | _ => 0
/-- The box has a draw left for each attempt that waits for its opening. -/
def Room (s : Late) : Prop := s.2.1 + load isFixed s.1.1 ≤ s.1.1.used.length ∧ s.1.1.used.length ≤ C.tries
end Graupel.Flat.Signer.End
