import Common.Channels.Proof.Core
import Common.Channels.Proof.Pads
import Common.Channels.Proof.Commit
/-! # The channels as a layer over pads, commitments and tags

Each view has an instance of the pads, each context and party an instance of the commitment, and each input of a tag a
value of its own. The layer makes the messages from them. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} (Γ : Suite ρ)

inductive Ix | padV (v : Γ.View) | padD (v : Γ.View) | com (c : ρ.Cx) (j : τ.Id) | tag (x : Γ.Handle × Γ.Input)
inductive Op | padV (x : Pads.Call τ.Id ρ.V) | padD (x : Pads.Call τ.Id ρ.D) | com (x : Commit.Call Γ.Rnd Γ.W) | tag
abbrev Op.Ans : Op Γ → Type | .padV _ => ρ.V | .padD _ => ρ.D | .com _ => Γ.Com × Γ.Rnd | .tag => Γ.Stream
abbrev PadReal (Id M : Type) := (Id × Id → Option M) × (Id → Option M)
abbrev PadIdeal (Id M : Type) := (Id → Option M) × (Id → Option M)
inductive Part
  | realV (H : Finset τ.Id) (s : PadReal τ.Id ρ.V) | idealV (H : Finset τ.Id) (s : PadIdeal τ.Id ρ.V)
  | realD (H : Finset τ.Id) (s : PadReal τ.Id ρ.D) | idealD (H : Finset τ.Id) (s : PadIdeal τ.Id ρ.D)
  | com (real : Bool) (s : Commit.State Γ.Rnd Γ.Fp Γ.W) | tag (y : Option Γ.Stream)
variable {Γ}
def Op.idle : (x : Op Γ) → x.Ans | .padV _ => 0 | .padD _ => 0 | .com _ => ((default, 0), default) | .tag => (0, 0, default)
def part' : (x : Op Γ) → Part Γ → PMF (x.Ans × Part Γ)
  | .padV x, .realV H s => (Pads.real H x s).map fun r => (r.1, .realV H r.2)
  | .padV x, .idealV H s => (Pads.ideal H x s).map fun r => (r.1, .idealV H r.2)
  | .padD x, .realD H s => (Pads.real H x s).map fun r => (r.1, .realD H r.2)
  | .padD x, .idealD H s => (Pads.ideal H x s).map fun r => (r.1, .idealD H r.2)
  | .com x, .com b s => (Commit.host b x s).map fun r => (r.1, .com b r.2)
  | .tag, .tag y => (y.elim (unif _) .pure).map fun y => (y, .tag (some y))
  | x, s => .pure (x.idle, s)
variable (bad : τ.Id → Prop)
/-- The first state, with real or ideal pads and commitments. -/
def start (pads coms : Bool) : Ix Γ → Part Γ
  | .padV v => if pads then .realV (honest bad v.1.2) (fun _ => none, fun _ => none) else .idealV (honest bad v.1.2) (fun _ => none, fun _ => none)
  | .padD v => if pads then .realD (honest bad v.1.2) (fun _ => none, fun _ => none) else .idealD (honest bad v.1.2) (fun _ => none, fun _ => none)
  | .com .. => .com coms (fun _ => none, none)
  | .tag _ => .tag none
abbrev Parts (Γ : Suite ρ) := Prog (Ix Γ × Op Γ) fun x => x.2.Ans
def op (i : Ix Γ) (x : Op Γ) : Parts Γ x.Ans := .ask (i, x) .ret
abbrev Named (Γ : Suite ρ) := Γ.KN → τ.Id → τ.Id → Γ.K
/-- The primitives as party `i` calls them for tags, for pads with corrupt peers and for `G`. -/
def prims (k : Named Γ) (i : τ.Id) : (y : Γ.Prim) → Parts Γ y.Ans
  | .stream j x => if bad j then pure (Γ.F (k (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x)) else op (.tag (Γ.handle i j x, x)) .tag
  | .G c j r => Prod.fst <$> op (.com c j) (.com (.G r))
  | .key .. => pure ()
structure Lay (Γ : Suite ρ) where
  (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (named : Named Γ) (side : ρ.At → τ.Id → ρ.D)
def Lay.init : Lay Γ := ⟨fun _ => .init Γ, fun _ => none, fun _ _ _ => default, fun _ _ => 0⟩
/-- The value for the commitment, unless it comes late. -/
def early (late : Bool) (i : τ.Id) (v : Γ.View) (z : ρ.D) : Parts Γ (Option Γ.W) :=
  if late then pure none else (fun m => some (Γ.enc (m + z))) <$> op (.padD v) (.padD (.reveal i))
/-- The message for an act. If `late` holds, the commitment gets its value at the opening. -/
def Lay.emit (late : Bool) (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : Lay Γ) (x : Act ρ ρ.V ρ.D) : Parts Γ (Γ.Msg × Lay Γ) :=
  let l := s.loc i; let set (l : Γ.Local) (s : Lay Γ) : Lay Γ := { s with loc := update s.loc i l }
  match x with
  | .send a y => if ρ.Member i a ∧ ¬ l.sent a then do
      let v := (a, l.hist n)
      let z ← (zeroShare i (·.1) .pad v (a.2.filter bad)).via (prims bad s.named i)
      let _ ← op (.padV v) (.padV (.fix i y))
      let m ← op (.padV v) (.padV (.reveal i))
      pure (.padded (m + z), set (l.after i n e x.head) s)
    else pure (.none, s)
  | .commit a δ => if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let v := (a, l.hist n)
      let z ← (zeroShare i (·.2.1) .check v (a.2.filter bad)).via (prims bad s.named i)
      let _ ← op (.padD v) (.padD (.fix i δ))
      let y ← early late i v z
      let c ← Prod.fst <$> op (.com (ρ.ctx a.1) i) (.com (.commit y))
      let ts ← (tagsTo i (.commitment c) v a.2).via (prims bad s.named i)
      pure (.commitment c ts, set (l.vow n a c default) { s with side := update s.side a (update (s.side a) i z) })
    else pure (.none, s)
  | .release a => match l.own a with
    | some (h, c, _) => do
      let m ← op (.padD (a, h)) (.padD (.reveal i))
      let r ← Prod.snd <$> op (.com (ρ.ctx a.1) i) (.com (.reveal (Γ.enc (m + s.side a i))))
      let l := { l.after i n e x.head with own := update l.own a (some (h, c, r)) }
      let ts ← (tagsTo i (.opening r) (a, l.hist n) a.2).via (prims bad s.named i)
      pure (.opening r ts, set l s)
    | none => pure (.none, s)
  | .passes a => let l := l.after i n e x.head
    if i ∈ a.2 then (fun ts => (.passed ts, set l s)) <$> (tagsTo i .passed (a, l.hist n) (ρ.watchers a.1)).via (prims bad s.named i)
    else pure (.none, set l s)
  | x => pure (.none, set (l.after i n e x.head) s)
def layer (late : Bool) : (x : Core Γ) → Lay Γ → Parts Γ (x.Ans × Lay Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1, { s with
      loc := update s.loc i r.2, cur := update s.cur i (if r.1 then some e else none) })) <$>
      (hear i (s.loc i) e).via (prims bad s.named i)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else
      s.emit bad late i n ((s.cur i).getD .none) x
  | .prim c y, s => if ∀ i ∈ c, bad i then match y with
      | .stream .. => pure ((0, 0, default), s)
      | .G a j r => (fun y => (y.1, s)) <$> op (.com a j) (.com (.G r))
      | .key n i j k => pure ((), { s with named := update s.named n (update (s.named n) i (update (s.named n i) j k)) })
    else pure (y.idle, s)
/-- The layer over the parts, as one host. -/
def layered (late : Bool) (x : Core Γ) (u : Lay Γ × (Ix Γ → Part Γ)) : PMF (x.Ans × Lay Γ × (Ix Γ → Part Γ)) :=
  under (par part') (layer bad late) x u
def lawOf {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Draws (R x × σ)) (x : Q) (s : σ) : PMF (R x × σ) := (h x s).law
/-- The ideal host that does not wait for the board's verdict. -/
def trustingCore : (x : Core Γ) → IdealSt Γ → Draws (x.Ans × IdealSt Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1,
      ⟨r.1.2, update s.cur i (if r.1.1 then some e else none), r.2⟩)) <$> onBoard bad (s.sim.hear bad i e) s.board
  | x, s => idealCore bad x s
def cost : Core Γ → ℕ | .hear .. => ρ.N | .emit .. | .prim _ (.G ..) => 1 | _ => 0
def hears : Core Γ → Bool | .hear .. => true | _ => false

/-! ## The steps -/
variable (Z : Prog (Core Γ) Core.Ans Prop)
def StepReal : Prop := win (lawOf (realCore bad)) Z .init ≤ win (layered bad false) Z (.init, start bad true true)
def StepCommit : Prop := ∀ t, Z.Spent cost t → win (layered bad false) Z (.init, start bad true true) ≤
  win (layered bad false) Z (.init, start bad true false) + 2 * t ^ 2 / Fintype.card Γ.Rnd
def StepLate : Prop := win (layered bad false) Z (.init, start bad true false) ≤ win (layered bad true) Z (.init, start bad true false)
def StepPads : Prop := win (layered bad true) Z (.init, start bad true false) ≤ win (layered bad true) Z (.init, start bad false false)
def StepBoard : Prop := win (layered bad true) Z (.init, start bad false false) ≤ win (lawOf (trustingCore bad)) Z .init
def StepSound : Prop := ∀ t n, Z.Spent cost t → Z.Calls hears n → win (lawOf (trustingCore bad)) Z .init ≤
  win (lawOf (idealCore bad)) Z .init + (n * ρ.N / Fintype.card Γ.Tag + 2 * t ^ 2 / Fintype.card Γ.Fp)
end Common.Channels
