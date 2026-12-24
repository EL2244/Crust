import Glaze.Game.Proof.Keys.Plan
/-! # Names: what a run may do, and the game with the calls for names left open -/
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game (B32)
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Ora₆ Ora₆.Ans Peers VeilInput Veil Widest Caller layered Tight Valid Clash)

/-! ## All ends of a program whose calls move a state along a relation -/
section
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
def Wp (S : (x : Q) → σ → R x → σ → Prop) : Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, E => E a s
  | .draw l k, s, E => ∀ b ∈ l.support, Wp S (k b) s E
  | .ask x k, s, E => ∀ r s', S x s r s' → Wp S (k r) s' E
variable {S : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R α} {s : σ} {E E' : α → σ → Prop}
theorem Wp.pure {a : α} (h : E a s) : Wp S (pure a) s E := h
theorem Wp.mono (h : Wp S p s E) (e : ∀ a s, E a s → E' a s) : Wp S p s E' := by
  induction p generalizing s with
  | ret a => exact e _ _ h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r s' c => ih r (h r s' c)
theorem Wp.bind {f : α → Prog Q R β} {E : β → σ → Prop} (h : Wp S p s fun a s => Wp S (f a) s E) : Wp S (p >>= f) s E := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r s' c => ih r (h r s' c)
theorem Wp.map {f : α → β} {E : β → σ → Prop} (h : Wp S p s fun a s => E (f a) s) : Wp S (f <$> p) s E := Wp.bind h
theorem Wp.sample {l : PMF α} (h : ∀ a ∈ l.support, E a s) : Wp S (sample l) s E := h
theorem Wp.ask {x : Q} {E : R x → σ → Prop} (h : ∀ r s', S x s r s' → E r s') : Wp S (.ask x .ret) s E := h
/-- A loop with an invariant. -/
theorem Wp.mapM {ι : Type} {f : ι → Prog Q R α} (I : σ → Prop) (step : ∀ x s, I s → Wp S (f x) s fun _ => I) :
    ∀ (l : List ι) s, I s → Wp S (l.mapM f) s fun _ => I
  | [], _, h => h
  | x :: l, s, h => by
    rw [List.mapM_cons]
    exact .bind ((step x s h).mono fun _ s h => .bind ((Wp.mapM I step l s h).mono fun _ _ h => h))
/-- A host whose answers keep to a relation. -/
theorem Wp.serve {S' : (y : Q') → τ → R' y → τ → Prop} {g : (x : Q) → β → Prog Q' R' (R x × β)} {S : (x : Q) → β × τ → R x → β × τ → Prop}
    (hg : ∀ x b t, Wp S' (g x b) t fun r t' => S x (b, t) r.1 (r.2, t')) {b t} {E : α → β × τ → Prop} (h : Wp S p (b, t) E) :
    Wp S' (p.serve g b) t fun r t' => E r.1 (r.2, t') := by
  induction p generalizing b t with
  | ret a => exact h
  | draw l k ih => exact fun c hc => ih c (h c hc)
  | ask x k ih => exact Wp.bind ((hg x b t).mono fun r t' c => ih r.1 (h _ _ c))
/-- The same with an invariant alone. -/
theorem Wp.serve_inv {S' : (y : Q') → τ → R' y → τ → Prop} {g : (x : Q) → β → Prog Q' R' (R x × β)} (I : β → τ → Prop)
    (hg : ∀ x b t, I b t → Wp S' (g x b) t fun r => I r.2) (p : Prog Q R α) {b t} (h : I b t) : Wp S' (p.serve g b) t fun r => I r.2 := by
  induction p generalizing b t with
  | ret a => exact h
  | draw l k ih => exact fun c _ => ih c h
  | ask x k ih => exact Wp.bind ((hg x b t h).mono fun r t' c => ih r.1 c)
theorem Wp.via {S' : (y : Q') → σ → R' y → σ → Prop} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x s, Wp S' (g x) s (S x s)) (h : Wp S p s E) :
    Wp S' (p.via g) s E := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun c hc => ih c (h c hc)
  | ask x k ih => exact Wp.bind ((hg x s).mono fun r t' c => ih r (h _ _ c))
theorem Wp.sound {g : (x : Q) → τ → PMF (R x × τ)} (π : τ → σ) (hg : ∀ x t, ∀ r ∈ (g x t).support, S x (π t) r.1 (π r.2)) {t : τ}
    (h : Wp S p (π t) E) : ∀ r ∈ (lawWith g p t).support, E r.1 (π r.2) := by
  induction p generalizing t with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b hb) r hr
  | ask x k ih => intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (h _ _ (hg x t y hy)) r hr
end

variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G} (s : Crs G) (ρ : Rules G)
/-! ## Points -/
variable (Φ) in
def step (y : Last G) : Φ.plan.S := (nameOf y.1, .three)
variable (Φ) in
def fits (y : Last G) (v : Φ.plan.V) : Prop := Tight s y.1.1 (y.1.2.map (·.body)) (challenge v.1.2.2) y.2.2.1 y.2.2.2 ∧
  (∀ j ∉ y.1.1.old, y.2.1 j = 0 ∧ y.2.2.1 j = 0) ∧ #y.1.1.old ≤ 128
def Ok (z : Tosses.State Φ.plan) (y : Last G) : Prop := Valid Φ.plan (step Φ) (·.1) (·.2.1) (fits Φ s) z y

/-! ## What the calls of the channel code may do -/
/-- The parties and the tosses. -/
abbrev Base (Φ : Suite G) := Parties G × Tosses.State Φ.plan
def lowly : (x : Op F ⊕ Prim Φ) → Base Φ → Two (Op.Ans F) (Prim.Ans Φ) x → Base Φ → Prop
  | .inl x, u, r, u' => u'.2 = u.2 ∧ ∀ E, Leaves E (ofCoins (parties ρ s x u.1)) → E (r, u'.1)
  | .inr (.toss x), u, r, u' => u'.1 = u.1 ∧ (r, u'.2) ∈ (Tosses.host false x u.2).support
  | .inr _, u, _, u' => u' = u
variable [Fintype F.W] [Nonempty F.W]
/-- The same beside the table of names. -/
def named : (x : (Op F ⊕ Prim Φ) ⊕ Last G) → Base Φ × (Last G → Option F.W) → Two (Two (Op.Ans F) (Prim.Ans Φ)) (fun _ => F.W) x →
    Base Φ × (Last G → Option F.W) → Prop
  | .inl x, u, r, u' => lowly s ρ x u.1 r u'.1 ∧ u'.2 = u.2
  | .inr y, u, r, u' => u'.1 = u.1 ∧ (r, u'.2) ∈ (value (Common.unif F.W) u.2 y).support

/-! ## The game with the calls for names left open -/
variable (Ψ : Wider Φ)
/-- What lies between the layer and the parties: the pad of the key step with its table, and the channel code. -/
abbrev Between (Φ : Suite G) := Book Φ × (Peers G × PadInput G → Option Pad) × Desk G
def merge : (y : (Move F Φ ⊕ Small Φ) ⊕ Handle G × PadInput G) →
    Prog ((Move F Φ ⊕ Small Φ) ⊕ Peers G × PadInput G) (Two (Asking F Φ) fun _ => Pad) (Two (Asking F Φ) (fun _ => Pad) y)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1.2, y.2)) .ret
def unpart : (y : Move F Φ ⊕ Small Φ) → Prog (Move F Φ) Move.Reply (Asking F Φ y)
  | .inl m => call m
  | .inr ⟨.inl p, i⟩ => ((entries G).e · i) <$> (call (Move.G (.toss p.1 p.2)) : Prog (Move F Φ) Move.Reply _)
  | .inr ⟨.inr m, i⟩ => (elements.e · i) <$> (call (Move.G (.crs m)) : Prog (Move F Φ) Move.Reply _)
def lower (x : Move F Φ ⊕ Small Φ) (u : Between Φ) : Code F Φ (Asking F Φ x × Between Φ) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((((paddingParts Ψ x u.1).via merge).serve
    (keeps (V' := fun _ : Peers G × PadInput G => Pad) fun _ => Common.unif _) u.2.1).via unpart).serve (wire limits s.W) u.2.2
/-- The tables of the five oracles and of the pads of openings. -/
abbrev Tabs (F : Face G) (Φ : Suite G) := (z : Ora₆ G ⊕ Peers G × VeilInput G) → Option (Two (Ora₆.Ans F Φ) (fun _ => Veil) z)
def laws : (z : Ora₆ G ⊕ Peers G × VeilInput G) → PMF (Two (Ora₆.Ans F Φ) (fun _ => Veil) z) | .inl z => z.law | .inr _ => Common.unif _
abbrev Opened (F : Face G) (Φ : Suite G) := Prog ((Op F ⊕ Prim Φ) ⊕ Last G) (Two (Two (Op.Ans F) (Prim.Ans Φ)) fun _ => F.W)
def top : (x : (Move F Φ ⊕ Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G) → Tabs F Φ × Between Φ →
    Opened F Φ (Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil) x × Tabs F Φ × Between Φ)
  | .inl x, u => (fun r => (r.1, u.1, r.2)) <$> (lower s Ψ x u.2).via fun y => .ask (.inl y) .ret
  | .inr (.inl (.name y)), u => .ask (.inr y) fun r => .ret (r, u)
  | .inr z, u => (u.1 z).elim ((fun v => (v, update u.1 z (some v), u.2)) <$> sample (laws z)) fun v => pure (v, u)
variable {Ψ} (Ξ : Widest Ψ) (p : Fin G.n → Fin G.n → B32) (A : Caller F Φ α)
def opened (i : F.I) (T : Tabs F Φ) : Opened F Φ ((α × Prop) × Tabs F Φ × Between Φ) :=
  (layered Ξ p A (i, s)).serve (top s Ψ) (T, .init, fun _ => none, desk s)

/-- **A name that came twice is a clash**, on each path. -/
def Holds : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Φ : Suite G) [Fintype F.W] [Nonempty F.W] (Ψ : Wider Φ) (Ξ : Widest Ψ) p
  (A : Caller F Φ α) (ρ : Rules G) s i T N, G.Ok → ρ.Ok → Wp (named s ρ) (opened s Ξ p A i T) ((⟨[], [], 0⟩, .init _), N) fun a u =>
    a.1.2 → Clash Φ.plan (step Φ) (·.1) (·.2.1) (fits Φ s) ρ.nb u.1.2 u.2

/-! ## The channel code, move by move -/
omit [Fintype F.W] [Nonempty F.W]
/-- The views and the nonces, as the layer notes them. -/
abbrev Notice (G : Setup) := List (Fin G.n × Digest G) × (ℕ → Fin G.n → ℕ ⊕ ℕ)
def note : (x : Move F Φ) → x.Reply → Notice G → Notice G
  | .start j t, r, b => if r then (b.1 ++ [(j, t, [])], b.2) else b
  | .begin c ns, r, b => if r.isSome then (b.1, update b.2 c ns) else b
  | .reply c r .., some _, b => (b.1[c]?.elim b.1 fun y => b.1.set c
      (y.1, y.2.1, bare { r with nonces := if y.2.2 = [] then b.2 c else r.nonces } :: y.2.2), b.2)
  | _, _, b => b
/-- Run `c` of a first honest party has passed, with the last digest `y`. -/
def Done (P : Parties G) (c : ℕ) (y : Last G) : Prop := c ∈ P.passed ∧ ∃ a, P.runs[c]? = some a ∧ a.Leads ∧ a.kept.isSome ∧ y = last a.dg
/-- What the layer needs of the channel code: an invariant with these properties. -/
structure Wired (F : Face G) (Inv : Desk G → Base Φ → Notice G → Prop) : Prop where
  init : ∀ n, Inv (desk s) (⟨[], [], 0⟩, .init _) ([], n)
  few : ∀ D u b, Inv D u b → {x | ∃ y, step Φ y = x ∧ Ok s u.2 y}.encard ≤ ρ.nb
  ok : ∀ D u b c y, Inv D u b → Done u.1 c y → Ok s u.2 y
  apart : ∀ D u b c c' y, Inv D u b → Done u.1 c y → Done u.1 c' y → c = c'
  move : ∀ (x : Move F Φ) D u b, Inv D u b → (∀ j t, x = .start j t → t.to = none) → Wp (lowly s ρ) (wire limits s.W x D) u fun r u' =>
    Inv r.2 u' (note x r.1 b) ∧ (∀ y, Ok s u.2 y → Ok s u'.2 y) ∧ (∀ c y, Done u.1 c y → Done u'.1 c y) ∧
    match x, r.1 with
    | .pass c .., some _ => c ∉ u.1.passed ∧ ∀ y ∈ b.1[c]?, Done u'.1 c (last y.2)
    | _, _ => True
def Wires : Prop := ∀ (G : Setup) (F : Face G) (Φ : Suite G) (ρ : Rules G) (s : Crs G), G.Ok → ρ.Ok → ∃ Inv, Wired (Φ := Φ) s ρ F Inv

end MoulinUnaided.EngineWire.PoolNames
