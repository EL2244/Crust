import MoulinUnaided.Whole.Simulator
open Common Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

abbrev Table := (z : Ora) → z.Ans
abbrev Duo (G : Setup) := Sim G × List KeyState
def Duo.init : Duo G := (.init, [])
def Duo.holder (D : Duo G) (of : ℕ) : KeyState := D.2.getD of ⟨.c32, 0, [], none, none, ⟨[], []⟩⟩
def Valid (row : Proof.Row) (s : Pair) (t : Told) (d : Auth Fp) : Prop :=
  (d - t.d).v = 0 ∧ (d - t.d).tg = tagged (d - t.d).tk (plain row s)
def Duo.Valid (D : Duo G) (r : ℕ) (d : Auth Fp) : Prop :=
  ∃ u ∈ D.1.s.runs[r]?, Box.Valid u.row (D.holder u.of).s (D.1.told r) d
def Duo.under (D : Duo G) {x : Call G} (p : Boxed (x.Reply × Sim G)) : X (x.Reply × Duo G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (Proof.Box.answer G.caps (step G.caps)) D.2
def both (x : Call G) (D : Duo G) : X (x.Reply × Duo G) := D.under (Sim.judged D.Valid x D.1)
def bothSim (x : Call G) (D : Duo G) : X (x.Reply × Duo G) := D.under (Sim.answer x D.1)

abbrev Noise := (Fin 3 → Fp) × (Fin 127 → Auth Fp) × (Fin 127 → Vec 5 Fq) × (Ln → F) × (Fin 982 → F) × F × (Tn → Keys × F)
instance : Fintype Noise := inferInstance
abbrev Noise.tk (n : Noise) := n.1
abbrev Noise.ψ (n : Noise) := n.2.1
abbrev Noise.ψq (n : Noise) := n.2.2.1
abbrev Noise.α (n : Noise) := n.2.2.2.1
abbrev Noise.β (n : Noise) := n.2.2.2.2.1
abbrev Noise.ν (n : Noise) := n.2.2.2.2.2.1
abbrev Noise.try (n : Noise) := n.2.2.2.2.2.2
def Setup.runs (G : Setup) : ℕ := G.R + G.B + G.Rh
abbrev Noises (G : Setup) := Fin G.runs → Noise

structure Known where
  (row : Proof.Row) (s : Pair) (qm : Proof.Quotient) (tk : Fin 3 → Fp) (t : Told) (A : Mat) (g : Weights) (τ : Tn → Proof.Box.Attempt)
  (note : Tn → Note)
def Duo.try (D : Duo G) (of r : ℕ) (i : Tn) : Proof.Box.Attempt :=
  ((D.holder of).tries.get (blockNo r i) i.2).getD ⟨0, 0, 0, 0, 0, 0, .done⟩
variable (O : Table)
def Duo.known (D : Duo G) (n : Noises G) (r : ℕ) (u : Run G) : Known :=
  let k := D.holder u.of; let t := D.1.told r
  ⟨u.row, k.s, (k.shown.map (·.1)).getD 0, (nth n u.of).tk, t, O (.a (rhoOf t.ω)), O (.tie u.sid t.ω), D.try u.of r,
    D.1.notes r⟩
variable (K : Known) (n : Noise)
def Known.key : Auth Fp := whole K.row K.s K.tk
def Known.masks : Auth Fp := K.key - K.t.d
def Known.base : Vec 5 Fp := (modP K.s).1 - K.t.d.v.s.1

def Known.ties (x : Fin 7 → TieRow) : Fin 7 → TieRow := fun i =>
  let v : Vec 5 Fp := K.base - fun k => (x i).tie (.inl k)
  (x i).put (Sum.elim v fun a => -weighed K.g v (third i a))
    (Sum.elim v fun a => K.t.yq (third i a) - weighed K.g (modP K.s).1 (third i a) - (x i).tie (.inr a)) (n.α (.inr (.inl i)))
def Known.move (x : Conversion Fp) : Conversion Fp :=
  ⟨K.ties n x.tie, fun i => (x.ω i).put 0 (fun a => K.t.ω (finProdFinEquiv (i, a)) - (x.ω i).tie a) (n.α (.inl i))⟩
def Known.tee (x : Image Fp) : Image Fp :=
  ⟨x.bits.put 0 (bitVals (Proof.bits K.row K.s) - x.bits.tie) (n.α (.inr (.inr (.inl ())))), fun y =>
    let v := meet (modP K.s).1 (rest K.s K.qm) y - (x.tz y).tie
    (x.tz y).put (Sum.elim (fun e => v (.inl e)) fun a => -∑ e, coords (teeCo K.A y (.inl e)) a * v (.inl e)) v
      (n.α (.inr (.inr (.inr y))))⟩
def Known.keyRows (x : KeyRows) : KeyRows := fun b => (x b).plus (K.masks.rowed b) (n.β b)
def Seen.db (L : Seen G) : Fin 21 → Fp := match L.getLast? with | some (.sums _ _ a) => a.2 | _ => 0
def Told.value (t : Told) (db : Fin 21 → Fp) : Ln → F
  | .inl i => elem fun a => t.ω (finProdFinEquiv (i, a))
  | .inr (.inl i) => elem fun a => t.yq (third i a) - db (third i a)
  | .inr (.inr (.inl _)) => t.bits
  | .inr (.inr (.inr x)) => elem fun a => ntt (poly t.Tz (finProdFinEquiv (x.2, a))) x.1
def Line.put (x : Line) (a y α : F) : Line := ⟨x.base, x.comb + a, x.key + α, x.prod + α * (y - x.base)⟩

variable (A : Mat) (i : Tn)
def Known.packed : Fin 768 → Fp := pack (enc' 14 (Common.image A (K.τ i).y))
def unflat {α : Type} (x : Fin 768 → α) (g : Fin 256) (a : Fin 3) : α := x (finProdFinEquiv (g, a))
def Known.gv (c : Chal) : Fp := (logRatio K.row (K.τ i).x K.s c : ℤ) + (K.τ i).gn + (K.τ i).gr
def Known.ready (t : Ready) : Ready := let τ := K.τ i; let k := (n.try i).1
  ⟨⟨t.rows.test.plus (gateOn K.row K.masks.v τ.x τ.gn τ.gr) k.1, t.rows.cell.plus (hots τ.gr) k.2.1,
    fun g => (t.rows.digit g).put (unflat (K.packed A i) g)
      (unflat (K.packed A i + (K.note i).mw) g - (t.rows.digit g).tie) (k.2.2.1 g),
    covers t.rows.cover k.2.2.2.2 k.2.2.2.1⟩, t.y1 + modq τ.y.1⟩
def Known.pool (p : Pool) : Pool := ⟨p.A, p.ks + modq K.s.1, fun i => (p.attempts i).map (K.ready n p.A i)⟩
variable (a : Request G)
def Known.TrueW : Prop := flat (fun g => coords (a.W i g)) = a.dw i + (K.note i).mw + K.packed a.A i
def Known.gvOn : Fp := K.gv i ((a.picks i).getD 0)
def Known.Clean : Prop := K.TrueW i a ∧ a.testVal i = inF3 (K.gvOn i a) ∧ Accepts K.row (K.gvOn i a) (K.τ i).gr
def Known.gated (t : Tested) : Tested := let τ := K.τ i; let k := (n.try i).1; let y := inF3 (K.gvOn i a)
  ⟨t.σ + if K.TrueW i a then 0 else (n.try i).2, t.test.put (y - t.test.base) y k.1, t.cell.plus (hots τ.gr) k.2.1,
    covers t.cover k.2.2.2.2 k.2.2.2.1, t.y1 + modq τ.y.1⟩
def Known.covered (t : Covered) : Covered := let k := (n.try i).1
  let vl := if a.out4 = none ∧ K.Clean i a then -(K.note i).sm else k.2.2.2.2
  ⟨fun g => (covers t.cover vl k.2.2.2.1 g).unmasked, t.y1 + modq (K.τ i).y.1⟩
def Known.wave : Request G := { a with
  ks := a.ks + modq K.s.1
  attempts := match a.attempts with
    | .two x => .two fun i => (x i).map (K.ready n a.A i)
    | .three x => .three fun i => (x i).map (K.gated n i a)
    | .four x => .four fun i => (x i).map (K.covered n i a)
    | .done => .done
  out2 := a.out2.map fun v i => (v i).map fun x g => x g + elem (unflat (K.packed a.A i) g)
  out3 := a.out3.map fun v => (v.1, fun i => (v.2 i).map (· + inF3 (K.gvOn i a) -
    (testLine ⟨(K.note i).tie, 0, 0, 0⟩ K.row ((a.picks i).getD 0) a.d.v).base))
  out4 := a.out4.map fun v => (v.1, fun i => (v.2 i).map
    (· + (if a.attempts matches .four _ ∧ K.Clean i a then 0 else (n.try i).2) - (n.try i).1.2.2.2.2)) }

def Known.then : Then G → Then G
  | .rho dq db tie tee => .rho dq db (K.ties n tie) (K.tee n tee)
  | .serve d dw pool => .serve d dw (K.pool n pool)
  | .weights d dq db tie => .weights d dq db (K.ties n tie)
  | k => k
def Known.Shifted : Then G → Prop | .weights d .. => ¬ Valid K.row K.s K.t d | _ => False
def Known.Holds (u : Run G) (L : Seen G) : Prop := K.t.Holds (Valid K.row K.s K.t) u L
def Known.member (u : Run G) (b : PartyRun G) : PartyRun G := ⟨b.seen, match b.stage with
  | .made move tee => .made (K.move n move) (K.tee n tee)
  | .entered key pool => .entered (K.keyRows n key) (K.pool n pool)
  | .resharing key move => .resharing (K.keyRows n key) (K.move n move)
  | .sums ls σ k => .sums (fun x => (ls x).map (·.put 0 (K.t.value b.seen.db x) (n.α x)))
      (σ + if K.Shifted k then n.ν else 0) (K.then n k)
  | .coms y σ k => .coms y (σ + if K.Holds u b.seen then 0 else n.ν) (K.then n k)
  | .opens y coms k => .opens y coms (K.then n k)
  | .serving d dw pool => .serving d dw (K.pool n pool)
  | x => x⟩
def Known.held (u : Run G) (j : Party G) : Held := match u with
  | .batch .. => 0
  | _ => let φ := curve Fq u.home (modq K.s.1) n.ψq j; (curve Fp u.home K.key n.ψ j, φ, -weighed K.g φ)
def Duo.plus (D : Duo G) (n : Noises G) : State G := let s := D.1.s; { s with
  place := fun r j => match s.runs[r]? with
    | some u => if lead u.parties = some j then (D.known O n r u).member (nth n r) u (s.place r j) else s.place r j
    | none => s.place r j
  requests := s.requests.map fun a => match s.runs[a.run]? with
    | some u => if lead u.parties = some a.party then (D.known O n a.run u).wave (nth n a.run) a else a
    | none => a
  held := fun r j => s.held r j + s.runs[r]?.elim 0 fun u => (D.known O n r u).held (nth n r) u j }

def Duo.Found (D : Duo G) : Prop :=
  ∃ g ∈ D.1.found, ∃ k ∈ D.2[g.1]?, k.shown.isSome ∧ ∃ x ∈ k.live, Finds x.1.A x.2 g.2
def Then.more : Then G → ℕ | .rho .. | .weights .. => 1 | _ => 0
def Stage.left : Stage G → ℕ
  | .made .. | .entered .. => 2 | .resharing .. => 3 | .sums _ _ k | .coms _ _ k => 1 + k.more | .opens _ _ k => k.more | _ => 0
def somes {α : Type} (x : Tn → Option α) : ℕ := #{i | (x i).isSome}
def Attempts.left : Attempts → ℕ | .two x => somes x | .three x => somes x | .four x => somes x | .done => 0
def State.Leads (s : State G) (r : ℕ) (j : Party G) : Prop := ∃ u ∈ s.runs[r]?, lead u.parties = some j
def State.budget (s : State G) : ℕ := (G.N - s.met) + 2 * (G.R - s.made) + 2 * (G.B - s.batches) + 3 * (G.Rh - s.reshares) +
  ∑ r ∈ range s.runs.length, ∑ j with s.Leads r j, (s.place r j).stage.left +
  (s.requests.map fun a => if s.Leads a.run a.party then a.attempts.left else 0).sum
def State.lawCost (s : State G) : Call G → ℕ
  | .net r j (.sums ..) => if s.Leads r j ∧ ((s.place r j).stage matches .entered .. | .resharing ..) then 1 else 0
  | .turn c (.four _) => (s.led c).elim 0 fun x => match x.2.attempts with | .four ts => somes ts | _ => 0
  | _ => 0
def State.checkCost (s : State G) : Call G → ℕ
  | .net r j (.coms _) => if s.Leads r j ∧ ((s.place r j).stage matches .coms ..) ∧
      (∃ u ∈ s.runs[r]?, s.Tagged u.parties r (s.place r j).seen) then 1 else 0
  | _ => 0
def unit : ℝ≥0∞ := ((Moulin.P : ℝ≥0∞) ^ 3)⁻¹
end MoulinUnaided.Box
