import Refine.MoulinUnaided.Strict.Proof.Same
import MoulinUnaided.Statement.EngineApart
import Moulin.Proof.Engine.BaseSampler
/-! # A wide mask from its draw to the outputs of the engine -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common _root_.Moulin _root_.Moulin.Engine Function Classical
variable {Q α β : Type} {R : Q → Type} {G : Setup}

/-- Each path whose answers meet A makes calls that meet B and ends in P. -/
inductive Ends (B : Q → Prop) (A : (x : Q) → R x → Prop) (P : α → Prop) : Coin.Prog Q R α → Prop
  | ret {a} : P a → Ends B A P (.ret a)
  | coin {n k} : (∀ i, Ends B A P (k i)) → Ends B A P (.coin n k)
  | ask {x k} : B x → (∀ r, A x r → Ends B A P (k r)) → Ends B A P (.ask x k)
namespace Ends
variable {B : Q → Prop} {A : (x : Q) → R x → Prop} {P : α → Prop} {P' : β → Prop}
theorem pure {a} (h : P a) : Ends B A P (pure a) := .ret h
theorem bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} (e : Ends B A P p) (e' : ∀ a, P a → Ends B A P' (f a)) : Ends B A P' (p >>= f) := by
  induction e with
  | ret h => exact e' _ h
  | coin _ ih => exact .coin ih
  | ask h _ ih => exact .ask h ih
theorem mono {p : Coin.Prog Q R α} {P₂ : α → Prop} (e : Ends B A P p) (m : ∀ a, P a → P₂ a) : Ends B A P₂ p := by
  induction e with
  | ret h => exact .ret (m _ h)
  | coin _ ih => exact .coin ih
  | ask h _ ih => exact .ask h ih
theorem map {p : Coin.Prog Q R α} {f : α → β} (e : Ends B A P p) (m : ∀ a, P a → P' (f a)) : Ends B A P' (f <$> p) :=
  e.bind fun a h => .ret (m a h)
theorem all (p : Coin.Prog Q R α) : Ends (fun _ => True) A (fun _ => True) p := by
  induction p with
  | ret => exact .ret trivial
  | coin _ _ ih => exact .coin ih
  | ask _ _ ih => exact .ask trivial fun r _ => ih r
theorem any (p : Coin.Prog Q R α) {f : α → Coin.Prog Q R β} (e : ∀ a, Ends (fun _ => True) A P' (f a)) : Ends (fun _ => True) A P' (p >>= f) :=
  (all p).bind fun a _ => e a
theorem each {n} {p : Fin n → Coin.Prog Q R α} (e : ∀ i, Ends B A P (p i)) : Ends B A (fun v => ∀ i, P (v i)) (each n p) := by
  induction n with
  | zero => exact .ret fun i => i.elim0
  | succ n ih => exact (e 0).bind fun a ha => (ih fun i => e i.succ).bind fun v hv => .ret (Fin.cases ha hv)
theorem family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R α} (e : ∀ i, Ends B A P (p i)) : Ends B A (fun v => ∀ i, P (v i)) (family p) :=
  (each fun _ => e _).map fun _ h _ => h _
theorem sure {p : Coin.Prog Q R α} (e : Ends B A P p) :
    Sure (⟨fun _ => B, fun _ x r _ => A x r⟩ : Rule Unit Q R) (fun a _ => P a) (ofCoins p) () := by
  induction e with
  | ret h => exact .ret h
  | coin _ ih => exact .draw fun i _ => ih i
  | ask h _ ih => exact .ask h fun r _ h => ih r h
end Ends

abbrev Narrow (w : Low → ℤ) : Prop := ∀ l, (w l).natAbs ≤ 2 ^ 61
/-- The sampler of wide masks stays within 2^61. -/
def drew : (x : Port G) → x.Reply → Prop | .draw l, z => l = .wide 13 0 → z.natAbs ≤ 2 ^ 61 | .send _, _ => True
abbrev Leaves (P : α → Prop) (p : PartyProg G α) : Prop := Ends (fun _ => True) drew P p
abbrev Stops (P : α → Prop) (p : Steps G α) : Prop := Leaves (fun o => ∀ a ∈ o, P a) p.run
theorem Stops.bind {P : α → Prop} {P' : β → Prop} {p : Steps G α} {f : α → Steps G β} (e : Stops P p) (e' : ∀ a, P a → Stops P' (f a)) :
    Stops P' (p >>= f) := Ends.bind (p := p.run) e fun
  | none, _ => .ret fun _ h => nomatch h
  | some a, h => e' a (h a rfl)
theorem Stops.any {P' : β → Prop} (p : Steps G α) {f : α → Steps G β} (e : ∀ a, Stops P' (f a)) : Stops P' (p >>= f) :=
  Stops.bind (P := fun _ => True) ((Ends.all p.run).mono fun _ _ _ _ => trivial) fun a _ => e a
theorem Stops.pure {P : α → Prop} {a} (h : P a) : Stops (G := G) P (pure a) := .ret fun _ e => Option.some.inj e ▸ h
theorem Stops.fail {P : α → Prop} : Stops (G := G) P failure := .ret fun _ e => nomatch e

variable (D : Scene G) (j : Party G)
theorem loose_narrow : Leaves (G := G) (fun lo => Narrow lo.2.2) drawLoose :=
  Ends.any _ fun _ => (Ends.family (P := fun z : ℤ => z.natAbs ≤ 2 ^ 61) fun _ => .ask trivial fun _ h => .ret (h rfl)).bind fun _ h => .ret h
theorem drawn_narrow : Leaves (fun x => Narrow x.loose.2.2) (drawn j) := by
  unfold drawn
  refine Ends.any _ fun ⟨_, _⟩ => ?_
  iterate 7 refine Ends.any _ fun _ => ?_
  exact loose_narrow.bind fun _ h => .ret h
theorem middle_lo (σ given lo r) : Stops (fun y => y.1.lo = lo) (D.middle j σ given lo r) := by
  unfold Scene.middle
  refine Stops.any _ fun ⟨o, _, _⟩ => ?_
  cases o with
  | none => exact Stops.fail
  | some _ => exact Stops.any _ fun _ => Stops.any _ fun _ => Stops.pure rfl
theorem front_lo (x m) : Stops (fun F => F.kept.lo = x.loose) (D.front j x m) := by
  unfold Scene.front
  refine Stops.any _ fun ⟨_, _⟩ => Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun ⟨_, _⟩ => Stops.any _ fun _ =>
    Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun ⟨_, _⟩ => ?_
  exact (middle_lo _ j _ _ _ _).bind fun ⟨_, _⟩ h => Stops.pure h
theorem back_kept (F : Front G) (x m mw me c) : Stops (· = F.kept) (F.back j x m mw me c) := by
  unfold Front.back
  exact Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun ⟨_, _⟩ => Stops.any _ fun _ =>
    Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun _ => Stops.pure rfl
theorem party_lo (x) : Stops (fun k => k.lo = x.loose) (D.party j x) := by
  unfold Scene.party
  exact (front_lo D j x _).bind fun F h => Stops.any _ fun ⟨_, _⟩ => Ends.mono (back_kept j F x _ _ _ _) fun o e a ha => e a ha ▸ h
theorem newcomer_lo (ρ) : Stops (fun k => k.lo = 0) (newcomer j ρ) := by
  unfold newcomer
  exact Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun _ => Stops.any _ fun _ =>
    Stops.any _ fun _ => Stops.pure rfl
end Refine.MoulinUnaided.Strict
