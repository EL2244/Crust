import Block.Active.Proof.Wire.Core
/-! # Two runs of a party on replies that differ only where it does not read -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {β γ : Type}

theorem coin_assoc {Q α : Type} {R : Q → Type} (p : Coin.Prog Q R α) (f : α → Coin.Prog Q R β) (g : β → Coin.Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Coin.Prog.coin n) (funext ih)
  | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext ih)
instance lawfulCoin {Q : Type} {R : Q → Type} : LawfulMonad (Coin.Prog Q R) := LawfulMonad.mk' _
  (fun p => by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Coin.Prog.coin n) (funext ih)
    | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext ih))
  (fun _ _ => rfl) fun p f g => coin_assoc p f g
/-- The number of replies so far, the rank of the last echo, the messages left if that is known, and whether toss 4 may open. -/
structure Stage where (n k : ℕ) (left : Option ℕ) (four : Prop)
def Stage.Ok (σ : Stage) (e : Option Echo) : Prop :=
  (e = some .one ↔ σ.n = 1) ∧ (∀ x ∈ e, σ.k < Echo.rank x ∧ x ≠ .final ∧ σ.n ≠ 0) ∧ σ.left ≠ some 0 ∧ (e = some .four → σ.four)
def Stage.next (σ : Stage) (e : Option Echo) : Stage :=
  ⟨σ.n + 1, e.elim σ.k Echo.rank, if e = some .three then some 1 else σ.left.map (· - 1), σ.four⟩
def Opens (e : Option Echo) : Prop := e ∈ [some Echo.one, some .two, some .three]
/-- The replies agree on what the party reads. -/
def Hears (old new : Prop) (e : Option Echo) (r r' : Got G) : Prop :=
  r.body = r'.body ∧ r.held = r'.held ∧ r.g = r'.g ∧ (new → r.given = r'.given) ∧ (old ∧ Opens e → r.coin = r'.coin)
inductive Twin (old new : Prop) (Q : Stage → β → β → Prop) : Stage → PartyProg G β → PartyProg G β → Prop
  | ret {σ a b} : Q σ a b → Twin old new Q σ (.ret a) (.ret b)
  | coin {σ} (m f f') : (∀ i, Twin old new Q σ (f i) (f' i)) → Twin old new Q σ (.coin m f) (.coin m f')
  | draw {σ} (l f f') : (∀ z, Twin old new Q σ (f z) (f' z)) → Twin old new Q σ (.ask (.draw l) f) (.ask (.draw l) f')
  | send {σ} (m : Sent G) (f f') : σ.Ok m.echo → ¬ (old ∧ Opens m.echo) →
      (∀ r r', Hears old new m.echo r r' → Twin old new Q (σ.next m.echo) (f r) (f' r')) →
      Twin old new Q σ (.ask (.send m) f) (.ask (.send m) f')
  | toss {σ} (m : Sent G) (f f' : Got G → PartyProg G β) : σ.Ok m.echo →
      (∀ r r', Hears old new m.echo r r' → Twin old new Q (σ.next m.echo) (f r) (f' r')) →
      Twin old new Q σ ((Coin.unif (Coins G)).bind fun c => .ask (.send { m with coin := some c }) f)
        ((Coin.unif (Coins G)).bind fun c => .ask (.send { m with coin := some c }) f')
variable {old new : Prop} {Q : Stage → β → β → Prop} {Q' : Stage → γ → γ → Prop} {σ : Stage}
theorem Twin.bind {p p' : PartyProg G β} {f f' : β → PartyProg G γ} (h : Twin old new Q σ p p')
    (hf : ∀ σ a b, Q σ a b → Twin old new Q' σ (f a) (f' b)) : Twin old new Q' σ (p >>= f) (p' >>= f') := by
  induction h with
  | ret q => exact hf _ _ _ q
  | coin m g g' _ ih => exact .coin m _ _ ih
  | draw l g g' _ ih => exact .draw l _ _ ih
  | send m g g' a b _ ih => exact .send m _ _ a b ih
  | toss m g g' a _ ih => exact .toss m (fun r => (g r).bind f) (fun r => (g' r).bind f') a ih
theorem Twin.shape {p p' : PartyProg G β} (h : Twin old new Q σ p p') : Shape σ.n σ.k p := by
  have refl (e) (r : Got G) : Hears old new e r r := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  induction h with
  | ret q => exact .ret ..
  | coin m g g' _ ih => exact .coin m _ ih
  | draw l g g' _ ih => exact .draw l _ ih
  | send m g g' a b _ ih => exact .send m _ a.1 a.2.1 fun r => ih r r (refl ..)
  | toss m g g' a _ ih => exact .coin _ _ fun i => .send _ _ a.1 a.2.1 fun r => ih r r (refl ..)

theorem Twin.never {p p' : PartyProg G β} (h : Twin old new Q σ p p') (f : ¬ σ.four) : Never p := by
  have refl (e) (r : Got G) : Hears old new e r r := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  induction h with
  | ret q => exact .ret ..
  | coin m g g' _ ih => exact .coin m _ fun i => ih i f
  | draw l g g' _ ih => exact .draw l _ fun i => ih i f
  | send m g g' a b _ ih => exact .send m _ (fun e => f (a.2.2.2 e)) fun r => ih r r (refl ..) f
  | toss m g g' a _ ih => exact .coin _ _ fun i => .send _ _ (fun e => f (a.2.2.2 e)) fun r => ih r r (refl ..) f

/-- The program sends nothing. -/
inductive Quiet : PartyProg G β → Prop
  | ret (a) : Quiet (.ret a) | coin (m f) : (∀ i, Quiet (f i)) → Quiet (.coin m f)
  | draw (l f) : (∀ z, Quiet (f z)) → Quiet (.ask (.draw l) f)
theorem Quiet.bind {p : PartyProg G β} {f : β → PartyProg G γ} (h : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  induction h with
  | ret a => exact hf a
  | coin m g _ ih => exact .coin m _ ih
  | draw l g _ ih => exact .draw l _ ih
theorem Quiet.pure (a : β) : Quiet (pure a : PartyProg G β) := .ret a
theorem Quiet.map {p : PartyProg G β} (f : β → γ) (h : Quiet p) : Quiet (f <$> p) := h.bind fun _ => .ret _
theorem Quiet.each {n : ℕ} {p : Fin n → PartyProg G β} (h : ∀ i, Quiet (p i)) : Quiet (each n p) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _
theorem Quiet.family {ι : Type} [Fintype ι] {p : ι → PartyProg G β} (h : ∀ i, Quiet (p i)) : Quiet (family p) :=
  .map _ (.each fun _ => h _)
theorem Quiet.elt {d : ℕ} {p : PartyProg G ℤ} (h : Quiet p) : Quiet (elt d p) := .map _ (.each fun _ => h)
theorem Quiet.drawn (l : Dist) : Quiet (MoulinBlock.Engine.draw (G := G) l) := .draw l _ .ret
theorem Quiet.interval (n : ℕ) : Quiet (interval (G := G) n) := .map _ (.coin _ _ fun _ => .ret _)
theorem Quiet.unif [Fintype β] [Nonempty β] : Quiet (Coin.unif β : PartyProg G β) := .coin _ _ fun _ => .ret _
theorem Quiet.secrets (j : Party G) (l : Dist) : Quiet (secrets j l) := by
  have one (d : ℕ) (p : Prop) : Quiet (if p then MoulinBlock.Engine.elt d (MoulinBlock.Engine.draw l) else Pure.pure 0 : PartyProg G O) := by
    split_ifs; exacts [.elt (.drawn l), .ret _]
  exact (Quiet.family fun _ => one ..).bind fun _ => (Quiet.family fun _ => one ..).bind fun _ => .ret _
theorem Quiet.twin {p : PartyProg G β} {f f' : β → PartyProg G γ} (h : Quiet p) (hf : ∀ a, Twin old new Q' σ (f a) (f' a)) :
    Twin old new Q' σ (p >>= f) (p >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin m g _ ih => exact .coin m _ _ ih
  | draw l g _ ih => exact .draw l _ _ ih

/-! ## Steps that may fail -/
def Both (Q : Stage → β → β → Prop) (σ : Stage) : Option β → Option β → Prop
  | some a, some b => Q σ a b | none, none => True | _, _ => False
def Twins (old new : Prop) (Q : Stage → β → β → Prop) (σ : Stage) (p p' : Steps G β) : Prop := Twin old new (Both Q) σ p.run p'.run
theorem Twins.bind {p p' : Steps G β} {f f' : β → Steps G γ} (h : Twins old new Q σ p p')
    (hf : ∀ σ a b, Q σ a b → Twins old new Q' σ (f a) (f' b)) : Twins old new Q' σ (p >>= f) (p' >>= f') :=
  Twin.bind h fun σ a b q => match a, b, q with
    | some a, some b, q => hf σ a b q | none, none, _ => .ret trivial
theorem Twins.pure {a b : β} (h : Q σ a b) : Twins (G := G) old new Q σ (pure a) (pure b) := .ret h
theorem Twins.fail : Twins (G := G) old new Q σ failure failure := .ret trivial
theorem Twins.guard {p : Prop} {i : Decidable p} {f f' : Unit → Steps G γ} (h : Twins old new Q' σ (f ()) (f' ())) :
    Twins old new Q' σ (@guard _ _ p i >>= f) (@guard _ _ p i >>= f') := by
  cases i
  exacts [.ret trivial, h]
theorem Twins.quiet {p : PartyProg G β} {f f' : β → Steps G γ} (h : Quiet p) (hf : ∀ a, Twins old new Q' σ (f a) (f' a)) :
    Twins old new Q' σ (OptionT.lift p >>= f) (OptionT.lift p >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin m g _ ih => exact .coin m _ _ ih
  | draw l g _ ih => exact .draw l _ _ ih
theorem Twins.send {m : Sent G} {f f' : Got G → Steps G γ} (a : σ.Ok m.echo) (b : ¬ (old ∧ Opens m.echo))
    (h : ∀ r r', Hears old new m.echo r r' → Twins old new Q' (σ.next m.echo) (f r) (f' r')) :
    Twins old new Q' σ (OptionT.lift (Coin.call (Port.send m)) >>= f) (OptionT.lift (Coin.call (Port.send m)) >>= f') :=
  Twin.send m _ _ a b h
theorem Twins.toss {m : Sent G} {f f' : Coins G → Got G → Steps G γ} (a : σ.Ok m.echo) (e : ∀ c, f c = f (0, 0, 1, 0))
    (e' : ∀ c, f' c = f' (0, 0, 1, 0))
    (h : ∀ r r', Hears old new m.echo r r' → Twins old new Q' (σ.next m.echo) (f (0, 0, 1, 0) r) (f' (0, 0, 1, 0) r')) :
    Twins old new Q' σ (MoulinBlock.Engine.toss >>= fun c => OptionT.lift (Coin.call (Port.send { m with coin := some c })) >>= f c)
      (MoulinBlock.Engine.toss >>= fun c => OptionT.lift (Coin.call (Port.send { m with coin := some c })) >>= f' c) := by
  rw [show f = fun _ => f (0, 0, 1, 0) from funext e, show f' = fun _ => f' (0, 0, 1, 0) from funext e']
  exact Twin.toss m _ _ a h
end MoulinBlock.EngineWire
