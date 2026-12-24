import Graupel.Keygen.Joins.Statement.Moving
import Graupel.Keygen.Joins.Proof.Resharing.Top
/-! # Resharing under one ML-KEM key: the adversary of the game with second keys, and the parts of the proof -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Sender)
open AfterKeygen (Rings)
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}
/-- The store with the decapsulation key d. -/
def rekeyed (d : kem.DK) (g : Ring kem) : Ring kem := { g with dk := d }
/-- After the links a step reads no decapsulation key, and with the true halves it is the step before the links. A step keeps both keys. -/
def Links : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (z : Machine E L kem) r x, let w := wanted F z r x
  running F r x (z.1, linked z.2.1 r w (fun k => (w k).elim 0 fun y => half F (kem.decaps z.2.1.dk y.1) y.2.1), z.2.2) = running F r x z ∧
  (∀ h d, running F r x (z.1, rekeyed d (linked z.2.1 r w h), z.2.2) =
    (fun y => (y.1, y.2.1, rekeyed d y.2.2.1, y.2.2.2)) <$> running F r x (z.1, linked z.2.1 r w h, z.2.2)) ∧
  Leaves (fun y => y.2.2.1.dk = z.2.1.dk ∧ y.2.2.2 = z.2.2) (running F r x z)

variable {C : Finset (Seat L)} {R : ℕ} {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)} {σ : Slots} [AddCommGroup Key]
  {party : Fin σ.U → Fin (L.n 0)} {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key}
variable (C J party G) in
/-- The keys k, where the hosts have the keys x. -/
def merged (x : Fin σ.U → kem.EK × kem.DK) (k : Rings L (shown C J party G)) : Rings L (shown C J party G) :=
  (fun s => if h : ∃ u, s = seat party u then ((x h.choose).1, fun c => table C J party G (kem.decaps (x h.choose).2 c) c) else k.1 s,
    fun s => if h : ∃ u, s = seat party u then rekeyed (kem := shown C J party G) (x h.choose).2 (k.2 s) else k.2 s)
/-- These keys have the law of the set-up. -/
def Merges : Prop := ∀ (L : Line) (kem : Kem) (C : Finset (Seat L)) R (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) (σ : Slots)
  [AddCommGroup Key] (party : Fin σ.U → Fin (L.n 0)) G, Injective (seat party) →
  ((each σ.U fun _ => kem.keygen).bind fun x => (keys L (shown C J party G)).map (merged C J party G x)) = keys L (shown C J party G)
variable {F : Prims E L kem.CT} {c : Count} {win : Win E L (shown C J party G) α} {out : α → α}
abbrev Table' (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) (kem : Kem) (σ : Slots) :=
  Fin σ.n × Sender J (capsule kem) × Fin σ.U × kem.CT → Option Key
variable (C J party G F c win out) in
abbrev old := later (kem := shown C J party G) F C J.late c win out
/-- The answers to the adversary of held, for the keys k that the game with second keys shows and the capsules ct. -/
def inner (k : Issued L (shown C J party G)) (ct : Fin σ.n → kem.CT) : (x : Ideal.Call (held C J party G F c win out)) → Table' J kem σ →
    Prog (Ideal.Call (old C J party G F c win out)) (Ideal.Call.Ans _) (x.Ans × Table' J kem σ)
  | .oracle z, t => (·, t) <$> call (Ideal.Call.oracle z)
  | .later (.inl (.inl x)), t => (·, t) <$> call (Ideal.Call.later (F := old C J party G F c win out) (.inl x))
  | .later (.inl (.inr (.inl z))), t => (·, t) <$> call (Ideal.Call.later (F := old C J party G F c win out) (.inr (.inl z)))
  | .later (.inl (.inr (.inr _))), t => pure ((fun m => (k.1 m).1, k.2), t)
  | .later (.inr .keys), t => pure (fun u => (k.1 (seat party u)).1, t)
  | .later (.inr (.send a)), t => pure (ct a, t)
  | .later (.inr (.half j x z)), t => (slotOf (κ := capsule kem) ct j x none).elim (pure ((k.1 (seat party j)).2 x (j, z), t))
      fun a => Suite.lookup (Y := Key) t (a, z, j, x)
  | .choose h, t => (·, t) <$> call (Ideal.Call.choose h)
  | .name d, t => (·, t) <$> call (Ideal.Call.name d)
  | .store i, t => (·, t) <$> call (Ideal.Call.store i)
variable (B : Ideal.Adversary (held C J party G F c win out))
/-- The adversary of the game with second keys. -/
def second : Ideal.Adversary (old C J party G F c win out) := fun t =>
  call (Ideal.Call.later (F := old C J party G F c win out) (.inr (.inr ()))) >>= fun k : Issued L (shown C J party G) =>
    sample (each σ.n fun a => (capsule kem).encaps (k.1 (seat party (σ.host a))).1) >>= fun cap =>
      Prod.fst <$> (B t).serve (inner k fun a => (cap a).1) fun _ => none
/-- The two reductions are one program, and the counts hold. -/
def Joined : Prop := Always fun c E L _ C _ J _ _ party G F => ∀ (α : Type) (win : Win E L (shown C J party G) α) out
  (B : Ideal.Adversary (held C J party G F c win out)), staged (second B) = Sides.answered (asking B) ∧
    ∀ qH M, Ideal.Counted B qH M → ∀ y, Law.Calls (AfterKeygen.isOracle _) (Sides.answered (asking B) y) qH ∧
      Law.Calls (!AfterKeygen.isOracle _ ·) (Sides.answered (asking B) y) M ∧ Law.Calls Sum.isRight (asking B y) M
end Graupel.Reshare.Joins.Moving
