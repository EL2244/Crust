import Refine.Nunatak.Proof.JoinedLink.Raw
/-! # That run as a draw of the key, the first stage and the batches -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Sid B32 PairKey hiddenKey RState RandState Seed)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Output)
open Refine.Nunatak.Keygen (expandA)
open _root_.Nunatak.Engine.Wire (via_aside)
open _root_.Nunatak.Whole (Raw fromRaw corrupt readAt readOne toSplit rename aside_rename batches batches_eq bothOn hostOn liftOn ends
  BatchCall BatchReply via_eq_shut aside_shut shut_serve shut_self aside_map)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable (C : Outside) (h : Coded) (A : Adversary Output) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
theorem played_congr {Q : Type} {R : Q → Type} (c : Corruption) {lift lift' hash hash'} {seed seed' : Party → Sid → Prog Q R Sd} {pad pad'}
    (hl : lift = lift') (hh : hash = hash') (hs : ∀ p, hiddenKey c p → seed p = seed' p) (hp : ∀ p, hiddenKey c p → pad p = pad' p)
    (strong : Bool) : played C c h lift hash seed pad strong A = played C c h lift' hash' seed' pad' strong A := by
  subst hl hh
  letI := EarlyRule.specified
  have e1 : Nunatak.Engine.Wire.hook world c C.Fw lift seed = Nunatak.Engine.Wire.hook world c C.Fw lift seed' := by
    funext a s piece keys
    unfold Nunatak.Engine.Wire.hook
    congr 1
    funext p rq sd st
    split
    · rw [hs p ‹_›]
    · rfl
  have e2 : ∀ p sd i j x, (if hiddenKey c p then pad p sd i j else x) = if hiddenKey c p then pad' p sd i j else x := by
    intro p sd i j x
    split
    · rw [hp p ‹_›]
    · rfl
  simp only [played, e1, e2]
variable (c : Party)
abbrev Under := Nunatak.Whole.Below (fun _ : Empty => Unit) gfField etaMac padLen
def liftUnder : (y : world.Q ⊕ Call gfField etaMac) → Prog _ Under (Two world.R (Call.Reply gfField etaMac) y)
  | .inl y => y.elim
  | .inr y => call (R := Under) (.inl (.inr y))
/-- The batches after the first stage, on uniform bytes: a forged MAC, a slip or a sampler past its bytes, or more. -/
def secondRaw (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (x : A.σ) : world.Prog Prop :=
  letI := EarlyRule.specified
  aside (fun _ => unif (Raw padLen)) ((fun r => (((Accepts a (image a.2 s) (bytes r.1.1.1.msg.val) (Code.sigOf (bytes r.1.1.1.sig.val)) ∧
      bytes r.1.1.1.msg.val ∉ r.1.2.1.map Prod.fst) ∨ r.1.2.2) ∨ r.1.1.2.notes.forged = true) ∨ r.2) <$>
    (batches c C.Fw H expandA (crateCode h) a s (Nunatak.Engine.Keygen.idealPieces c s named) keys
      (Prog.via (fun y => call (R := Two (fun _ : Empty => Unit) (BatchReply gfField etaMac (.plain H expandA))) (.inr y))
        ((A.rest x).serve (relay (corrupt c) C.O.mac (a, image a.2 s)) noBooks))).serve (readOne e e') False)
theorem rawRun_eq : rawRun C (corrupt c) h A e e' = (do
    let a ← world.matrix; let s ← sample Stock.key
    let (named, keys, x) ← A.first (a, image a.2 s)
    secondRaw C h A e e' c a s named keys x) := by
  letI := EarlyRule.specified
  have hid : ∀ p, hiddenKey (corrupt c) p ↔ p = c := fun p => ⟨fun h => h rfl, fun h _ => h⟩
  let P := aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν (played C (corrupt c) h liftUnder
    (fun y => call (R := Under) (Sum.inr y)) (fun _ s => readAt (.inl s)) (fun _ sd i j => readAt (.inr (sd, i, j))) false A))
  have e1 : splitRun C (corrupt c) h false A = P.via (toSplit c) := by
    refine Eq.trans ?_ (via_aside ..).symm
    refine congrArg (aside _) (Eq.trans ?_ (via_aside ..).symm)
    refine congrArg (aside _) (Eq.trans ?_ (played_via ..).symm)
    refine played_congr C h A _ (funext fun y => ?_) rfl (fun p hp => ?_) (fun p hp => ?_) false
    · rcases y with y | y
      exacts [y.elim, rfl]
    · rw [(hid p).1 hp]; rfl
    · rw [(hid p).1 hp]; rfl
  have e2 : (P.via (toSplit c)).serve (fromRaw e e') False = (P.serve (readOne e e') False).via (rename c) := by
    rw [serve_via, via_serve]
    congr 1; funext y f
    rcases y with y | y | y
    · exact y.elim
    all_goals rfl
  refine (congrArg (fun p => aside _ (_ <$> Prog.serve _ p _)) e1).trans ((congrArg (fun p => aside _ (_ <$> p)) e2).trans ?_)
  refine (congrArg (aside _) (via_map ..).symm).trans ((aside_rename ..).trans ?_)
  have sh : ∀ {α : Type} (p : Prog Empty (fun _ => Unit) α) (g) (f : α → Prog _ Under Prop),
      aside (fun _ => unif (Raw padLen)) ((fun r => r.1 ∨ r.2) <$> (aside (Nunatak.Engine.ν gfField etaMac)
        (aside Nunatak.Engine.Wire.Hash.ν (p.via g >>= f))).serve (readOne e e') False) =
        p >>= fun a => aside (fun _ => unif (Raw padLen)) ((fun r => r.1 ∨ r.2) <$> (aside (Nunatak.Engine.ν gfField etaMac)
          (aside Nunatak.Engine.Wire.Hash.ν (f a))).serve (readOne e e') False) := fun p g f => by
    rw [via_eq_shut p g, aside_shut, aside_shut, serve_seq, shut_serve, bind_map_left, _root_.map_bind, aside_shut, shut_self]
  simp only [P]
  unfold played begun
  refine (sh _ _ _).trans (congrArg _ (funext fun a => ?_))
  refine (sh (sample Stock.key) (fun e => Empty.elim e) _).trans (congrArg _ (funext fun s => ?_))
  refine (sh _ _ _).trans (congrArg _ (funext fun ⟨named, keys, x⟩ => ?_))
  have fin : ∀ {β γ : Type} (p p' : Prog _ Under β) (f : β → Prop) (g : β → γ) (t : γ × Prop → Prop), p = p' →
      (∀ b (x : Prop), (f b ∨ x) = t (g b, x)) → aside (fun _ => unif (Raw padLen)) ((fun r => r.1 ∨ r.2) <$>
        (aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν (p >>= fun b => pure (f b)))).serve
          (readOne e e') False) =
      aside (fun _ => unif (Raw padLen)) (t <$> (aside (Nunatak.Engine.ν gfField etaMac)
        (aside Nunatak.Engine.Wire.Hash.ν (g <$> p'))).serve (readOne e e') False) := fun p p' f g t z i => by
    simp only [z, bind_pure_comp, aside_map, serve_map, Functor.map_map, i]
  simp only [accepts_eq, via_pure, pure_bind, hid]
  refine Eq.trans ?_ (congrArg (fun p => aside _ (_ <$> Prog.serve _ p _)) (batches_eq ..).symm)
  refine fin _ _ _ _ _ ?_ fun b x => rfl
  refine Eq.trans ?_ (serve_via ..).symm
  congr 1
  funext y u
  refine Eq.trans ?_ (serve_call (bothOn (RO := fun _ : Empty => Unit) c C.Fw H expandA (crateCode h) a s
    (Nunatak.Engine.Keygen.idealPieces c s named) keys) (.inr y) u).symm
  show _ = hostOn (RO := fun _ : Empty => Unit) c C.Fw H expandA (crateCode h) a s (Nunatak.Engine.Keygen.idealPieces c s named) keys y u
  unfold hostOn
  congr 2
  funext y
  rcases y with y | y
  exacts [y.elim, rfl]

end Refine.Nunatak.Whole
