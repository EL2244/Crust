import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Counted.Proof.Programs.LawCount
import MoulinMajority.Counted.Proof.Programs.LawLight
import MoulinMajority.Counted.Proof.Programs.LawMask
import MoulinMajority.Counted.Proof.Programs.RelayStub
import MoulinMajority.Proof.Packed.SizeForms
open Cost Moulin.Counted MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Counted.Programs.Flat
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common
open Quantum (Same)
open Common (Layer Nothing Sends)
open Common.Hop (tools)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α I' Q Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {k : Kit G} {M : ℕ}
attribute [local irreducible] Sends
theorem keeps_below (ν : (z : Z) → PMF (V z)) (T) (q : Prog Q R α) :
    (q.via fun y => call (R := Two R V) (Sum.inl y)).serve (keeps ν) T = (·, T) <$> q := by
  induction q with
  | ret => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem _root_.MoulinMajority.Counted.Programs.Returns.of_eq {A F} {p : Prog (Q' ⊕ Z) (Two R' V) α} {a b} (e : a = b) (h : Returns A F p a) : Returns A F p b := e ▸ h
theorem _root_.MoulinMajority.Counted.Programs.Returns.ite {β : Type} {A F} {c : Prop} {d d' : Decidable c} {p q : Prog (Q' ⊕ Z) (Two R' V) α} {a b : β} (f : β → α)
    (h : Returns A F p (f a)) (h' : Returns A F q (f b)) : Returns A F (@ite _ c d p q) (f (@ite _ c d' a b)) := by
  by_cases e : c <;> simp only [e, if_true, if_false, h, h']
theorem both {p q r : Prog Q R α} (h : Same p q) (h' : Same q r) : Same p r := Moulin.Counted.Same.trans h h'
theorem comp_run {I I'' Q'' β α'' : Type} {R'' : Q'' → Type} (L : Layer I R β I' R' α') (L' : Layer I' R' α' I'' R'' α'') (A) :
    (L.comp L').run A = L'.run (L.run A) := tools.composes _ _ _ _ _ _ _ _ _ _ _ _ L L' A
theorem step_comp {I I'' Q'' β α'' : Type} {R'' : Q'' → Type} {C : Layer I R β I' R' α'} {L L₁ : Layer I' R' α' I'' R'' α''} {B D}
    (h : ∀ i, Same (D i) (C.run B i)) (e : ∀ i, Same (L.run D i) (L₁.run D i)) (i) : Same (L.run D i) ((C.comp L₁).run B i) :=
  comp_run C L₁ B ▸ step_same h e i
theorem top_same (ideal : Bool) {B : ByteAdversary G α} (h : Sends ByteMove.isOra B M) (i) :
    Same ((vault ideal _ α).run ((wire k α).run B) i) (((wireL k M α).comp (vault ideal _ α)).run B i) :=
  step_comp (limit_same h) (fun _ => Moulin.Counted.Same.refl _) i
theorem pieces_limit {I β Z' : Type} {V' : Z' → Type} {L : Layer I R β I' R' α'} {ν : (z : Z') → PMF (V' z)} {route owner o N d B}
    (H : Pieces L.ν ν route owner) (h : Sends o B N) (i) : Same (L.run B i) ((limited' (split L ν route) o N d).run B i) :=
  both (split_same H B i) (limit_same h i)
theorem marked_limit {I β Z' : Type} {V' : Z' → Type} {L : Layer I R β I' R' α'} {ν : (z : Z') → PMF (V' z)} {m t owner o N d B}
    {cut : (z : Bool × L.Z) → Prog Z' V' (L.V z.2)} (H : Pieces L.ν ν (fun z => cut (true, z)) owner)
    (l : ∀ x s, m x = false → Light (ownPart t) (L.host x s))
    (c : ∀ F z, ∃ v, worth F (cut (true, z)) = some v ∧ worth F (cut (false, z)) = some (t z v)) (h : Sends o B N) (i) :
    Same (L.run B i) ((limited' (split (marked L m) ν cut) o N d).run B i) :=
  both (split_same H B i) (both (marked_same l c B i) (limit_same h i))

open MoulinMajority.Reduction
theorem up_chain (ok : k.Ok) (κ : ℕ) {B : ByteAdversary G Win} (h : Sends ByteMove.isOra B M) :
    Sends Ask.isOra ((keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) B)))) (2 ^ 22 * (M + 2)) ∧ ∀ i,
    Same ((keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) B))) i) ((upChain k M κ).run B i) := by
  rw [show reduced (k := k) B = _ from (comp_run _ _ _).trans (comp_run _ _ _)]
  have m := sends_move ok h
  have a := step_comp (L₁ := relayL k M) (top_same true h) fun i => both (fun σ g s => (relay_law k Win _ σ g s).symm)
    (marked_limit (L := relay' k Win) (cut := evenCut) pieces_even (relay_light k) cut_even (sends_relay ok h) i)
  have b := step_comp (L := simulator G) (L₁ := simL M G) a (by rw [← masked_same]; exact limit_same m)
  have c := step_comp (L₁ := oneL M G κ) b (limit_same (sends_box m))
  exact ⟨sends_ask _ (sends_one _ κ (sends_box m)),
    step_comp (L₁ := innerL M G) c (pieces_limit (L := keyFree G.caps) pieces_ora (sends_one _ κ (sends_box m)))⟩
def askVal (t : Shelf G) (W : (z : Fun ⊕ Place) → Even z) : (f : Fun) → f.Ans
  | .g w y => (t.nameOf w y).elim (W (.inl (.g w y))) fun c => (t.held (c, w, y.drop 67)).elim (W (.inr (2, c, w, y.drop 67))) id
  | f => W (.inl f)
theorem worth_ask (t : Shelf G) (W) : ∀ f, worth W (t.ask f) = some (askVal t W f)
  | .hash _ => rfl | .prf .. => rfl
  | .g w y => by
    simp only [Shelf.ask, askVal, Shelf.own]
    cases t.nameOf w y with
    | none => rfl
    | some c => simp only [Option.elim_some]; cases t.held (c, w, y.drop 67) <;> rfl
section
variable {A' : (x : Call) → x.Reply → Prop}
theorem sim_ora {s F z v} (h : A' (.ora z) v) : Yields (simL M G) s A' F (.online (.ora z)) v :=
  .limited rfl (Returns.down (x := Call.ora z) h .ret)
theorem one_ora {κ s F z v} (h : A' (.ora z) v) : Yields (oneL M G κ) s A' F (.ora z) v :=
  .limited rfl (Returns.down (x := Call.ora z) h .ret)
end
end MoulinMajority.Counted.Programs.Flat
