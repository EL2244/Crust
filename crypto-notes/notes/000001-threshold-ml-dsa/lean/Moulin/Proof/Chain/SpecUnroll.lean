import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Moulin.Proof.Unroll
open Classical Function Common Quantum
open Common (Layer Sends onBelow)
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool)
def Held : (y : Q' ⊕ L.Z) → Two R' L.V y → Prop | .inl _, _ => True | .inr z, v => v ∈ (L.ν z).support
abbrev Kept (y : Q' ⊕ L.Z) := {v // Held L y v}
def kept (y : Q' ⊕ L.Z) : Prog (Q' ⊕ L.Z) (Kept L) (Two R' L.V y) := .ask y fun r => .ret r.1
def Skips {Y β : Type} {V : Y → Type} (p : Prog Y V β) (y : Y) : Prop := Law.Calls (fun z => decide (z = y)) p 0
def Called (y : Q' ⊕ L.Z) : Prop := ∃ x s, o x ∧ ¬ Skips (L.host x s) y
def Fits (U : Type) : Prop := Finite U ∧ ∀ y, Called L o y → Nonempty (Kept L y ↪ U)
def Unrolls (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) (k w : ℕ) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∃ U, Fits L o U) ∧ (∀ y, Called L o y → m y) ∧
  (∀ μ, ∃ ν : ∀ y, PMF (Kept L y), (fun y => (ν y).map Subtype.val) = laws μ L.ν) ∧ ∃ ans c, c 1 < k ∧ L.Reads o o' data ans c ∧
  (∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) 1) ∧ ∀ i (A : Attacker I Q R α) q d h,
    let P := A.wrap (L.wrap fits ans data i)
    ∀ (enc : ∀ x, R x → A.S.V) (side : ∀ y, Kept L y → A.S.V), (∀ y, Called L o y → Injective (side y)) → A.Usual o enc q d h →
      ∃ (B : Attacker Unit (Q' ⊕ L.Z) (Kept L) α') (e : A.S.V ≃+ B.S.V),
        B.Meets (fun _ => false) (Once (decide <| Called L o ·) fun y r => e (side y r)) ((2 * k - 1) * q) ((2 * k - 1) * d) 0 ∧
        Alike (B.tree ()).skel ((P.tree ()).skel.via (kept L)) ∧
        (∀ N, Sends o (fun j => (A.tree j).skel) N → Law.Calls m (B.tree ()).skel (w * (N + 2) + k * h)) ∧
        (∀ (σ : Type) (host : ∀ y, σ → PMF (Kept L y × σ)) t, Still m host →
          lawWith host (B.shadow ()) t = lawWith host ((P.shadow ()).via (kept L)) t) ∧
        ∀ (ν : ∀ y, PMF (Kept L y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
          lazy ν (B.shadow () >>= fun a => (K a).via (kept L)) (fun _ => none) true =
            lazy (fun y => (ν y).map Subtype.val) (P.shadow () >>= K) (fun _ => none) true
def Roomy : Prop := ∀ (I Q α I' Q' α' U W : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o (seen : ∀ x, R x → Prop),
  Nonempty I → Nonempty α → (∃ x, o x) → Fits L o U → Finite W → (∀ x, o x → Nonempty ({r // seen x r} ↪ W)) →
  ∃ (A : Attacker I Q R α) (enc : ∀ x, R x → A.S.V) (side : ∀ y, Kept L y → A.S.V),
    (∀ x, o x → Set.InjOn (enc x) {r | seen x r}) ∧ (∀ y, Called L o y → Injective (side y)) ∧ A.Usual o enc 1 1 0 ∧
    ¬ A.Usual o enc 0 1 0 ∧ Sends o (fun j => (A.tree j).skel) 0
end Moulin.Proof.Unroll
