import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Rime.Witness.Live.Spec
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Function Shared.Games Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
open Rime.Live (Play)
variable {G : Setting} {T : Signer G}
def Tied : Prop := ((1753 : Fq) ^ brv 1 = 4808194 ∧ (1753 : Fq) ^ brv 255 = 7648983 ∧ zeta 0 = 1753 ∧ zeta 1 = -1753) ∧
  ∀ (a : Poly) (v : Vec 1 Fq), ntt (ringMul a v 0) = ntt a * ntt fun k => v (finProdFinEquiv (0, k))
def Needed : Prop := (∃ u : Stream, (taken u).length < 256 ∧ unif Stream u ≠ 0 ∧ rej (fill 1 u) ≠ 1) ∧
  ∀ x y : Stream, (∀ i, if i.val % 3 = 2 then (x i).val % 128 = (y i).val % 128 else x i = y i) → rej x = rej y
def Shared : Prop := ∀ G (T : Signer G) (C : Coding T) (x : Point G), ∃ k k', C.text (.h x) = .ask (.o (input C.w x)) k ∧
  C.text (.f (input C.w x)) = .ask (.o (input C.w x)) k'
def NeedsSizes : Prop := ∀ (G : Setting) (w : Wire G), ∃ e e' : Entry G, e ≠ e' ∧ input w (.entry e) = input w (.entry e')
def Halves : Prop := tags.length = 72 ∧ (tags.map fun s => (padded s).take 32).Nodup
def Bald (C : Coding T) : Prop := (∀ s ∈ tags, C.sort (padded s) = .f (padded s)) ∧
  C.sort (padded "rime/keygen/sub" ++ [0]) = .h (.other (padded "rime/keygen/sub" ++ [0]))
def sent (C : Coding T) (l : Play (Call.Reply (T := T))) (ok : ∀ x ∈ l, C.Fair x.1) :
    Play (Ask.Reply Whole.Ask.Reply (ok := Bare C)) :=
  l.pmap (fun x h => ⟨.send (.send x.1 h) fun _ e => (by cases e), x.2⟩) ok
def Controls : Prop := Tied ∧ Needed ∧ Shared ∧ NeedsSizes ∧ Halves
end Rime.Mldsa87.Wide
