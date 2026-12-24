import Refine.GyreHelpedBatch.Statement.KeyJoin
/-! # Key generation: secret shares, names and the take of the dealings

`SecretsTrue` joins both batches: honest helpers compute shares of `s₁` and of each `σᵢ = ⟨Kᵢ, Σ⟩`. Here `Kᵢ` is the value at 0 of the polynomial
through their points of the share form, which need not fit degree `h` in that claim. It need not be the key that holder `i` dealt, since the
coordinator can move a dealing. Signing uses the level form, and the key leaks if the forms disagree. `FormsTrue` ties the two forms between
the batches, under premises of its own, and `FormsAgree` carries this to the points that `SecretsTrue` and the helpers' keys read. The crate gives these values out only at a helper that ends, so one helper may end alone. In setting A they are the
holder's share (`KeptShare`). In setting B they are handed on and erased, and no claim joins them to `Receives`. No claim says that an honest run ends.
`KeyNamed` says what the run's digest covers before batch 2 (the digest of batch 2 and `kid` are outside it), and `Entered` turns true MACs on it into the entries on the receiver's own views that `MovesBetween`
asks. `TakesForms` compares one helper's points of the dealings with those of one process of the model. No claim joins the streams of all
helpers to one table, or `Party.Planned` to the plan of a process in the game. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- **The secret shares.** Under the premises of `KeyTrue` and `ProductsTrue` together, the values that honest helpers compute are shares of
degree `h` of the circuit's `s₁` and, under the weights, of the signing layer's `σᵢ` for that `s₁`, the matrix of the key and the keys that the points `k` fix. -/
def SecretsTrue : Prop := ∀ (c : Committee) (Ch : Finset (Fin c.M)), #Ch ≤ c.h →
  ∀ τ₁ τ₁', ∃ bad₁ : List (Input 1) → Finset (Ext Fq), (∀ V, #(bad₁ V) ≤ 2 ^ 25) ∧
  ∀ τ₂ τ₂' (k : Fin c.M → Fin c.N × Fin 284 × Fin 11 → Fq) (base : Fin c.M → Fin 256 × Fin 11 → Fq),
  ∃ bad₂ : List (Input 1) → Finset (Ext Fq), (∀ V, #(bad₂ V) ≤ 2 ^ 25) ∧
    ∀ O K raw (u : Crew c) (l : Fin c.M → List Bytes) m₁ m₂, ∀ j ∉ Ch, let y a := u.after O K raw a (l a)
    (∀ a ∉ Ch, (∀ i e d, ((y a).forms O (u.member a) a).key i e d = k a (i, e, d)) ∧ ∀ p d, slots.baseAt ((expand (y a).rho).getD 0)
      ((((y a).drawn O (u.member a) a).map (·.s1)).getD 0) p d = base a (p, d)) →
    Fair O Ch (fun a => (y a).first O (u.member a) a) (fun a => (y a).one) m₁ τ₁ τ₁' bad₁ j →
    Fair (α := Fin c.N → Fin 256 → Fin 11 → Fq) O Ch (fun a => (y a).second O (u.member a) a) (fun a => (y a).two) m₂ τ₂ τ₂' bad₂ j →
    TrueSeals O K raw u Ch l → TrueEchoes O K raw u Ch l → (y j).phase = .done →
    ∃ x A, (Key.circuit LinearMap.id (lanesThrough (g := c.geo) Ch τ₁)).run.2 = some x ∧ expand (y j).rho = some A ∧
      (∀ a ∉ Ch, (y a).rho = (y j).rho ∧ (y a).t = A.app (fun i => x.s1 i 0) + fun i => x.s2 i 0) ∧
      (∀ i : Fin (5 * 256), Shares (g := c.geo) Ch c.h (fun a => (y a).kept i) (x.s1 i)) ∧
      ∀ s : Pair, modq s.1 = (x.s1 · 0) → ∀ (i : Fin c.N) (e : Fin 256) (d : Fin 11),
        Shares (g := c.geo) Ch c.h (fun a => weigh c.N (y a).kept (5 * 256 + (i.val * 256 + e.val) * 11 + d.val)) fun _ =>
          coords (Layer.sigma lock A s (fun e' => elem fun d' => lanesThrough (g := c.geo) Ch k (i, e', d') (0 : Fin 1)) e) d
/-- **The share of a holder** that is a helper is what it computed, under the weights. -/
def KeptShare : Prop := ∀ O (w : Member) (y : Party w.c) (i : Fin w.c.N), (∀ v, (y.holderKey O w i).share.1 v = y.kept v) ∧
  ∀ (a : Fin w.c.N) (k : Fin 256), (y.holderKey O w i).share.2 a k = elem fun d => weigh w.c.N y.kept (5 * 256 + (a.val * 256 + k.val) * 11 + d.val)

variable (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256) (w : Member) (y : Party w.c) (j : Fin w.c.M)
/-- What the run's digest takes in at a message: the digest of batch 1, an open list as it came, or the values of lists under MACs. -/
def Party.taken (b : Bytes) : Bytes := if y.phase = .circuit then (y.one.round O (y.first O w j) b).2.dg else match y.node O w j with
  | .list .. => b
  | .sealed v _ => ((readDelivery (M := w.c.M) (fun _ => v.length) b).map fun x => (ofFn x.1).flatMap three).getD []
  | _ => []
/-- The helper has sent its MACs of the stage `s` on the run's digest and waits for those of the others. -/
def Party.Waits (s : ℕ) : Prop := y.phase = .middle ∧ match y.node O w j with
  | .echo _ => s = 4
  | .sealed .. => s = y.seals w
  | _ => False
variable {c : Committee} (u : Crew c) (Ch : Finset (Fin c.M)) (l : Fin c.M → List Bytes)
/-- The inputs under which an honest helper may extend the run's digest: at the pass of batch 1, and between the batches. -/
def Extends (x : List Bytes) : Prop := ∃ a ∉ Ch, ∃ m b, m ++ [b] <+: l a ∧ let y := u.after O K raw a m
  (y.phase = .middle ∨ y.phase = .circuit ∧ (y.one.round O (y.first O (u.member a) a) b).2.stage = .passed) ∧
  x = [y.dg, y.taken O (u.member a) a b]
/-- The digests do not clash: that of the run at these inputs, and that of batch 1, whose messages are `m`. -/
def Apart (m : Fin c.M → List Bytes) : Prop := let y a := u.after O K raw a (l a)
  (∀ x x', Extends O K raw u Ch l x → Extends O K raw u Ch l x' → O.digest (label "keygen-common") x = O.digest (label "keygen-common") x' → x = x') ∧
  (∀ a ∉ Ch, (y a).one = ((y a).first O (u.member a) a).after O (m a)) ∧ ¬ Clash (g := c.geo) O Ch (fun a => (y a).first O (u.member a) a) m
/-- **Names.** Two honest helpers that wait at one stage under one digest hold one name of the run, one view of batch 1 and one view since. -/
def KeyNamed : Prop := ∀ O K raw c (u : Crew c) Ch l m₁, Apart O K raw u Ch l m₁ →
  ∀ a ∉ Ch, ∀ e ∉ Ch, ∀ m m' s, m <+: l a → m' <+: l e → let y := u.after O K raw a m; let y' := u.after O K raw e m'
    y.Waits O (u.member a) a s → y'.Waits O (u.member e) e s → y.dg = y'.dg →
    (u.member a).run O = (u.member e).run O ∧ y.one.view = y'.one.view ∧ y.view = y'.view
/-- **True MACs.** When an honest helper accepts MACs of a stage, each honest helper has waited at that stage under the same digest, and a sealed
list in its name is the one that it sent. -/
def TrueMacs : Prop := ∀ a ∉ Ch, ∀ m b s, m ++ [b] <+: l a → let y := u.after O K raw a m
  y.Waits O (u.member a) a s → (y.round O K (u.member a) b).1.isOk → ∀ e ∉ Ch, ∃ m', m' <+: l e ∧ let y' := u.after O K raw e m'
    y'.Waits O (u.member e) e s ∧ y.dg = y'.dg ∧ ∀ v k L τ, y'.node O (u.member e) e = .sealed v k →
      readDelivery (fun _ => v.length) b = some (L, τ) → L e = v.map (·.1)
/-- **The log.** Let entries read the name of the run and the whole view, and let the log hold each entry that an honest helper made between the
batches. With true MACs and no clash it holds the entries that `MovesBetween` asks for each accepted message. -/
def Entered : Prop := ∀ (S : Type) O K raw c (u : Crew c) Ch l m₁ (echo : Bytes → List (Input 1) → S) (mark : Bytes → List (Input 1) → List Fq → S)
    (said : List (Fin c.M × S)), let y a m := u.after O K raw a m; let view a m := .taken :: (y a m).one.view ++ (y a m).view
  Apart O K raw u Ch l m₁ → TrueMacs O K raw u Ch l →
  (∀ e ∉ Ch, ∀ m, m <+: l e → (y e m).phase = .middle →
    (∀ k, (y e m).node O (u.member e) e = .echo k → (e, echo ((u.member e).run O) (view e m)) ∈ said) ∧
    ∀ v k, (y e m).node O (u.member e) e = .sealed v k → (e, mark ((u.member e).run O) (view e m) (v.map (·.1))) ∈ said) →
  ∀ a ∉ Ch, ∀ m b, m ++ [b] <+: l a → (y a m).phase = .middle → ((y a m).round O K (u.member a) b).1.isOk →
    (∀ k, (y a m).node O (u.member a) a = .echo k → ∀ e ∉ Ch, (e, echo ((u.member a).run O) (view a m)) ∈ said) ∧
    ∀ v k L τ, (y a m).node O (u.member a) a = .sealed v k → readDelivery (fun _ => v.length) b = some (L, τ) →
      ∀ e ∉ Ch, (e, mark ((u.member a).run O) (view a m) (L e)) ∈ said

/-- The helpers' points of key value `n` in the share and at the levels. -/
def formsAt (F : Fin c.M → Key.Forms Fq c.N c.M 284 11) (n : ℕ) : (Fin c.M → Fq) × (ℕ → Fin c.M → Fq) :=
  (fun a => Key.flat (F a).key n, fun l a => Key.flat ((F a).keyAt l) n)
/-- **The test of form.** For the honest helpers' points `F` of the dealings there are at most `3124 N` bad coins. With true MACs, no clash and another
coin, once an honest helper has opened `ρ`, the two forms of each key value, and of the sum of the blinds, are well formed on the
honest helpers. The count is a small chance (under `2^-346` for a uniform coin) only if all points `F` are fixed before anyone knows the coin,
which no claim here says. The honest points fix both polynomials if `l + h` helpers are honest, as with at most `h` corrupt ones
(`FormsAgree`). With fewer, the conclusion can be empty. -/
def FormsTrue : Prop := ∀ (c : Committee) (Ch : Finset (Fin c.M)) (F : Fin c.M → Key.Forms Fq c.N c.M 284 11),
  ∃ bad : Finset (Ext Fq), #bad ≤ c.N * 284 * 11 ∧ ∀ O K raw (u : Crew c) l m₁,
    (∀ a ∉ Ch, ∀ m, m <+: l a → (u.after O K raw a m).phase = .middle → (u.after O K raw a m).forms O (u.member a) a = F a) →
    Apart O K raw u Ch l m₁ → TrueMacs O K raw u Ch l → ∀ j ∉ Ch, ∀ m, m <+: l j → let y := u.after O K raw j m
    y.Waits O (u.member j) j 1 → (∀ δ, .coin δ ∈ y.view → δ ∉ bad) → (∀ n < c.N * 284 * 11, Key.Formed c.h [c.l] (univ \ Ch) (formsAt F n)) ∧
      ∀ k, Key.Formed c.h [c.l] (univ \ Ch) (fun a => (∑ b, (F a).blind b) k, fun l a => (∑ b, (F a).blindAt l b) k)
/-- **The two forms agree at the end.** Let at most `h` helpers be corrupt, and let `F` be the points that the honest helpers hold after their
messages. Under the premises of `FormsTrue`, once an honest helper has ended, the honest points of each key value fit degree `h` in the share
and degree `l + h - 1` at the level, which the helpers' keys hold. Each lane of the level has the value that `SecretsTrue` reads from the
share. This value need not be the key that its holder dealt. -/
def FormsAgree : Prop := ∀ (c : Committee) (Ch : Finset (Fin c.M)), #Ch ≤ c.h → ∀ F : Fin c.M → Key.Forms Fq c.N c.M 284 11,
  ∃ bad : Finset (Ext Fq), #bad ≤ c.N * 284 * 11 ∧ ∀ O K raw (u : Crew c) (l : Fin c.M → List Bytes) m₁, let y a := u.after O K raw a (l a)
    (∀ a ∉ Ch, (y a).forms O (u.member a) a = F a) → Apart O K raw u Ch l m₁ → TrueMacs O K raw u Ch l →
    ∀ j ∉ Ch, (y j).phase = .done → (∀ δ, .coin δ ∈ (y j).view → δ ∉ bad) → ∀ i e,
      (∀ a ∉ Ch, ((y a).helperKey O (u.member a) a).K i e = elem ((F a).keyAt c.l i e)) ∧ ∀ d,
      let P := Lagrange.interpolate (univ \ Ch) helperPt fun a => (F a).key i e d
      let Q := Lagrange.interpolate (univ \ Ch) helperPt fun a => (F a).keyAt c.l i e d
      P.natDegree ≤ c.h ∧ Q.natDegree ≤ c.l + c.h - 1 ∧ ∀ s : Fin c.l,
        toLanes c.l Q s = lanesThrough (g := c.geo) Ch (fun a x => (F a).key x.1 x.2.1 x.2.2) (i, e, d) (0 : Fin 1)

/-- The number of a party of the model. -/
def Committee.number (c : Committee) {Ch Cs runs procs groups len} : Role (c.setup Ch Cs runs procs groups len) → ℕ
  | .inl a => a
  | .inr i => c.M + i
/-- **The take.** A helper's points of all dealings, in the share and at the level, are those of the model's process, if both got the same
lists, deal the same values and read the same streams at the places of a dealing. -/
def TakesForms : Prop := ∀ O (w : Member) Ch Cs runs procs groups len, let p := w.c.setup Ch Cs runs procs groups len
  ∀ (ω : Table p lock) (x : Proc p 1) (y : Party w.c) (j : Fin w.c.M) V, j.val = w.me → x.party = .inl j → 0 < takesIn V →
    (∀ n < dealtCount slots x.party, dealtValues slots ω x.run x.party n = w.values O n) →
    (∀ a : Role p, (x.got.getD 0 fun _ => []) a = y.got (w.c.number a) ∧ ∀ b : Fin w.c.M, a = .inl j ∨ b = j →
      ∀ n ∈ Deal.formPlaces [w.c.l] (dealtCount slots a), x.stream ω (.inr ()) 0 a (.inl b) n = y.stream O w (w.c.number a) b n) →
    let F := x.forms slots ω V
    let F' := y.forms O w j
    F.key = F'.key ∧ F.keyAt w.c.l = F'.keyAt w.c.l ∧ F.blind = F'.blind ∧ F.blindAt w.c.l = F'.blindAt w.c.l
end Refine.GyreHelpedBatch
