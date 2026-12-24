import Refine.RimeOpen.Statement.Judge
import Refine.RimeOpen.Proof.Links
/-! # What the open form's coordinator keeps, against the model's record -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

/-- The polynomials v hold the values of w, six to an index. -/
def Highs {t : ℕ} (v : List (Array I32 256#usize)) (w : Index ℓ → Wrap t) : Prop :=
  v.length = 6 * (ℓ.K + 4) ∧ ∀ (m : Index ℓ) (p : Fin 6) (i : Fin 256),
    ∃ a ∈ v[6 * m.val + p.val]?, (a.val[i.val]!).val = ((w m) (finProdFinEquiv (p, i))).val
variable (O : Oracles φ κ) (g : Group (G φ κ))
/-- The code's record of signer j holds what the coordinator has of it before the step k: its number, handle and token; after
Commit its digest cm, the list and the padded commitments; after the Reveal values its seed of the pad and the commitments
less the pad. -/
structure IsRec (S : SignerSet (G φ κ)) (k : ℕ) (j : Fin ℓ.n) (b : Batch ℓ (φ.world κ)) (c : judge.Record) : Prop where
  party : IsParty c.l j
  hd : dig c.hd = b.u
  tk : dig c.tk = hs O (.tau g.gid j b.u b.salt S)
  kept : 1 ≤ k → ∃ x ∈ b.kept, bytes c.cm.val = x.1.bytes ∧ bytes c.list.val = listBytes x.2.2 ∧
    (k ≤ 2 → Highs c.highs.val x.2.1) ∧
    (3 ≤ k → ∃ sd ∈ b.sd, bytes c.sd.val = sd.bytes ∧ Highs c.highs.val fun m => x.2.1 m - (hs O (.cm g.gid j S sd)).2 m)
  range : 3 ≤ k → ∀ x ∈ b.kept, ∀ sd ∈ b.sd, ∀ m, (unwrap (x.2.1 m - (hs O (.cm g.gid j S sd)).2 m)).isSome
  fresh : k ≤ 3 → c.codes.val = [] ∧ c.responses.val = []
/-- The record holds the codes of the outcomes z, and the responses among them. -/
def Outs (c : judge.Record) (z : Fin ℓ.K → Outcome) : Prop :=
  nats c.codes.val = List.ofFn (fun m => codeOf (z m)) ∧ c.responses.val.length = ℓ.K ∧ ∀ m : Fin ℓ.K, ∃ v ∈ c.responses.val[m.val]?,
    match z m with
    | .answer w => v.val.length = 5 ∧ ∀ i : Fin (5 * 256), coef v.val i = w i ∧ |w i| ≤ 2 ^ 19
    | _ => v.val = []
/-- What the session holds beside its step and its records. -/
structure Knows (t : Record φ κ) (x : judge.OpenSession) : Prop where
  gid : dig x.gid = g.gid
  set : IsSet x.s t.S.1
  quiet : IsSet x.quiet t.quiet
  sets : ∀ j ∈ t.S.1, (t.batch j).S = t.S
  none : t.step ≤ 2 → x.picks.val = [] ∧ ∀ j, (t.batch j).sd = none
  asked : 2 ≤ t.step → t.step ≤ 4 → ∃ c : Asked ℓ, (∀ j ∈ t.S.1, (t.batch j).asked = some c) ∧ bytes x.ctx.val = c.ctx ∧
    bytes x.msg.val = c.M ∧ bytes x.mu.val = (t.content O g c).mu ∧ dig x.ssid = (t.content O g c).ct ∧
    AreLive x.live.val ℓ.K c.pick ∧ bytes x.sum.val = wraps c.sealed ∧
    (3 ≤ t.step → ArePicks g x.picks.val (t.content O g c).mu (t.opened O g c) (t.picks O g c))
/-- The list holds n picks. -/
def Marks (K : ℕ) (l : List (Option rime.steer.Pick)) (n : ℕ) : Prop :=
  l.length ≤ K ∧ ∑ k ∈ Finset.range l.length, (if l[k]!.isSome then 1 else 0) = n
/-- The code's session holds the model's record t. -/
structure IsJ (x : judge.OpenSession) (t : Record φ κ) : Prop where
  knows : Knows O g t x
  step : x.step.val = t.step
  records : t.step ≤ 4 → List.Forall₂ (fun c j => IsRec O g t.S t.step j (t.batch j) c ∧ (t.step = 4 → Outs c (t.outs j)))
    x.records.val (Rime.Tie.listOf t.S.1)
  ended : 4 < t.step → x.records.val = [] ∧ Marks ℓ.K x.picks.val (t.made O g)
end Rime.Tie.OpenTie
