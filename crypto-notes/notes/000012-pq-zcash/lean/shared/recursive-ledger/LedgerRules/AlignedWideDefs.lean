import LedgerRules.PrivacyStrangerPublic
/-! Wide runs in which strangers read packs that the coalition has not seen. A version counts as shown when its body lies in a
    shown pack; one step past the end of the run, every argument of a stranger counts as shown (the leak names them all). -/
namespace LedgerRules.Criterion.UnseenPacks
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} (p : KP P two R accts roles)
def Arg (k v : Nat) : Prop := ∃ w tip op args, Agg p k w tip op args ∧ v ∈ args
def Via (Q : PackRec (design P two R Term (symOps p.lt)) → PackRec (design P two R Term (symOps p.lt)) → Prop) (k j v : Nat) : Prop :=
  PackAt p k j v ∨ (∃ k0 < k, Arg p k0 v) ∧ (k = p.ms.length ∨ ∃ w y y0, PackAt p k j w ∧ p.w.pack? w = some y ∧ p.w.pack? v = some y0 ∧ Q y0 y)
def Seen := Via p fun y0 y => ∀ a ∈ (id y0.pack : Pack Term), ∃ b ∈ (id y.pack : Pack Term), b.1 = a.1
def SeenR := Via p fun y0 y => y.rel = y0.rel
variable (h : Nat)   -- horizon: events below h
def Out (r f e : Nat) : Prop := ∃ k j v k' an, k < h ∧ Seen p k j v ∧ Ver p k' v r f an e
def Shown : N → Prop
  | .A r _ | .cm r _ => ∃ f e, Out p h r f e
  | .memo r i => (∃ f e, Out p h r f e) ∧ ∃ q pl, Shut p r q pl ∧ i < pl.q.hd.memo.length
  | .nf r _ e => ∃ f x, Out p h r f x ∧ (e = x ∨ e = x + 1)
  | .pad r t => (∃ f e, Out p h r f e) ∨ ∃ k < h, ∃ n, NoteAt p k r t n
  | .rcm r t => (∃ f e n, Out p h r f e ∧ OutAt p r t n ∧ acct p n.pk = none) ∨ ∃ k < h, ∃ n, NoteAt p k r t n
  | .cmF r f => ∃ e, Out p h r f e
  | .rcmF r => ∃ f e n, Out p h r f e ∧ ChgOf p r n ∧ acct p n.pk = none
  | .rel t => ∃ k', t = k' + 1 ∧ ((∃ k < h, ∃ j v r f an e, SeenR p k j v ∧ Ver p k' v r f an e) ∨ (k' < h ∧ ∃ v l, p.x[k']? = some (.offer v l)) ∨
      (∃ v tip op args, Agg p k' v tip op args) ∧ ∃ k < h, ∃ j v y, PackAt p k j v ∧ p.w.pack? v = some y ∧ y.rel = k' + 1)
  | .pk a => ∃ k < h, p.x[k]? = some (.reveal (.pk a)) ∨ ∃ r t n, NoteAt p k r t n ∧ acct p n.pk = some a
def Vals (a : Term) : Prop := ∃ ν, Shown p h ν ∧ Val p ν a
/-- One world: the coalition knows what the shown words give; these differ by name; only seals of opened notes are rebuilt. -/
structure Table : Prop where
  know : ∀ h k a, k < h ∧ a ∈ (ent p k).words ∨ k ≤ h ∧ a ∈ (inp p k).words → Der (Vals p h) a
  inj : ∀ h ν μ a, Shown p h ν → Shown p h μ → Val p ν a → Val p μ a → ν = μ
  opq : ∀ h ν a, Val p ν a → (∀ r t, ν = .cm r t → ¬ Shown p h (.rcm r t)) → (∀ r f, ν = .cmF r f → ¬ Shown p h (.rcmF r)) →
    Opaque (Vals p h) a
  credit : ∀ (k : Nat) a i tip ok, p.x[k]? = some (.credit a (.got i) tip ok) → ent p k = .n 1
  tree : ∀ h r q pl, Shut p r q pl → Der (Vals p h) (tree (symOps p.lt) DomainTagNumber.ta pl.q.hd.As) → ∃ f e, Out p h r f e
  /-- an A word or a payment key of an account that the coalition can write was shown -/
  seen : ∀ h ν a, Val p ν a → Der (Vals p h) a → (∃ r j, ν = .A r j) ∨ (∃ b ∈ accts, ν = .pk b) → Shown p h ν
  txid : ∀ h r q pl, Shut p r q pl → Der (Vals p h) (pl.q.hd.m (symOps p.lt) P) → ∃ f e, Out p h r f e
  vis : ∀ h ≤ p.ms.length, ∀ ν a, Shown p h ν → Val p ν a → ∃ k < h, a ∈ (Criterion.ent p k).words
end LedgerRules.Criterion.UnseenPacks
