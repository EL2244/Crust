import DevicePrivacy.LedgerRules.PlainRunWords
import DevicePrivacy.LedgerRules.RelatedDocuments
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Payment keys that the coalition writes in passive plays: statements. -/
namespace DevicePrivacy.LedgerRules.Criterion.PaymentKeys
open LedgerRules.ChainCircuits
/-- the words outside all sets -/
def ow : Doc α → List α | .w x => [x] | .cons a b => ow a ++ ow b | _ => []
/-- no key of the coalition is paid -/
def noHk (x : List Ev) : Bool := x.all fun | .plan _ _ _ _ _ _ _ _ _ _ _ hk .. => hk.all (· == 0) | _ => true
/-- no object of the coalition (weaker than LedgerRules.Priv.DeliverySim.pasv) -/
def calm (x : List Ev) : Bool := x.all fun
  | .pressX _ | .offer .. | .deliver .. | .reveal (.disk ..) | .block _ _ _ _ _ false _ | .absorb _ _ _ false => false | _ => true
def ordEv : Ev → Bool | .send .. | .block .. => false | _ => true
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
/-- ordered words of the entries below k, at events other than send and block (of a revealed seed's entry: the seed) -/
def OW (p : KP P two R accts roles) (k : Nat) (a : Term) : Prop := ∃ j < k, ∃ e, p.x[j]? = some e ∧ ordEv e = true ∧ a ∈ ow (ent p j) ∧ ∀ l, a ≠ .h DomainTagNumber.an l
variable (P two R) in
def PkO : Prop := ∀ accts roles (p : KP P two R accts roles), calm p.x = true → noHk p.x = true → p.w.hkeys = [] ∧
  (∀ k a x, Val p (.pk a) x → Der (fun y => ∃ j < k, y ∈ (ent p j).words) x → Der (OW p k) x) ∧
  ∀ k, (∃ l, inp p k = .ws l) ∧ ∀ x ∈ (inp p k).words, (∃ a ∈ accts, Val p (.pk a) x) ∧ Der (OW p k) x
theorem ow_sub {x : α} : ∀ {d : Doc α}, x ∈ ow d → x ∈ d.words
  | .w _, h => h | .cons .., h => (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ow_sub h)) fun h => List.mem_append_right _ (ow_sub h)
theorem ow_wire {lt : α → α → Bool} : ∀ d : Doc α, ow (d.wire lt) = ow d
  | .w _ | .n _ | .nil | .set _ => rfl | .cons a b => by rw [Doc.wire, ow, ow, ow_wire a, ow_wire b]
variable {Q : Term → Term → Prop}
theorem pr_ow {d d'} (h : PR Q d d') : LR Q (ow d) (ow d') := by
  induction h with
  | w r => exact lr_cons.2 ⟨r, lr_nil⟩ | cons _ _ i j => exact i.app j | _ => exact lr_nil
theorem dp_ow {d d'} (h : DP Q d d') : LR Q (ow d) (ow d') := by
  induction h with
  | w r => exact lr_cons.2 ⟨r, lr_nil⟩ | cons _ _ i j => exact i.app j | _ => exact lr_nil
end DevicePrivacy.LedgerRules.Criterion.PaymentKeys
