import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.CallSteps
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
import MoulinMajority.WithoutKeyFile.Proof.Approvals.GateBase
open MoulinMajority.ByteBlame.Road MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.WithoutKeyFile.Approvals (D Trace Report File)
variable {G : Setup} {α β : Type} {k : Kit G} {g : Linking.Keep.Fix'} {z z' : ByteBlame.Road.St G} {d : Hosts G} {T : List (Trace G)}

def Inner (x : ByteMove G) : Prop := (∃ o, x = .ora o) ∨ ∃ w p, x = .fn (.hash (encode (label w :: p)))
def Only (P : β → Prop) : Prog (ByteMove G) ByteMove.Reply β → Prop
  | .ret b => P b | .draw _ f => ∀ a, Only P (f a) | .ask x f => Inner x ∧ ∀ y, Only P (f y)
theorem Only.bind {P : α → Prop} {Q : β → Prop} {p : Prog (ByteMove G) ByteMove.Reply α} {f} (h : Only P p) (u : ∀ a, P a → Only Q (f a)) :
    Only Q (p.bind f) := by
  induction p with
  | ret a => exact u a h
  | draw q f ih => exact fun a => ih a (h a)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Only.path (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) {P : β → Prop} {p b} (h : Only P p)
    (u : Approvals.Path (ByteBlame.Road.Makes k g) p z b z') : P b ∧ z' = z := by
  induction p with
  | ret a => exact ⟨u.1 ▸ h, u.2⟩
  | draw q f ih => obtain ⟨a, u⟩ := u; exact ih a (h a) u
  | ask x f ih =>
    obtain ⟨y, z₁, m, u⟩ := u
    obtain rfl : z₁ = z := by
      rcases h.1 with ⟨o, rfl⟩ | ⟨w, q, rfl⟩
      exacts [((F.asked G k g ok law z hz).1 o y z₁ m).1, ((F.asked G k g ok law z hz).2.1 w q y z₁ m).1]
    exact ih y (h.2 y) u

variable (T) in
def Still (p : D G β) : Prop := ∀ d : Hosts G, d.traces = T → Only (fun r => r.2.traces = T) (p d)
theorem d_bind (p : D G α) (f : α → D G β) (d) :
    (p >>= f) d = (p d).bind fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
  show (p d >>= fun r => _) = p d >>= _
  congr 1; funext ⟨r, s⟩; cases r <;> rfl
theorem still_bind {p : D G α} {f : α → D G β} (h : Still T p) (u : ∀ a, Still T (f a)) : Still T (p >>= f) := fun d e => by
  rw [d_bind]
  refine (h d e).bind fun ⟨r, s⟩ v => ?_
  cases r
  exacts [v, u _ s v]
theorem still_pure (b : β) : Still T (pure b : D G β) := fun _ e => e
theorem still_fail : Still T (failure : D G β) := fun _ e => e
theorem still_get : Still T (get : D G _) := fun _ e => e
theorem still_need (c : Prop) : Still T (Approvals.need c) := by unfold Approvals.need; split_ifs; exacts [still_pure _, still_fail]
theorem still_modify {u : Hosts G → Hosts G} (h : ∀ s, (u s).traces = s.traces) : Still T (modify u : D G PUnit) :=
  fun d e => (h d).trans e
theorem still_ora (o) : Still T (Approvals.ora o) := fun _ e => ⟨.inl ⟨_, rfl⟩, fun _ => e⟩
theorem still_hashed (w p) : Still T (hashed w p) := fun _ e => ⟨.inr ⟨_, _, rfl⟩, fun _ => e⟩
theorem still_map {p : D G α} (f : α → β) (h : Still T p) : Still T (f <$> p) := still_bind (f := fun a => pure (f a)) h fun _ => still_pure _
theorem still_key (r : Report) : Still T r.keyHash :=
  still_bind (still_ora _) fun _ => still_bind (still_hashed _ _) fun _ => still_hashed _ _
theorem still_holding (r : Report) : Still T (holding r) := still_map _ (still_hashed _ _)
theorem still_cert (f : File) : Still T (certified f) := by
  unfold certified verify recompute digest
  repeat' first
    | with_reducible_and_instances first
      | exact still_pure _ | exact still_ora _ | exact still_holding _ | refine still_bind ?_ fun _ => ?_
theorem still_own (h r) : Still T (ownRecord k h r) := by
  unfold ownRecord
  repeat' first
    | with_reducible_and_instances first
      | exact still_pure _ | exact still_fail | exact still_get | exact still_key _ | exact still_need _ | refine still_bind ?_ fun _ => ?_
    | split
theorem still_word (w : OperatorCall G) (n : ∀ h, w ≠ .restart h) : Still T (w.answer k) := by
  cases w
  case restart => exact (n _ rfl).elim
  all_goals unfold OperatorCall.answer
  all_goals repeat' first
    | with_reducible_and_instances first
      | exact still_pure _ | exact still_fail | exact still_get | exact still_key _ | exact still_need _ | exact still_hashed _ _
      | exact still_cert _ | exact still_own _ _ | exact still_holding _ | exact still_modify fun _ => rfl
      | refine still_map _ ?_ | refine still_bind ?_ fun _ => ?_
    | split
theorem still_tested (a : OnBytes.Aim) : Still T (OnBytes.tested a) := by
  rcases a with w | o | o <;> unfold OnBytes.tested
  all_goals repeat' first
    | with_reducible_and_instances first
      | exact still_pure _ | exact still_key _ | exact still_cert _ | exact still_holding _ | refine still_bind ?_ fun _ => ?_

variable (k g) in
def Wg (p : D G β) (d : Hosts G) (z : ByteBlame.Road.St G) (P : Option β → Hosts G → ByteBlame.Road.St G → Prop) : Prop :=
  ∀ r d' z', Approvals.Path (ByteBlame.Road.Makes k g) (p d) z (r, d') z' → P r d' z'
variable {P : Option β → Hosts G → ByteBlame.Road.St G → Prop}
theorem wg_bind {p : D G α} {f : α → D G β}
    (h : Wg k g p d z fun r d₁ z₁ => match r with | some a => Wg k g (f a) d₁ z₁ P | none => P none d₁ z₁) : Wg k g (p >>= f) d z P :=
  fun r d' z' u => by
    rw [d_bind] at u
    obtain ⟨⟨r₁, d₁⟩, z₁, v, w⟩ := path_bind.1 u
    have := h _ _ _ v
    cases r₁
    · obtain ⟨e, rfl⟩ := w; cases e; exact this
    · exact this _ _ _ w
theorem wg_pure {b : β} (h : P (some b) d z) : Wg k g (pure b) d z P := fun _ _ _ ⟨e, e'⟩ => by cases e; cases e'; exact h
theorem wg_fail (h : P none d z) : Wg k g failure d z P := fun _ _ _ ⟨e, e'⟩ => by cases e; cases e'; exact h
theorem wg_get {f : Hosts G → D G β} (h : Wg k g (f d) d z P) : Wg k g (get >>= f) d z P := h
theorem wg_set {s} {f : PUnit → D G β} (h : Wg k g (f ⟨⟩) s z P) : Wg k g (set s >>= f) d z P := h
theorem wg_modify {u} {f : PUnit → D G β} (h : Wg k g (f ⟨⟩) (u d) z P) : Wg k g (modify u >>= f) d z P := h
theorem wg_need {c} {f : Unit → D G β} (n : ¬ c → P none d z) (h : c → Wg k g (f ()) d z P) : Wg k g (Approvals.need c >>= f) d z P := by
  unfold Approvals.need; split_ifs with e
  exacts [h e, wg_fail (n e)]
theorem wg_pass {x : ByteMove G} {φ : x.Reply → Option β} (h : ∀ y z', ByteBlame.Road.Makes k g x z y z' → P (φ y) d z') : Wg k g (Approvals.pass x φ) d z P :=
  fun _ _ _ ⟨y, z₁, v, e, e'⟩ => by cases e; cases e'; exact h _ _ v
theorem wg_hashed (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) {w p} {f : Bytes → D G β}
    (u : ∀ a d', d'.traces = d.traces → Wg k g (f a) d' z P) : Wg k g (hashed w p >>= f) d z P := fun r d' z' ⟨y, z₁, m, v⟩ => by
  obtain rfl := ((F.asked G k g ok law z hz).2.1 w p y z₁ m).1
  exact u _ _ (by rfl) r d' z' v
theorem wg_key (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) {x : Report} {f : Bytes → D G β}
    (u : ∀ a d', d'.traces = d.traces → Wg k g (f a) d' z P) : Wg k g (x.keyHash >>= f) d z P :=
  fun r d' z' ⟨y, z₁, m, y₂, z₂, m₂, y₃, z₃, m₃, v⟩ => by
    obtain rfl := ((F.asked G k g ok law z hz).1 _ y z₁ m).1
    obtain rfl := ((F.asked G k g ok law _ hz).2.1 _ _ y₂ z₂ m₂).1
    obtain rfl := ((F.asked G k g ok law _ hz).2.1 _ _ y₃ z₃ m₃).1
    exact u _ _ (by rfl) r d' z' v
end MoulinMajority.WithoutKeyFile.Gate
