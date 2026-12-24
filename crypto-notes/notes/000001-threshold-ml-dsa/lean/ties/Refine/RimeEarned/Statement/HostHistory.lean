import Refine.RimeEarned.Statement.HostCalls
import Refine.RimeEarned.Statement.HostBound
/-! # Histories of the translated calls of one sample host -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped Relation
open Fips204 (Bytes)
namespace Refine.RimeEarned
variable [rime_earned.Ext]

/-- The translated host y after public calls from new on, and the ledger after the same calls of the specification. The bounds on
lengths are those of the claims on the calls, and each name of a key has the one row that rowOf gives and the one did and tr that the ledger gives. -/
inductive History (φ : Fns) (rowOf : Bytes → Row) : host.Host → Host.Ledger → Prop
  | new (machine label) (l : host.Limits) (keyOf y) : host.Host.new machine label l = ok y →
      History φ rowOf y (.new (bytes machine.val) (bytes label.val) ⟨l.accounts.val, l.sessions.val, l.files.val, l.bytes.val⟩ keyOf)
  | takeUp {y w} (x a) (date : U64) (r y') : History φ rowOf y w → IsSigner x a → a.g.ρ = rowOf a.g.gid →
      a.g.key = w.keyOf a.g.gid → w.host.proc.keys.length < 2 ^ 30 → y.take_up x date = ok (r, y') →
      History φ rowOf y' { w with host := (w.host.takeUp a date.val).2 }
  | «admit» {y w} (account r y') : History φ rowOf y w → w.host.proc.accounts.length < 2 ^ 30 → y.admit account = ok (r, y') →
      History φ rowOf y' { w with host := (w.host.admit (bytes account.val)).2 }
  | grant {y w} (account gid) (n : U64) (r y') : History φ rowOf y w → w.host.proc.keys.length < 2 ^ 30 →
      y.grant account gid n = ok (r, y') → History φ rowOf y' { w with
        host := (w.host.grant (bytes account.val) (bytes gid.val) n.val).2
        granted := fun key => w.granted key + if w.keyOf (bytes gid.val) = key then (match r with | .Ok _ => n.val | .Err _ => 0) else 0 }
  | install {y w} (account gid) (b : Slice U8) (r y') : History φ rowOf y w → y.install account gid b = ok (r, y') →
      History φ rowOf y' { w with host := (w.host.install φ (bytes account.val) (bytes gid.val) (bytes b.val)).2 }
  | approveMessage {y w} (gid) (ctx msg : Slice U8) (y') : History φ rowOf y w → w.host.messages.length < 2 ^ 30 →
      y.approve_message gid ctx msg = ok y' →
      History φ rowOf y' { w with host := w.host.approveMessage (bytes gid.val) (bytes ctx.val) (bytes msg.val) }
  | withdrawMessage {y w} (gid) (ctx msg : Slice U8) (y') : History φ rowOf y w → ctx.length + msg.length < 2 ^ 31 →
      y.withdraw_message gid ctx msg = ok y' →
      History φ rowOf y' { w with host := w.host.withdrawMessage φ (bytes gid.val) (bytes ctx.val) (bytes msg.val) }
  | approveSet {y w} (gid) (set : U64) (y') : History φ rowOf y w → w.host.sets.length < 2 ^ 30 → y.approve_set gid set = ok y' →
      History φ rowOf y' { w with host := w.host.approveSet (bytes gid.val) set.val }
  | withdrawSet {y w} (gid) (set : U64) (y') : History φ rowOf y w → y.withdraw_set gid set = ok y' →
      History φ rowOf y' { w with host := w.host.withdrawSet (bytes gid.val) set.val }
  | expire {y w} (account cm y') : History φ rowOf y w → y.expire account cm = ok y' →
      History φ rowOf y' { w with host := w.host.expire (bytes account.val) (bytes cm.val) }
  | sweep {y w} (before : U64) (y') : History φ rowOf y w → y.sweep before = ok y' →
      History φ rowOf y' { w with host := w.host.sweep before.val }
  | request {y w} (account fresh) (now : U64) (b : Slice U8) (r y' h') : History φ rowOf y w → w.host.slots.length < 2 ^ 30 →
      b.length < 2 ^ 31 → y.request account fresh now b = ok (r, y') →
      (w.host.request φ (bytes account.val) (bytes fresh.val) now.val (bytes b.val)).2 = h' → History φ rowOf y' { w with
        host := h', com := fun gid => w.com gid + (rowOf gid).K * w.host.begun h' gid
        att := fun gid => w.att gid + (rowOf gid).K * w.host.passed h' gid 2
        res := fun gid => w.res gid + (b.length - 73) / 2 * w.host.passed h' gid 6 }
/-- After each history of translated calls, the ledger is reached in the specification from a new host, the translated host shows
its end and its sessions and gives its reply or refusal to each request, and the bounds on the counts hold. -/
def RationedCalls : Prop := ∀ φ, Computes φ → ∀ rowOf y w, History φ rowOf y w →
  (∃ machine process limits keyOf, ReflTransGen (Host.Call φ rowOf) (.new machine process limits keyOf) w) ∧
  host.Host.impl.ended y ⦃ (· = w.host.ended) ⦄ ∧ (∀ account, y.sessions account ⦃ (·.val = w.host.sessions (bytes account.val)) ⦄) ∧
  (∀ account fresh (now : U64) (b : Slice U8), w.host.slots.length < 2 ^ 30 → b.length < 2 ^ 31 → y.request account fresh now b
    ⦃ r _ => Gives Same r (w.host.request φ (bytes account.val) (bytes fresh.val) now.val (bytes b.val)).1 ⦄) ∧
  (∀ gid, (rowOf gid).D * w.res gid ≤ w.att gid ∧ w.att gid ≤ w.com gid) ∧
  ∀ key (G : Finset Bytes), (∀ gid ∈ G, w.keyOf gid = key) → ∑ gid ∈ G, w.com gid ≤ w.granted key
end Refine.RimeEarned
