import Gyre.Party.Statement.Naming
import Refine.Gyre.Statement.Run
/-! # The coordinator of the code marks no honest party as a liar

The states that the translated coordinator and the translated honest members reach by their calls, against any replies under
`2^40` bytes from the corrupt parties in `C`. Beside each state stands that of the specification on the same inputs, and the premises
of `Gyre.Party.Statement.Naming` are read there. The host, the scope and the limits are those of that file. Two duties are needed: a
caller takes a new share at the delivery that stores it and sends the certificate as that reply or never, and the host drops the
replies to earlier copies of a delivery. The claim holds batch by batch. Room in memory is asked as in `Leads`. A party with no
process takes no delivery. -/
noncomputable section
namespace Refine.Gyre.Naming
open Aeneas Aeneas.Std Classical Common gyre Rust Polynomial
open _root_.Gyre Run
variable [Ext] (O : Party.Oracles) (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))) (C : List ℕ) (x : Party.Task)
  (me : ℕ → task.Identity) (link fresh : ℕ → Array U8 64#usize)

/-- A delivery to a member whose caller holds a share, none or damaged bytes. A new share that the caller takes goes with its certificate. -/
def Answered (id : task.Identity) (m : member.Member) (b : Slice U8) (reply : Option Bytes) (m' : member.Member) : Prop :=
  ∃ r m₁ held s, member.Member.step m (some id) b = .ok (r, m₁) ∧ (held = .Damaged ∨ ∃ a h, held = heldAs a ∧ Option.Rel ShareIs a h) ∧
    online.Member.take_share m₁ held = .ok (s, m') ∧ reply = s.elim (outcome (bytes ·.val) r).toOption fun a => some (bytes a.2.val)
/-- The coordinator and the processes of the code, and the coordinator and the members of the specification. -/
inductive Reached : coordinator.Coordinator → (ℕ → Option member.Member) → Party.Lead → (ℕ → Party.Member) → Prop
  /-- Honest parties join with points of one sharing, and the coordinator lists them under a fair book. -/
  | start (task) (held : ℕ → Option gyre.task.Share) (h : ℕ → Option Party.Share) (P : Fin 1280 → Fq[X]) (b) (hellos : Slice (Option (alloc.vec.Vec U8))) (c) (xs : ℕ → Option member.Member) (d)
      (ys : ℕ → Party.Member) : TaskIs task x → (∀ i ∉ C, Option.Rel ShareIs (held i) (h i)) → (book b).Fair C x →
      (∀ t, (P t).natDegree ≤ x.who.f) → (∀ i ∉ C, ∀ s ∈ h i, ∀ t, s.s1 t = (P t).eval (i : Fq)) →
      (∀ i ∉ C, (∀ v ∈ hellos.val.getD (i - 1) none, i ∈ x.who.all → (xs i).isSome) ∧ ∀ m ∈ xs i, ∃ (u : U32) (v : alloc.vec.Vec U8),
        u.val = i ∧ member.Member.join (me i) task u (link i) (heldAs (held i)) (fresh i) = .ok (some (m, v)) ∧ ∀ w ∈ hellos.val.getD (i - 1) none, w = v) →
      coordinator.Coordinator.new task b hellos = .ok (some c) →
      (∀ d' ∈ Party.lead O x (book b) (hellos.val.map (·.map (bytes ·.val))), d = d') →
      (∀ i, ∀ a ∈ Party.join O (ids me i) x i (seeds link i) (h i) (seeds fresh i), ys i = a.1) → Reached c xs d ys
  /-- A member takes a delivery, and its reply is lost. -/
  | deliver {c xs d ys} (out) (a : U32 × alloc.vec.Vec U8) (m r m') : Reached c xs d ys → d.Framed → Room d → coordinator.Coordinator.outgoing c = .ok out →
      a ∈ out.val → a.1.val ∉ C → m ∈ xs a.1.val → Answered (me a.1.val) m a.2.deref r m' →
      Reached c (Function.update xs a.1.val (some m')) d
        (Function.update ys a.1.val (Party.respond O H E Ends (ids me a.1.val) (ys a.1.val) (bytes a.2.val)).2)
  /-- Members take their last copies, and the coordinator takes the replies. -/
  | collect {c xs d ys} (out) (replies : alloc.vec.Vec (U32 × Option (alloc.vec.Vec U8))) (rs : List (ℕ × Option Bytes)) (xs' : ℕ → Option member.Member)
      (ys' : ℕ → Party.Member) (e c') : Reached c xs d ys →
      d.Framed → Room d → coordinator.Coordinator.outgoing c = .ok out → (∀ a ∈ replies.val, ∀ b ∈ a.2, b.val.length < 2 ^ 40) →
      rs = replies.val.map (fun a => (a.1.val, a.2.map (bytes ·.val))) →
      (∀ i ∉ C, (xs' i = xs i ∧ ys' i = ys i ∧ ∀ b, (i, some b) ∈ rs → d.Ended b) ∨ ∃ a ∈ out.val, a.1.val = i ∧ ∃ m ∈ xs i, ∃ r m',
        Answered (me i) m a.2.deref r m' ∧ xs' i = some m' ∧ ys' i = (Party.respond O H E Ends (ids me i) (ys i) (bytes a.2.val)).2 ∧
        ∀ b, (i, some b) ∈ rs → r = some b ∧ Party.Verified O x (ids me) i b) →
      (d.mode = .dealing → (d.incoming O H E Ends dec assemble rs).2.Straight O C) →
      (d.mode = .seeds → ∀ j ∈ C, ∀ b, (j, some b) ∈ rs → d.Bound O C ys j b) →
      coordinator.Coordinator.incoming c replies = .ok (e, c') → Reached c' xs' (d.incoming O H E Ends dec assemble rs).2 ys'
  /-- The caller asks for a signature. -/
  | sign {c xs d ys} (m : Slice U8) (parties : Slice U32) (approvals : Slice (alloc.vec.Vec U8)) (ok c') : Reached c xs d ys → Room d →
      m.val.length + (approvals.val.map (·.val.length)).sum < 2 ^ 40 → conduct.Coordinator.sign c m parties approvals = .ok (ok, c') →
      Reached c' xs (d.sign O (bytes m.val) (nats parties.val) (approvals.val.map (bytes ·.val))).2 ys
  /-- A member's caller approves a message under the member's record. Under another record the call changes nothing. -/
  | approve {c xs d ys} (i m) (ctx msg : Slice U8) (ok m') : Reached c xs d ys → m ∈ xs i → msg.val.length < 2 ^ 62 →
      approveOwn m ctx msg = .ok (ok, m') → Reached c (Function.update xs i (some m')) d
        (Function.update ys i ((ys i).approve O (bytes ctx.val) (bytes msg.val)))
  /-- The caller merges a fair book into the batch, and the call takes it. Else nothing changes. -/
  | merge {c xs d ys} (b c') : Reached c xs d ys → (book b).Fair C x → coordinator.Coordinator.merge c b = .ok (true, c') →
      Reached c' xs { d with book := d.book.merge (book b) d.task.who.f } ys
/-- **Naming on the code.** The decoder and the relations are those of the claims on single calls. The states beside the code's are
its own by these relations, and the coordinator's book stays fair, also in a merge with a fair book in either order. In particular, it marks no honest
party as a liar. -/
def Names : Prop := ∃ dec, (∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 →
  Party.Decodes f n l (dec f n l)) ∧ ∃ L R, Leads O dec L ∧ Simulates O R ∧ ∀ C x me link fresh c xs d ys, Party.Whole O →
  C.length ≤ x.who.f → Party.Connects O C x (seeds link) → Reached O dec C x me link fresh c xs d ys →
  L c d ∧ (∀ i ∉ C, ∀ m ∈ xs i, R true m { ys i with stored := none }) ∧
  (book c.book).Fair C x ∧ (∀ b ok r, (book b).Fair C x →
    coordinator.Book.merge c.book b = .ok (ok, r) ∨ coordinator.Book.merge b c.book = .ok (ok, r) → (book r).Fair C x) ∧
  ∀ i ∈ x.who.all, i ∉ C → c.book.lied.val.getD (i - 1) false = false
end Refine.Gyre.Naming
