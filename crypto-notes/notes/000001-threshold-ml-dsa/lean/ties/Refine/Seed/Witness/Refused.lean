import Refine.Seed.Witness.Strict

/-! # The code's checks refuse a false signature, a false part and a false key

Each control runs the honest session under the strict stand-ins, changes one input, and shows the refusal beside the
honest twin that passes. The proofs stand in FalseKey and FalsePart. -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset

section Code
variable [varve.Ext] (st : setup.Setup) (id : ℕ → setup.Identity) (r : ℕ → session.Member)
  (bs : Slice (alloc.vec.Vec U8))
/-- The senders of the joins that reader k reads in its delivery of the replies bs. -/
def Joined (k : U16) (senders : List U16) : Prop := ∃ d ps, log.deliver bs k = ok d ∧
  log.read st.n st.keys st.sid 1#u8 k d.slice = ok (.Ok ps) ∧ ps.val.map (·.sender) = senders
/-- Each reader reads the join of party j. If the whole reply of another party i stands in the place of j, with the
signature that i made, each reader drops it and still reads i. -/
def SignatureRefused : Prop := ∀ i j k, Of st i → Of st j → Of st k → i ≠ j →
  (∃ l, Joined st bs k l ∧ j ∈ l) ∧ ∃ b ∈ bs.val[i.val - 1]?, log.whole b.slice = ok true ∧
    ∀ bs' : Slice (alloc.vec.Vec U8), bs'.val = bs.val.set (j.val - 1) b → ∃ l, Joined st bs' k l ∧ j ∉ l ∧ i ∈ l
/-- On its delivery of the dealings bs, member j states the verdict v on dealer i: 1 is good and 2 a complaint. The
reply holds four bytes of length, the step, the count of parts, and 49 bytes for each member, the verdict first. -/
def Says (j i : U16) (v : U8) : Prop := ∃ d o r', log.deliver bs j = ok d ∧
  session.Member.step (r j.val) st (id j.val) d.slice = ok (.Ok o, r') ∧ o.val[6 + 49 * (i.val - 1)]? = some v
/-- The reply b' is b but for the point in the part of j, after its ciphertext: it holds other values below 3329, as many
as a point has. -/
def Shifted (j : U16) (b b' : alloc.vec.Vec U8) : Prop := ∃ head sig parts c v v',
  nats b.val = Log.replyOf head sig parts ∧ parts[j.val - 1]? = some (c ++ pack12 v) ∧ c.length = 1568 ∧
  nats b'.val = Log.replyOf head sig (parts.set (j.val - 1) (c ++ pack12 v')) ∧
  v.length = dealtLen st + 36 ∧ v'.length = v.length ∧ ∀ x ∈ v', x < 3329
/-- For each dealer i, some other member j finds the honest dealing good, and complains of a whole reply in its place
that differs in j's point alone. -/
def PartRefused : Prop := ∀ i, Of st i → ∃ j, Of st j ∧ j ≠ i ∧ Says st id r bs j i 1#u8 ∧
  ∃ b ∈ bs.val[i.val - 1]?, ∃ b', Shifted st j b b' ∧ log.whole b'.slice = ok true ∧
    ∀ bs' : Slice (alloc.vec.Vec U8), bs'.val = bs.val.set (i.val - 1) b' → Says st id r bs' j i 2#u8
/-- View 1 reads a row. On each member's table and each view that reads a row, the field of party i has 32 bytes and passes, and 32 bytes
that do not begin with the number i are refused. -/
def KeyRefused : Prop := setup.Plan.row st.plan 1#u64 = ok (some 1#usize) ∧ ∀ j, Of st j → ∃ d z r', log.deliver bs j = ok d ∧
  session.Member.finish (r j.val) st d.slice = ok (.Ok z, r') ∧
  ∀ view u, setup.Plan.row st.plan view = ok (some u) → ∃ k, ∃ rw ∈ z.table.rows.val[k.val]?,
    table.Table.place_of z.table st view = ok (some k) ∧ ∀ i, Of st i →
      (∃ vt b y, table.Voter.new (id i.val) i z.table.head z.table.capsules.slice = ok (some vt) ∧
        table.Voter.field vt st z.table.head rw view = ok (some b) ∧ b.length = 32 ∧
        table.Row.check rw st z.table.head view i b.slice = ok (some y)) ∧
      ∀ b : Slice U8, b.length = 32 → (b.val.headD 0#u8).val ≠ i.val →
        table.Row.check rw st z.table.head view i b = ok none
end Code

/-- Stand-ins that meet Premises found a session of n parties with the plan pl, and after k honest rounds P holds. -/
def Control (n : ℕ) (pl : setup.Plan) (k : ℕ) (P : varve.Ext → setup.Setup → (ℕ → setup.Identity) →
    (ℕ → session.Member) → Slice (alloc.vec.Vec U8) → Prop) : Prop :=
  ∃ X : varve_keys.Ext, @Premises X ∧ ∃ caller ls st seed secret id fresh r bs, st.n.val = n ∧
    @Founded X.toExt caller pl ls st seed secret id ∧ @Ran X.toExt st id fresh k r bs ∧ P X.toExt st id r bs

end Refine.Seed.Witness
