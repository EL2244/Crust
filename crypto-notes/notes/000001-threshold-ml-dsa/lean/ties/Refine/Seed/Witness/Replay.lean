import Refine.Seed.Proof.Session.Names
/-! # Why a voter is made by Voter::on -/
namespace Refine.Seed.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Proof

/-- A dealer's voter under another name c, on a head that keeps the run and a row that was read under it, gives the very field of the first
session. -/
theorem replay [varve.Ext] (vt : table.Voter) (st : setup.Setup) (hd : table.Head) (rw view) (c e : Array U8 48#usize) (k)
    (a : st.sid = vt.sid) (b : hd.sid = vt.sid) (r : hd.run = vt.run) (h : OfHead st hd rw)
    (h' : table.head_id { hd with sid := c } = .ok e) (d : setup.place (alloc.vec.Vec.deref hd.dealers) vt.j = .ok (some k)) :
    table.Voter.field { vt with sid := c } { st with sid := c } { hd with sid := c } { rw with head := e } view =
      table.Voter.field vt st hd rw view := by
  have s : table.Row.serves { rw with head := e } { st with sid := c } { hd with sid := c } view = table.Row.serves rw st hd view := by
    simp [table.Row.serves, lift, Vote.same_arr, h.1, h.2, h']
  unfold table.Voter.field
  simp only [lift, bind_tc_ok, Vote.same_arr]
  simp [a, b, r, d, ← s]
end Refine.Seed.Witness
