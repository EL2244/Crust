import Refine.Seed.Statement.Names
import Refine.Seed.Proof.Listed
import Refine.Seed.Proof.Session.Join
import Refine.Seed.Proof.Votes
import Refine.Seed.Proof.Parse

/-! # The join list names the run -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow

variable [varve.Ext] {H : Calls} {b : Slice U8} {ps : Slice log.Post}

theorem names_spec (run : ∀ c b, hash.run c b ⦃ d => dig d = H.run (dig c) (nats b.val) ⦄) (c r l) :
    count.names c r l ⦃ y => y = true ↔ H.run (dig c) (nats l.val) = dig r ⦄ := by
  unfold count.names
  refine spec_bind (run c l) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (Log.Proof.same_spec _ _) fun y hy => hy.trans ?_
  rw [← ha]
  exact ⟨fun e => congrArg dig (Std.Array.ext _ _ (by simpa using e)), fun e => by rw [dig_inj e]⟩

theorem names_true (run : ∀ c b, hash.run c b ⦃ d => dig d = H.run (dig c) (nats b.val) ⦄) {c r l} :
    count.names c r l = ok true ↔ H.run (dig c) (nats l.val) = dig r := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (names_spec run c r l)
  rw [e, ← hy]; simp

theorem on_eq (hH : CallsAre H) (st : setup.Setup) (me : setup.Identity) (j) (hd : table.Head) (c l s) (hk : Log.KeysOk st.keys)
    (hs : hash.kem_seed me.secret = ok s) : table.Voter.on st me j hd c l =
      if hd.sid = st.sid ∧ Listed st.keys st.encapsulation.val me (H.kemKey (wide s)) j.val ∧
        H.run (dig hd.sid) (nats l.val) = dig hd.run then table.Voter.new me j hd c else ok none := by
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (names_spec (CallsAre.run_is hH) hd.sid hd.run l)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Refine.Seed.Proof.lists_spec st hk.1 me j (P := (· = s)) (ek := H.kemKey (wide s)) (hs ▸ (spec_ok _).2 rfl)
    fun _ e => e ▸ CallsAre.kemKey_is hH s)
  unfold table.Voter.on
  simp only [lift, bind_tc_ok, Vote.same_arr, ez, ey, ← hy, ← hz]
  by_cases a : hd.sid = st.sid <;> cases y <;> cases z <;> simp [a]
theorem member_joins (hH : CallsAre H) (r : session.Member) : session.Member.joins r ⦃ o => o.map (nats ·.val) =
    r.frame.bind fun fr => if H.run (dig r.sid) (octets r.roster) = dig fr.run then some (octets r.roster) else none ⦄ := by
  unfold session.Member.joins
  rcases r.frame with _ | fr <;> simp only [wraps, bind_tc_ok]
  · exact ret rfl
  refine spec_bind (names_spec (CallsAre.run_is hH) r.sid fr.run _) fun y hy => ?_
  split
  · exact ret (if_pos (hy.1 ‹_›)).symm
  · exact ret (if_neg fun e => ‹¬ _› (hy.2 e)).symm
theorem field_other (vt : table.Voter) (st : setup.Setup) (hd : table.Head) (rw view)
    (other : ¬ (st.sid = vt.sid ∧ hd.sid = vt.sid ∧ hd.run = vt.run)) : table.Voter.field vt st hd rw view = ok none := by
  unfold table.Voter.field
  simp only [lift, bind_tc_ok, Vote.same_arr]
  by_cases a : st.sid = vt.sid <;> by_cases b : hd.sid = vt.sid <;> by_cases c : hd.run = vt.run <;> simp_all

theorem names : Names := fun H hH => by
  have run := CallsAre.run_is hH
  have inj {α : Type} {a b : α} (e : (ok a : Result α) = ok b) : a = b := (spec_ok (p := (a = ·)) _).1 (e ▸ (spec_ok _).2 rfl)
  refine ⟨names_spec run, on_eq hH, fun c c' r l l' ne a a' =>
    ⟨fun e => ne (dig_inj e), ((names_true run).1 a).trans ((names_true run).1 a').symm⟩, field_other,
    fun K st₀ me j hd c l vt st hd' rw view y hK hk h1 h2 a b => ?_, member_joins hH, fun st π m r hm hh n2 => ?_⟩
  · obtain ⟨s, es, -⟩ := spec_imp_exists (hK.1 me.secret)
    rw [on_eq hH st₀ me j hd c l s hk es] at a
    split at a
    · rename_i e
      have v := (voting H.toDigests K hH.2.1 hK).1 me j hd c h1 h2
      rw [a] at v
      have keeps := ((spec_ok _).1 v).2 vt rfl
      by_contra ne
      rw [field_other vt st hd' rw view fun ⟨p, _, r⟩ => ne (by rw [p, r, keeps.1, keeps.2]; exact ⟨e.1, e.2.2⟩)] at b
      cases inj b
    · cases inj a
  · obtain ⟨-, -, -, -, -, ⟨-, s, l⟩, -, -, -, f, -⟩ := hh
    rw [if_pos n2] at f
    obtain ⟨fr, e1, e2⟩ := Option.map_eq_some_iff.1 f
    have er : H.run (dig r.sid) (octets r.roster) = dig fr.run := by rw [s, l, show dig fr.run = _ from congrArg (·.1) e2]; rfl
    refine spec_mono (member_joins hH r) fun o ho => ?_
    rw [e1, Option.bind_some, if_pos er] at ho
    obtain ⟨y, rfl, ey⟩ := Option.map_eq_some_iff.1 ho
    refine ⟨y, rfl, ey.trans l, fun t ht x hx => (names_true run).2 ?_⟩
    obtain ⟨g, z, rfl⟩ := (Reached.inv hm).made t ht
    have a := hx.1
    simp only [headOf, Prod.mk.injEq] at a
    rw [a.1, a.2.1, ey, l]; rfl

end Refine.Seed.Session.Proof
