import Refine.Serac.Witness.Runs
import Refine.Serac.Proof.Lengths
import Refine.Serac.Proof.Honest.Unseals
import Refine.SeedEngine.Proof.Relay.Unsealing
/-! # Seals change the messages, and a sealed holder joins only signers that it has admitted -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Refine.Serac.Proof Classical
open serac.profile (Profile)
open serac.party (Party)
open Refine.NunatakCores.Witness (copies copies_val)
open Common (Bytes)
open Refine.Mldsa (read)

/-- **Under a sealed row of the second kind the top is longer than the plain one.** Control: under the plain row it is sent as it is. -/
theorem sealedTop : ∃ sh sh' : key.Share, ∃ S, FitShare sh ∧ FitShare sh' ∧ sh.group.profile = { sh'.group.profile with sealed := true } ∧
    Signs sh.group.profile sh.me.val S ∧ ∀ layer d b, (sealMessage sh layer S d 0 b).length = b.length + 64 ∧ sealMessage sh' layer S d 0 b = b := by
  have h := rows.2.1
  have h' : Row { threeOfFour with sealed := true } := { h with }
  obtain ⟨sh, -, f, -, -, e, j, -⟩ := share _ h' 0#usize (by decide)
  obtain ⟨sh', -, f', -, -, e', -⟩ := share _ h 0#usize (by decide)
  have s : Signs sh.group.profile sh.me.val (firstSet threeOfFour).val := by rw [e, j]; exact first_signs h'
  refine ⟨sh, sh', _, f, f', by rw [e, e'], s, fun layer d b => ⟨?_, sealMessage_off (by rw [e']; exact fun c => nomatch c.1) ..⟩⟩
  rw [(lengths_holds sh layer _ d f s).1, e, sealBytes, if_pos ⟨rfl, rfl, Nat.zero_le _⟩, Nat.add_comm]
  rfl

/-- **Other tags give the stream of the seal another input.** They open the message only if the oracle gives the same bytes on both inputs. -/
theorem otherTags (S d i j) (t t' b : Bytes) (ne : t ≠ t') : let x (t : Bytes) := le 4 S ++ le 1 i ++ le 1 j ++ d ++ t
    x t ≠ x t' ∧ covered S d i j t (covered S d i j t b) = b ∧ (covered S d i j t' (covered S d i j t b) = b ↔
      read (oracle "serac/seal" (x t)) 0 b.length = read (oracle "serac/seal" (x t')) 0 b.length) := by
  intro x
  refine ⟨fun e => ne (List.append_cancel_left e), Honest.covered_twice .., fun e => ?_, fun e => ?_⟩
  · have twice {a s : Bytes} (h : a.length = s.length) : xorBytes a (xorBytes a s) = s := by
      have swap (u v : Bytes) : xorBytes u v = xorBytes v u := List.zipWith_comm_of_comm fun _ _ => by rw [Nat.xor_comm]
      rw [swap a s, swap, Batch.Proof.Relay.xor_twice h.ge]
    have := (Honest.covered_twice S d i j t b).trans e.symm
    have l := Sealing.covered_length S d i j t b
    generalize covered S d i j t b = c at this l
    unfold covered at this
    rw [← l, ← twice (a := c) (s := read (oracle _ (x t)) 0 _) (by simp [Mldsa.read]), this, twice (by simp [Mldsa.read])]
  · rw [covered, Sealing.covered_length, ← e, ← Sealing.covered_length S d i j t b]
    exact Honest.covered_twice ..

/-- **On one slot each holder with sealed keys joins a batch of signers that it has admitted,** from new by salt, admit_signers and join.
Control: before admit_signers it refuses the same request. -/
theorem sealedJoins [serac.Ext] (W : Words64) {p : Profile} (h : Row p) (on : p.sealed) (one : slots p = 1) (j : Usize) (hj : j.val < N p) :
    ∃ sh k P fresh list s P₁ sets P₂ more b out P₃, FitShare sh ∧ Seal.Sealed k ∧ sh.group.profile = p ∧ sh.me = j ∧
      Party.new sh k = ok (.Ok P) ∧ Party.impl.salt P fresh list = ok (.Ok s, P₁) ∧ Party.join P₁ more b = ok (.Err .Order, P₁) ∧
      Party.admit_signers P₁ sets = ok P₂ ∧ Party.join P₂ more b = ok (.Ok out, P₃) ∧ P₃.work.isSome := by
  obtain ⟨sh, k₀, hs, hk₀, ha, rfl, rfl, dr⟩ := share p h j hj
  obtain ⟨r, e0, hr⟩ := spec_imp_exists ((Serac.Proof.starts_holds W).2.1 sh k₀ hs hk₀)
  cases r with
  | Err e => exact absurd ha hr.2
  | Ok P =>
  obtain ⟨fit, rfl, rfl, -, w0, m0, u0, -, -, a0, l0⟩ := hr
  let z := Array.repeat 64#usize 1#u8
  obtain ⟨s, k, es, sk, s1, s2, s3⟩ := some_salt P dr l0 z ⟨1#u8, by simp [z], by simp⟩
  have hk := sk.either hk₀
  obtain ⟨⟨r, P₁⟩, e1, g⟩ := spec_imp_exists ((joins_holds W P fit).1 z nothing _ k es)
  dsimp only [uncurry'] at g
  rw [if_neg (by simp [w0]), if_neg (by simp [nothing])] at g
  obtain ⟨⟨v, rfl, -⟩, g1, g2, fit₁⟩ := g
  let sets := (copies 1 (firstSet P.share.group.profile) (by omega)).deref
  obtain ⟨P₂, e2, g3, g4⟩ := spec_imp_exists ((Serac.Proof.starts_holds W).2.2.1 P₁ sets)
  have m1 : memory id P₁.pool = {} := by rw [g2, m0]; simp [nothing, NunatakCores.dropList, bytes]
  obtain ⟨A, hA⟩ := all_set h
  have hb : HasAdmitted P.share k := by have := fit₁.keys.2; rwa [g1] at this
  obtain ⟨a, ea, R, tm, pr, no, ga⟩ := one_kit W h one hk.fit.valid hb.1.1 hA
  let o : order.Order := ⟨firstSet P.share.group.profile, .Kits 1#usize⟩
  have od : Ordered P.share.group.profile o :=
    ⟨by simp [o, countOf, kindOf], by simp [o], by simp [o, named], by simp [o, carried, named], by simp [o, carried, named],
      by simp [o, batchesOf, carried, named, NunatakCores.firsts]⟩
  have lb : (body o).length = 7 := by simp [o, body, le]
  obtain ⟨q, b, q1, q2, q3, q4, rq, -, ad, x, ex⟩ := asked W hk s2 s3 R tm (ga.2 k hb.1.2.2.2.2) (by rw [pr, hA, hb.1.1.1]; rfl) no
    (.from (unbytes (body o)) (by have := @usize_big; simp [lb]; omega)) (by simp [lb])
  have oo : orderOf P.share.group.profile (body o) = .ok o := by
    have ex : ∃ o', Ordered P.share.group.profile o' ∧ body o' = body o := ⟨o, od, rfl⟩
    rw [orderOf, dif_pos ex, ((orders_holds W).2 _ h.stages.2).1 _ _ ex.choose_spec.1 od ex.choose_spec.2]
  have tests (Q : Party) (h1 : Q.share = P.share) (h2 : Q.keys = k) (h3 : Q.salt = some s) (h4 : Q.work = none) (h5 : Q.pool = P₁.pool) :
      admitted Q (bytes b.val) = if o.signers ∈ Q.admitted.val then .ok (s, q, o, []) else .error .Order := by
    have c : Chosen P.share.group.profile o.signers.val ∧ q.preparers.val = everyone P.share.group.profile ∧ q.outsiders.val = 0 :=
      ⟨(first_signs h).1, by rw [q3, pr, hA], by rw [q4]; rfl⟩
    have n1 : NunatakCores.need (Q.work.isNone = true) .Order = .ok () := if_pos (by rw [h4]; rfl)
    have n2 : NunatakCores.need (SeedEngine.Admits q k s) .Order = .ok () := if_pos ad
    have n3 : NunatakCores.need _ .Order = .ok () := if_pos c
    have n4 : NunatakCores.need ((memory id Q.pool).count + room P.share.group.profile o ≤ 8192) .Order = .ok () :=
      if_pos (by rw [h5, m1]; simp [room, o, Memory.count])
    have b2 : bytes q.body.val = body o := by rw [q2]; simp
    have th {α β : Type} (a : α) (f : α → Except seed_engine.Abort β) : (Except.ok a >>= f) = f a := rfl
    simp only [admitted, h1, h2, h3, orElse, th, n1, rq, n2, b2, oo, n3, n4, on, forall_const]
    unfold NunatakCores.need
    split <;> rfl
  let more := Array.repeat 48#usize 0#u8
  have J1 := (joins_holds W P₁ fit₁).2 more b (by rw [g1]; simp [u0])
  rw [tests P₁ (by rw [g1]) (by rw [g1]) (by rw [g1]) (by rw [g1]; exact w0) rfl, if_neg (by rw [g1]; simp [a0])] at J1
  obtain ⟨⟨_, _⟩, e3, rfl, rfl⟩ := spec_imp_exists J1
  have fit₂ : FitParty P₂ := by rw [g3]; exact { fit₁ with }
  have x1 : P₂.share = P.share := by rw [g3, g1]
  have x2 : P₂.keys = k := by rw [g3, g1]
  have J2 := (joins_holds W P₂ fit₂).2 more b (by rw [g3, g1]; simp [u0])
  rw [tests P₂ x1 x2 (by rw [g3, g1]) (by rw [g3, g1]; exact w0) (by rw [g3]), if_pos (by simp [g4, sets, copies_val, o])] at J2
  have jn : joins P.share k s q (.Ok a) = ok (.Ok ((x.1, a.1), x.2)) := by
    rw [joins, if_neg (by simp [q1, s1, q4, hb.1.2.2.2.1]), ex, bind_tc_ok]
  obtain ⟨y, ey, rfl⟩ := spec_imp_exists ((kitsStarts_holds W _ o.signers 1#usize h).2 P.share k s q _ _ rfl hk.fit.valid (by rw [q3, pr]; exact ea) jn)
  obtain ⟨⟨r, P₃⟩, e4, rfl, -, -, g5, -⟩ := spec_imp_exists (J2 (.from [] (by simp)) (.Ok (.Kits ⟨x.1, a.1⟩, x.2)) (by simp [nats])
    (by simp only [begin, o, x1, x2]; rw [ey]; exact Joined.map_ok' ..))
  exact ⟨_, _, P, _, _, v, _, _, P₂, more, b, _, P₃, hs, ⟨hk₀, by rw [← ha.1.2.2.2.2, on]⟩, rfl, rfl, e0, e1, e3, e2, e4, by rw [g5]; rfl⟩

end Refine.Serac.Witness
