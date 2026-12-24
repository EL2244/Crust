import Refine.NunatakCores.Witness.Batch
import Refine.NunatakCores.Witness.Keygen
import Refine.NunatakCores.Proof.Keygen.Maker
/-! # Holders with sealed keys join batches and key generations -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Refine.NunatakCores.Proof Classical
open nunatak_cores.party (Party)
open nunatak_cores.keygen.sealed (Maker)
open Refine.NunatakCores.Prep (blockIn asked starts_one)

/-- **A holder with sealed keys joins a batch of signers that it has admitted,** from new by salt, admit_sets and join. Control: before
admit_sets it refuses the same request. -/
theorem sealed_joins [nunatak_cores.Ext] (W : Words64) : ∃ sh k P fresh list s P₁ sets P₂ more b out P₃, FitShare sh ∧ Seal.Sealed k ∧
    Party.new sh k = ok (.Ok P) ∧ Party.impl.salt P fresh list = ok (.Ok s, P₁) ∧ Party.join P₁ more b = ok (.Err .Order, P₁) ∧
    Party.admit_sets P₁ sets = ok P₂ ∧ Party.join P₂ more b = ok (.Ok out, P₃) ∧ P₃.work.isSome := by
  have big := @usize_big
  obtain ⟨sh, k, hs, hk, ha, hp, hj, z⟩ := share (blockIn true) ((row_sealed _ _).2 oneBlock_row) 0#usize (by decide)
  have on : k.«seal».isSome := by rw [← ha.1.2.2.2, hp]
  obtain ⟨r, e0, hr⟩ := spec_imp_exists ((starts_holds W).2.1 sh k hs hk)
  cases r with
  | Err _ => exact absurd ha hr.2
  | Ok P =>
  obtain ⟨fit, rfl, rfl, -, w0, m0, j0, a0, -⟩ := hr
  obtain ⟨s, k', es, c, s1, s2, s3⟩ := first_salt on z P.share.group.kid P.share.setup zero64
  obtain ⟨⟨r, P₁⟩, e1, g⟩ := spec_imp_exists ((joins_holds W P fit).1 zero64 (Slice.new U8) _ k' (by rw [salted, if_pos on, es]))
  simp only [uncurry'_pair] at g
  rw [if_neg (by simp [w0]), if_neg (by simp)] at g
  obtain ⟨⟨v, rfl, -⟩, g1, g2, fit₁⟩ := g
  obtain ⟨P₂, e2, g3, g4⟩ := spec_imp_exists ((starts_holds W).2.2 P₁ (one 3#u32).deref)
  have od : Ordered P.share.group.profile oneOrder := by
    rw [hp]; exact ⟨oneOrder_ordered.1, oneOrder_ordered.2, oneOrder_ordered.3, oneOrder_ordered.4, oneOrder_ordered.5, oneOrder_ordered.6⟩
  have lb : (body oneOrder).length ≤ 99 := by
    simp [body, oneOrder_named, batchesOf, carried, firsts, partBytes, show oneOrder.approvers.val = 0 from rfl]
  let bd : alloc.vec.Vec U8 := .from (unbytes (body oneOrder)) (by simp; omega)
  have eb : bytes bd.val = body oneOrder := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  let more := Array.repeat 48#usize 0#u8
  obtain ⟨A, l, y, el, st⟩ := starts_one W hp (c.admitted ha).1 hj s1 s2 s3 bd (bytes more.val)
  have lq' : bd.val.length ≤ 99 := by rwa [← bytes_length, eb]
  have lq : (asked s bd).body.val.length < 2 ^ 32 := lq'.trans_lt (by norm_num)
  have formed : Formed (asked s bd) := ⟨lq, A.1.2.2.2.2.2.2.2⟩
  let b : Slice U8 := .from (unbytes (requestBytes (asked s bd))) (by simp [requestBytes_length, asked, copies_val]; omega)
  have rq : requestOf (bytes b.val) = .ok (asked s bd) := by
    have ex : ∃ r, Formed r ∧ requestBytes r = requestBytes (asked s bd) := ⟨_, formed, rfl⟩
    rw [Slice.from_val, bytes_unbytes, requestOf, dif_pos ex,
      (requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 formed (by rw [ex.choose_spec.2])).1]
  have oo : orderOf P.share.group.profile (bytes (asked s bd).body.val) = .ok oneOrder := by
    have ex : ∃ o, Ordered P.share.group.profile o ∧ body o = body oneOrder := ⟨_, od, rfl⟩
    rw [show bytes (asked s bd).body.val = _ from eb, orderOf, dif_pos ex, body_inj (by rw [hp]; decide) ex.choose_spec.1 od ex.choose_spec.2]
  have ad : Admitted P.share.group.profile oneOrder.signers.val (asked s bd).preparers.val := by
    rw [hp]; exact (Prep.accepts (on := true) (t := ⟨3#usize, 1#usize, zero64, .Aes, 1#usize⟩) ⟨rfl, rfl, rfl⟩).2.2.2.1
  have tests (Q : Party) (h1 : Q.share = P.share) (h2 : Q.keys = k') (h3 : Q.salt = some s) (h4 : Q.work = none)
      (h5 : memory id Q.pool = ⟨[], []⟩) : admitted Q (bytes b.val) =
      if oneOrder.signers ∈ Q.admitted.val then .ok (s, asked s bd, oneOrder, []) else .error .Order := by
    have room : HasRoom P.share.group.profile (Q.pool.items.val.length + Q.pool.attempts.val.length) (named oneOrder).length := by
      simp only [memory, Memory.mk.injEq, List.map_eq_nil_iff] at h5
      rw [HasRoom, h5.1, h5.2, hp, oneOrder_named]; decide
    simp only [admitted, h1, h2, h3, h4, room, rq, orElse, need, ok_then, Option.isNone_none, if_true, A, oo, ad, true_and, c.same.2.2.2.1, on,
      show (asked s bd).outsiders.val = 0 from rfl, forall_const, Memory.admits, show carriedAt oneOrder = [] by simp [carriedAt, oneOrder_named]]
    split <;> rfl
  have J1 := (joins_holds W P₁ fit₁).2 more b (by rw [g1]; simp [j0])
  rw [tests P₁ (by rw [g1]) (by rw [g1]) (by rw [g1]) (by rw [g1]; exact w0) (g2.trans m0), if_neg (by rw [g1]; simp [a0])] at J1
  obtain ⟨⟨_, _⟩, e3, rfl, rfl⟩ := spec_imp_exists J1
  have fit₂ : FitParty P₂ := by rw [g3]; exact ⟨fit₁.share, fit₁.keys, fit₁.layer, fit₁.limits, fit₁.pool, fit₁.work⟩
  have J2 := (joins_holds W P₂ fit₂).2 more b (by rw [g3, g1]; simp [j0])
  have q1 : P₂.share = P.share := by rw [g3, g1]
  have q2 : P₂.keys = k' := by rw [g3, g1]
  rw [tests P₂ q1 q2 (by rw [g3, g1]) (by rw [g3, g1]; exact w0) (by rw [g3]; exact g2.trans m0), if_pos (by simp [g4, one_val, oneOrder])] at J2
  obtain ⟨x, ex, l', el', m⟩ := spec_imp_exists (Prep.starts_holds W P₂.share P₂.keys s (asked s bd) oneOrder P₂.pool.items.deref (Slice.new Usize) more
    fit₂.keys.1 lq (by simp [attempts, oneOrder, one_val]) (by simp) (by simp))
  rw [q1, q2] at el' m
  obtain rfl : l' = l := Result.ok_injective (el'.symm.trans el)
  rw [show (Slice.new Usize).val = [] from rfl, List.filterMap_nil, st] at m
  obtain ⟨⟨_, P₃⟩, e4, g5⟩ := spec_imp_exists (J2 (Slice.new Usize) x rfl ex)
  cases x with
  | Err _ => exact m.elim
  | Ok a =>
    obtain ⟨rfl, -, g6, -⟩ := g5
    exact ⟨_, _, P, _, _, v, _, _, P₂, more, b, _, P₃, hs, ⟨hk, on⟩, e0, e1, e3, e2, e4, by rw [g6]; rfl⟩

/-- **Under each sealed row each holder starts a key generation on sealed keys, and its step takes a request.** Controls: the start of
the plain form refuses these keys, and a maker refuses the plain profile. -/
theorem sealed_makes (W : Words64) (X : nunatak_cores.Ext) (aes : Cipher) (A : Aes X.toExt aes) (L : Batch.Aligns X.toExt) {p : profile.Profile} (h : Row p)
    (z : p.sealed) {t} (ht : Valid t) (hs : Serves t p) (j : Usize) (hj : j.val < t.n.val) : ∃ k kems fresh s m b out m', k.terms = { t with holders := k.terms.holders } ∧ k.me = j ∧
    Maker.start ⟨k, none⟩ p (none, kems) fresh = ok (.Ok s, m) ∧ Maker.step m b = ok (.Ok out, m') ∧ (∃ g ∈ m'.work, g.run.isSome) ∧
    (∀ q more, keygen.Keygen.new q (k, none, kems) more = ok (.Err .Order)) ∧
    Maker.start ⟨k, none⟩ { p with sealed := false } (none, kems) fresh = ok (.Err .Order, ⟨k, none⟩) := by
  obtain ⟨a, kems, few, lists⟩ := listed t ht
  obtain ⟨k, hk, et, rfl, on, d, o⟩ := eitherRun { t with holders := a } ht j hj true
  obtain ⟨⟨r, m⟩, e, g⟩ := spec_imp_exists ((Keygen.begins_holds W).2.2 ⟨k, none⟩ p none kems zero64 (.inl hk) few)
  simp only [uncurry'_pair] at g
  rw [if_pos ⟨z, ⟨o, et ▸ lists⟩, h, et ▸ hs⟩] at g
  obtain ⟨kid, x, -, ex, g⟩ := g
  obtain ⟨s, k', es, -, -, s2, s3⟩ := first_salt on.symm d kid kid zero64
  cases Result.ok_injective (es.symm.trans ex)
  obtain ⟨⟨v, rfl, -⟩, g, P, H, -⟩ := g
  obtain ⟨b, out, x', st, run⟩ := Keygen.takes_request W aes H.work.2 H.keys.2.2.1 H.keys.2.2.2.1 H.keys.2.2.2.2 s2 s3
    (H.keys.2.1.trans H.keys.1.2.symm)
  obtain ⟨⟨r, m'⟩, e', mt, -, g', -, H'⟩ := spec_imp_exists (((Keygen.makes_holds W X aes A L m b).2 g P _ H).2.1 _ x' st)
  cases r with
  | Err _ => exact mt.elim
  | Ok o =>
    refine ⟨k, kems, _, v, m, b, o, m', by rw [et], rfl, e, e', ⟨g', H'.work.1, ?_⟩, fun q more => ?_, by simp [Maker.start]⟩
    · have := H'.work.2.run.1
      revert this run
      cases g'.run <;> cases x'.run <;> simp
    · obtain ⟨r, e, hr⟩ := spec_imp_exists (Keygen.starts_holds W q k none kems more hk few)
      cases r with
      | Ok _ => simp [hr.2.1] at on
      | Err _ => rw [e, hr.1]

end Refine.NunatakCores.Witness
