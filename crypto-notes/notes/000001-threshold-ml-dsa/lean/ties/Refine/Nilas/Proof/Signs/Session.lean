import Refine.Nilas.Proof.Signs.Steps
import Refine.Nilas.Witness.RunProof
/-! # The model's honest session, carried to the crate call by call, from any state -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas nilas.coordinator Refine.Nilas.Witness

/-- The nonce that the party at place `i` draws. -/
def nonceAt (O : Oracles) (grp : list.Group) (v : Round) (w : U8 → party.Signer) (kid : Dig) (i : ℕ) : Common.Pair × Seed :=
  nonceDraw O grp.row (bytes (v.fresh (up i)).val) (bytes (w (up i)).share.secret.hedge.val) kid (w (up i)).share.made.val
/-- What an honest session fixes. -/
structure Fixes (O : Oracles) (P : Nilas.Params) (k : Nilas.KeyState) (M' : Bytes) (y : ℕ → Common.Pair) (q : Nilas.Asked P.b) :
    Prop where
  hashes : Hashes O k.t M' q
  spins : ∃ x, q.g = words (O.g (label "nilas/spin") x)
  ball : q.c = sampleInBall (O.h q.ct)
  opened : q.opened = k.S.map fun i => ShortLived.enc P.b (image (aOf O).2 (y i))
  kappa : q.kappa = ShortLived.pick P.R (aOf O).2 (ShortLived.dec (Nilas.turned q.g q.opened))
  w1 : q.w1 = ShortLived.steered P.R (aOf O).2 (ShortLived.dec (Nilas.turned q.g q.opened))

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext} {grp : list.Group}
theorem signer_fields {x r} (h : HoldsSigner O set P L x r) : x.share.made.val = r.made ∧ x.revealed.val = r.count ∧
    x.answered.val = r.answered ∧ r.answered ≤ r.count ∧ sums x.ledger = r.ledger :=
  let ⟨_, _, _, _, s, _, a, b, c, _, d, _⟩ := h; ⟨s.2.2.2.2.2.2.2.2.2.2.2.1, a, b, c, d⟩

theorem signing {S : Slice U8} {ck k w s} {v : Round} {ky : certificate.Certified} (hX : Runs X O) (hR : Real65 O)
    (hg : GroupIs O grp P L set) (ready : Ready O set P L S ck k w s)
    (caps : ∀ i ∈ S.val, (w i).share.made.val < P.cap ∧ (w i).revealed.val < P.cap) (hc : v.ctx.val.length ≤ 255)
    (hl : Fit v.ctx v.M) (kp : bytes ky.pk.val = (PK.of (aOf O) k.t).encode) {last}
    (fin : ∀ (q : Nilas.Asked P.b) (answered : Prop) (signs : Key → Prop),
      Fixes O P k (Nilas.formatted (bytes v.ctx.val) (bytes v.M.val)) (fun i => (nonceAt O grp v w k.kid i).1) q →
      ((∀ i ∈ S.val, Room P (sums (w i).ledger) ((w i).revealed.val - (w i).answered.val) q.c) → answered) →
      ∀ quiet, quiet = Quiet (aOf O).2 (ans O set P.b (.turn k.kid)) k.S q s (fun i => (nonceAt O grp v w k.kid i).1)
        grp.row.z_bits.val →
      (answered → quiet → ∀ k' l, HoldsKey O set P L k' { k with ledger := l } → Room P l 0 q.c → signs k') →
      last q.c answered quiet signs) :
    @Signing O set P L X grp S ck k w s v ky last := by
  obtain ⟨-, -, hCm, -, -, hRv, hAn, -, -, -, -, -, hCR, hCA, hCo, -⟩ := (claim.2.2.2.2.2.2 O).2.2.2.2 set P L
  obtain ⟨-, -, honestSession, -, -, -, -, sessionSigns, -⟩ := Nilas.correct_all
  obtain ⟨hk, hS, ht, held⟩ := ready
  have lS : (nats S.val).length = P.T := hS ▸ hk.1
  have ne : S.val ≠ [] := List.ne_nil_of_length_pos (by
    have := hg.1.1; have := hg.2.2.2.2.2.2.2.2.2.1; rw [nats_length] at lS; omega)
  have nodup : (nats S.val).Nodup := hS ▸ hk.2.1.1.nodup
  obtain ⟨r, hr⟩ := pick_all ne held
  obtain ⟨r₂, er⟩ : ∃ r₂ : ℕ → Nilas.Run Bytes P.b, ∀ i : U8, r₂ i.val = r i := ⟨fun n => r (up n), fun i => congrArg r (up_val i)⟩
  simp only [← er] at hr
  -- Commit
  obtain ⟨cm, se, ds', sum', ask, r₃, r₄, r₅, n1, n2, n3, n4, n5, n6, n7, n8⟩ := honestSession Bytes P (ans O set P.b) (aOf O) k
    s (fun i => (nonceAt O grp v w k.kid i).1) (fun i => (nonceAt O grp v w k.kid i).2)
    (Rust.fixed 32 v.salt'.val) (bytes v.ctx.val) (bytes v.M.val) r₂ hk.1 (hS ▸ nodup) (by rwa [bytes_length])
    (hS ▸ all_nats fun i hi => by
      obtain ⟨a, b, -, c, -⟩ := signer_fields (hr i hi).1
      exact ⟨(hr i hi).2, a ▸ (caps i hi).1, b ▸ (caps i hi).2, c⟩)
  have digests : k.S.map (fun i => (cm i).1) = k.S.map fun i => (ans O set P.b (.nonce k.kid i (nonceAt O grp v w k.kid i).2)).1 :=
    List.map_congr_left fun n hn => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (hS ▸ hn)
      obtain ⟨ri, -, -, a, ha, -, ak, -⟩ := (hr i hi).2
      have := Nilas.pure_inj ((n1 _ hn).symm.trans (Nilas.commit_passes P _ _ _ _ ha
        ((signer_fields (hr i hi).1).1 ▸ (caps i hi).1)))
      rw [Except.ok.inj (Prod.mk.inj this).1, ak, ri]
  rw [hS] at n1 n3 n5
  obtain ⟨f₅, h₅⟩ := pick_all (α := ((party.Nonce × alloc.vec.Vec U8) × party.Signer) × Nilas.Opened × Nilas.Nonce P.b)
    (Q := fun i x => @party.Signer.commit X (w i) grp (v.fresh i) = ok (.Ok x.1.1, x.1.2) ∧
      HoldsSigner O set P L x.1.2 (r₃ i.val) ∧ (r₃ i.val).opened = some x.2.1 ∧ (r₃ i.val).nonces (r₂ i.val).made = some x.2.2 ∧
      HoldsNonce P x.1.1.1 x.2.1.kid x.1.2.share.place.val x.2.2 ∧
      bytes x.1.1.2.val = List.ofFn (cm i.val).1 ++ padBytes (cm i.val).2) ne fun i hi => by
    obtain ⟨-, -, -, a, ha, -, ak, -⟩ := (hr i hi).2
    obtain ⟨c, x, y, e, h⟩ := commit_goes hX hg hCm (v.fresh i) (hr i hi).1 ha (d := nonceAt O grp v w k.kid i.val)
      (by rw [nonceAt, up_val, ak, (signer_fields (hr i hi).1).1]) (n1 _ (mem_nats hi))
    exact ⟨(((c, x), y), a, e), h⟩
  -- Reveal
  obtain ⟨cs, rv, e₁₁, hs, hkid, b₁₁⟩ := session_goes hX hg hCR (cms := sent S fun i => (f₅ i).1.1.2) (salt := v.salt') hk hl
    (by rw [hS]; exact lengths_sent fun i hi => by rw [(h₅ i hi).2.2.2.2.2, List.length_append, List.length_ofFn, pad_length])
    (by rw [map_sent (F := cm) fun i hi => by rw [(h₅ i hi).2.2.2.2.2, commitmentOf_bytes], ← hS]; exact n2)
  have t5 : revealOf P.T P.b (bytes rv.deref.val) =
      some (Rust.fixed 32 v.salt'.val, ds', sum', bytes v.ctx.val, bytes v.M.val) := by
    rw [deref_val, b₁₁, ← lS, ← hS, ← List.length_map cm, ← reveal_shape n2, ← bytes_length v.ctx.val]
    exact revealOf_request ds' _ _ _ _ (by rwa [bytes_length])
  obtain ⟨f₆, h₆⟩ := pick_all (α := ((party.Bound × alloc.vec.Vec U8) × party.Signer) × Nilas.Nonce P.b)
    (Q := fun i x => @party.Signer.reveal X (f₅ i).1.2 grp (f₅ i).1.1.1 rv.deref v.ctx v.M = ok (.Ok x.1.1, x.1.2) ∧
      HoldsSigner O set P L x.1.2 (r₄ i.val) ∧ (r₄ i.val).opened = some (f₅ i).2.1 ∧ (r₄ i.val).nonces (r₂ i.val).made = some x.2 ∧
      HoldsBound O set P x.1.1.1 (f₅ i).2.1.kid x.1.2.share.place.val x.2 ∧
      bytes x.1.1.2.val = List.ofFn (nonceAt O grp v w k.kid i.val).2) ne fun i hi => by
    obtain ⟨-, a, b, c, d, -⟩ := h₅ i hi
    obtain ⟨c, w, y, e, h⟩ := reveal_goes hX hg hRv a b c d t5 (n3 _ (mem_nats hi))
    exact ⟨(((c, w), y), e), h⟩
  -- Answer
  obtain ⟨ca, aq, e₁₄, has, hkid', b₁₄⟩ := asked_goes hX hg hCA (ops := sent S fun i => (f₆ i).1.1.2) hk hs hkid
    (by rw [hS]; exact lengths_sent fun i hi => by rw [(h₆ i hi).2.2.2.2.2, List.length_ofFn])
    (by rw [map_sent (F := fun i => (nonceAt O grp v w k.kid i).2) fun i hi => by rw [(h₆ i hi).2.2.2.2.2, fix_ofFn], ← hS]; exact n4)
  have t6 : openingsOf P.T (bytes aq.deref.val) = some ((nats S.val).map fun i => (nonceAt O grp v w k.kid i).2) := by
    rw [deref_val, b₁₄, hS, ← lS, ← List.length_map]; exact openings_flat _
  have idx : ∀ i ∈ S.val, (i.val, (nats S.val).idxOf i.val) ∈ (nats S.val).zipIdx := fun i hi =>
    List.mem_zipIdx_iff_getElem?.2 (by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (mem_nats hi)), List.getElem_idxOf])
  obtain ⟨f₇, h₇⟩ := pick_all ne fun i hi => by
    obtain ⟨-, a, b, c, d, -⟩ := h₆ i hi
    exact answer_step hX hg hAn a b c d t6 (n5 _ (idx i hi)).1
  have room : ∀ i ∈ S.val, Room P (sums (w i).ledger) ((w i).revealed.val - (w i).answered.val) ask.c ↔ ∀ ζ, (r₂ i.val).ledger ζ +
      ShortLived.worst * ((r₂ i.val).count - (r₂ i.val).answered) + ShortLived.charge ask.c ζ ≤ P.B * 2 ^ 32 := fun i hi => by
    obtain ⟨-, a, b, -, c⟩ := signer_fields (hr i hi).1
    rw [a, b, c]; rfl
  -- Combine
  obtain ⟨-, hq, spins⟩ := hashes_of n2 n4
  refine ⟨fun i => (f₅ i).1.1, fun i => (f₅ i).1.2, fun i hi => (h₅ i hi).1, (cs, rv), e₁₁,
    fun i => (f₆ i).1.1, fun i => (f₆ i).1.2, fun i hi => (h₆ i hi).1, (ca, aq), e₁₄, ask, has,
    by rw [spins, List.map_map]; exact congrArg (fun d => ans O set P.b (.spin _ _ _ d)) digests, n6, ⟨n7, n8⟩, hq,
    fun i => (f₇ i).1, fun i => (f₇ i).2, fun i hi => ⟨(h₇ i hi).1, ?_⟩,
    ⟨hk, hS, ht, fun i hi => ⟨_, (h₇ i hi).2.1, (n5 _ (idx i hi)).2⟩⟩,
    fin ask _ _ ⟨hq, ⟨_, spins⟩, has.2.2.1, n6, n7, n8⟩ (fun a i hi => (h₇ i hi).2.2.1 ((room i hi).1 (a i hi))) _ rfl ?_⟩
  · split
    · next c => exact (h₇ i hi).2.2.1 ((room i hi).1 c)
    · next c => exact (h₇ i hi).2.2.2.1 fun d => c ((room i hi).2 d)
  rintro answered ⟨q1, q2, q3, q4, q5⟩ k' l hk' free
  obtain ⟨x, hx⟩ := pick_all ne answered
  have bx := fun i hi => (h₇ i hi).2.2.2.2 _ (hx i hi)
  obtain ⟨σ, c, -⟩ := sessionSigns Bytes P (ans O set P.b) (aOf O) (boundsOf grp.row) k _ _ _ _ _ _ _ _ ask
    s (fun i => (nonceAt O grp v w k.kid i).1) l n2 n4 ht n7 n8 (fun ζ => by simpa using free ζ) q1 q2 q3
  have dec : (replies (sent S x)).map (responseOf grp.row.z_bits.val) = Nilas.responses ask.g
      (ans O set P.b (.turn k.kid)) ask.c k.S s fun i => (nonceAt O grp v w k.kid i).1 := by
    rw [hS] at q4 ⊢
    rw [replies_sent]
    refine List.ext_getElem (by simp [Nilas.responses]) fun j j1 j2 => ?_
    have j3 : j < S.val.length := by simpa using j1
    have e : (nats S.val).idxOf S.val[j].val = j := by
      simpa only [nats, List.getElem_map] using nodup.idxOf_getElem j (by rwa [nats_length])
    have z := q4 _ (List.getElem_mem j2)
    simp only [Nilas.responses, List.getElem_map, List.getElem_zipIdx, nats, zero_add] at z ⊢
    rw [bx _ (List.getElem_mem j3), e]
    exact responseOf_bytes hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 z
  have kid : ca.kid = k'.kid := hkid'.trans (Std.Array.ext _ _ (bytes_inj.1 (by
    rw [bytes64, bytes64, hk.2.2.2.2.2.2.1, hk'.2.2.2.2.2.2.1])))
  obtain ⟨out, k'', e, -, ver⟩ := combine_verifies hg hR.1 hk' has hq (sent S x)
  have p := post_of (hCo grp k' _ ca ask _ hR.1 hR.2.1 q5 hg hk' has kid) e
  rw [show lengthsOf k.S _ _ = _ from hS ▸ lengths_sent fun i hi => by rw [bx i hi, responseBytes, bitPack_length]; omega] at p
  dsimp only at p
  rw [dec, c] at p
  rcases out with (_ | σ') | f
  · exact p.2.elim
  · exact ⟨x, σ', k'', hx, e, fun now n1 n2 => verify_takes hX hR rfl n1 n2 hc (by rw [kp, deref_val]; exact ver σ' rfl)⟩
  · exact p.2.elim

theorem laterSigns : LaterSigns := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hX hR hg ready caps hc hl kp =>
  signing hX hR hg ready caps hc hl kp fun _ _ _ _ _ _ _ h => h
end Refine.Nilas.Signs
