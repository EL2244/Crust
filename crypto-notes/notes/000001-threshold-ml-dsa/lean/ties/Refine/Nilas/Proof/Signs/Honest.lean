import Refine.Nilas.Proof.Signs.Session
/-! # The model's honest run, carried to the crate call by call, for each threshold -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas nilas.coordinator Refine.Nilas.Witness

/-- The share that the party at place `i` draws. -/
def shareAt (O : Oracles) (grp : list.Group) (u : Inputs) (i : ℕ) : Common.Pair × Seed × Dig :=
  shareDraw O grp.row (bytes (u.seed (up i)).val) (bytes (u.lasting (up i)).val) (Rust.fixed 64 grp.list.hash.val) i

theorem played {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext} {grp : list.Group}
    {u : Inputs} (hX : Runs X O) (hR : Real65 O) (hP : P = paramsOf grp.row grp.list.t.val (pure 0) (pure 0))
    (hg : GroupIs O grp P L set) (nd : L.keys.Nodup) (hcap : 0 < P.cap) (hB : 2402 ≤ P.B) (hT : u.S.val.length = L.t)
    (rising : Rising L.n (nats u.S.val)) (fit : (terms u.τ).Fit L) (hc : u.ctx.val.length ≤ 255) (hl : Fit u.ctx u.M)
    (ids : ∀ i ∈ u.S.val, setNo (u.id i).set = set ∧ L.key i.val = some (bytes (u.id i).public.val) ∧ Sound O (u.id i))
    {given : Prop → Prop → Prop} {A : Prop} (join : ∀ c r : Prop, (c → r) → (A → c) → given c r)
    (signs : A → ∀ s sk m rnd, (O.sign s sk m rnd).isSome)
    (quiet : A → ∀ (k : Nilas.KeyState) w q, let r := ans O set P.b (.turn k.kid); k.S = nats u.S.val →
      k.t = Nilas.turned r (k.S.map fun i => image (aOf O).2 (shareAt O grp u i).1) →
      Fixes O P k (Nilas.formatted (bytes u.ctx.val) (bytes u.M.val)) (fun i => (nonceAt O grp u.toRound w k.kid i).1) q →
      Quiet (aOf O).2 r k.S q (fun i => (shareAt O grp u i).1) (fun i => (nonceAt O grp u.toRound w k.kid i).1) grp.row.z_bits.val) :
    @Played O X grp u given := by
  obtain ⟨hOf, hOp, -, hFi, hVo, -, -, -, -, hCO, hCF, hCC, -⟩ := (claim.2.2.2.2.2.2 O).2.2.2.2 set P L
  obtain ⟨honestKey, -⟩ := Nilas.correct_all
  have big := max_ge
  have eT : P.T = L.t := hg.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t2, tn, n128, last, -⟩ := hg.1
  have ne : u.S.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have lS : (nats u.S.val).length = P.T := by rw [nats_length, hT, eT]
  have place : ∀ i ∈ u.S.val, 1 ≤ i.val ∧ i.val ≤ L.n := fun i hi => rising.2 _ (mem_nats hi)
  -- Offer
  obtain ⟨f₁, h₁⟩ := pick_all ne fun i hi => offer_step hX hg hOf i (u.seed i) (u.lasting i) (place i hi).1 (place i hi).2
    (d := shareAt O grp u i.val) (by rw [shareAt, up_val])
  obtain ⟨o, ds, sum, k, r₁, r₂, m1, m2, m3, m4, hS, hτ, hl0, ht, -⟩ := honestKey Bytes P (ans O set P.b) (aOf O) L (nats u.S.val)
    (fun _ => 0) (fun i => (shareAt O grp u i).1) (fun i => (shareAt O grp u i).2.1) (Rust.fixed 32 u.salt.val) (terms u.τ)
    (fun i => (f₁ (up i)).2.1) (fun i => (f₁ (up i)).2.2) lS rising fit (all_nats fun i hi => by rw [up_val]; exact (h₁ i hi).2.1)
  obtain ⟨oS, dl⟩ := new_shape m1
  rw [List.length_map] at dl
  obtain ⟨co, rq, e₃, ho, b₃⟩ := new_goes hX hg hCO (S := u.S) (offers := sent u.S fun i => (f₁ i).1.2) (salt := u.salt)
    (τ := u.τ) ⟨lS, rising⟩ fit
    (lengths_sent fun i hi => by rw [(h₁ i hi).2.2.2.1, List.length_append, List.length_ofFn, body_length])
    (firstBad_sent (Q := fun x => ∀ i < 1536, field 23 (x.drop 64) i < q) fun i hi j hj => by
      rw [(h₁ i hi).2.2.2.1, drop_append_ofFn, ← List.append_nil (bodyBytes _), body_field _ [] j hj]; exact ZMod.val_lt _)
    (by rw [map_sent (F := fun i => (f₁ (up i)).2.2) fun i hi => by rw [(h₁ i hi).2.2.2.1, offerOf_bytes, up_val]]; exact m1)
  -- Open
  simp only [List.append_assoc] at b₃
  obtain ⟨p1, p2, p3⟩ := id fit
  have t1 : termsOf (bytes rq.deref.val) = some (terms u.τ, (terms u.τ).bytes.length) := by
    rw [deref_val, b₃, termsOf_bytes _ (by omega) (by omega) p3]
  have t2 : openOf P.T ((bytes rq.deref.val).drop (terms u.τ).bytes.length) =
      some (nats u.S.val, ds, Rust.fixed 32 u.salt.val, sum) := by
    rw [deref_val, b₃, List.drop_left, ← lS, openOf_request (fun j hj => by have := (rising.2 j hj).2; omega) ds dl]
  have t3 : rq.deref.val.length + 256 ≤ Usize.max := by
    have := congrArg List.length b₃
    simp only [bytes_length, List.length_append, terms_length, joined_length, dl, List.length_ofFn, body_length,
      byteList_length, lS] at this
    rw [deref_val]; omega
  obtain ⟨f₂, h₂⟩ := pick_all ne fun i hi => open_step hX hg hOp (h₁ i hi).2.2.1 t3 t1 t2
    (by simpa only [up_val] using m2 _ (mem_nats hi))
  -- Finish
  obtain ⟨ck, fq, e₆, hk, b₆⟩ := key_goes hX hg hCF hR.2.2.1 (ops := sent u.S fun i => (f₂ i).2) ho
    (by rw [oS]; exact lengths_sent fun i hi => by rw [(h₂ i hi).2.2.1, List.length_ofFn])
    (by rw [map_sent (F := fun i => (shareAt O grp u i).2.1) fun i hi => by rw [(h₂ i hi).2.2.1, fix_ofFn]]; exact m3)
  have t4 : openingsOf P.T (bytes fq.deref.val) = some ((nats u.S.val).map fun i => (shareAt O grp u i).2.1) := by
    rw [deref_val, b₆, ← lS, ← List.length_map]; exact openings_flat _
  obtain ⟨f₃, h₃⟩ := pick_all ne fun i hi => finish_step hX hg hFi (h₂ i hi).2.1 t4 (m4 _ (mem_nats hi)).1
  refine ⟨_, fun i hi => (h₁ i hi).1, (co, rq), e₃, f₂, fun i hi => (h₂ i hi).1, (ck, fq), e₆, f₃, fun i hi => (h₃ i hi).1,
    join _ _ (fun sg => ?_) fun a i _ => signs a ..⟩
  -- Vouch, certificate and check
  have who : ∀ i ∈ u.S.val, (f₃ i).2.party.val = i.val := fun i hi => (h₃ i hi).2.2.2.1.trans (m4 _ (mem_nats hi)).2.1.1
  obtain ⟨f₄, h₄⟩ := pick_all ne fun i hi => vouch_step hX hg hVo (rnd := u.rnd i) (ids i hi).2.2 (ids i hi).1 (h₃ i hi).2.2.1
    (who i hi ▸ (place i hi).1) (who i hi ▸ (place i hi).2) (who i hi ▸ (ids i hi).2.1) (sg i hi)
  obtain ⟨ce, i₃⟩ := certificate_step hX hg hCC (v := f₄) hk hS fun i hi => ⟨(h₄ i hi).2.1, _, (ids i hi).2.1, (h₄ i hi).2.2⟩
  obtain ⟨ky, i₄, -, kp, kt⟩ := certificate_passes hX hg hk (hτ ▸ fit) nd i₃
  -- The session
  have ready : Ready O set P L u.S ck k (fun i => (f₃ i).1) fun i => (shareAt O grp u i).1 :=
    ⟨hk, hS, hS ▸ ht, fun i hi => ⟨_, (h₃ i hi).2.1, (m4 _ (mem_nats hi)).2.1⟩⟩
  have fresh : ∀ i ∈ u.S.val, (f₃ i).1.share.made.val = 0 ∧ (f₃ i).1.revealed.val = 0 ∧ sums (f₃ i).1.ledger = 0 ∧
      Rust.fixed 64 (f₃ i).1.share.secret.hedge.val = (shareAt O grp u i.val).2.2 := fun i hi => by
    obtain ⟨a, b, -, -, c⟩ := signer_fields (h₃ i hi).2.1
    obtain ⟨-, -, d, e, -, f⟩ := m4 _ (mem_nats hi)
    exact ⟨a.trans d, b.trans e, c.trans f, by rw [(h₃ i hi).2.2.2.2, (h₂ i hi).2.2.2, (h₁ i hi).2.2.2.2]⟩
  have run := signing (last := fun _ answered quiet signs => answered ∧ given quiet (signs ck)) (v := u.toRound) hX hR hg ready
    (fun i hi => ⟨(fresh i hi).1 ▸ hcap, (fresh i hi).2.1 ▸ hcap⟩) hc hl kp fun q _ _ fixes all _ e h => by
    have room : Room P 0 0 q.c := fun ζ => by
      rw [mul_zero, Pi.zero_apply, zero_add, zero_add, fixes.ball]
      exact (ShortLived.chargeBounds (O.h q.ct) ζ).2.trans (worst_le hB)
    have a := all fun i hi => by rw [(fresh i hi).2.1, (fresh i hi).2.2.1, Nat.zero_sub]; exact room
    exact ⟨a, join _ _ (fun Q => h a Q ck k.ledger hk (hl0 ▸ room)) fun c => e ▸ quiet c k _ q hS ready.2.2.1 fixes⟩
  subst hP
  exact ⟨f₄, fun i hi => (h₄ i hi).1, ce, i₃, ky, i₄, set, L, k, hg, ready, hl0, kp, kt.trans hτ, fresh, run⟩

/-- The group that a well-formed list gives, with the bounds of its row that an honest run needs. -/
theorem group_of {O : Oracles} {X : nilas.Ext} (hX : Runs X O) {x : Slice U8} (wf : ListGood (bytes x.val)) :
    ∃ grp, @list.Group.new X x (arr 32#usize O.domain) = ok (.Ok grp) ∧ RowFor grp.row (listOf (bytes x.val)).1.t ∧
      let P := paramsOf grp.row grp.list.t.val (pure 0) (pure 0)
      GroupIs O grp P (listOf (bytes x.val)).1 (listOf (bytes x.val)).2 ∧ 0 < P.cap ∧ 2402 ≤ P.B := by
  obtain ⟨r, e, h⟩ := spec_imp_exists ((claim.2.2.2.2.2.2 O).2.2.1.2.2 X x _ hX (fixed_arr 32#usize _))
  rcases r with grp | k
  swap; · exact absurd wf h.2
  obtain ⟨-, hr, hg⟩ := h
  obtain ⟨m, hm, row, -⟩ := id hr
  have hg := hg (pure 0) (pure 0)
  rw [← hg.2.2.2.2.2.1] at hg
  have : ∀ m ∈ ShortLived.rows, 0 < m.cap ∧ 2402 ≤ m.B := by decide
  obtain ⟨c, b⟩ := this m (List.mem_of_find?_eq_some hm)
  exact ⟨grp, e, hr, hg, c.trans_eq row.2.2.2.2.2.2.2.1.symm, b.trans_eq row.2.2.2.2.2.2.1.symm⟩

theorem honestSigns : HonestSigns := fun O X x u hX hR ⟨wf, h1, h2, h3, h4, h5, h6⟩ =>
  let ⟨grp, e, _, hg, c, b⟩ := group_of hX wf
  ⟨grp, e, played hX hR rfl hg wf.2 c b h1 h2 h3 h4 h5 h6 (A := False) (fun _ _ h _ => h) False.elim False.elim⟩
end Refine.Nilas.Signs
