import Refine.RangeKeys.Proof.SignerBase
/-! # Rounds 1 and 2 of signing -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
variable {O : Oracles} {g : Group} {grp : shape.Group} {x : signer.Signer}

theorem open_spec [X : Ext] (U : Under X O grp g) (x : signer.Signer) (hx : Own g x.session.group (SignerGood g x))
    (req : Slice U8) : signer.Signer.open x grp req ⦃ r y => Does g («open» O g (bytes req.val)) x r y ⦄ := by
  have big := usize_big
  unfold signer.Signer.open
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    have h1 : (signerOf x).session.on g = .error k := hr
    exact (spec_ok _).2 (refuses (by simp only [«open», step_bind, step_get, step_need, h1]) hx)
  have h1 : (signerOf x).session.on g = .ok () := hr.1
  have hg := hx hr.2
  simp only [branch_ok, bind_tc_ok]
  step with index_spec as ⟨r1, h2⟩
  rcases r1 with v | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (refuses (by simp only [«open», step_bind, step_get, step_need, h1, h2]) hx)
  obtain ⟨h2, h4, h5⟩ := h2
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s, hs, hsl⟩
  step with hold_spec U x hg v s as ⟨r2, y, hr2, hy, hgy, hns, hlen, hvl⟩
  rw [show bytes s.val = (bytes req.val).drop 4 by simp [hs, bytes_drop]] at hr2 hy
  rcases h3 : hold O g v.val ((bytes req.val).drop 4) (signerOf x) with ⟨r3, Y⟩
  rw [h3] at hr2 hy
  obtain rfl : signerOf y = Y := hy
  rcases r2 with u2 | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    obtain rfl : r3 = .error k := hr2
    exact (spec_ok _).2 (refuses (by simp only [«open», step_bind, step_get, step_need, h1, h2, h3]) fun _ => hgy)
  obtain rfl : r3 = .ok () := hr2.1
  have hv : v.val < y.nonces.val.length := hlen ▸ hvl _ rfl
  simp only [branch_ok, bind_tc_ok]
  step as ⟨n, hn⟩
  obtain ⟨⟨-, o2, -, -⟩, -, r2⟩ := nonce_ok_of hgy hv
  rw [← hn] at o2 r2
  have ho : n.openings.val.length ≤ 17 * 43 := by
    have := (group_sizes U.group.ok).2.2.2.2.1
    simp only [nonceOf, fq_length] at o2; omega
  step with put_values_spec (alloc.vec.Vec.new U8) n.openings.deref (by rwa [deref_val]) (by simp [packedLen]; omega)
    as ⟨reply, hrep⟩
  refine does_of (by simp only [«open», step_bind, step_get, step_need, step_pure, h1, h2, h3]; rfl) ⟨?_, trivial⟩ rfl fun _ => hgy
  show _ = Except.ok (bytes reply.val)
  rw [hrep, nonces_get y hv, ← hn]
  simp [nonceOf]

theorem echo_spec [X : Ext] (U : Under X O grp g) (x : signer.Signer) (hx : Own g x.session.group (SignerGood g x))
    (req ctx M : Slice U8) (u : Usize) (hM : M.val.length < 2 ^ 61) : signer.Signer.echo x grp req u ctx M ⦃ r y =>
      Does g (echo O g (bytes req.val) u.val (bytes ctx.val) (bytes M.val)) x r y ⦄ := by
  have big := usize_big
  have hX := U.runs
  have hw := U.wide
  obtain ⟨-, -, -, -, -, b1, b2, -⟩ := group_sizes U.group.ok
  unfold signer.Signer.echo
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with _ | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    have h1 : (signerOf x).session.on g = .error k := hr
    exact (spec_ok _).2 (refuses (by simp only [echo, h1]; rfl) hx)
  have h1 : (signerOf x).session.on g = .ok () := hr.1
  have hg := hx hr.2
  simp only [branch_ok, bind_tc_ok]
  step with index_spec as ⟨r1, h2⟩
  rcases r1 with v | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2]; rfl) hx)
  obtain ⟨h2, h4, h5⟩ := h2
  simp only [branch_ok, bind_tc_ok]
  step with nonce_body_len_spec U.group as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  split
  · have c : (bytes req.val).length ≠ 4 + 192 * g.b := by rw [bytes_length]; scalar_tac
    exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_pos c]) hx)
  have c1 : ¬ (bytes req.val).length ≠ 4 + 192 * g.b := by rw [bytes_length]; scalar_tac
  have l1 : req.val.length = 4 + 192 * g.b := by scalar_tac
  split
  · have c : v.val ≠ u.val ∨ (signerOf x).nonces.length ≤ v.val := .inl (by scalar_tac)
    exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_pos c]) hx)
  have e2 : v.val = u.val := by scalar_tac
  step with stage_spec as ⟨r2, h3⟩
  rcases r2 with st | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    have h3 : (signerOf x).stage v.val = .error k := h3
    have c : ¬ v.val < (signerOf x).nonces.length := fun c => by simp only [Signer.stage, if_pos c] at h3; cases h3
    obtain rfl : k = .Index := by simp only [Signer.stage, if_neg c] at h3; exact (Except.error.inj h3).symm
    have c : v.val ≠ u.val ∨ (signerOf x).nonces.length ≤ v.val := .inr (by omega)
    exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_pos c]) hx)
  obtain ⟨h3, hv⟩ := h3
  have c2 : ¬ (v.val ≠ u.val ∨ (signerOf x).nonces.length ≤ v.val) := by simp [e2 ▸ hv, e2]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s, hs, hsl⟩
  have hs' : bytes s.val = (bytes req.val).drop 4 := by simp [hs, bytes_drop]
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hget : (signerOf x).nonces[v.val]! = nonceOf n := by rw [nonces_get x hv, hn]
  obtain rfl : n.stage = st := by
    simp only [Signer.stage, if_pos (show v.val < (signerOf x).nonces.length by simpa using hv), hget] at h3
    exact Except.ok.inj h3
  step as ⟨b, hb⟩
  rw [to_slice_val, to_slice_val, ha, hs'] at hb
  split
  swap
  · have c : short O "range-keys/mark" ((bytes req.val).drop 4) ≠ (nonceOf n).mark := fun e => ‹¬ b = true› (hb.2 e)
    exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_neg c2, hget, if_pos c]) hx)
  have c3 : ¬ short O "range-keys/mark" ((bytes req.val).drop 4) ≠ (nonceOf n).mark := fun e => e (hb.1 ‹_›)
  step as ⟨o, ho⟩
  rcases o with _ | mu
  · have c : 255 < (bytes ctx.val).length := by by_contra c; simp_all
    exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_neg c2, hget, if_neg c3, if_pos c]) hx)
  have c4 : ¬ 255 < (bytes ctx.val).length := fun c => by rw [if_pos (by simpa using c)] at ho; cases ho
  have hmu : take 64 (O.h ((signerOf x).tr ++ Nilas.formatted (bytes ctx.val) (bytes M.val))) = bytes mu.val := by
    rw [if_neg (by simpa using c4)] at ho; exact (Option.some.inj ho).symm
  dsimp only
  step with label_request_spec hX x.plan mu req hw (by omega) as ⟨d, hd⟩
  have hd' : dig O "range-keys/request" ((signerOf x).plan ++ bytes mu.val ++ bytes req.val) = bytes d.val := hd.symm
  simp only [stage_eq, bind_tc_ok]
  have hk := links_ok_of hg
  split
  · have c : (nonceOf n).stage = .Fresh := of_decide_eq_true ‹_›
    step as ⟨n1, k1, hn1, hk1⟩
    step as ⟨n2, k2, hn2, hk2⟩
    · simpa [hk1] using hv
    step as ⟨n3, k3, hn3, hk3⟩
    · simpa [hk2, hk1] using hv
    step as ⟨s3, hs3, hsl3⟩
    step as ⟨v2, hv2⟩
    step as ⟨n4, k4, hn4, hk4⟩
    · simpa [hk3, hk2, hk1] using hv
    step with links_echo_spec U _ hk as ⟨v4, hv4⟩
    let e : signer.Nonce := { n with stage := .Echoed, request := d, mu := mu, sum := v2 }
    have hset : (k4 { n4 with sum := v2 }).val = x.nonces.val.set v.val e := by
      simp [hk4, hn4, hk3, hn3, hk2, hn2, hk1, hn1, e, hn]
    have hsum : bytes v2.val = (bytes req.val).drop 4 := by simp [hv2, hs3, bytes_drop]
    obtain ⟨⟨o1, o2, o3, -⟩, r1, r2⟩ := nonce_ok_of hg hv
    rw [← hn] at o1 o2 o3 r1 r2
    refine does_of (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_neg c2, hget, if_neg c3, if_neg c4, Pure.pure,
      Except.pure, hmu, hd', if_pos c]; rfl) ⟨congrArg _ hv4.symm, trivial⟩ ?_ fun _ => good_set hg e
        ⟨⟨o1, o2, fun _ => o3 (by rw [c]; simp), fun _ => ?_⟩, r1, r2⟩ _ hset
    · rw [put_eq x v.val e _ hset, ← hsum]; rfl
    · show (bytes v2.val).length = _
      rw [hsum]; simp [l1]
  · have c : ¬ (nonceOf n).stage = .Fresh := fun e => ‹¬ decide _ = true› (decide_eq_true e)
    step as ⟨n1, hn1⟩
    step as ⟨b2, hb2⟩
    rw [to_slice_val, to_slice_val, hn1, ← hn] at hb2
    split
    · have c5 : ¬ bytes d.val ≠ (nonceOf n).request := fun e => e (hb2.1 ‹_›)
      step with links_echo_spec U _ hk as ⟨v4, hv4⟩
      exact does_of (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_neg c2, hget, if_neg c3, if_neg c4, Pure.pure,
        Except.pure, hmu, hd', if_neg c, if_neg c5]; rfl) ⟨congrArg _ hv4.symm, trivial⟩ rfl hx
    · have c5 : bytes d.val ≠ (nonceOf n).request := fun e => ‹¬ b2 = true› (hb2.2 e)
      exact (spec_ok _).2 (refuses (by simp only [echo, h1, h2, Bind.bind, Except.bind, if_neg c1, if_neg c2, hget, if_neg c3,
        if_neg c4, Pure.pure, Except.pure, hmu, hd', if_neg c, if_pos c5]) hx)

end Refine.RangeKeys
