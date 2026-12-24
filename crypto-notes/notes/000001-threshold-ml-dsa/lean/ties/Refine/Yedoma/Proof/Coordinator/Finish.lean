import Refine.Yedoma.Proof.Coordinator.Start
/-! # Spending and the signature follow their steps -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
open Refine.Mldsa (Poly rq vq vi ri)
variable [Engine] {x y : coordinator.Coordinator} {c : Yedoma.Coordinator}

omit [Engine] in
theorem flat_get (v : List Poly) (i j : ℕ) (hi : i < v.length) (hj : j < 256) : (flat v)[256 * i + j]! = (v[i]!.val[j]!).val := by
  induction v generalizing i with
  | nil => simp at hi
  | cons a v ih =>
    have ha : (nats a.val).length = 256 := by simp [nats]
    cases i with
    | zero =>
      simp only [flat, List.flatMap_cons, List.getElem!_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by omega)]
      simp [nats, hj]
    | succ i =>
      have := ih i (by simpa using hi)
      simp only [flat, List.flatMap_cons, List.getElem!_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by omega), ha, show 256 * (i + 1) + j - 256 = 256 * i + j by omega, this]
      simp
omit [Engine] in
theorem unflatten_spec (l : Slice U32) (z : Slice Poly) (hz : z.val.length = 5) (h : l.val.length = 1280) :
    give.unflatten l z ⦃ r => r.val.length = 5 ∧ ∀ i < 5, ∀ j < 256, r.val[i]!.val[j]! = l.val[256 * i + j]! ⦄ := by
  unfold give.unflatten give.unflatten_loop
  refine index_loop _ (fun k r => r.val.length = 5 ∧ ∀ i < k, ∀ j < 256, r.val[i]!.val[j]! = l.val[256 * i + j]!) _ _ _ _ (by simp)
    ⟨hz, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [give.unflatten_loop.body, e, bind_tc_ok]
    have : i.val < 5 := by scalar_tac
    step*
    · scalar_tac
    have ev : (a.from_slice s1).val = s1.val := by simp [Array.from_slice, show s1.val.length = 256 by scalar_tac]
    rw [index_mut_back_post, to_slice_mut_back_post, s2_post]
    refine ⟨_, rfl, by simpa using h1, fun k hk j hj => ?_⟩
    by_cases e : k = i.val
    · subst e
      simp [List.getElem!_eq_getElem?_getD, h1, this, ev, s1_post, List.slice, i1_post, i3_post, i2_post, Nat.mul_add, hj]
    · rw [← h2 k (by omega) j hj]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
  · rintro it it' s e hs
    simp only [give.unflatten_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa [hz] using hs⟩

omit [Engine] in
theorem assemble65 {key : mldsa.verify.PublicKey} {pk tr A} (hs : key.set = .MlDsa65) (hk : Mldsa.IsPublicOn (k := 6) (l := 5) key pk A tr)
    (c : Poly) (ct : Slice U8) (z w1 : Slice Poly) (sig : Slice U8) (hc : Mldsa.Red c) (h1 : 48 ≤ ct.val.length) (h2 : sig.val.length = 3309)
    (h3 : Mldsa.AllRed z.val 5) (h4 : 6 ≤ w1.val.length) :
    mldsa.verify.PublicKey.assemble_for key c ct z w1 sig ⦃ b r =>
      Mldsa.assembleOn Fips204.ml65 A (Mldsa.centre1 (rq c)) pk ((bytes ct.val).take 48) (vq z.val 5) (vi w1.val 6) =
        if b then some (bytes r.val) else none ⦄ := by
  obtain ⟨set, a, t, tr'⟩ := key
  cases hs
  refine spec_mono (Mldsa.assemble_for_spec ⟨.MlDsa65, a, t, tr'⟩ A c ct z w1 sig hk hc) fun ⟨b, r⟩ ⟨k1, _, k3⟩ => ?_
  have e1 : (Mldsa.par .MlDsa65).lambda / 4 = 48 := by decide
  have e2 : (Mldsa.par .MlDsa65).sigLen = 3309 := by decide
  dsimp only at k1 k3
  rw [e1] at k3
  rw [e1, e2] at k1
  cases b with
  | true => exact k3 rfl
  | false => exact Option.not_isSome_iff_eq_none.1 fun k => absurd (k1.2 ⟨h1, h2, h3, h4, k⟩) nofun
theorem verify65 (h : IsCoordinator x c) (mu : Array U8 64#usize) (sig : Slice U8) :
    mldsa.verify.PublicKey.verify_mu x.key mu sig ⦃ b =>
      (b = true ↔ Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used c.group.pk (bytes mu.val) (bytes sig.val) = some true) ⦄ := by
  obtain ⟨hg, hs, hk⟩ := h.key
  obtain ⟨-, p2, p3⟩ := pk_facts hg
  generalize x.key = key at hs hk
  obtain ⟨set, a, t, tr'⟩ := key
  cases hs
  exact Mldsa.verify_mu_spec _ mu sig ⟨hk.1, ⟨c.group.A, by rw [← p2] at p3; exact p3, hk.2.1⟩, hk.2.2.1, hk.2.2.2⟩

theorem signature_follows (hw : Words64) (h : IsCoordinator x c) (l : coordinator.Live) {σ} (e : Coordinator.signature c.group (.of l) = some σ) :
    x.signature l ⦃ s good => σ = if good then some (bytes s.val) else none ⦄ := by
  unfold coordinator.Coordinator.signature
  simp only [Coordinator.signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Live.of,
    Sign.Script.of, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨t, ht, rfl⟩, z, hz, _, hg, rfl⟩ := e
  have hg : Residues Common.q 1280 z ∧ Residues Common.q 256 (Sign.Try.of t).c := by
    by_contra k; simp [guard, k] at hg
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  step as ⟨t, ht⟩
  step with (((scriptFollows hw).2.2 l.script).2 _ seed_engine.relay.Relay.Insts.YedomaSignShown l.relay).1 z hz as ⟨v, hv⟩
  step as ⟨s1, back, hs1, hback⟩
  step with unflatten_spec v.deref s1 (by simp [hs1]) (by rw [deref_val, ← hg.1.1, ← hv]; simp [nats]) as ⟨s2, h1, h2⟩
  step with Mldsa.sig_len_spec as ⟨i, hi'⟩
  step as ⟨sig, hsig⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  rw [← ht] at hg ⊢
  have ez : s4.val = s2.val := by simp [hs4, hback, Array.from_slice, h1]
  have zv (i j) (hi : i < 5) (hj : j < 256) : (s4.val[i]!.val[j]!).val = z[256 * i + j]! := by
    have : 256 * i + j < v.val.length := by have := hg.1.1; rw [← hv] at this; simp only [nats, List.length_map] at this; omega
    rw [ez, h2 i hi j hj, ← hv]; simp [nats, this]
  have cv (j : ℕ) (hj : j < 256) : (t.c.val[j]!).val = (Sign.Try.of t).c[j]! := by simp [Sign.Try.of, nats, hj]
  have below {n} {l : List ℕ} (hl : Residues Common.q n l) (k) (hk : k < n) : l[k]! < Common.q := by
    rw [getElem!_pos l k (hl.1 ▸ hk)]; exact hl.2 _ (List.getElem_mem _)
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with assemble65 h.key.2.1 h.key.2.2 t.c s3 s4 s5 _ (fun j hj => by rw [cv j hj]; exact below hg.2 j hj) (by simp [hs3])
    (hsig ▸ show (List.replicate i.val 0#u8).length = 3309 by rw [List.length_replicate, hi']; decide : sig.val.length = 3309) ⟨by rw [ez, h1], fun i hi j hj => by rw [zv i j hi hj]; exact below hg.1 _ (by omega)⟩
    (by simp [hs5]) as ⟨made, s7, hm⟩
  have e1 : (polys 1 (Sign.Try.of t).c)[0] = rq t.c := Vector.ext fun j hj => by simp only [polys, rq, Vector.getElem_ofFn, cv j hj]; simp
  have e2 : polys 5 z = vq s4.val 5 := Vector.ext fun i hi => Vector.ext fun j hj => by
    simp only [polys, vq, rq, Vector.getElem_ofFn, zv i j hi hj]
  have e3 : (Vector.ofFn fun i : Fin 6 => Vector.ofFn fun j : Fin 256 => (((Sign.Try.of t).w1[256 * i.val + j.val]! : ℕ) : ℤ)) = vi s5.val 6 :=
    Vector.ext fun i hi => Vector.ext fun j hj => by
      simp only [vi, ri, Vector.getElem_ofFn, Sign.Try.of, hs5, Array.val_to_slice, flat_get t.w1.val i j (by simpa using hi) hj]
  have e4 : (Sign.Try.of t).cTilde = bytes s3.val := by simp [Sign.Try.of, hs3]
  rw [e1, e2, e4]
  erw [e3, hm]
  split
  · step with verify65 h as ⟨good, hgood⟩
    simp only [deref_val, vec_mk_val] at hgood
    simp only [Option.filter, Request.of, ← hgood, vec_mk_val]; simp
  · exact spec_of_eq rfl rfl

theorem spend_follows (hw : Words64) (h : IsCoordinator x c) (hl : Loose c.books) (l : coordinator.Live)
    (h1 : l.script.spend_gate → 0 < l.script.begun.val ∧ l.script.begun.val ≤ 32) (h2 : l.script.spend.val.length ≤ 16)
    (h3 : ∀ a ∈ nats l.script.spend.val, a < l.kept.val.length) :
    x.spend l ⦃ y l' => IsCoordinator { y with live := some l' } (c.spend (.of l)) ⦄ := by
  unfold coordinator.Coordinator.spend
  have ec : Used.of x.counts = c.books.counts := congrArg Books.counts h.books
  have b1 : x.counts.gates.val < 2 ^ 63 := by have := hl.2 c.books.counts.gates (by simp); rwa [← ec] at this
  have b2 : x.counts.bands.val < 2 ^ 63 := by have := hl.2 c.books.counts.bands (by simp); rwa [← ec] at this
  have b3 : x.counts.kept.val < 2 ^ 63 := by have := hl.2 c.books.counts.kept (by simp); rwa [← ec] at this
  have b4 : x.parts.val.length < 2 ^ 50 := by have := hl.1 c.books.parts.length (by simp); rw [← h.books] at this; simpa [Books.of] using this
  refine spec_bind (Pₘ := fun (y, b, i) => ∃ n : U64, y = { x with counts.gates := n } ∧ b = l.script.spend_gate ∧
    let more : Bool := l.script.spend_gate ∧ ¬ l.spent.val.testBit (l.script.begun.val - 1)
    n.val = x.counts.gates.val + more.toNat ∧ i = if more then l.spent ||| word32 (2 ^ (l.script.begun.val - 1)) else l.spent) ?_ ?_
  · split
    · next hs =>
      obtain ⟨k1, k2⟩ := h1 hs
      have gate := ((scriptFollows hw).2.2 l.script).1 k1
      step with gate as ⟨g, hg⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb : i3 = 0#u32 ↔ ¬ l.spent.val.testBit (l.script.begun.val - 1) := by
        rw [← hg, Nat.testBit, ← hi2, Nat.and_comm, UScalar.eq_equiv, hi3]; simp
      refine spec_bind (Pₘ := fun (y, i) => ∃ n : U64, y = { x with counts.gates := n } ∧ n.val = x.counts.gates.val + (decide (i3 = 0#u32)).toNat ∧
        i = if i3 = 0#u32 then l.spent ||| word32 (2 ^ g.val) else l.spent) ?_ ?_
      · split
        · next h0 =>
          step with gate as ⟨g', hg'⟩
          step as ⟨i6, hi6⟩
          step as ⟨i7, hi7⟩
          step as ⟨i8, hi8⟩
          refine ⟨i8, rfl, by simp [hi8, h0], ?_⟩
          have : i6 = word32 (2 ^ g.val) := by
            have : 2 ^ g.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
            rw [UScalar.eq_equiv, word32_val this, hi6, hg', ← hg, Nat.shiftLeft_eq, U32.size_eq]; simpa using this
          rw [← this, UScalar.eq_equiv, hi7]
        · next h0 => exact spec_of_eq rfl ⟨_, rfl, by simp [h0], rfl⟩
      · rintro ⟨y, i⟩ ⟨n, rfl, hn, rfl⟩
        exact spec_of_eq rfl ⟨n, rfl, hs.symm, by simp [hs, hn, hb], by simp [hs, hb, hg]⟩
    · next hs => exact spec_of_eq rfl ⟨_, rfl, by simpa using hs, by simp [hs]⟩
  · rintro ⟨y, b, i⟩ ⟨n, rfl, rfl, hn, rfl⟩
    have st : sign.Stage.Insts.CoreCmpPartialEqStage.eq l.script.stage .Band ⦃ b => b = decide (Sign.Stage.of l.script.stage = .band) ⦄ := by
      unfold sign.Stage.Insts.CoreCmpPartialEqStage.eq
      cases l.script.stage <;> simp [Sign.Stage.of, read_discriminant, sign.Stage.read_discriminant]
    simp only
    step with st as ⟨b1, hb1⟩
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = b1.toNat := by cases b1 <;> simp [hi1]
    step with U64.add_spec (x := x.counts.bands) (y := i1) (by rw [hi1']; cases b1 <;> simp [U64.max_eq] <;> omega) as ⟨i2, hi2⟩
    have hy : IsCoordinator { x with counts := { x.counts with gates := n, bands := i2 } }
        { c with books.counts := { c.books.counts with gates := n.val, bands := i2.val } } :=
      ⟨h.key, h.fixed, by rw [← h.books]; rfl, h.work, h.live⟩
    step with spend_loop_spec { x with counts := { x.counts with gates := n, bands := i2 } } l.kept l.script.spend l.script.spend.len (by simp) h2 (fun a ha => h3 _ (List.mem_map_of_mem ha)) b4 b3 as ⟨y, hy'⟩
    have := holds_of hy hy'
    rw [hy.books] at this
    refine ⟨this.key, this.fixed, this.books.trans ?_, this.work, rfl⟩
    simp only [Coordinator.spend, hn, hi2, hi1', hb1, ← ec]
    rfl

theorem with_live (h : IsCoordinator x c) (l : coordinator.Live) : IsCoordinator { x with live := some l } { c with live := some (.of l) } :=
  ⟨h.key, h.fixed, h.books, h.work, rfl⟩
theorem finish_follows (hw : Words64) (h : IsCoordinator x c) (hsm : c.books.Small) (l : coordinator.Live)
    (ht : l.request.attempts.val.length ≤ 16 ∧ l.request.gates.val.length ≤ 2 ∧ l.kept.val.length ≤ 16) :
    Follows (coordinator.Coordinator.finish { x with live := some l }) (Coordinator.finish (.of l) c) (Matches (Turn.of · = ·)) IsCoordinator := by
  rintro r t e
  simp only [Coordinator.finish, get_bind, reply_bind, set_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨σ, hσ, rfl, rfl⟩ := e
  unfold coordinator.Coordinator.finish
  dsimp only
  step with signature_follows hw (with_live h l) l hσ as ⟨s, good, hs⟩
  have ec : Used.of x.counts = c.books.counts := congrArg Books.counts h.books
  have b1 : x.counts.released.val < 2 ^ 62 := by have := hsm.2 c.books.counts.released (by simp); rwa [← ec] at this
  step with U64.add_spec (x := x.counts.released) (y := 1#u64) (by simp [U64.max_eq]; omega) as ⟨i, hi⟩
  have hy : IsCoordinator { x with live := some l, counts.released := i }
      { c with live := some (.of l), books.counts.released := c.books.counts.released + 1 } :=
    ⟨h.key, h.fixed, by rw [← h.books]; simp [Books.of, Used.of, hi], h.work, rfl⟩
  step with close_follows hw hy (¬ good) ⟨(loose_of_small hsm).1, by
      have := hsm.2; simp only [List.forall_mem_cons] at this ⊢; simp; omega⟩
    (by rintro _ ⟨⟩; simpa [Live.of, Request.of] using ht) as ⟨y, hy'⟩
  subst hs
  cases good
  · replace hy' : IsCoordinator y (Coordinator.close _ true) := hy'
    exact spec_of_eq rfl ⟨rfl, hy'.key, hy'.fixed, by simp [← hy'.books, Books.of], hy'.work, hy'.live⟩
  · replace hy' : IsCoordinator y (Coordinator.close _ false) := hy'
    exact spec_of_eq rfl ⟨rfl, hy'.key, hy'.fixed, by simp [← hy'.books, Books.of], hy'.work, hy'.live⟩

end Refine.Yedoma.Proof.Coordinator
