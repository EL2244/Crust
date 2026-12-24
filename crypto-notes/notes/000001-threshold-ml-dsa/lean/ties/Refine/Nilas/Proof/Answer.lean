import Refine.Nilas.Proof.Reveal
import Refine.Nilas.Proof.List
/-! # Answer, and nonces of another key or place (party.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Refine.Flurry

/-- What Answer does, in the crate's own values. -/
theorem answer_cases (X : nilas.Ext) (O : Oracles) (A : Mat) (x : party.Signer) (grp : list.Group) (bd : party.Bound)
    (request : Slice U8) (hl : grp.list.hash = x.share.list) (hρ : grp.basis.rho = x.share.rho)
    (hT : x.share.signers.val.length ≤ 128) (hp : x.share.place.val < x.share.signers.val.length) (hrow : RowOk grp.row)
    (hcol : Within q 6 grp.basis.column.val) (hA : modQ 6 grp.basis.column.val = ShortLived.column A)
    (hcap : x.revealed.val ≤ grp.row.cap.val) (hled : ∀ j, sums x.ledger j ≤ grp.row.budget.val * 2 ^ 32)
    (hs : Small (2 ^ 24) 5 x.share.secret.s1.val)
    (hown : bd.kid = x.share.kid ∧ bd.place = x.share.place → Runs X O ∧
      bd.digests.val.length = 64 * x.share.signers.val.length ∧ Within (2 ^ grp.row.w_bits.val) 6 bd.sum.val ∧
      Small (2 ^ 24) 5 bd.y.val) {T : ℕ} (eT : T = x.share.signers.val.length) {γ : Fin 128 → ZMod 512}
    (eg : γ = words (O.g (label "nilas/spin")
      (bytes x.share.kid.val ++ bytes bd.mu.val ++ bytes bd.salt.val ++ bytes bd.digests.val)))
    {s : ℕ → ℕ → Fin 256} (es : s = fun j => O.g (label "nilas/nonce")
      (stemOf (bytes x.share.kid.val) (nats x.share.signers.val)[j]! (((bytes request.val).drop (48 * j)).take 48)))
    {c : Fin 256 → ℤ} (ec : c = sampleInBall (O.h (take 48 (O.h (bytes bd.mu.val ++ w1Encode (ShortLived.steered
      grp.row.radius.val A (ShortLived.dec (modB grp.row.w_bits.val 6 bd.sum.val -
        ∑ j ∈ Finset.range T, rot (Nilas.turn γ j) (padOf grp.row.w_bits.val (s j)))))))))) :
    @party.Signer.answer X x grp bd request ⦃ out =>
      if request.val.length ≠ 48 * T then out = (.Err .Malformed, x)
      else if ¬ (bd.kid = x.share.kid ∧ bd.place = x.share.place ∧ x.answered.val < x.revealed.val) then
        out = (.Err .OwnCommitment, x)
      else if ¬ ∀ j < T, fix 64 (first (s j) 64) = fix 64 ((bytes bd.digests.val).drop (64 * j)) then
        out = (.Err .Opening, x)
      else if ¬ ∀ j, sums x.ledger j + ShortLived.worst * (x.revealed.val - x.answered.val - 1) + ShortLived.charge c j ≤
          grp.row.budget.val * 2 ^ 32 then ∃ l, out = (.Err .Budget, { x with ledger := l }) ∧ sums l = sums x.ledger
      else ∃ (reply : alloc.vec.Vec U8) (i : U32) (l : ledger.Ledger),
        out = (.Ok reply, { x with answered := i, ledger := l }) ∧ i.val = x.answered.val + 1 ∧
        sums l = sums x.ledger + ShortLived.charge c ∧ bytes reply.val = responseBytes grp.row.z_bits.val
          (rot (Nilas.turn γ x.share.place.val) (intVec 5 bd.y.val) + scale c (intVec 5 x.share.secret.s1.val)) ⦄ := by
  have big := usize_big
  subst eT
  obtain ⟨b1, b2, z1, z2, hB, hC, hR, -⟩ := hrow
  unfold party.Signer.answer
  rw [array_ne, bind_tc_ok, if_neg (by simp [hl]), array_ne, bind_tc_ok, if_neg (by simp [hρ])]
  dsimp only
  step as ⟨i1, hi1⟩
  rw [vec_len_val] at hi1
  by_cases y1 : request.val.length = 48 * x.share.signers.val.length
  swap
  · rw [if_pos (by scalar_tac), spec_ok, if_pos y1]
  rw [if_neg (by scalar_tac)]
  have n1 := not_not.2 y1
  apply spec_bind (owns_spec x bd.kid bd.place)
  intro b2' hb2
  by_cases y2 : b2' = true
  swap
  · rw [if_neg y2, spec_ok, if_neg n1, if_pos fun h => y2 (hb2.2 ⟨h.1, h.2.1⟩)]
  rw [if_pos y2]
  by_cases y3 : x.answered ≥ x.revealed
  · rw [if_pos y3, spec_ok, if_neg n1, if_pos fun h => by scalar_tac]
  rw [if_neg y3]
  have lt : x.answered.val < x.revealed.val := by scalar_tac
  have n2 := not_not.2 (And.intro (hb2.1 y2).1 (And.intro (hb2.1 y2).2 lt))
  obtain ⟨hX, hd, hw, hy⟩ := hown (hb2.1 y2)
  simp only [lift, bind_tc_ok]
  apply spec_bind (spins_spec hX _ _ _ _ _ (by rw [deref_val]; omega))
  rintro g ⟨gl, gv⟩
  rw [deref_val, hd, Nat.mul_div_cancel_left _ (by norm_num)] at gl
  rw [deref_val, hd, Nat.mul_div_cancel_left _ (by norm_num), to_slice_val, spin_label, ← eg] at gv
  apply spec_bind (open_sum_bits_spec vectors hX _ _ _ request x.share.kid _ bd.sum grp.row.w_bits
    (by simpa using hd) (by simpa using y1) (by simpa using gl) ?_ b1 b2 hw)
  swap
  · intro u hu
    rw [deref_val] at hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    have := (gv j (gl ▸ hj)).1
    rwa [getElem!_pos] at this
  intro op hop
  simp only [deref_val, to_slice_val, nonce_label] at hop
  simp only [← congrFun es] at hop
  obtain ⟨o1, o2⟩ := hop
  cases op with
  | none => dsimp only; rw [spec_ok, if_neg n1, if_neg n2, if_pos fun h => by simpa using o1.2 h]
  | some v =>
  have n3 := not_not.2 (o1.1 rfl)
  obtain ⟨v1, v2⟩ := o2 v rfl
  have turns : ∀ f : ℕ → Pad grp.row.w_bits.val, turnedBy x.share.signers.val.length (fun j => (nats g.val)[j]!) f =
      ∑ j ∈ Finset.range x.share.signers.val.length, rot (Nilas.turn γ j) (f j) := fun f =>
    Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.1 hj
      beta_reduce
      rw [← (gv j hj).2, getElem!_pos (nats g.val) j (by simpa [gl] using hj), getElem!_pos g.val j (by omega)]
      simp [nats]
  rw [turns] at v2
  dsimp only
  apply spec_bind (dec_vector_spec v _ b2 v1)
  rintro w ⟨w1, w2⟩
  apply spec_bind (new_spec hX w _ _ bd.mu A w1 hcol hA hR)
  rintro ch ⟨-, -, -, -, c1, c2, c3⟩
  rw [w2, v2] at c2 c3
  have c2' : signs ch.c = c := by rw [c2, ec]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = x.revealed.val - x.answered.val - 1 := by scalar_tac
  apply spec_bind (spend_spec x.ledger ch.c i3 grp.row.budget hB (by omega) hled)
  rintro ⟨b3, l⟩ ⟨l1, l2⟩
  dsimp only at l1 l2
  rw [fits_iff, c2', e3] at l1
  rw [c2', charge_eq] at l2
  simp only [uncurry_apply_pair]
  by_cases y4 : b3 = true
  swap
  · rw [if_neg y4] at l2
    rw [if_neg y4, spec_ok, if_neg n1, if_neg n2, if_neg n3, if_pos fun h => y4 (l1.2 h)]
    exact ⟨l, rfl, l2⟩
  rw [if_pos y4] at l2
  rw [if_pos y4]
  step as ⟨i4, hi4⟩
  apply spec_bind (answer_loop_spec _ _ bd.y g ch.c _ _ (by omega) (gv _ hp).1 hy c1 c3 hs)
  rintro ⟨s6, z⟩ ⟨rfl, hz⟩
  simp only [uncurry_apply_pair]
  apply spec_bind (packed_len_spec _ _ z1 (by rw [L_val]; simp; omega))
  intro room _
  apply spec_bind (put_response_spec _ z _ z1 z2 (by simp [alloc.vec.Vec.with_capacity]; omega))
  intro reply hr
  rw [spec_ok, if_neg n1, if_neg n2, if_neg n3, if_neg (not_not.2 (l1.1 y4))]
  refine ⟨reply, i4, l, rfl, hi4, l2, ?_⟩
  rw [hr, packedZ_response, hz, (gv _ hp).2, ec]
  simp [alloc.vec.Vec.with_capacity]

/-- The answers of G on the openings of a request, one for each signer. -/
theorem opened_nonces (O : Oracles) (set b : ℕ) (kid : Dig) (S : List ℕ) (y : Bytes) (hy : y.length = 48 * S.length) :
    (S.zip ((List.range S.length).map fun j => fix 48 ((y.drop (48 * j)).take 48))).map
      (fun x => (ans O set b (.nonce kid x.1 x.2) : Dig × Pad b)) = (List.range S.length).map fun j =>
      let s := O.g (label "nilas/nonce") (stemOf (List.ofFn kid) S[j]! ((y.drop (48 * j)).take 48))
      (fix 64 (first s 64), padOf b s) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < S.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range, ans, stemOf, getElem!_pos S j hj]
  rw [ofFn_fix 48 _ (by simp; omega)]

theorem turned_range {S : Type} [CommRing S] (g : Fin 128 → ZMod 512) (T : ℕ) (f : ℕ → Vec 6 S) :
    Nilas.turned g ((List.range T).map f) = ∑ j ∈ Finset.range T, rot (Nilas.turn g j) (f j) := by
  rw [turned_eq, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

/-- The model's Answer, case by case. -/
theorem eval_answer {P : Nilas.Params} (a : Rho × Mat) (f : (x : Nilas.Point Bytes P.b) → x.Ans) {n : ℕ}
    {ops : List Seed} {r : Nilas.Run Bytes P.b} {o : Nilas.Opened} {y : Pair} {op : Seed} {cm : Dig}
    {β : Nilas.Binding P.b} (ho : r.opened = some o) (he : r.nonces n = some ⟨y, op, cm, some β⟩) (hl : ops.length = P.T)
    {got : List (Dig × Pad P.b)} (hg : (o.S.zip ops).map (fun x => (f (.nonce o.kid x.1 x.2) : Dig × Pad P.b)) = got)
    {c : Fin 256 → ℤ} (hc : c = sampleInBall (f (.h (take 48 (f (.h (β.mu ++ w1Encode (ShortLived.steered P.R a.2
      (ShortLived.dec (β.sum - Nilas.turned β.g (got.map (·.2))))))))))))
    {r' : Nilas.Run Bytes P.b}
    (hr : r' = { r with nonces := Function.update r.nonces n none, spent := ⟨y, op, cm, some β⟩ :: r.spent }) :
    let fits := ∀ j, r.ledger j + ShortLived.worst * (r.count - r.answered - 1) + ShortLived.charge c j ≤ P.B * 2 ^ 32
    let v := eval f (Nilas.answer P a n ops r)
    (¬ r.answered < r.count → v = some (.error .ownCommitment, r)) ∧ (r.answered < r.count →
      (got.map (·.1) ≠ β.ds → v = some (.error .opening, r')) ∧ (got.map (·.1) = β.ds →
        (¬ fits → v = some (.error .budget, r')) ∧ (fits → v = some (.ok (rot (Nilas.turn β.g (r.place o.S)) y.1 +
          scale c (rot (Nilas.turn o.r (r.place o.S)) r.s.1)),
          { r' with ledger := fun j => r.ledger j + ShortLived.charge c j, answered := r.answered + 1 })))) := by
  have run := eval_mapM f (o.S.zip ops) (fun x => Nilas.G (.nonce o.kid x.1 x.2))
    (fun x => (f (.nonce o.kid x.1 x.2) : Dig × Pad P.b)) fun _ _ => rfl
  rw [hg] at run
  subst hr
  dsimp only
  unfold Nilas.answer
  rw [ho, he]
  dsimp only
  rw [if_neg (not_not.2 hl)]
  refine ⟨fun h => by rw [if_pos h, eval_pure], fun h => ?_⟩
  rw [if_neg (not_not.2 h), eval_bind, run, Option.bind_some]
  refine ⟨fun h => by rw [if_pos h, eval_pure], fun h => ?_⟩
  rw [if_neg (not_not.2 h), eval_bind]
  generalize ShortLived.steered P.R a.2 _ = w1 at hc ⊢
  have e : eval f (challengeOf Nilas.hashH β.mu w1) = some (take 48 (f (.h (β.mu ++ w1Encode w1))), c) := by
    unfold challengeOf
    rw [hc]
    generalize β.mu ++ w1Encode w1 = z
    rfl
  rw [e, Option.bind_some]
  exact ⟨fun h => by rw [if_pos h, eval_pure], fun h => by rw [if_neg (not_not.2 h), eval_pure]; rfl⟩

theorem answers (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Answers O set P L := by
  intro X grp x r bd n e o request hX hg hx ho he hn
  obtain ⟨o', t, ho', ht, hs, htr, hc, ha, hac, hcc, hl, hB⟩ := id hx
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := share_fits hg hs
  obtain ⟨nk, np, ny, ns, β, eb, bm, bs, bl, bds, bw, bu, bg⟩ := hn
  obtain ⟨sb, sl, sρ, sS, sT, sp, sp', sk, sr, s1, s2, sm, smc, sn⟩ := hs
  have own : bd.kid = x.share.kid ∧ bd.place = x.share.place :=
    ⟨Std.Array.ext _ _ ((fixed_inj (n := 64) (by simp) (by simp)).1 (nk.trans sk.symm)), UScalar.eq_of_val_eq np⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, pc, pB, pb, pR, hrow, -, -, hcol, hA⟩ := hg
  obtain ⟨T, cap, B, b, R, sh, nl⟩ := P
  obtain ⟨y, op, cm, bound⟩ := e
  dsimp only at *
  rw [← f3] at f4 f5 f6
  subst pb pc pB pR f5 eb
  have gone (k : ℕ) (hk : r.made ≤ k) : Function.update r.nonces n none k = none := by
    by_cases c : k = n
    · rw [c, Function.update_self]
    · rw [Function.update_of_ne c]; exact sn k hk
  have lS : o'.S.length = x.share.signers.val.length := by rw [← sS, nats_length]
  have kid : List.ofFn o'.kid = bytes x.share.kid.val := by rw [← sk, ofFn_fixed _ _ (by simp)]
  have mu : β.mu = bytes bd.mu.val := by rw [← bm, ofFn_fixed _ _ (by simp)]
  have spin : β.g = words (O.g (label "nilas/spin")
      (bytes x.share.kid.val ++ bytes bd.mu.val ++ bytes bd.salt.val ++ bytes bd.digests.val)) := by
    rw [bg, ← kid, ← mu, ← bs, ← bds]
    simp only [ans]
    rw [joined_digestsOf _ _ (by simp [bl]), ofFn_fixed _ _ (by simp), List.take_of_length_le (by simp [bl])]
  obtain ⟨s, es⟩ : ∃ s : ℕ → ℕ → Fin 256, s = fun j => O.g (label "nilas/nonce") (stemOf (bytes x.share.kid.val)
    (nats x.share.signers.val)[j]! (((bytes request.val).drop (48 * j)).take 48)) := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, c = sampleInBall (O.h (take 48 (O.h (bytes bd.mu.val ++ w1Encode (ShortLived.steered
    grp.row.radius.val (aOf O).2 (ShortLived.dec (modB grp.row.w_bits.val 6 bd.sum.val - ∑ j ∈ Finset.range
      x.share.signers.val.length, rot (Nilas.turn β.g j) (padOf grp.row.w_bits.val (s j))))))))) := ⟨_, rfl⟩
  refine spec_mono (answer_cases X O (aOf O).2 x grp bd request f1 f2 f4 f6 hrow hcol hA (hc ▸ hcc) (hl ▸ hB) s2
    (fun _ => ⟨hX, bl, bw, ns⟩) rfl spin es ec) fun out h => ?_
  unfold openingsOf
  rw [bytes_length]
  by_cases c1 : request.val.length = 48 * x.share.signers.val.length
  swap
  · rw [if_pos c1] at h; rw [if_neg c1]; subst h; exact ⟨rfl, rfl, hx⟩
  rw [if_neg (not_not.2 c1), hc, ha, hl] at h
  rw [if_pos c1]
  have got := opened_nonces O set grp.row.w_bits.val o'.kid o'.S (bytes request.val) (by simp [lS, c1])
  rw [lS, kid] at got
  simp only [← sS, ← congrFun es] at got
  rw [sS] at got
  obtain ⟨m1, m2⟩ := eval_answer (P := ⟨x.share.signers.val.length, grp.row.cap.val, grp.row.budget.val, grp.row.w_bits.val,
    grp.row.radius.val, sh, nl⟩) (aOf O) (ans O set grp.row.w_bits.val) ho he (by simp) got (c := c)
    (by rw [ec, ans_h, ans_h, List.map_map, turned_range, mu, bu]; rfl) rfl
  dsimp only
  by_cases c2 : r.answered < r.count
  swap
  · rw [if_pos fun k => c2 k.2.2] at h
    subst h
    rw [m1 c2]
    exact ⟨rfl, rfl, hx⟩
  rw [if_neg (not_not.2 ⟨own.1, own.2, c2⟩)] at h
  obtain ⟨m3, m4⟩ := m2 c2
  have same : (((List.range x.share.signers.val.length).map fun j =>
      ((fix 64 (first (s j) 64), padOf grp.row.w_bits.val (s j)) : Dig × Pad grp.row.w_bits.val)).map (·.1) = β.ds) ↔
      ∀ j < x.share.signers.val.length, fix 64 (first (s j) 64) = fix 64 ((bytes bd.digests.val).drop (64 * j)) := by
    rw [← bds, digestsOf, List.map_map, List.map_inj_left]
    simp only [List.mem_range, fix_take, Function.comp_def]
  have share := And.intro sb (And.intro sl (And.intro sρ (And.intro sS (And.intro sT (And.intro sp (And.intro sp'
    (And.intro sk (And.intro sr (And.intro s1 (And.intro s2 (And.intro sm (And.intro smc gone))))))))))))
  by_cases c3 : ∀ j < x.share.signers.val.length, fix 64 (first (s j) 64) = fix 64 ((bytes bd.digests.val).drop (64 * j))
  swap
  · rw [if_pos c3] at h
    subst h
    rw [m3 fun k => c3 (same.1 k)]
    exact ⟨rfl, rfl, o', t, ho, ht, share, htr, hc, ha, hac, hcc, hl, hB⟩
  rw [if_neg (not_not.2 c3)] at h
  obtain ⟨m5, m6⟩ := m4 (same.2 c3)
  by_cases c4 : ∀ j, r.ledger j + ShortLived.worst * (r.count - r.answered - 1) + ShortLived.charge c j ≤
    grp.row.budget.val * 2 ^ 32
  swap
  · rw [if_pos c4] at h
    obtain ⟨l, rfl, el⟩ := h
    rw [m5 c4]
    exact ⟨rfl, rfl, o', t, ho, ht, share, htr, hc, ha, hac, hcc, el, hB⟩
  rw [if_neg (not_not.2 c4)] at h
  obtain ⟨reply, i, l, rfl, hi, el, hr⟩ := h
  rw [m6 c4]
  refine ⟨rfl, ⟨o', t, ho, ht, share, htr, hc, hi, c2, hcc, el, fun j => le_trans ?_ (c4 j)⟩, ?_⟩
  · dsimp only; omega
  · rw [hr, ny, s1, sp]

theorem foreignNonces (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    ForeignNonces O set P L := by
  refine ⟨fun X grp x r nc request ctx M hg hx hn => ?_, fun X grp x r bd request hg hx hn => ?_⟩
  all_goals
    obtain ⟨o, t, -, -, hs, -, hc, -, -, hcc, hl, hB⟩ := hx
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := share_fits hg hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, pc, pB, pb, -, hrow, -, -, hcol, hA⟩ := hg
    have no := not_and_or.2 hn
  · obtain ⟨T, cap, B, b, R, sh, nl⟩ := P
    dsimp only at *
    subst pb f5
    refine spec_mono (reveal_cases X O x grp nc request ctx M f1 f2 f3 f4 hrow.1 hrow.2.1 fun k => absurd k no)
      fun out h => ?_
    cases hr : revealOf grp.list.t.val grp.row.w_bits.val (bytes request.val) with
    | none => rw [hr] at h; subst h; exact ⟨rfl, rfl⟩
    | some v =>
      obtain ⟨salt, ds, sum, c, m⟩ := v
      rw [hr] at h
      dsimp only at h ⊢
      by_cases c1 : (c, m) ≠ (bytes ctx.val, bytes M.val)
      · rw [if_pos c1] at h ⊢; subst h; exact ⟨rfl, rfl⟩
      · rw [if_neg c1, if_pos fun k => no ⟨k.1, k.2.1⟩] at h; rw [if_neg c1]; subst h; exact ⟨rfl, rfl⟩
  · refine spec_mono (answer_cases X O (aOf O).2 x grp bd request f1 f2 (f3 ▸ f4) (f3 ▸ f6) hrow hcol hA (by omega)
      (fun j => by rw [hl, ← pB]; exact hB j) hs.2.2.2.2.2.2.2.2.2.2.1 (fun k => absurd k no) rfl rfl rfl rfl) fun out h => ?_
    rw [f5, ← f3]
    by_cases c1 : request.val.length = 48 * x.share.signers.val.length
    · rw [if_neg (not_not.2 c1), if_pos fun k => no ⟨k.1, k.2.1⟩] at h; rw [if_pos c1]; subst h; exact ⟨rfl, rfl⟩
    · rw [if_pos c1] at h; rw [if_neg c1]; subst h; exact ⟨rfl, rfl⟩

end Refine.Nilas
