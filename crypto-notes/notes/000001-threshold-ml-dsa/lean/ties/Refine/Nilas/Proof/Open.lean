import Refine.Nilas.Proof.Asked
import Refine.Nilas.Proof.PublicKey
import Refine.Nilas.Proof.Bridge
import Refine.Nilas.Proof.Challenge
import Refine.Nilas.Proof.Vector
import Refine.Nilas.Proof.Commit
import Refine.Nilas.Proof.Ledger

/-! # Open and Finish of a party, and what the application reads -/

namespace Refine.Nilas
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas Refine.Flurry

/-! ## Terms -/

theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) :=
  Eq.trans (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]) (slice_eq a.deref b.deref)
    |>.trans (by simp)

theorem terms_inj {a b : certificate.Terms} : terms a = terms b ↔
    a.not_before = b.not_before ∧ a.not_after = b.not_after ∧ a.note.val = b.note.val := by
  simp only [terms, Nilas.Terms.mk.injEq, bytes_inj, UScalar.eq_equiv]

theorem terms_ne (a b : certificate.Terms) :
    core.cmp.PartialEq.ne.trait_default certificate.Terms.Insts.CoreCmpPartialEqTerms a b ⦃ r =>
      r = true ↔ terms a ≠ terms b ⦄ := by
  have e : ∃ c : Bool, certificate.Terms.Insts.CoreCmpPartialEqTerms.eq a b = ok c ∧ (c = true ↔ terms a = terms b) := by
    unfold certificate.Terms.Insts.CoreCmpPartialEqTerms.eq
    rw [terms_inj, vec_eq]
    split_ifs with h1 h2
    · exact ⟨_, rfl, by simp [h1, h2]⟩
    · exact ⟨_, rfl, by simp [h2]⟩
    · exact ⟨_, rfl, by simp [h1]⟩
  obtain ⟨c, e, hc⟩ := e
  rw [ne_of_eq _ (c := c) e, WP.spec_ok, Ne, ← hc]
  cases c <;> simp

theorem terms_clone (t : certificate.Terms) : certificate.Terms.Insts.CoreCloneClone.clone t = ok t := by
  unfold certificate.Terms.Insts.CoreCloneClone.clone
  simp [vec_clone, lift]

/-! ## The turn of the share -/

theorem small_rot {m : ℕ} {p r : Ints} {g : ℕ} (hg : g < 512) (hp : Small m 1 [p])
    (h : intVec 1 [r] = rot (g : ZMod 512) (intVec 1 [p])) : Small m 1 [r] := by
  rw [small_one] at hp ⊢
  intro j hj
  have e := congrFun h ⟨j, by omega⟩
  rw [intVec_one, rot_one g hg _ (fun k => (p.val[k]!).val) (fun k => intVec_one p k)] at e
  simp only at e
  rw [e]
  have := Nat.mod_lt g (show 0 < 256 by norm_num)
  split_ifs <;> first
    | exact hp _ (by omega)
    | (rw [Int.natAbs_neg]; exact hp _ (by omega))

@[step] theorem open_loop_spec (g : U16) (s : party.Secret) (hg : g.val < 512) (hs : Small (2 ^ 24) 5 s.s1.val) :
    party.Offer.open_loop ⟨0#usize, suite.L⟩ g s ⦃ r => r.hedge = s.hedge ∧ Small (2 ^ 24) 5 r.s1.val ∧
      intVec 5 r.s1.val = rot (g.val : ZMod 512) (intVec 5 s.s1.val) ⦄ := by
  rw [Flurry.small_iff] at hs
  unfold party.Offer.open_loop
  rw [L_val]
  refine Rust.index_loop _ (fun k (x : party.Secret) => x.hedge = s.hedge ∧ (∀ j, k ≤ j → x.s1.val[j]! = s.s1.val[j]!) ∧
    ∀ j < k, Small (2 ^ 24) 1 [x.s1.val[j]!] ∧ intVec 1 [x.s1.val[j]!] = rot (g.val : ZMod 512) (intVec 1 [s.s1.val[j]!]))
    _ 0#usize 5#usize s (by simp) ⟨rfl, fun _ _ => rfl, fun j hj => absurd hj (by simp)⟩ ?_ ?_
  · rintro i it it' x hi hn ⟨h1, h2, h3⟩
    have hi' : i.val < 5 := hi
    simp only [party.Offer.open_loop.body, hn, bind_tc_ok]
    apply WP.spec_bind (read_spec x.s1 i hi')
    intro a ha
    rw [h2 _ le_rfl] at ha
    have sa : Small (2 ^ 24) 1 [a] := ha ▸ hs _ hi'
    apply WP.spec_bind (rotate_short_spec a g (fun k hk => (sa k hk).trans (by norm_num)) hg)
    rintro b ⟨-, hb⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hy, set_get _ _ _ _ hi', if_neg (by omega)]; exact h2 j (by omega)
    · simp only [hy]
      rw [set_get _ _ _ _ hi']
      split_ifs with e
      · subst e; exact ⟨small_rot hg sa hb, by rw [hb, ha]⟩
      · exact h3 j (by omega)
  · rintro it it' x hn ⟨h1, -, h3⟩
    simp only [party.Offer.open_loop.body, hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, h1, Flurry.small_iff.2 fun j hj => (h3 j hj).1, polyOf_ext fun j => ?_⟩
    rw [polyOf_rot, polyOf_intVec, polyOf_intVec]
    exact (h3 j j.isLt).2

/-! ## Digests and signer sets -/

theorem digestsOf_get (T : ℕ) (x : Bytes) {j : ℕ} (hj : j < T) : (digestsOf T x)[j]? = some (fix 64 (x.drop (64 * j))) := by
  simp [digestsOf, hj, fix_of_take]

theorem same_bytes {N : Usize} {a b : Std.Array U8 N} (h : Rust.fixed N.val a.val = Rust.fixed N.val b.val) : a = b :=
  Aeneas.Std.Array.ext _ _ ((fixed_inj a.property b.property).1 h)

theorem key_turns {X : nilas.Ext} {O : Oracles} (h : Runs X O) (kid : Std.Array U8 64#usize) (n : Usize) (hn : n.val ≤ 128) :
    @commit.turns X suite.TURN.to_slice kid n ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, (r.val[j]!).val < 512 ∧
      ((r.val[j]!).val : ZMod 512) = Nilas.turn (words (O.g (label "nilas/turn") (List.ofFn (Rust.fixed 64 kid.val)))) j ⦄ := by
  unfold commit.turns
  simp only [lift, bind_tc_ok]
  refine WP.spec_mono (exponents_spec h _ _ n hn) fun r hr => ?_
  rwa [to_slice_val, to_slice_val, turn_label, ← ofFn_fixed 64 _ kid.property] at hr

theorem index_signer (S : alloc.vec.Vec U8) (j : Usize) (h : j.val < S.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) S j ⦃ p => p.val = (nats S.val)[j.val]! ⦄ := by
  step as ⟨p, hp⟩
  rw [nats_get _ _ h, hp]

/-! ## What the application reads -/
section
variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes}

theorem opened_accepts_spec {X : nilas.Ext} (grp : list.Group) (x : party.Opened) (r : Nilas.Run Bytes P.b)
    (o : Nilas.Opened) (j : Usize) (op : Slice U8) (hX : Runs X O) (hG : GroupIs O grp P L set)
    (hH : HoldsOpened O set P L x r) (ho : r.opened = some o) :
    @party.Opened.accepts X x grp j op ⦃ b => b = true ↔ j.val < P.T ∧ op.val.length = 48 ∧
      o.ds[j.val]? = some (ans O set P.b (.share r.h o.S[j.val]! (Rust.fixed 48 op.val))).1 ⦄ := by
  obtain ⟨o', ho', -, ⟨⟨-, hh, -⟩, -, -, hS, ⟨hT, -⟩, -⟩, hd, hds, -⟩ := hH
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  obtain ⟨-, -, -, -, -, -, -, -, hhash, -⟩ := hG
  have lS : x.share.signers.val.length = P.T := by rw [← hT, ← hS]; simp
  have big := usize_big
  have hm : x.digests.val.length ≤ Usize.max := x.digests.property
  unfold party.Opened.accepts
  dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
  have hj : j.val < P.T := by scalar_tac
  split
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
  have hop : op.val.length = 48 := by scalar_tac
  step as ⟨s, hs⟩
  apply WP.spec_bind (index_signer _ j (by omega))
  intro p hp
  apply WP.spec_bind (pad_mod_q_spec hX s grp.list.hash p op (by omega))
  rintro ⟨d, w⟩ ⟨hd', -⟩
  step as ⟨i, hi⟩
  refine WP.spec_mono (digest_at_spec _ i d (by rw [deref_val]; omega)) fun b hb => ?_
  rw [hb, ← hds, digestsOf_get _ _ hj, deref_val, hi, hd', hs, to_slice_val, share_label, hp, hS, hh, ← hhash]
  simp only [ans, ofFn_fixed 64 _ grp.list.hash.property, ofFn_fixed 48 _ hop, hj, hop, true_and, Option.some.injEq]

theorem bound_accepts_spec {X : nilas.Ext} (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b)
    (o : Nilas.Opened) (bd : party.Bound) (e : Nilas.Nonce P.b) (β : Nilas.Binding P.b) (j : Usize) (op : Slice U8)
    (hX : Runs X O) (hG : GroupIs O grp P L set) (hH : HoldsSigner O set P L x r) (ho : r.opened = some o)
    (hB : HoldsBound O set P bd o.kid x.share.place.val e) (hβ : e.bound = some β) :
    @party.Bound.accepts X bd grp x j op ⦃ b => b = true ↔ j.val < P.T ∧ op.val.length = 48 ∧
      β.ds[j.val]? = some (ans O set P.b (.nonce o.kid o.S[j.val]! (Rust.fixed 48 op.val))).1 ⦄ := by
  obtain ⟨o', t, ho', -, ⟨-, -, -, hS, ⟨hT, -⟩, -⟩, -⟩ := hH
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  obtain ⟨hk, -, -, -, β', hβ', -, -, hd, hds, -⟩ := hB
  obtain rfl : β' = β := Option.some.inj (hβ'.symm.trans hβ)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨h1, h2, -⟩, -⟩ := hG
  have lS : x.share.signers.val.length = P.T := by rw [← hT, ← hS]; simp
  have big := usize_big
  have hm : bd.digests.val.length ≤ Usize.max := bd.digests.property
  unfold party.Bound.accepts
  dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
  have hj : j.val < P.T := by scalar_tac
  step as ⟨i1, hi1⟩
  split
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
  split
  · exact (WP.spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
  have hop : op.val.length = 48 := by scalar_tac
  step as ⟨s, hs⟩
  apply WP.spec_bind (index_signer _ j (by omega))
  intro p hp
  apply WP.spec_bind (pad_bits_spec vectors hX s bd.kid p op grp.row.w_bits (by omega) h1 h2)
  rintro ⟨d, w⟩ ⟨hd', -⟩
  step as ⟨i, hi⟩
  refine WP.spec_mono (digest_at_spec _ i d (by rw [deref_val]; omega)) fun b hb => ?_
  rw [hb, ← hds, digestsOf_get _ _ hj, deref_val, hi, hd', hs, to_slice_val, nonce_label, hp, hS, ← hk]
  simp only [ans, ofFn_fixed 64 _ bd.kid.property, ofFn_fixed 48 _ hop, hj, hop, true_and, Option.some.injEq]
end

theorem shows (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Shows O set P L := by
  refine ⟨terms_of_spec, fun grp request hG => ?_, fun X grp x r o j op => opened_accepts_spec grp x r o j op,
    fun X grp x r o bd e β j op => bound_accepts_spec grp x r o bd e β j op, fun st => ?_, fun grp request hG h => ?_⟩
  · obtain ⟨⟨-, h1, h2, -⟩, -, -, -, -, ht, -, -, -, hT, -, -, hb, -, ⟨-, h3, -⟩, -⟩ := hG
    obtain ⟨T, cap, B, b, R, sh, no⟩ := P
    obtain rfl : T = grp.list.t.val := hT.trans ht.symm
    obtain rfl : b = grp.row.w_bits.val := hb
    refine WP.spec_mono (message_of_spec grp request (by omega) h3) fun res h => ?_
    dsimp only
    rcases e : revealOf grp.list.t.val grp.row.w_bits.val (bytes request.val) with _ | ⟨_, _, _, c, m⟩ <;>
      rcases res with ⟨u, v⟩ | k <;> simp only [e] at h ⊢ <;> exact h
  · simp [party.Statement.impl.bytes]
  · have hT : P.T = grp.list.t.val := hG.2.2.2.2.2.2.2.2.2.1.trans hG.2.2.2.2.2.1.symm
    unfold party.signers_of
    apply WP.spec_bind (decode_head request h)
    intro r hr
    rcases hd : termsOf (bytes request.val) with _ | ⟨τ, e⟩ <;> rcases r with ⟨t, e'⟩ | k <;> simp only [hd] at hr ⊢
    · subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · obtain ⟨-, rfl, he⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hT]
      step as ⟨i, hi⟩
      split
      · exact (WP.spec_ok _).2 (by rw [if_pos (by scalar_tac)])
      step as ⟨j, hj⟩
      step as ⟨s, hs⟩
      simp only [to_vec_eq, bind_tc_ok, WP.spec_ok]
      rw [if_neg (by scalar_tac)]
      exact ⟨_, rfl, by simp_all [List.slice]⟩

/-! ## Finish -/

theorem map_openings {α : Type} (S : List ℕ) (x : Bytes) (f : ℕ → Seed → α) :
    (S.zip ((List.range S.length).map fun j => fix 48 ((x.drop (48 * j)).take 48))).map (fun p => f p.1 p.2) =
      (List.range S.length).map fun j => f S[j]! (fix 48 ((x.drop (48 * j)).take 48)) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have : j < S.length := by simpa using h2
  simp [this]

theorem finishes (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Finishes O set P L := by
  intro X grp x r request hX hG hH
  obtain ⟨o, ho, hkey, hsh, hd, hds, hw, hsum, hτ, hfree, hc, ha, hl⟩ := hH
  have hsh' := hsh
  obtain ⟨⟨hL, hh, hi, -, -⟩, hlist, hxρ, hS, ⟨hT, -⟩, hpl, hlt, hkid, hr, -⟩ := hsh'
  obtain ⟨⟨-, h1, h2, -⟩, -, -, -, -, -, -, -, hhash, hPT, -, -, -, -, -, hrho, -⟩ := hG
  have lS : x.share.signers.val.length = P.T := by rw [← hT, ← hS]; simp
  have T128 : P.T ≤ 128 := by omega
  have big := usize_big
  have same : grp.list.hash = x.share.list := same_bytes (hhash.trans (hh.symm.trans hlist.symm))
  have sameρ : grp.basis.rho = x.share.rho := same_bytes (hrho.trans hxρ.symm)
  unfold party.Opened.finish
  rw [array_ne, bind_tc_ok, if_neg (by simp [same]), array_ne, bind_tc_ok, if_neg (by simp [sameρ])]
  dsimp only
  step as ⟨i1, hi1⟩
  have e1 : i1.val = 48 * P.T := by rw [hi1, vec_len_val, lS]
  unfold openingsOf
  split
  · rw [if_neg (by rw [bytes_length]; scalar_tac)]; simp
  have lr : request.val.length = 48 * P.T := by scalar_tac
  rw [if_pos (by rw [bytes_length, lr])]
  simp only [lift, bind_tc_ok]
  apply WP.spec_bind (key_turns hX x.share.kid _ (by rw [vec_len_val]; omega))
  rintro g ⟨lg, hg⟩
  rw [vec_len_val, lS] at lg hg
  rw [hkid] at hg
  apply WP.spec_bind (open_sum_spec vectors hX _ _ _ request grp.list.hash _ x.sum (by simp [hd, lS]) (by simp [lr, lS])
    (by simp [lg, lS]) (fun y hy => by
      rw [deref_val] at hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have := (hg j (by simpa [lg] using hj)).1
      rwa [getElem!_pos g.val j hj] at this) hw)
  rintro opened ⟨hsome, hval⟩
  simp only [deref_val, lS, to_slice_val, share_label, hS] at hsome hval
  have hy (j : ℕ) (hj : j < P.T) : ans O set P.b (.share r.h o.S[j]! (fix 48 (((bytes request.val).drop (48 * j)).take 48))) =
      O.gq (label "nilas/share") (stemOf (bytes grp.list.hash.val) o.S[j]! (((bytes request.val).drop (48 * j)).take 48)) := by
    have : 48 * j + 48 ≤ 48 * P.T := by omega
    simp only [ans, stemOf]
    rw [ofFn_fix _ _ (by simp; omega), hh, ← hhash, ofFn_fixed 64 _ grp.list.hash.property]
  have got := eval_mapM (ans O set P.b) (o.S.zip ((List.range P.T).map fun j => fix 48 (((bytes request.val).drop (48 * j)).take 48)))
    (fun y => Nilas.G (.share r.h y.1 y.2)) (fun y => ans O set P.b (.share r.h y.1 y.2)) (fun _ _ => rfl)
  have got' := map_openings o.S (bytes request.val) fun i op => ans O set P.b (.share r.h i op)
  rw [hT] at got'
  rw [got', List.map_congr_left fun j hj => hy j (List.mem_range.1 hj)] at got
  simp only [Nilas.finish, ho, hkey, List.length_map, List.length_range, ne_eq, not_true_eq_false, if_false, eval_bind, got,
    Option.bind_some, List.map_map]
  have test : (List.range P.T).map ((·.1) ∘ fun j => O.gq (label "nilas/share")
      (stemOf (bytes grp.list.hash.val) o.S[j]! (((bytes request.val).drop (48 * j)).take 48))) = o.ds ↔ opened.isSome := by
    rw [hsome, ← hds, digestsOf, List.map_inj_left]
    simp only [List.mem_range, Function.comp, fix_of_take]
  rcases opened with _ | key
  · rw [if_pos (by rw [test]; simp)]
    exact (WP.spec_ok _).2 rfl
  rw [if_neg (by rw [test]; simp)]
  obtain ⟨kw, kv⟩ := hval key rfl
  have hP : suite.PK_LEN.val = 1952 := by simp [suite.PK_LEN]
  apply WP.spec_bind (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 suite.PK_LEN rfl)
  rintro pk ⟨-, lpk⟩
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut]
  apply WP.spec_bind (split_key_spec grp.basis.rho (aOf O).2 key.to_slice pk.slice (by simp) (by simpa using kw)
    (by rw [← hP, ← lpk]; rfl))
  rintro ⟨t0, s7⟩ ⟨hpk, l7⟩
  have lτ : x.terms.note.val.length ≤ 255 := by rw [← hτ] at hfree; simpa [terms] using hfree
  apply WP.spec_bind (statement_spec grp.list _ _ x.terms (by simp only [deref_val, vec_mk_val, lS, l7]; omega))
  intro st hst
  apply WP.spec_bind (index_signer _ x.share.place (by omega))
  intro p hp
  apply WP.spec_bind (key_hash_spec hX _)
  intro tr htr
  step as ⟨l, hl'⟩
  have ht : modQ 6 key.val = o.sum - Nilas.turned o.r ((List.range P.T).map ((·.2) ∘ fun j => O.gq (label "nilas/share")
      (stemOf (bytes grp.list.hash.val) o.S[j]! (((bytes request.val).drop (48 * j)).take 48)))) := by
    rw [kv, hsum, turned_eq, turnedBy, List.length_map, List.length_range]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    rw [nats_get _ _ (by omega), ← getElem!_pos g.val j (by omega), (hg j hj').2, hr]
    simp [hj', ans]
  simp only [deref_val, vec_mk_val, to_slice_val, hrho, ht] at hst htr hpk
  change _ ∧ _
  refine ⟨⟨o, _, rfl, rfl, hsh, by rw [htr, hpk], hc.symm, ha.symm, by simp [hc, ha], by simp [hc], hl'.trans hl.symm,
    fun j => by simp [hl]⟩, rfl, hp.trans hi.symm, congrArg (Nilas.formatted Nilas.vouchContext) ?_⟩
  have e1 : List.ofFn r.h = bytes grp.list.hash.val := by rw [hh, ← hhash, ofFn_fixed 64 _ grp.list.hash.property]
  have e2 : o.S.map (Fin.ofNat 256) = bytes x.share.signers.val := by rw [← hS]; exact byteList_of_nats _
  simp only [Nilas.Vouch.bytes, e1, e2, hst, hpk, hτ, lS, hT]

/-! ## Open -/

theorem place_eq {S : List ℕ} {p j : ℕ} (hS : S.Pairwise (· < ·)) (hj : j < S.length) (h : S[j]! = p) : S.idxOf p = j := by
  rw [getElem!_pos S j hj] at h
  rw [← h]
  exact List.Nodup.idxOf_getElem (hS.imp ne_of_lt) j hj

section
variable {P : Nilas.Params} (f : (x : Nilas.Point Bytes P.b) → x.Ans) {S : List ℕ} {ds : List Dig} (salt : Nilas.Salt)
  (sum : Vec 6 Fq) {τ : Nilas.Terms} {r : Nilas.Run Bytes P.b} (ho : r.opened = none)
include ho
theorem open_set (h : ¬ Nilas.SignerSet P.T r.L S r.i) :
    eval f (Nilas.open P S ds salt sum τ r) = some (.error .signerSet, r) := by
  rw [Nilas.open, if_neg (by simp [ho]), if_pos fun c => h c.1]; rfl
variable (h1 : Nilas.SignerSet P.T r.L S r.i ∧ ds.length = P.T)
include h1
theorem open_own (h : ds[r.place S]? ≠ some r.cm) :
    eval f (Nilas.open P S ds salt sum τ r) = some (.error .ownCommitment, r) := by
  rw [Nilas.open, if_neg (by simp [ho]), if_neg (not_not.2 h1), if_pos h]; rfl
variable (h2 : ds[r.place S]? = some r.cm)
include h2
theorem open_terms (h : ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ r.L.last ∧ τ.free.length ≤ 255)) :
    eval f (Nilas.open P S ds salt sum τ r) = some (.error .terms, r) := by
  rw [Nilas.open, if_neg (by simp [ho]), if_neg (not_not.2 h1), if_neg (not_not.2 h2), if_pos h]; rfl
theorem open_ok (h : τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ r.L.last ∧ τ.free.length ≤ 255) :
    eval f (Nilas.open P S ds salt sum τ r) = some (.ok r.op, { r with opened := some ⟨S, ds, salt, sum, τ,
      f (.key r.h S ds salt τ), f (.turn (f (.key r.h S ds salt τ)))⟩ }) := by
  rw [Nilas.open, if_neg (by simp [ho]), if_neg (not_not.2 h1), if_neg (not_not.2 h2), if_neg (not_not.2 h)]; rfl
end

theorem opens (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Opens O set P L := by
  intro X grp x r request τ hX hG hH hlen
  obtain ⟨⟨hL, hh, hi, hi1, hi2⟩, hlist, hxρ, hs1, hsm, hop, hcm, hopened, hkey, hmade, hc, ha, hl, hn⟩ := hH
  obtain ⟨⟨-, h1, h2, -⟩, -, -, -, -, ht, hN, hlast, hhash, hPT, -, -, -, -, -, hrho, -⟩ := hG
  have eT : grp.list.t.val = P.T := by omega
  have T128 : P.T ≤ 128 := by omega
  have big := usize_big
  have same : grp.list.hash = x.list := same_bytes (hhash.trans (hh.symm.trans hlist.symm))
  have sameρ : grp.basis.rho = x.rho := same_bytes (hrho.trans hxρ.symm)
  have hQ : vector.Q_BITS.val = 23 := by simp [vector.Q_BITS]
  unfold party.Offer.open
  rw [array_ne, bind_tc_ok, if_neg (by simp [same]), array_ne, bind_tc_ok, if_neg (by simp [sameρ])]
  apply WP.spec_bind (decode_head request hlen)
  intro d hd
  rcases hτ : termsOf (bytes request.val) with _ | ⟨τ', e⟩ <;> rcases d with ⟨asked, e'⟩ | k <;> simp only [hτ] at hd ⊢
  · subst hd
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨rfl, he, hle⟩ := hd
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  apply WP.spec_bind (terms_ne asked τ)
  intro b1 hb1
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (hb1.1 ‹_›)])
  simp only [if_neg (mt hb1.2 ‹_›)]
  clear hb1 hτ
  step as ⟨y, hy, ly⟩
  have ey : bytes y.val = (bytes request.val).drop e := by rw [hy, bytes_drop, he]
  rw [← ey]
  clear ey hy ly
  step as ⟨i1, hi1'⟩
  step as ⟨i2, hi2'⟩
  apply WP.spec_bind (packed_six _ hQ.le)
  intro i3 hi3
  step as ⟨i4, hi4⟩
  have e4 : i4.val = 65 * P.T + 32 + 4416 := by omega
  unfold openOf
  split
  · rw [if_neg (by rw [bytes_length]; scalar_tac)]; simp
  have ly : y.val.length = 65 * P.T + 32 + 4416 := by scalar_tac
  step as ⟨S, hS, lS⟩
  step as ⟨i5, hi5⟩
  step as ⟨ds, hds, lds⟩
  step as ⟨i6, hi6⟩
  step as ⟨salt, hsalt⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨sum, hw, hsum⟩
  step as ⟨s, hs⟩
  have hK : suite.K.val = 6 := by simp [suite.K]
  apply WP.spec_bind (below_q_spec s suite.K (by rw [hs, hK]; simp))
  intro b2 hb2
  rw [hK, hs, to_slice_val] at hb2
  rw [hQ, show i8.val = 65 * P.T + 32 by omega] at hsum
  have below : b2 = true ↔ ∀ i < 1536, field 23 ((bytes y.val).drop (65 * P.T + 32)) i < q := by
    rw [hb2]; exact forall₂_congr fun i hi => by rw [hsum i hi]
  have lS' : S.val.length = P.T := by scalar_tac
  have lds' : ds.val.length = 64 * P.T := by scalar_tac
  have eS : ((bytes y.val).take P.T).map Fin.val = nats S.val := by
    rw [← map_val_bytes, hS, bytes_slice, eT]; rfl
  have eds : bytes ds.val = ((bytes y.val).drop P.T).take (64 * P.T) := by
    rw [hds, bytes_slice, eT, show i5.val - P.T = 64 * P.T by omega]
  have eD : digestsOf P.T ((bytes y.val).drop P.T) = digestsOf P.T (bytes ds.val) := by
    refine List.map_congr_left fun j hj => ?_
    have : 64 * j + 64 ≤ 64 * P.T := by have := List.mem_range.1 hj; omega
    rw [eds, List.drop_take, List.take_take, min_eq_left (by omega)]
  have esalt : fix 32 ((bytes y.val).drop (65 * P.T)) = Rust.fixed 32 salt.val := by
    rw [hsalt, show i6.val = 65 * P.T by omega]
  have esum : (fun i : Fin (6 * 256) => (field 23 ((bytes y.val).drop (65 * P.T + 32)) i : Fq)) = modQ 6 sum.val :=
    funext fun i => by rw [modQ, hsum i (by have := i.isLt; omega)]
  split
  swap
  · rw [if_neg fun h => ‹¬ b2 = true› (below.2 h.2)]; simp
  rw [if_pos ⟨by rw [bytes_length, ly], below.1 ‹_›⟩]
  have hw' : Within q 6 sum.val := hb2.1 ‹_›
  rw [eS, eD, esalt, esum]
  dsimp only
  subst hL
  rw [← hi] at hi1 hi2
  clear hS hds hsalt hsum below hb2 eS eD esalt esum eds hw
  step as ⟨o, hnone, hsome⟩
  rcases o with _ | place
  · rw [open_set _ _ _ hopened fun h => hnone.1 rfl (hi ▸ h.2.2.2)]
    exact (WP.spec_ok _).2 rfl
  obtain ⟨hp1, hp2, -⟩ := hsome place rfl
  have hmem : x.party.val ∈ nats S.val := by by_contra c; cases hnone.2 c
  clear hnone hsome
  step as ⟨b3, hb3⟩
  rw [hN] at hb3
  split
  swap
  · rw [open_set _ _ _ hopened fun h => ‹¬ b3 = true› (hb3.2 ⟨h.2.1, h.2.2.1⟩)]
    exact (WP.spec_ok _).2 rfl
  obtain ⟨hr1, hr2⟩ := hb3.1 ‹_›
  have hset : Nilas.SignerSet P.T r.L (nats S.val) r.i := ⟨by simpa using lS', hr1, hr2, hi ▸ hmem⟩
  have hplace : r.place (nats S.val) = place.val := place_eq hr1 (by simpa using hp1) (hp2.trans hi.symm)
  have hset' := And.intro hset (digestsOf_length P.T (bytes ds.val))
  have hat := digestsOf_get P.T (bytes ds.val) (show place.val < P.T by omega)
  rw [← hplace] at hat
  step as ⟨i9, hi9⟩
  apply WP.spec_bind (digest_at_spec ds i9 x.digest (by omega))
  intro b4 hb4
  rw [hi9, hcm, ← hplace] at hb4
  split
  swap
  · rw [open_own _ _ _ hopened hset' fun h => ‹¬ b4 = true› (hb4.2 (Option.some.inj (hat.symm.trans h)))]
    exact (WP.spec_ok _).2 rfl
  have hown := hat.trans (congrArg some (hb4.1 ‹_›))
  step as ⟨b5, hb5⟩
  have fit : b5 = true ↔ (terms τ).notBefore ≤ (terms τ).notAfter ∧ (terms τ).notAfter ≤ r.L.last ∧ (terms τ).free.length ≤ 255 := by
    rw [hb5, hlast]; simp [terms]
  split
  swap
  · rw [open_terms _ _ _ hopened hset' hown fun h => ‹¬ b5 = true› (fit.2 h)]
    exact (WP.spec_ok _).2 rfl
  have hfit := fit.1 ‹_›
  have lτ : τ.note.val.length ≤ 255 := (hb5.1 ‹_›).2.2
  rw [open_ok _ _ _ hopened hset' hown hfit]
  step as ⟨s1, hs1'⟩
  step as ⟨v, hv, lv⟩
  apply WP.spec_bind (key_id_spec hX s1 grp.list.hash S ds salt _ (by rw [deref_val]; omega))
  intro kid hkid
  have ekid : Rust.fixed 64 kid.val =
      ans O set P.b (.key r.h (nats S.val) (digestsOf P.T (bytes ds.val)) (Rust.fixed 32 salt.val) (terms τ)) := by
    rw [hkid, hs1', to_slice_val, key_label, deref_val, hv, hh, ← hhash]
    simp only [ans, ofFn_fixed 64 _ grp.list.hash.property, ofFn_fixed 32 _ salt.property, byteList_of_nats, nats_length]
    rw [joined_digestsOf _ _ (by simp [lds']), List.take_of_length_le (by simp [lds'])]
  simp only [lift, bind_tc_ok]
  apply WP.spec_bind (key_turns hX kid _ (by omega))
  rintro g ⟨lg, hg⟩
  obtain ⟨g1, g2⟩ := hg place.val (by omega)
  step as ⟨turn, hturn⟩
  rw [getElem!_pos g.val _ (by omega), ← hturn] at g1 g2
  step as ⟨secret, c1, c2, c3⟩
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  rw [terms_clone, bind_tc_ok]
  step as ⟨v4, hv4⟩
  rw [← ekid]
  refine ⟨⟨_, rfl, hkey, ⟨⟨rfl, hh, ?_, ?_, ?_⟩, hlist, hxρ, by rw [hv2], hset, hplace.symm, ?_, rfl, rfl, ?_, c2, hmade.symm,
    by simp [hmade], fun n _ => hn n⟩, by rw [hv3, lds'], by rw [hv3], hw', rfl, rfl, hfit.2.2, hc, ha, hl⟩, c1, ?_⟩
  · simp only [hv2, hp2, hi]
  · simp only [hv2, hp2, ← hi, hi1]
  · simp only [hv2, hp2, ← hi, hi2]
  · simpa using hp1
  · simp only [c3, g2, hs1, ans]
  · rw [hv4, to_slice_val, ← hop, ofFn_fixed 48 _ x.opening.property]

end Refine.Nilas
