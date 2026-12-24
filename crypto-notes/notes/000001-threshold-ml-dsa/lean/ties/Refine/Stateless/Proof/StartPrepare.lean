import Refine.Stateless.Proof.StartReport
import Refine.Stateless.Proof.SignRing
/-! # What an evaluator forms after the rounding of w, and the dealer's tags -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)
open Function Finset

theorem low_polys (x : Vec 5 Fq) (y : Vec 6 Fq) : (polys x y).low = y := funext fun k => congrArg y (pair_eta k)
theorem low_add (u v : Polys) : (u + v).low = u.low + v.low := rfl
theorem low_sum (s : Finset Party) (f : Party → Polys) : (∑ j ∈ s, f j).low = ∑ j ∈ s, (f j).low :=
  funext fun k => by simp [Polys.low, Finset.sum_apply]
/-- ψ' of one piece, as the crate forms it. -/
theorem part_low (L : Setting) (j : Party) (i : Item) : (L.part j i).low =
    (itemPart L.a.2 (L.X i.1 j) (L.P i j)).low + ((8380417 - 16 : ℕ) : Fq) • scale (L.c i) (L.key j).2 := by
  have : ((8380417 - 16 : ℕ) : Fq) = -16 := by
    rw [Nat.cast_sub (by norm_num), show ((8380417 : ℕ) : Fq) = 0 from ZMod.natCast_self q]; simp
  rw [Setting.part, low_add, keyPart, low_polys, this, neg_smul, ← Nat.cast_smul_eq_nsmul Fq, Nat.cast_ofNat]
theorem sum_below (f : Party → Vec 6 Fq) (me : Party) (j : ℕ) (hj : j < 4) :
    ∑ x ∈ (univ.erase me).filter (·.val < j + 1), f x =
      ∑ x ∈ (univ.erase me).filter (·.val < j), f x + if j = me.val then 0 else f ⟨j, hj⟩ := by
  split
  · rename_i c
    rw [add_zero]
    exact Finset.sum_congr (by ext x; simp only [mem_filter, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff]; omega) fun _ _ => rfl
  · rename_i c
    rw [add_comm _ (f _), ← Finset.sum_insert (by simp)]
    exact Finset.sum_congr (by ext x; simp only [mem_filter, mem_insert, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff]; omega)
      fun _ _ => rfl

theorem sums_loop (L : Setting) (i : Item) (me ix shown : Usize) (xi2 : alloc.vec.Vec (Std.Array (alloc.vec.Vec U32) 4#usize))
    (pieces : Std.Array (alloc.vec.Vec U32) 4#usize) (c : Mldsa.Poly) (own : alloc.vec.Vec U32) (x : Vec 6 Fq)
    (hme : me.val = L.me) (hs : shown.val = L.other) (hne : L.other ≠ L.me) (hix : ix.val < xi2.val.length)
    (hx : ∀ j : Party, j ≠ L.me → Below q ((xi2.val[ix.val]).val[j.val]!).val (itemPart L.a.2 (L.X i.1 j) (L.P i j)).low)
    (hp : ∀ j : Party, j ≠ L.me → IsPiece (pieces.val[j.val]!).val (L.key j)) (hc : IsChallenge c (L.c i))
    (ho : Below q own.val x) : party.Run.prepare_attempt_loop1 ⟨0#usize, params.PARTIES⟩ me xi2 pieces ix shown c own
      (alloc.vec.Vec.new U32) ⦃ o s => Below q o.val (x + ∑ j ∈ univ.erase L.me, (L.part j i).low) ∧
        Below q s.val (L.part L.other i).low ⦄ := by
  have h4 := parties_val
  unfold party.Run.prepare_attempt_loop1
  refine index_loop _ (fun j (y : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    Below q y.1.val (x + ∑ z ∈ (univ.erase L.me).filter (·.val < j), (L.part z i).low) ∧
    (L.other.val < j → Below q y.2.val (L.part L.other i).low)) _ _ _ _ (by simp) ⟨by simpa using ho, by simp⟩ ?_ ?_
  · rintro j it it' ⟨o, s⟩ hj en ⟨h1, h2⟩
    have hj : j.val < 4 := by omega
    dsimp only at h1 h2
    rw [sum_below _ _ _ hj]
    simp only [party.Run.prepare_attempt_loop1.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c0
      have c0 : j.val ≠ L.me.val := fun h => by simp [UScalar.eq_of_val_eq (h.trans hme.symm)] at c0
      have c1 : (⟨j.val, hj⟩ : Party) ≠ L.me := fun h => c0 (congrArg Fin.val h)
      step as ⟨v, ev⟩
      step with Sign.times_c_spec c v.deref _ _ hc (by rw [deref_val, ev, bang]; exact hp _ c1) as ⟨c1', c2, _, hc2⟩
      step as ⟨a, ea⟩
      step as ⟨w, ew⟩
      have hQ := Q_val
      step as ⟨f, ef⟩
      step with with_product_spec w.deref c2.deref f (by rw [deref_val, ew, ea, bang]; exact hx _ c1)
        (by rw [deref_val]; exact hc2) (by rw [q_val]; omega) as ⟨p, hp'⟩
      rw [ef, hQ, ← part_low] at hp'
      step with party_plus_spec o.deref p.deref (by rw [deref_val]; exact h1) (by rw [deref_val]; exact hp') as ⟨o', ho'⟩
      rw [if_neg c0, ← add_assoc]
      split
      · rename_i c3
        have : L.other = ⟨j.val, hj⟩ := Fin.ext (hs.symm.trans (congrArg UScalar.val c3).symm)
        rw [show alloc.vec.CloneVec.clone core.clone.CloneU32 p = ok p from clone_u32 p, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, ho', fun _ => by rw [this]; exact hp'⟩
      · rename_i c3
        have : j.val ≠ L.other.val := fun h => c3 (UScalar.eq_of_val_eq (h.trans hs.symm))
        rw [bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, ho', fun _ => h2 (by omega)⟩
    · rename_i c0
      have c0 : j.val = L.me.val := by rw [← hme]; simpa using c0
      have : L.other.val ≠ L.me.val := fun h => hne (Fin.ext h)
      rw [if_pos c0, add_zero]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun _ => h2 (by omega)⟩
  · rintro it it' ⟨o, s⟩ en ⟨h1, h2⟩
    simp only [party.Run.prepare_attempt_loop1.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    rw [h4, Finset.filter_true_of_mem fun x _ => x.2] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1, h2 (by rw [h4]; exact L.other.2)⟩

theorem other_ne {s : Listing} (hv : s.Valid) (e : Party) : s.model.other e ≠ e := by
  unfold Session.other
  split
  · rename_i c; exact c ▸ hv.distinct.2.2.symm
  · rename_i c; exact Ne.symm c

/-- What the run holds of one attempt after the rounding. -/
def IsAttempt (L : Setting) (x : party.Attempt) (i : Item) : Prop := x.nu.val = i.1.val ∧ x.a.val = i.2.val ∧
    x.nonce.val = L.nonces.idxOf i.1 ∧ Below 16 x.w1.val (L.w1 i) ∧ bytes x.c_tilde.val = Nunatak.ctOf H L.mu (L.w1 i) ∧
    IsChallenge x.c (L.c i) ∧ IntsAre x.ct0.val (scale (L.c i) (low L.t)) ∧ Below q x.show2.val (L.part L.other i).low ∧
    Below q x.own2.val (L.own i).low

variable {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}

theorem prepare_attempt_spec (hk : HoldsKeys K e k) {s : Listing} {g w1 dealt} (r : party.Run) (h : Slice U32) (ix : Usize)
    (ha : s.attempts = true) (hb : Begun s (setting O K s e g w1 dealt) r)
    (hh : nats h.val = (s.listed.flatMap fun i => .ofFn fun j => (w1 i j).val)) (hi : ix.val < s.listed.length) :
    party.Run.prepare_attempt r k h ix ⦃ x => IsAttempt (setting O K s e g w1 dealt) x s.listed[ix.val] ⦄ := by
  obtain ⟨hs, hv, -, me, mu⟩ := hb.session
  subst hs
  obtain ⟨li, l64, hat⟩ := items_at hv
  obtain ⟨lh, hh⟩ := block_at hh
  obtain ⟨e1, e2⟩ := hat ix.val (by omega) hi
  set L := setting O K (listing r.session) e g w1 dealt with hL
  set i := (listing r.session).listed[ix.val]
  have mem : i.1 ∈ L.nonces := List.mem_dedup.2 (List.mem_map_of_mem (List.getElem_mem hi))
  have lt := List.idxOf_lt_length_of_mem mem
  obtain ⟨ln, hn⟩ := List.forall₂_iff_get.1 hb.nonces
  obtain ⟨lx, hx⟩ := List.forall₂_iff_get.1 (hb.xi2 ha)
  unfold party.Run.prepare_attempt
  step with other_spec hb rfl as ⟨o, p, eo, _⟩
  step as ⟨ν, a, ea⟩
  rw [← ea] at e1 e2
  step with nonce_place_spec r ν (hb.nonces.imp fun _ _ h => h.1) (List.nodup_dedup _) mem e1 as ⟨n, en⟩
  have en : n.val = L.nonces.idxOf i.1 := en
  step with zeros core.clone.CloneU8 (fun _ => rfl) as ⟨z, ez⟩
  unfold party.Run.prepare_attempt_loop0
  refine spec_bind (narrow_loop _ _ ix h z (w1 i) (by norm_num) commit_len (by rw [ez, List.length_replicate, commit_len])
    (by rw [lh]; exact Nat.mul_le_mul_left _ (by omega)) (hh _ _) fun _ _ => rfl) fun w hw => ?_
  step with Sign.challenge_spec r.mu w.deref (w1 i) (by rw [deref_val]; exact hw) as ⟨ct, c, hct, hc⟩
  rw [mu] at hct hc
  step with Sign.ct0_spec c k.t0.deref _ K.t hc (by rw [deref_val]; exact hk.key.2) as ⟨t0, ht0⟩
  step as ⟨y, ey⟩
  have hy : Below 8 y.g.val (g i.1) := by
    have := (hn n.val (by omega) (by omega)).2.1 ha
    have e0 : L.nonces.get ⟨n.val, by omega⟩ = i.1 := by simp only [List.get_eq_getElem, en, List.getElem_idxOf]
    rw [e0] at this
    rw [ey]; exact this
  step with shift_spec k.public.a y.g.deref hk.key.1.2.2 (by rw [deref_val]; exact hy) as ⟨v, hv'⟩
  unfold party.link_commit_xi
  step with commit_xi_below v.deref (by rw [deref_val]; exact hv') as ⟨u, hu⟩
  step with sums_loop L i r.me ix o r.xi2 k.pieces c u _ me eo (other_ne hv e) (by rw [lx]; exact hi)
    (fun j hj => hx ix.val _ hi j hj) (fun j hj => (hk.others j hj).2.2.1) hc hu as ⟨own, sh, h1, h2⟩
  refine ⟨e1, e2, en, hw, hct, hc, ht0, h2, ?_⟩
  rwa [Setting.own, low_add, low_polys, low_sum]

theorem prepare_spec (hk : HoldsKeys K e k) {s : Listing} {g w1 dealt} (r : party.Run) (h : Slice U32) (told : List Told)
    (ha : s.attempts = true) (hb : Begun s (setting O K s e g w1 dealt) r)
    (hd : IsDealt (setting O K s e g w1 dealt) r.dealer_tags.val) (ht : List.Forall₂ IsTold r.report.val told)
    (hh : nats h.val = (s.listed.flatMap fun i => .ofFn fun j => (w1 i j).val)) :
    party.Run.prepare_attempts r k h ⦃ r' => r' = { r with attempts := r'.attempts, passes := r'.passes } ∧
      Ready s (setting O K s e g w1 dealt) [] told r' ⦄ := by
  obtain ⟨li, l64, -⟩ := items_at (hb.session.1 ▸ hb.session.2.1 : (listing r.session).Valid)
  rw [hb.session.1] at li
  have := usize_big
  unfold party.Run.prepare_attempts party.Run.prepare_attempts_loop
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec party.Attempt) =>
    List.Forall₂ (IsAttempt (setting O K s e g w1 dealt)) v.val (s.listed.take j))
    (fun v => List.Forall₂ (IsAttempt (setting O K s e g w1 dealt)) v.val s.listed) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v lt en hv
    have lt : i.val < s.listed.length := by simpa [li] using lt
    have lv : v.val.length = i.val := by rw [hv.length_eq]; simp; omega
    simp only [party.Run.prepare_attempts_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with prepare_attempt_spec hk { r with attempts := v } h i ha ⟨hb.session, hb.role, hb.nonces, hb.xi2⟩ hh lt as ⟨x, hx⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, List.take_add_one, List.getElem?_eq_getElem lt]
    exact List.rel_append hv (.cons hx .nil)
  · intro it it' v en hv
    simp only [party.Run.prepare_attempts_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [li])] at hv⟩
  step with alloc.vec.from_elem_spec (nunatak_stateless.core.option.Option.Insts.CoreCloneClone core.clone.CloneUsize)
    (none : Option Usize) r.nonces.len rfl as ⟨p, ep, _⟩
  refine ⟨⟨ha, ⟨hb.session, hb.role, hb.nonces, hb.xi2⟩, hd⟩, hv, ?_, ht⟩
  simp [ep, hb.nonces.length_eq]

theorem tags_length (l : List Tag) : (l.flatMap Nunatak.tagBytes).length = 27 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, Nunatak.tagBytes_length, List.length_cons]; omega

theorem take_map_succ {α β : Type} (f : α → β) (l : List α) (j : ℕ) (h : j < l.length) :
    (l.take (j + 1)).map f = (l.take j).map f ++ [f l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append]; rfl
theorem take_flat_succ {α β : Type} (f : α → List β) (l : List α) (j : ℕ) (h : j < l.length) :
    (l.take (j + 1)).flatMap f = (l.take j).flatMap f ++ f l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.flatMap_append, Option.toList_some, List.flatMap_singleton]
theorem flat_length {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ x, (f x).length = n) (l : List α) :
    (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons]; ring

variable [nunatak_stateless.Ext]

/-- One tag of the dealer: χ_p x plus the mask, appended. -/
theorem one_tag (R : Runs O) (χ : nunatak.tags.Chi) (κ : TagKey) (hχ : IsRows χ.values.val κ.1) {n : ℕ} (v : alloc.vec.Vec U32)
    {x : Vec n Fq} (hv : Below q v.val x) (p i1 : Usize) (hp : p.val < n) (r : Poly) (h1 : i1.val = place r)
    (seed : Std.Array U8 32#usize) (kd mu : Std.Array U8 64#usize) (code : alloc.vec.Vec U8) (hc : code.val.length ≤ 12)
    (w : Usize) (hw : w.val < 4) (out : alloc.vec.Vec U8) (ho : out.val.length + 27 ≤ Usize.max)
    {β : Type} (f : alloc.vec.Vec U8 → β) (g : Result (Std.Array U8 32#usize)) (hg : g = ok seed) : (do
      let v2 ← party.poly v.deref p
      let t ← tags.poly_tag χ i1 v2.deref
      let a4 ← g
      let i3 ← Std.lift (UScalar.cast .U32 i1)
      let i4 ← Std.lift (UScalar.cast .U32 w)
      let k ← oracle.item_mask a4 kd mu code.deref i3 i4
      let a5 ← party.tags_plus t k
      let out1 ← nunatak.tags.encode a5 out
      ok (f out1)) ⦃ y => ∃ o : alloc.vec.Vec U8, y = f o ∧ bytes o.val = bytes out.val ++ Nunatak.tagBytes
        (applyChi κ r (fun k => x (finProdFinEquiv (⟨p.val, hp⟩, k))) +
          O.mask (bytes seed.val) (bytes kd.val) (bytes mu.val) (bytes code.val) (place r) w.val) ⦄ := by
  subst hg
  have := place_lt r
  step with party_poly_spec v.deref p (by rw [deref_val]; exact hv) hp as ⟨u, hu⟩
  step with poly_tag_spec χ i1 u.deref hχ h1 (by rw [deref_val]; exact hu) as ⟨t, ht⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e3 : i3.val = place r := by rw [e3, UScalar.cast_val_eq, h1]; exact Nat.mod_eq_of_lt (by simp; omega)
  have e4 : i4.val = w.val := by rw [e4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with R.mask seed kd mu code.deref i3 i4 (by rw [Brief, deref_val]; omega) as ⟨m, hm⟩
  rw [e3, e4, deref_val] at hm
  unfold party.tags_plus
  step with Nunatak.plus_spec t m ht hm as ⟨a, ha⟩
  step with Nunatak.encode_spec a out ha ho as ⟨o, eo⟩
  exact ⟨o, rfl, eo⟩

theorem deals (R : Runs O) (hk : HoldsKeys K e k) : Deals O K e k := by
  intro r s P W g w1 hv ha hs hD hPW L tg mu hn hx
  subst hs
  obtain ⟨li, l64, hat⟩ := items_at hv
  obtain ⟨-, r1, r2⟩ := hv.roles
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := id hv
  have W4 : W.val < 4 := by omega
  have P4 : P.val < 4 := by omega
  have eW : L.me.val = W.val := Nat.mod_eq_of_lt W4
  have eP : L.other = ⟨P.val, P4⟩ := by
    refine Fin.ext ?_
    show ((listing r.session).model.other L.me).val = P.val
    unfold Session.other
    split
    · rename_i c; have := congrArg Fin.val c; omega
    · rename_i c; have : L.me.val ≠ (listing r.session).model.E₁.val := fun h => c (Fin.ext h)
      omega
  have seed : bytes (k.seeds.val[P.val]!).val = K.seed L.other := eP ▸ (hk.others ⟨P.val, P4⟩ fun h => by
    have := congrArg Fin.val h; simp only at this; omega).1
  obtain ⟨-, kd, rules, -⟩ := hk.me
  obtain ⟨ln, hn⟩ := List.forall₂_iff_get.1 hn
  obtain ⟨lx, hx⟩ := List.forall₂_iff_get.1 hx
  have n64 : L.nonces.length ≤ 64 := (List.dedup_sublist _).length_le.trans (by rw [List.length_map]; exact li ▸ l64)
  have lI : L.items.length = r.session.items.val.length := li.symm
  have big := usize_big
  have l4 : k.seeds.val.length = 4 := k.seeds.property
  have gs : Array.index_usize k.seeds P = ok k.seeds.val[P.val]! := by
    obtain ⟨y, ey, h⟩ := spec_imp_exists (Array.index_usize_spec k.seeds P (by simpa using P4))
    rw [ey, h, bang]
  unfold party.Run.dealer_tags_for
  simp only [vec_wipe, array_wipe, bind_ok_id]
  rw [gs, bind_tc_ok]
  step with lasting_spec R _ k.kd k.rules W W4 as ⟨χ, ms, hχ, _⟩
  rw [seed, kd, rules, ← eW] at hχ
  have hχ : IsRows χ.values.val L.κ.1 := hχ
  refine room_mul (by simp; omega) fun c1 ec1 => room_mul (by simp; omega) fun c2 ec2 => ?_
  simp only [vec_len_val, show (6#usize).val = 6 from rfl, show (5#usize).val = 5 from rfl] at ec1 ec2
  refine room_add (by omega) fun c3 ec3 => spec_bind tag_len fun c4 ec4 => room_mul (by rw [ec4]; omega) fun c5 _ => ?_
  unfold party.Run.dealer_tags_for_loop0 party.Run.dealer_tags_for_loop1
  refine spec_bind (index_loop _ (fun j (o : alloc.vec.Vec U8) =>
    bytes o.val = ((L.items.take j).flatMap fun i => lows.map (tg i)).flatMap Nunatak.tagBytes)
    (fun o => bytes o.val = (L.items.flatMap fun i => lows.map (tg i)).flatMap Nunatak.tagBytes) _ _ _ (by simp) (by simp)
    ?_ ?_) fun o ho => ?_
  · intro i it it' o lt en ho
    have lt : i.val < L.items.length := by simpa [lI] using lt
    obtain ⟨e1, e2⟩ := hat i.val (by omega) lt
    simp only [party.Run.dealer_tags_for_loop0.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨ν, a, ea⟩
    rw [← ea] at e1 e2
    step as ⟨c, ec⟩
    have lc : c.val.length = 12 := by simpa using congrArg List.length ec
    have lo : o.val.length = 27 * (6 * i.val) := by
      have := congrArg List.length ho
      rwa [bytes_length, tags_length, flat_length _ 6 (fun _ => by simp [lows]), List.length_take, min_eq_left lt.le] at this
    unfold party.Run.dealer_tags_for_loop0_loop0
    refine spec_bind (index_loop _ (fun j (u : alloc.vec.Vec U8) =>
      bytes u.val = bytes o.val ++ ((lows.take j).map (tg L.items[i.val])).flatMap Nunatak.tagBytes)
      (fun u => bytes u.val = bytes o.val ++ (lows.map (tg L.items[i.val])).flatMap Nunatak.tagBytes) _ _ _ (by simp) (by simp)
      ?_ ?_) fun u hu => (spec_ok _).2 ⟨_, rfl, by rw [hu, ho, take_flat_succ _ _ _ lt, List.flatMap_append]⟩
    · intro p jt jt' u hp ep hu
      have hp : p.val < 6 := hp
      have lu : u.val.length = o.val.length + 27 * p.val := by
        have := congrArg List.length hu
        rwa [List.length_append, bytes_length, bytes_length, tags_length, List.length_map, List.length_take,
          min_eq_left (by simp [lows]; omega)] at this
      simp only [party.Run.dealer_tags_for_loop0_loop0.body, vec_wipe, ep, bind_tc_ok, Std.uncurry_apply_pair]
      obtain ⟨i1, g1, e5⟩ := spec_imp_exists (Usize.add_spec (x := 5#usize) (y := p) (by scalar_tac))
      simp only [g1, bind_tc_ok]
      step as ⟨a3, e3⟩
      step as ⟨v1, ev⟩
      refine spec_mono (one_tag R χ L.κ hχ v1 (by rw [ev, e3, bang]; exact hx i.val _ lt) p i1 hp (.inr ⟨p.val, hp⟩)
        (by simpa [place] using e5) _ k.kd r.mu c (by omega) W W4 u (by omega) _ _ gs) ?_
      rintro _ ⟨u', rfl, eu⟩
      refine ⟨_, rfl, ?_⟩
      rw [eu, hu, take_map_succ _ _ _ (by simpa [lows] using hp), List.flatMap_append, List.append_assoc, seed, kd, mu, ec, e1, e2,
        ← eW, show lows[p.val]'(by simpa [lows] using hp) = .inr ⟨p.val, hp⟩ by simp [lows], List.flatMap_singleton]
      refine congrArg (fun x => _ ++ (_ ++ Nunatak.tagBytes x)) (congrArg₂ (· + ·) (congrArg _ (funext fun j => ?_)) rfl)
      simp only [Polys.low, div_pair, mod_pair]; rfl
    · intro jt jt' u ep hu
      simp only [party.Run.dealer_tags_for_loop0_loop0.body, vec_wipe, ep, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lows])] at hu⟩
  · intro it it' o en ho
    simp only [party.Run.dealer_tags_for_loop0.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lI])] at ho⟩
  have l0 : o.val.length = 27 * (6 * L.items.length) := by
    have := congrArg List.length ho
    rwa [bytes_length, tags_length, flat_length _ 6 (fun _ => by simp [lows])] at this
  refine index_loop _ (fun j (z : alloc.vec.Vec U8) => bytes z.val = bytes o.val ++
    ((L.nonces.take j).flatMap fun ν => highs.map (tg (ν, 0))).flatMap Nunatak.tagBytes) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z lt en hz
    have lt : i.val < L.nonces.length := by simpa [ln] using lt
    obtain ⟨e1, e2⟩ := hn i.val (by omega) lt
    simp only [party.Run.dealer_tags_for_loop1.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, ey⟩
    step as ⟨c, ec⟩
    have lc : c.val.length = 8 := by simpa using congrArg List.length ec
    have lz : z.val.length = o.val.length + 27 * (5 * i.val) := by
      have := congrArg List.length hz
      rwa [List.length_append, bytes_length, bytes_length, tags_length, flat_length _ 5 (fun _ => by simp [highs]),
        List.length_take, min_eq_left lt.le] at this
    unfold party.Run.dealer_tags_for_loop1_loop0
    refine spec_bind (index_loop _ (fun j (u : alloc.vec.Vec U8) =>
      bytes u.val = bytes z.val ++ ((highs.take j).map (tg (L.nonces[i.val], 0))).flatMap Nunatak.tagBytes)
      (fun u => bytes u.val = bytes z.val ++ (highs.map (tg (L.nonces[i.val], 0))).flatMap Nunatak.tagBytes) _ _ _ (by simp)
      (by simp) ?_ ?_) fun u hu => (spec_ok _).2 ⟨_, rfl, by
        rw [hu, hz, take_flat_succ _ _ _ lt, List.flatMap_append, List.append_assoc]⟩
    · intro p jt jt' u hp ep hu
      have hp : p.val < 5 := hp
      have lu : u.val.length = z.val.length + 27 * p.val := by
        have := congrArg List.length hu
        rwa [List.length_append, bytes_length, bytes_length, tags_length, List.length_map, List.length_take,
          min_eq_left (by simp [highs]; omega)] at this
      simp only [party.Run.dealer_tags_for_loop1_loop0.body, vec_wipe, ep, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨a3, e3⟩
      step as ⟨v1, ev⟩
      refine spec_mono (one_tag R χ L.κ hχ v1 (by rw [ev, e3, bang]; exact e2) p p hp (.inl ⟨p.val, hp⟩) rfl _ k.kd r.mu c
        (by omega) W W4 u (by omega) _ _ gs) ?_
      rintro _ ⟨u', rfl, eu⟩
      refine ⟨_, rfl, ?_⟩
      rw [eu, hu, take_map_succ _ _ _ (by simpa [highs] using hp), List.flatMap_append, List.append_assoc, seed, kd, mu, ec, ey,
        show (r.nonces.val[i.val]).nu.val = L.nonces[i.val].val from e1, ← eW,
        show highs[p.val]'(by simpa [highs] using hp) = .inl ⟨p.val, hp⟩ by simp [highs], List.flatMap_singleton]
      rfl
    · intro jt jt' u ep hu
      simp only [party.Run.dealer_tags_for_loop1_loop0.body, vec_wipe, ep, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [highs])] at hu⟩
  · intro it it' z en hz
    simp only [party.Run.dealer_tags_for_loop1.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hz, ho, List.take_of_length_le (by simp [ln]), List.flatMap_append]⟩

end Refine.Stateless
