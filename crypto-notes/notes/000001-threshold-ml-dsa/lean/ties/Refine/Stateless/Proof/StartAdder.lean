import Refine.Stateless.Proof.StartPlan
import Refine.Stateless.Proof.StartPrepare
import Refine.Stateless.Proof.LinkSession
/-! # The nonces that a party holds, and the summands and planes of its adder -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)
open Refine.Nunatak (vec_zeroize_spec)

theorem clone_vec32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
/-- An entry of an array, taken and put back, and then written. -/
theorem rewrite_spec {T : Type} {N : Usize} {β : Type} (a : Std.Array T N) (j : Usize) (x : T) (hj : j.val < N.val)
    (f : Std.Array T N → Result β) {post : β → Prop} (h : ∀ b : Std.Array T N, b.val = a.val.set j.val x → f b ⦃ post ⦄) : (do
      massert (j < N)
      let (v, back) ← Array.index_mut_usize a j
      let b ← Array.update (back v) j x
      f b) ⦃ post ⦄ := by
  have la : a.val.length = N.val := a.property
  step
  step as ⟨v, back, ev, eb⟩
  step as ⟨b, e⟩
  exact h b (by simp [e, eb])

/-- For each party but me, n words below B. -/
def Summed (xs : Std.Array (alloc.vec.Vec U64) 4#usize) (me n B : ℕ) : Prop :=
  ∀ j < 4, j ≠ me → (xs.val[j]!).val.length = n ∧ ∀ y ∈ (xs.val[j]!).val, y.val < B
theorem below_lt {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) :
    l.length = n ∧ ∀ y ∈ l, y.val < m := by
  obtain ⟨ll, h⟩ := below_iff.1 h
  refine ⟨ll, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [bang, h ⟨i, ll ▸ hi⟩]; exact ZMod.val_lt _

theorem widen_piece_spec (y : alloc.vec.Vec U32) (d : alloc.vec.Vec U8) {X : NoncePiece} (h : IsNonce ⟨y, d⟩ X)
    (out : alloc.vec.Vec U64) (ho : out.val.length < 2 ^ 20) (hb : ∀ x ∈ out.val, x.val < 8 * q) :
    party.widen_piece y.deref d.deref out ⦃ r => r.val.length = out.val.length + 1280 ∧ ∀ x ∈ r.val, x.val < 8 * q ⦄ := by
  have hn := nonce_len
  have := usize_big
  obtain ⟨l1, h1⟩ := nats_iff.1 h.1
  obtain ⟨l2, h2⟩ := below_iff.1 h.2
  dsimp only at l1 l2 h1 h2
  unfold party.widen_piece party.widen_piece_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec U64) => r.val.length = out.val.length + j ∧ ∀ x ∈ r.val, x.val < 8 * q) _ _ _ _
    (by simp) ⟨by simp, hb⟩ ?_ ?_
  · rintro i it it' r hi en ⟨lr, hr⟩
    have hi' : i.val < 5 * 256 := by omega
    have a1 := h1 ⟨i.val, hi'⟩
    have a2 := h2 ⟨i.val, hi'⟩
    have hx : (X ⟨i.val, hi'⟩).val < 8 * 8380417 := ZMod.val_lt _
    simp only [Nunatak.dither, ZMod.val_natCast] at a1 a2
    generalize (X ⟨i.val, hi'⟩).val = n at a1 a2 hx
    simp only [party.widen_piece_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_read y.deref i (by rw [deref_val]; omega) as ⟨u, eu⟩
    step as ⟨u', eu'⟩
    have e1 : u'.val = n / 8 := by rw [eu', ← a1, eu, deref_val]; simp
    step as ⟨z, ez⟩
    step with slice_read d.deref i (by rw [deref_val]; omega) as ⟨w, ew⟩
    step as ⟨w', ew'⟩
    have e2 : w'.val = n % 8 := by rw [ew', ← a2, ew, deref_val]; simp
    step as ⟨x, ex⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, lr]; omega, fun z hz => ?_⟩
    rw [er, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    exacts [hr z hz, by rw [q_val]; omega]
  · rintro it it' r en ⟨lr, hr⟩
    simp only [party.widen_piece_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by omega, hr⟩

theorem index_lt (k b : ℕ) (hk : k = 8 ∧ b = 17 ∨ k = 16 ∧ b = 15) (x : ℕ) (hx : x < k * q) :
    Nunatak.index k b (x : ZMod (k * q)) < 2 ^ 20 := by
  have : NeZero (k * q) := ⟨by omega⟩
  unfold Nunatak.index
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.div_lt_iff_lt_mul (by decide)]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [q_val] at hx ⊢ <;> omega

theorem index_small (x : U64) (b : Usize) (k : ℕ) (hk : k = 8 ∧ b.val = 17 ∨ k = 16 ∧ b.val = 15) (h : x.val < k * q) :
    pieces.index x b ⦃ r => r.val < 2 ^ 20 ⦄ := spec_mono (index_spec x b k hk h) fun _ e => e ▸ index_lt k b.val hk _ h

theorem index_planes_spec (x : Slice U64) (n b width : Usize) (k words : ℕ) (hk : k = 8 ∧ b.val = 17 ∨ k = 16 ∧ b.val = 15)
    (hn : n.val = 64 * words) (hl : x.val.length = n.val) (hx : ∀ y ∈ x.val, y.val < k * q) (hw : width.val ≤ 32) :
    party.index_planes x n b width ⦃ P => Planes P.val width.val words ⦄ := by
  unfold party.index_planes party.index_planes_loop
  simp only [vec_wipe, array_wipe, bind_ok_id]
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_bind (vec_fill _ id id (fun _ _ => True) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro c it it' z _ hc e lz _
    simp only [party.index_planes_loop.body, vec_wipe, id, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, ey⟩
    step with index_small y b k hk (hx y (ey ▸ List.getElem_mem _)) as ⟨v, ev⟩
    step with vec_write z c (by rw [lz, eo]; simpa using hc) as ⟨u, back, _, hb⟩
    exact ⟨v, _, hb v, rfl⟩
  · intro it it' z e
    simp [party.index_planes_loop.body, e]
  rintro _ ⟨v, rfl, lv, -⟩
  exact slice_spec _ width (by simp [lv, eo, hn]) hw

theorem shared_planes_spec (r : party.Run) (xs : Std.Array (alloc.vec.Vec U64) 4#usize) (sh : Slice U64) (b width : Usize)
    (k : ℕ) (hk : k = 8 ∧ b.val = 17 ∨ k = 16 ∧ b.val = 15) (hv : (listing r.session).Valid) (hp : r.parties = r.session.roles)
    (he : r.me.val = (listing r.session).E₁ ∨ r.me.val = (listing r.session).E₂) (hw : width.val ≤ 32)
    (hn : r.words.val ≤ 2 ^ 20) (hx : Summed xs r.me.val (64 * r.words.val) (k * q))
    (hs : r.session.kind = .Attempts → sh.val.length = 64 * r.words.val ∧ ∀ y ∈ sh.val, y.val < k * q) :
    party.Run.shared_planes r xs sh b width ⦃ P => Planes P.val width.val r.words.val ⦄ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := id hv
  have := usize_big
  have l4 : xs.val.length = 4 := xs.property
  unfold party.Run.shared_planes party.Run.shared_planes_loop
  simp only [vec_wipe, array_wipe, bind_ok_id]
  step as ⟨d, ed⟩
  have ed : d.val = (listing r.session).D := by rw [ed, hp, bang]; rfl
  step with fourth_spec r.session hv as ⟨f, f4, f0, f1, f2⟩
  rw [kind_eq, bind_tc_ok]
  obtain ⟨cn, ecn, bc⟩ : ∃ c : U64, (if decide (r.session.kind = .Attempts) = true then ok 2#u64 else ok 1#u64) = ok c ∧
      c.val ≤ 2 := by split; exacts [⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩]
  rw [ecn, bind_tc_ok]
  step as ⟨i, ei⟩
  have : 1 ≤ i.val := by
    have : 2 ^ width.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hw
    have : 1 ≤ 2 ^ width.val := Nat.one_le_two_pow
    rw [ei, Nat.shiftLeft_eq, Nunatak.size64, Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)]
    omega
  step as ⟨mask, _⟩
  step as ⟨n, en⟩
  step with zeros _ clone32 as ⟨o, eo⟩
  obtain ⟨ld, hd⟩ := hx d.val (by omega) (by omega)
  obtain ⟨lf, hf⟩ := hx f.val f4 (by omega)
  refine spec_bind (vec_fill _ id id (fun _ _ => True) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro c it it' z _ hc e lz _
    simp only [party.Run.shared_planes_loop.body, vec_wipe, id, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v1, e1⟩
    rw [bang] at e1; subst e1
    step as ⟨y1, ey1⟩
    have b1 := hd y1 (ey1 ▸ List.getElem_mem _)
    step with index_small y1 b k hk b1 as ⟨x1, ex1⟩
    step as ⟨w1, ew1⟩
    step as ⟨v2, e2⟩
    rw [bang] at e2; subst e2
    step as ⟨y2, ey2⟩
    have b2 := hf y2 (ey2 ▸ List.getElem_mem _)
    step with index_small y2 b k hk b2 as ⟨x2, ex2⟩
    step as ⟨w2, ew2⟩
    have ew1 : w1.val = x1.val := by simp [ew1]
    have ew2 : w2.val = x2.val := by simp [ew2]
    step as ⟨s1, es1⟩
    step as ⟨s2, es2⟩
    refine spec_bind (Pₘ := fun _ => True) ?_ fun s3 _ => ?_
    · split
      · rename_i a
        obtain ⟨ls, hs⟩ := hs (of_decide_eq_true a)
        step as ⟨y3, ey3⟩
        have b3 := hs y3 (ey3 ▸ List.getElem_mem _)
        step with index_small y3 b k hk b3 as ⟨x3, ex3⟩
        step as ⟨w3, ew3⟩
        have ew3 : w3.val = x3.val := by simp [ew3]
        step
      · exact (spec_ok _).2 trivial
    step as ⟨m, _⟩
    step with vec_write z c (by rw [lz, eo]; simpa using hc) as ⟨u, back, _, hb⟩
    step as ⟨v, _⟩
    exact ⟨v, _, hb v, rfl⟩
  · intro it it' z e
    simp [party.Run.shared_planes_loop.body, e]
  rintro _ ⟨v, rfl, lv, -⟩
  exact slice_spec _ width (by simp [lv, eo, en]) hw

theorem wipe_loop (body : Span × Std.Array (alloc.vec.Vec U64) 4#usize →
    Result (ControlFlow (Span × Std.Array (alloc.vec.Vec U64) 4#usize) Unit)) (xs : Std.Array (alloc.vec.Vec U64) 4#usize)
    (hb : ∀ it xs, body (it, xs) = party.Run.make_adder_loop1.body it xs) :
    loop body (⟨0#usize, params.PARTIES⟩, xs) ⦃ _ => True ⦄ := by
  have := parties_val
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' x hi en _
    simp only [hb, party.Run.make_adder_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v, back, _, _⟩
    refine spec_bind (Nunatak.wipe_vec _ (fun _ => .ret trivial) v) fun w _ => (spec_ok _).2 ⟨_, rfl⟩
  · intro it it' x en _
    simp only [hb, party.Run.make_adder_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

/-- A run of any role before its adder is made. -/
structure Holding (s : Listing) (L : Setting) (r : party.Run) : Prop where
  session : listing r.session = s ∧ s.Valid ∧ r.parties = r.session.roles ∧ r.me.val = L.me ∧ bytes r.mu.val = L.mu
  role : r.role = .Dealer ∧ s.D = L.me ∨ r.role = .First ∧ s.E₁ = L.me ∨ r.role = .Second ∧ s.E₂ = L.me
  nonces : List.Forall₂ (fun (h : party.NonceHeld) ν => h.nu.val = ν.val ∧
    (s.attempts → r.role ≠ .Dealer → Below 8 h.g.val (L.g ν)) ∧
    ∀ j : Party, j ≠ L.me → IsNonce ⟨h.y.val[j.val]!, h.dither.val[j.val]!⟩ (L.X ν j) ∧
      Below q (h.xi.val[j.val]!).val fun i => ((L.X ν j i).val : Fq)) r.nonces.val L.nonces

/-- The held nonce of item i. -/
theorem Holding.place {s : Listing} {L : Setting} {r : party.Run} (h : Holding s L r) (hL : L.items = s.listed) (i : Usize)
    (hi : i.val < s.listed.length) (ν : U32) (e : ν.val = s.listed[i.val].1.val) : party.Run.nonce_place r ν ⦃ k =>
      ∃ hk : k.val < r.nonces.val.length, (s.attempts → r.role ≠ .Dealer → Below 8 r.nonces.val[k.val].g.val (L.g s.listed[i.val].1)) ∧
        ∀ j : Party, j ≠ L.me →
          IsNonce ⟨r.nonces.val[k.val].y.val[j.val]!, r.nonces.val[k.val].dither.val[j.val]!⟩ (L.X s.listed[i.val].1 j) ⦄ := by
  have mem : s.listed[i.val].1 ∈ L.nonces := List.mem_dedup.2 (by
    rw [hL]; exact List.mem_map_of_mem (List.getElem_mem hi))
  have lt := List.idxOf_lt_length_of_mem mem
  obtain ⟨ln, hn⟩ := List.forall₂_iff_get.1 h.nonces
  refine spec_mono (nonce_place_spec r ν (h.nonces.imp fun _ _ h => h.1) (List.nodup_dedup _) mem e) fun n en => ?_
  have en : n.val = L.nonces.idxOf s.listed[i.val].1 := en
  have := (hn n.val (by omega) (by omega)).2
  have e0 : L.nonces.get ⟨n.val, by omega⟩ = s.listed[i.val].1 := by simp only [List.get_eq_getElem, en, List.getElem_idxOf]
  rw [e0] at this
  exact ⟨by omega, this.1, fun j hj => (this.2 j hj).1⟩

theorem summed_step {xs xs' : Std.Array (alloc.vec.Vec U64) 4#usize} {me n m B i : ℕ} {v : alloc.vec.Vec U64} (hi : i < 4)
    (h : ∀ j < 4, j ≠ me → (xs.val[j]!).val.length = n + (if j < i then m else 0) ∧ ∀ y ∈ (xs.val[j]!).val, y.val < B)
    (e : xs'.val = xs.val.set i v) (hv : v.val.length = n + m ∧ ∀ y ∈ v.val, y.val < B) :
    ∀ j < 4, j ≠ me → (xs'.val[j]!).val.length = n + (if j < i + 1 then m else 0) ∧ ∀ y ∈ (xs'.val[j]!).val, y.val < B := by
  intro j hj hm
  have l4 : xs.val.length = 4 := xs.property
  rw [e, set_at _ _ _ _ (by omega)]
  split
  · rw [if_pos (by omega)]; exact hv
  · rw [if_congr (show j < i + 1 ↔ j < i by omega) rfl rfl]; exact h j hj hm

theorem nonce_summands_spec {s : Listing} {L : Setting} {r : party.Run} (h : Holding s L r) (hL : L.items = s.listed) (i : Usize)
    (hi : i.val < s.listed.length) (xs : Std.Array (alloc.vec.Vec U64) 4#usize) (hx : Summed xs L.me (1280 * i.val) (8 * q)) :
    party.Run.nonce_summands r i xs ⦃ xs' => Summed xs' L.me (1280 * (i.val + 1)) (8 * q) ⦄ := by
  obtain ⟨hs, hv, -, me, -⟩ := h.session
  subst hs
  obtain ⟨li, l64, hat⟩ := items_at hv
  have h4 := parties_val
  unfold party.Run.nonce_summands party.Run.nonce_summands_loop
  step as ⟨ν, a, ea⟩
  step with h.place hL i hi ν (by rw [← (hat _ (by omega) hi).1, ← ea]) as ⟨n, hn, _, hX⟩
  refine index_loop _ (fun k (xs : Std.Array (alloc.vec.Vec U64) 4#usize) => ∀ j < 4, j ≠ L.me.val →
    (xs.val[j]!).val.length = 1280 * i.val + (if j < k then 1280 else 0) ∧ ∀ y ∈ (xs.val[j]!).val, y.val < 8 * q) _ _ _ _ (by simp)
    (by simpa [Summed] using hx) ?_ ?_
  · intro j it it' ys hj en hy
    simp only [party.Run.nonce_summands_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c
      have c : j.val ≠ L.me.val := fun h => by simp [UScalar.eq_of_val_eq (h.trans me.symm)] at c
      obtain ⟨ly, by'⟩ := hy j.val (by omega) c
      step as ⟨y, ey⟩
      step as ⟨v1, e1⟩
      step as ⟨y', ey'⟩
      step as ⟨v2, e2⟩
      step as ⟨v3, back, e3, eb⟩
      rw [bang] at e1 e2 e3
      rw [if_neg (by omega), ← e3] at ly
      step with widen_piece_spec v1 v2 (by rw [e1, e2, ey, ey']; exact hX ⟨j.val, by omega⟩ fun h => c (congrArg Fin.val h)) v3
        (by omega) (e3 ▸ by') as ⟨v4, l4, b4⟩
      exact ⟨_, rfl, summed_step (v := v4) (by omega) hy (by rw [eb]; exact Array.set_val_eq ..) ⟨by omega, b4⟩⟩
    · rename_i c
      have c : j.val = L.me.val := by rw [← me]; simpa using c
      exact (spec_ok _).2 ⟨_, rfl, fun x hx hm => by rw [if_congr (show x < j.val + 1 ↔ x < j.val by omega) rfl rfl]; exact hy x hx hm⟩
  · intro it it' ys en hy
    simp only [party.Run.nonce_summands_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj hm => by
      have := hy j hj hm; rwa [if_pos (by omega), ← Nat.mul_succ] at this⟩

variable [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}

theorem seed_at (hk : HoldsKeys K e k) (j : Usize) (hj : j.val < 4) (hne : j.val ≠ e.val) :
    Array.index_usize k.seeds j ⦃ a => bytes a.val = K.seed ⟨j.val, hj⟩ ⦄ := by
  step as ⟨a, ea⟩
  rw [ea, bang]; exact (hk.others ⟨j.val, hj⟩ fun h => hne (congrArg Fin.val h)).1

theorem hold_nonce_spec (R : Runs O) (hk : HoldsKeys K e k) (mu : Std.Array U8 64#usize) (ν : U32) (g : alloc.vec.Vec U8) :
    party.hold_nonce k mu ν g ⦃ h => h.nu = ν ∧ h.g = g ∧ ∀ j : Party, j ≠ e →
      IsNonce ⟨h.y.val[j.val]!, h.dither.val[j.val]!⟩ (O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val) ∧
      Below q (h.xi.val[j.val]!).val fun i => ((O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val i).val : Fq) ⦄ := by
  obtain ⟨me, kd, -⟩ := hk.me
  have h4 := parties_val
  unfold party.hold_nonce party.hold_nonce_loop
  simp only [core.default.DefaultArray.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine spec_bind (index_loop _ (fun n (x : Std.Array (alloc.vec.Vec U32) 4#usize × Std.Array (alloc.vec.Vec U32) 4#usize ×
      Std.Array (alloc.vec.Vec U8) 4#usize) => ∀ j : Party, j.val < n → j ≠ e →
      IsNonce ⟨x.1.val[j.val]!, x.2.2.val[j.val]!⟩ (O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val) ∧
      Below q (x.2.1.val[j.val]!).val fun i => ((O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val i).val : Fq))
    (fun x => ∀ j : Party, j ≠ e →
      IsNonce ⟨x.1.val[j.val]!, x.2.2.val[j.val]!⟩ (O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val) ∧
      Below q (x.2.1.val[j.val]!).val fun i => ((O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val i).val : Fq))
    _ _ _ (by simp) (by simp) ?_ ?_) fun ⟨a, b, c⟩ h => (spec_ok _).2 ⟨rfl, rfl, h⟩
  · rintro j it it' ⟨a, b, c⟩ hj en hy
    have hj : j.val < 4 := by omega
    simp only [party.hold_nonce_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c0
      have c0 : j.val ≠ e.val := fun h => by simp [UScalar.eq_of_val_eq (h.trans me.symm)] at c0
      step with seed_at hk j hj c0 as ⟨sd, es⟩
      step with nonce_expand_spec (R.nonce sd k.kd mu ν) as ⟨n, hn⟩
      rw [es, kd] at hn
      step with xi_spec n _ hn as ⟨v, hv⟩
      refine rewrite_spec b j v hj _ fun b' eb => ?_
      rw [clone_vec32, bind_tc_ok]
      refine rewrite_spec a j n.y hj _ fun a' ea => ?_
      rw [vec_clone, bind_tc_ok]
      refine rewrite_spec c j n.dither hj _ fun c' ec => (spec_ok _).2 ⟨_, rfl, fun x hx hne => ?_⟩
      have la : a.val.length = 4 := a.property
      have lb : b.val.length = 4 := b.property
      have lc : c.val.length = 4 := c.property
      dsimp only
      rw [ea, eb, ec, set_at _ _ _ _ (by omega), set_at _ _ _ _ (by omega), set_at _ _ _ _ (by omega)]
      split
      · rename_i x0
        obtain rfl : x = ⟨j.val, hj⟩ := Fin.ext x0
        exact ⟨hn, hv⟩
      · exact hy x (by omega) hne
    · rename_i c0
      have c0 : j.val = e.val := by rw [← me]; simpa using c0
      exact (spec_ok _).2 ⟨_, rfl, fun x hx hne => hy x (by have : x.val ≠ e.val := fun h => hne (Fin.ext h); omega) hne⟩
  · rintro it it' ⟨a, b, c⟩ en hy
    simp only [party.hold_nonce_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun x hne => hy x (by omega) hne⟩

theorem commit_loop (R : Runs O) (hk : HoldsKeys K e k) (me : Usize) (he : me.val = e) (mu : Std.Array U8 64#usize) (ν a : U32)
    (xs : Std.Array (alloc.vec.Vec U64) 4#usize) (z : Std.Array (alloc.vec.Vec U32) 4#usize) {n : ℕ} (hn : n < 2 ^ 20)
    (hx : Summed xs e n (16 * q)) : party.Run.commit_summands_loop ⟨0#usize, params.PARTIES⟩ me mu k xs ν a z ⦃ k' xs' v =>
      k' = k ∧ Summed xs' e (n + 1536) (16 * q) ∧ ∀ j : Party, j ≠ e → Below q (v.val[j.val]!).val (itemPart K.a.2
        (O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val) (O.attempt (K.seed j) K.Z.kd (bytes mu.val) ν.val a.val)).low ⦄ := by
  obtain ⟨-, kd, -⟩ := hk.me
  have h4 := parties_val
  have := usize_big
  unfold party.Run.commit_summands_loop
  refine index_loop _ (fun m (x : Std.Array (alloc.vec.Vec U64) 4#usize × Std.Array (alloc.vec.Vec U32) 4#usize) =>
    (∀ j < 4, j ≠ e.val → (x.1.val[j]!).val.length = n + (if j < m then 1536 else 0) ∧ ∀ y ∈ (x.1.val[j]!).val, y.val < 16 * q) ∧
    ∀ j : Party, j.val < m → j ≠ e → Below q (x.2.val[j.val]!).val (itemPart K.a.2
      (O.nonce (K.seed j) K.Z.kd (bytes mu.val) ν.val) (O.attempt (K.seed j) K.Z.kd (bytes mu.val) ν.val a.val)).low)
    _ _ _ _ (by simp) ⟨by simpa [Summed] using hx, by simp⟩ ?_ ?_
  · rintro j it it' ⟨ys, w⟩ hj en ⟨hy, hw⟩
    have hj : j.val < 4 := by omega
    dsimp only at hy hw
    simp only [party.Run.commit_summands_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c0
      have c0 : j.val ≠ e.val := fun h => by simp [UScalar.eq_of_val_eq (h.trans he.symm)] at c0
      obtain ⟨ly, by'⟩ := hy j.val hj c0
      step with seed_at hk j hj c0 as ⟨sd, es⟩
      step with nonce_expand_spec (R.nonce sd k.kd mu ν) as ⟨u, hu⟩
      step with seed_at hk j hj c0 as ⟨sd', es'⟩
      step with masks_expand_spec (R.attempt sd' k.kd mu ν a) as ⟨m, hm⟩
      rw [es, kd] at hu
      rw [es', kd] at hm
      step with commit_piece_spec k.public.a u m hk.key.1.2.2 hu hm as ⟨x, hx⟩
      step with commit_xi_below x.deref (by rw [deref_val]; exact hx) as ⟨v, hv⟩
      obtain ⟨lx, bx⟩ := below_lt hx
      refine rewrite_spec w j v hj _ fun w' ew => ?_
      step as ⟨v2, back, e2, eb⟩
      rw [bang] at e2
      rw [if_neg (by omega), ← e2] at ly
      step with extend_spec' _ clone64 v2 x.deref (by rw [deref_val]; omega) as ⟨v3, e3⟩
      refine ⟨_, rfl, summed_step (v := v3) hj hy (by rw [eb]; exact Array.set_val_eq ..) ⟨by simp [e3, ly, lx], fun y hy => ?_⟩, fun i hi hne => ?_⟩
      · rw [e3, deref_val, List.mem_append] at hy
        exact hy.elim (by' y <| e2 ▸ ·) (bx y)
      · have lw : w.val.length = 4 := w.property
        dsimp only
        rw [ew, set_at _ _ _ _ (by omega)]
        split
        · rename_i x0
          obtain rfl : i = ⟨j.val, hj⟩ := Fin.ext x0
          rwa [itemPart, low_polys]
        · exact hw i (by omega) hne
    · rename_i c0
      have c0 : j.val = e.val := by rw [← he]; simpa using c0
      exact (spec_ok _).2 ⟨_, rfl, fun x hx hm => by
        rw [if_congr (show x < j.val + 1 ↔ x < j.val by omega) rfl rfl]; exact hy x hx hm,
        fun x hx hne => hw x (by have : x.val ≠ e.val := fun h => hne (Fin.ext h); omega) hne⟩
  · rintro it it' ⟨ys, w⟩ en ⟨hy, hw⟩
    simp only [party.Run.commit_summands_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun j hj hm => by have := hy j hj hm; rwa [if_pos (by omega)] at this,
      fun j hne => hw j (by omega) hne⟩

end Refine.Stateless
