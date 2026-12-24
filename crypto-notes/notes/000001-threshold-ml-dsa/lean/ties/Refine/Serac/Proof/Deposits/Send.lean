import Refine.Serac.Proof.Deposits.Hands
/-! # Deposits -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem scale_at (y : Both) (L : Fp × K) : (∀ i < y.p.length, (y.scale L).p[i]! = y.p[i]! * inSix L.1) ∧
    ∀ i < y.k.length, (y.scale L).k[i]! = y.k[i]! * L.2 := by
  constructor <;> intro i hi <;> simp [Both.scale, hi]
theorem send_spec (W : Words64) {n b} (sh : key.Share) (L : view.Limits) (layer : Slice (Array U8 32#usize)) (pool : Array U8 64#usize)
    (y : deposits.Places) (S P : U32) (x : deposits.Both) (out : alloc.vec.Vec U8) (hp : Row sh.group.profile) (hn : NamesKey L sh.group)
    (hj : sh.me.val < N sh.group.profile) (hl : layer.val.length = N sh.group.profile) (hS : Chosen sh.group.profile S.val)
    (hP : P.val = everyone sh.group.profile) (hx : Sized x n) (h1 : n.1 < 2 ^ 50) (h2 : n.2 < 2 ^ 50) (ho : out.val.length < 2 ^ 59)
    (e : deposit sh (keyBytes layer.val) S.val (bytes pool.val) (lotOf y) (both x) = some b) :
    deposits.send (sh, L) layer pool y (S, P) x out ⦃ r => bytes r.val = bytes out.val ++ b ∧ b.length = bothBytes n ⦄ := by
  obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨lp, lk⟩ := hx.lengths
  obtain ⟨sp, sk⟩ := scale_at (both x) (weights sh (everyone sh.group.profile))
  have hx' := hx
  obtain ⟨x1, x2, -⟩ := hx'
  unfold deposits.send
  refine spec_bind (Batch.Proof.members_spec S) fun who hw => spec_bind (NunatakCores.Proof.small_spec' hp.cores) fun s hs => ?_
  refine spec_bind (weights_spec sh s P hp hs hj (by rw [hP, everyone]; exact Nat.sub_lt (Nat.two_pow_pos _) one_pos)) ?_
  rintro ⟨w1, w2⟩ ⟨hw1, hw2⟩
  rw [hP] at hw1 hw2
  dsimp only at hw1 hw2
  unfold deposits.send_loop0
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec seed_engine.prime.Six) => Filled x.p.val
    (fun j a => IsSix a ((both x).p[j]! * inSix (weights sh (everyone sh.group.profile)).1)) 0 k v.val)
    (fun r => r.2 = (w1, w2) ∧ Filled x.p.val (fun j a => IsSix a ((both x).p[j]! * inSix (weights sh (everyone sh.group.profile)).1)) 0
      x.p.val.length r.1.val) _ _ _ (by simp) (.start ..) ?_ ?_) ?_
  · intro i it it' v hi en I
    have hi : i.val < x.p.val.length := by simpa using hi
    simp only [deposits.send_loop0.body, en, bind_tc_ok]
    refine spec_bind (vec_at v i (I.1 ▸ hi)) fun a ha => ?_
    refine spec_bind (scaleSix a w1 (by rw [ha, I.2.2 _ (.inr le_rfl)]; exact hx.atP (by omega)) hw1) fun c hc => ?_
    refine spec_bind (vec_put v i (I.1 ▸ hi)) ?_
    rintro ⟨_, back⟩ hb
    exact (spec_ok _).2 ⟨_, rfl, by rw [hb]; exact I.set (by simp) hi hc⟩
  · intro it it' v en I
    simp only [deposits.send_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using I⟩
  rintro ⟨v, _⟩ ⟨rfl, hv⟩
  dsimp only at hv ⊢
  unfold deposits.send_loop1
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec seed_engine.k.K) => Filled x.k.val
    (fun j a => elK a = (both x).k[j]! * (weights sh (everyone sh.group.profile)).2) 0 k v.val)
    (fun r => Filled x.k.val (fun j a => elK a = (both x).k[j]! * (weights sh (everyone sh.group.profile)).2) 0 x.k.val.length r.val)
    _ _ _ (by simp) (.start ..) ?_ ?_) fun v1 hv1 => ?_
  · intro i it it' v hi en I
    have hi : i.val < x.k.val.length := by simpa using hi
    simp only [deposits.send_loop1.body, en, bind_tc_ok]
    refine spec_bind (vec_at v i (I.1 ▸ hi)) fun a ha => spec_bind (timesK_spec a w2) fun c hc => ?_
    refine spec_bind (vec_put v i (I.1 ▸ hi)) ?_
    rintro ⟨_, back⟩ hb
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb]
    exact I.set (by simp) hi (by rw [hc, hw2, ha, I.2.2 _ (.inr le_rfl), hx.atK (by omega)])
  · intro it it' v en I
    simp only [deposits.send_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  have l1 : ((both x).scale (weights sh (everyone sh.group.profile))).p.length = n.1 := by simpa [Both.scale] using lp
  have l2 : ((both x).scale (weights sh (everyone sh.group.profile))).k.length = n.2 := by simpa [Both.scale] using lk
  obtain ⟨hs', es'⟩ := both_of (x := ⟨v, v1⟩) (y := (both x).scale (weights sh (everyone sh.group.profile))) (by rw [l1, ← x1]; exact hv.1)
    (by rw [l2, ← x2]; exact hv1.1) (fun i hi => by rw [sp i (by omega)]; exact hv.2.1 i (by omega) (by omega))
    fun i hi => by rw [sk i (by omega)]; exact hv1.2.1 i (by omega) (by omega)
  rw [l1, l2] at hs'
  refine hands_rule L _ _ ?_
  simp only [if_true, bind_tc_ok]
  unfold deposits.send_loop2
  refine spec_bind (holders_loop (z := z) _ who _ _ hs' (by rw [hw, es']; exact ez) ?_ ?_) fun r ⟨hr, er⟩ => ?_
  · intro i it it' x z hi en hx ez
    have lt : (who.val[i.val]!).val < layer.val.length := by
      have : (who.val[i.val]!).val ∈ listed S.val := by rw [← hw, getElem!_pos who.val i.val hi]; exact List.mem_map_of_mem (List.getElem_mem _)
      rw [hl]; exact NunatakCores.Proof.Sign.listed_lt hS.2 _ this
    simp only [deposits.send_loop2.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [← hn] at ez
    cases ek : L.kid <;> rw [ek] at ez
    all_goals
      refine spec_bind (vec_at who i hi) ?_
      rintro _ rfl
      refine spec_bind (layer_at layer _ lt) fun a ha => spec_bind (vec_at who i hi) ?_
      rintro _ rfl
    · exact spec_bind (handed_spec x y a pool _ _ hx (by rw [ha]; exact ez)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · exact spec_bind (under_spec x y a _ pool _ _ hx (by rw [ha]; exact ez)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' x en
    simp [deposits.send_loop2.body, en]
  refine spec_mono (encodeBoth_spec W r out hr h1 h2 ho) fun o h => ⟨er ▸ h, ?_⟩
  rw [write_length, ← er, hr.lengths.1, hr.lengths.2]

theorem at_mem {T : Type} [Inhabited T] (l : List T) {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem _
theorem resPs_at (l : List U64) {i : ℕ} (h : i < l.length) : (resPs l)[i]! = resP l[i]! := by simp [resPs, h]

theorem at_pool_spec (sh : key.Share) (β : items.Blinds) (hs : FitShare sh) (hβ : RedP β.1.val) :
    deposits.at_pool sh β ⦃ r => Sized r (129, 1) ∧ both r = atPool sh (twin β) ⦄ := by
  have := hs.group.row.fields
  have g := gamma_val
  obtain ⟨lg, rg⟩ := hs.gamma
  unfold deposits.at_pool
  refine spec_bind (sizes_spec .Pool _ (by omega)) ?_
  rintro ⟨a, b⟩ hn
  refine spec_bind (zeros_spec a b) fun x ⟨hx, _⟩ => ?_
  dsimp only at hn
  rw [hn] at hx
  obtain ⟨x1, x2, -⟩ := hx
  simp only [lotOf, Lot.sizes] at x1 x2
  unfold deposits.at_pool_loop
  refine spec_bind (index_loop _ (fun k (y : deposits.Both) => y.k = x.k ∧ Filled x.p.val
    (fun j a => IsSix a (elSix β.1 * inSix (resP sh.gamma.val[j]!))) 0 k y.p.val)
    (fun r => r.1 = β ∧ r.2.k = x.k ∧ Filled x.p.val (fun j a => IsSix a (elSix β.1 * inSix (resP sh.gamma.val[j]!))) 0 128 r.2.p.val)
    _ _ _ (by simp) ⟨rfl, .start ..⟩ ?_ ?_) ?_
  · rintro i it it' y hi en ⟨I0, I⟩
    simp only [deposits.at_pool_loop.body, en, bind_tc_ok]
    refine spec_bind (vec_at sh.gamma i (by omega)) fun c hc => ?_
    refine spec_bind (scaleSix_spec β.1 c hβ (hc ▸ redP_get rg _)) fun d hd => spec_bind (vec_put y.p i (by rw [I.1]; omega)) ?_
    rintro ⟨_, back⟩ hb
    exact (spec_ok _).2 ⟨_, rfl, I0, by rw [hb]; exact I.set (by simp) (by omega) (hc ▸ hd)⟩
  · rintro it it' y en ⟨I0, I⟩
    simp only [deposits.at_pool_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I0, g ▸ I⟩
  rintro ⟨β', y⟩ ⟨e0, y0, I⟩
  obtain rfl : β = β' := e0.symm
  dsimp only at y0 I ⊢
  refine spec_bind (vec_put y.p _ (by rw [I.1]; omega)) ?_
  rintro ⟨_, back⟩ hb
  refine spec_bind (vec_put y.k _ (by rw [y0]; simp [x2])) ?_
  rintro ⟨_, back'⟩ hb'
  have l1 : (atPool sh (twin β)).p.length = 129 := by simp [atPool, resPs, lg]
  have := both_of (x := ⟨back β.1, back' β.2⟩) (y := atPool sh (twin β)) (by rw [l1, hb, List.length_set, I.1, x1])
    (by rw [hb', List.length_set, y0, x2]; rfl) (fun i hi => ?_) fun i hi => ?_
  · exact (spec_ok _).2 (l1 ▸ this)
  · rw [hb, set_at _ (by rw [I.1]; omega), g]
    split
    · subst i
      have : (atPool sh (twin β)).p[128]! = elSix β.1 := by simp [atPool, resPs, lg, twin]
      exact this ▸ isSix_self hβ
    · have c : i < 128 := by omega
      have : (atPool sh (twin β)).p[i]! = elSix β.1 * inSix (resP sh.gamma.val[i]!) := by
        simp [atPool, resPs, lg, twin, List.getElem!_eq_getElem?_getD, List.getElem?_append_left, c]
      exact this ▸ I.2.1 i (by omega) c
  · obtain rfl : i = 0 := by simpa [atPool] using hi
    rw [hb', set_at _ (by rw [y0]; simp [x2])]
    simp [atPool, twin]

theorem at_nonce_spec (β : items.Blinds) (y : items.Nonce) (hβ : RedP β.1.val) (lu : y.u.val.length = 256) (hu : RedP y.u.val) :
    deposits.at_nonce β y ⦃ r => Sized r (256, 0) ∧ both r = atNonce (twin β) y ⦄ := by
  unfold deposits.at_nonce
  refine spec_bind (zeros_spec _ _) fun x ⟨⟨x1, x2, _⟩, _⟩ => ?_
  replace x1 : x.p.val.length = 256 := x1
  replace x2 : x.k.val.length = 0 := x2
  unfold deposits.at_nonce_loop
  refine index_loop _ (fun k (z : deposits.Both) => z.k = x.k ∧ Filled x.p.val
    (fun j a => IsSix a (elSix β.1 * inSix (resP y.u.val[j]!))) 0 k z.p.val) _ _ _ _ (by simp) ⟨rfl, .start ..⟩ ?_ ?_
  · rintro i it it' z hi en ⟨I0, I⟩
    have hi : i.val < 256 := hi
    simp only [deposits.at_nonce_loop.body, en, bind_tc_ok]
    refine spec_bind (vec_at y.u i (by omega)) fun c hc => ?_
    refine spec_bind (scaleSix_spec β.1 c hβ (hc ▸ redP_get hu _)) fun d hd => spec_bind (vec_put z.p i (by rw [I.1]; omega)) ?_
    rintro ⟨_, back⟩ hb
    exact (spec_ok _).2 ⟨_, rfl, I0, by rw [hb]; exact I.set (by simp) (by omega) (hc ▸ hd)⟩
  · rintro it it' z en ⟨I0, I⟩
    simp only [deposits.at_nonce_loop.body, en, bind_tc_ok]
    have l1 : (atNonce (twin β) y).p.length = 256 := by simp [atNonce, resPs, lu]
    have := both_of (x := z) (y := atNonce (twin β) y) (by rw [l1, I.1, x1]) (by rw [I0, x2]; rfl) (fun i hi => ?_)
      fun i hi => by simp [atNonce] at hi
    · exact (spec_ok _).2 ⟨_, rfl, l1 ▸ this⟩
    · have c : i < 256 := by omega
      have : (atNonce (twin β) y).p[i]! = elSix β.1 * inSix (resP y.u.val[i]!) := by simp [atNonce, resPs, lu, twin, c]
      exact this ▸ I.2.1 i (by omega) c

theorem at_kit_spec (sh : key.Share) (z : Array seed_engine.k.K 8#usize) (β : items.Blinds) (κ : items.Kit) (hp : Row sh.group.profile)
    (hk : sh.group.profile.kind = .First) (hz : ArePowers (deg sh.group.profile.cores) z) (hβ : RedP β.1.val) (hκ : FitKit sh.group.profile κ) :
    deposits.at_kit sh.group.profile.t z β κ
      ⦃ r => Sized r (1 + T sh.group.profile, 63 + T sh.group.profile) ∧ both r = atKit sh (twin β) κ ⦄ := by
  have := hp.sizes
  have ht : T sh.group.profile = sh.group.profile.t.val := rfl
  obtain ⟨lf, rf⟩ := hκ.factors
  rw [tagging, if_pos hk] at lf
  have lp : κ.products.val.length = 64 := κ.products.property
  unfold deposits.at_kit
  refine spec_bind (sizes_spec (.Kit _) _ (by omega)) ?_
  rintro ⟨a, b⟩ hn
  refine spec_bind (zeros_spec a b) fun x ⟨hx, _⟩ => ?_
  dsimp only at hn
  rw [hn] at hx
  obtain ⟨x1, x2, -⟩ := hx
  replace x1 : x.p.val.length = 1 + T sh.group.profile := x1
  replace x2 : x.k.val.length = 63 + T sh.group.profile := x2
  refine spec_bind (scaleSix_spec β.1 κ.mask hβ hκ.mask) fun s hs => spec_bind (vec_put x.p _ (by simp [x1])) ?_
  rintro ⟨_, back⟩ hb
  have hb : (back s).val = x.p.val.set 0 s := hb s
  dsimp only
  unfold deposits.at_kit_loop0
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec seed_engine.k.K) => 1 ≤ k ∧ Filled x.k.val
    (fun j a => elK a = elK β.2 * inE (deg sh.group.profile.cores) (κ.products.val[j + 1]!).val) 0 (k - 1) v.val)
    (fun v => Filled x.k.val (fun j a => elK a = elK β.2 * inE (deg sh.group.profile.cores) (κ.products.val[j + 1]!).val) 0 63 v.val)
    _ _ _ (by simp) ⟨le_rfl, .start ..⟩ ?_ ?_) fun v hv => ?_
  · rintro i it it' v hi en ⟨I0, I⟩
    have hi : i.val < 64 := hi
    simp only [deposits.at_kit_loop0.body, en, bind_tc_ok]
    refine spec_bind (Residue.at_spec κ.products i hi) fun c hc => ?_
    have lt : c.val < 2 ^ deg sh.group.profile.cores := hκ.products c (hc ▸ at_mem _ (by omega))
    refine spec_bind (embed_spec z c hp.cores.degree.1 hz ⟨lt, rfl⟩) fun d hd => spec_bind (timesK_spec β.2 d) fun u hu => ?_
    step as ⟨j, hj⟩
    refine spec_bind (vec_put' v j (by rw [I.1]; omega)) ?_
    rintro ⟨_, back⟩ hb
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [hb, show i.val + 1 - 1 = j.val + 1 by omega]
    exact (hj ▸ I).set (by simp) (by omega) (by rw [hu, hd, hc, show j.val + 1 = i.val by omega])
  · rintro it it' v en ⟨_, I⟩
    simp only [deposits.at_kit_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  have l0 : (back s).val.length = 1 + T sh.group.profile := by rw [hb, List.length_set, x1]
  have l1 : v.val.length = 63 + T sh.group.profile := by rw [hv.1, x2]
  unfold deposits.at_kit_loop1
  refine spec_bind (index_loop _ (fun k (w : alloc.vec.Vec seed_engine.prime.Six × alloc.vec.Vec seed_engine.k.K) =>
    Filled (back s).val (fun j a => IsSix a (elSix (κ.factors.val[j - 1]!).1 * elSix κ.screens.1)) 1 (1 + k) w.1.val ∧
    Filled v.val (fun j a => elK a = elK (κ.factors.val[j - 63]!).2 * elK κ.screens.2) 63 (63 + k) w.2.val)
    (fun w => Filled (back s).val (fun j a => IsSix a (elSix (κ.factors.val[j - 1]!).1 * elSix κ.screens.1)) 1 (1 + T sh.group.profile) w.1.val ∧
    Filled v.val (fun j a => elK a = elK (κ.factors.val[j - 63]!).2 * elK κ.screens.2) 63 (63 + T sh.group.profile) w.2.val)
    _ _ _ (by simp) ⟨.start .., .start ..⟩ ?_ ?_) ?_
  · rintro i it it' ⟨w1, w2⟩ hi en ⟨I, J⟩
    have hi : i.val < T sh.group.profile := hi
    dsimp only at I J
    simp only [deposits.at_kit_loop1.body, en, bind_tc_ok]
    refine spec_bind (vec_at κ.factors i (by omega)) ?_
    rintro _ rfl
    refine spec_bind (timesSix_spec _ κ.screens.1 (rf κ.factors.val[i.val]! (at_mem _ (by omega))) hκ.screens) fun c hc => ?_
    step as ⟨j, hj⟩
    refine spec_bind (vec_put' w1 j (by rw [I.1]; omega)) ?_
    rintro ⟨_, back1⟩ hb1
    refine spec_bind (vec_at' κ.factors i (by omega)) ?_
    rintro _ rfl
    refine spec_bind (timesK_spec _ κ.screens.2) fun d hd => ?_
    step as ⟨j', hj'⟩
    refine spec_bind (vec_put' w2 j' (by rw [J.1]; omega)) ?_
    rintro ⟨_, back2⟩ hb2
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hb1, hj]; exact I.set (by omega) (by omega) (by rwa [Nat.add_sub_cancel_left])
    · rw [hb2, hj']; exact J.set (by omega) (by omega) (by rwa [Nat.add_sub_cancel_left])
  · rintro it it' ⟨w1, w2⟩ en I
    simp only [deposits.at_kit_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  rintro ⟨w1, w2⟩ ⟨I, J⟩
  dsimp only at I J
  have m1 : (atKit sh (twin β) κ).p.length = 1 + T sh.group.profile := by simp [atKit, lf, Nat.add_comm]
  have m2 : (atKit sh (twin β) κ).k.length = 63 + T sh.group.profile := by simp [atKit, lf, lp]
  have := both_of (x := ⟨w1, w2⟩) (y := atKit sh (twin β) κ) (by rw [m1, ← l0]; exact I.1) (by rw [m2, ← l1]; exact J.1)
    (fun i hi => ?_) fun i hi => ?_
  · exact (spec_ok _).2 (m1 ▸ m2 ▸ this)
  · cases i with
    | zero =>
      rw [show w1.val[0]! = s by rw [I.2.2 0 (.inl one_pos), hb, set_at _ (by omega), if_pos rfl]]
      exact hs
    | succ i =>
      have c : i < κ.factors.val.length := by omega
      have : (atKit sh (twin β) κ).p[i + 1]! = elSix (κ.factors.val[i + 1 - 1]!).1 * elSix κ.screens.1 := by simp [atKit, twin, c]
      exact this ▸ I.2.1 _ (by omega) (by omega)
  · by_cases c : i < 63
    · rw [show w2.val[i]! = v.val[i]! from J.2.2 i (.inl c), hv.2.1 i (by omega) c]
      simp [atKit, twin, List.getElem!_eq_getElem?_getD, List.getElem?_append_left, lp, c, nats, show i + 1 < 64 by omega]
    · have c' : i - 63 < κ.factors.val.length := by omega
      rw [show elK w2.val[i]! = _ from J.2.1 i (by omega) (by omega)]
      simp [atKit, twin, List.getElem!_eq_getElem?_getD, List.getElem?_append_right, lp, c', show 63 ≤ i by omega]

/-- A loop that appends one message of at most B bytes for each item. -/
theorem items_loop {α : Type} {l : List Bytes}
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (all : Slice α) (g : α × ℕ → Option Bytes) (out : alloc.vec.Vec U8) (B : ℕ) (e : all.val.zipIdx.mapM g = some l)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec U8) b (_ : i.val < all.val.length), nextOf it = ok (some i, it') →
      o.val.length ≤ out.val.length + i.val * B → g (all.val[i.val], i.val) = some b →
      body (it, o) ⦃ r => ∃ o', r = .cont (it', o') ∧ bytes o'.val = bytes o.val ++ b ∧ b.length ≤ B ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = .done o ⦄) :
    loop body (⟨0#usize, all.len⟩, out) ⦃ r => bytes r.val = bytes out.val ++ l.flatten ⦄ := by
  refine index_loop _ (fun k o => o.val.length ≤ out.val.length + k * B ∧ ∃ m, (all.val.zipIdx.drop k).mapM g = some m ∧
    bytes o.val ++ m.flatten = bytes out.val ++ l.flatten) _ _ _ _ (by simp) ⟨by simp, l, by simpa using e, rfl⟩ ?_ ?_
  · rintro i it it' o hi en ⟨h1, m, em, h2⟩
    have hi : i.val < all.val.length := by simpa using hi
    rw [List.drop_eq_getElem_cons (by simpa using hi), List.mapM_cons] at em
    obtain ⟨b, eb, em⟩ := Option.bind_eq_some_iff.1 em
    obtain ⟨m', em', em⟩ := Option.bind_eq_some_iff.1 em
    cases em
    refine spec_mono (hs i it it' o b hi en h1 (by simpa [hi] using eb)) ?_
    rintro _ ⟨o', rfl, h3, h4⟩
    refine ⟨_, rfl, ?_, m', em', by rw [h3, ← h2]; simp⟩
    have := congrArg List.length h3
    simp only [bytes, List.length_map, List.length_append] at this
    rw [Nat.add_mul]; omega
  · rintro it it' o en ⟨_, m, em, h2⟩
    rw [List.drop_eq_nil_of_le (by simp)] at em
    cases em
    refine spec_mono (hd it it' o en) ?_
    rintro _ rfl
    exact ⟨_, rfl, by simpa using h2⟩

theorem of_pool_spec (W : Words64) {S b} (sh : key.Share) (L : view.Limits) (layer : Slice (Array U8 32#usize)) (pool : Array U8 64#usize)
    (β : items.Blinds) (kits : Slice items.Kit) (hs : FitShare sh) (hn : NamesKey L sh.group) (hl : layer.val.length = N sh.group.profile)
    (hk : sh.group.profile.kind = .First) (hβ : RedP β.1.val) (h0 : kits.val ≠ []) (h1 : kits.val.length ≤ 1024)
    (h : ∀ κ ∈ kits.val, FitKit sh.group.profile κ ∧ κ.signers.val = S)
    (e : poolDeposits sh (keyBytes layer.val) S (bytes pool.val) (twin β) kits.val = some b) :
    deposits.of_pool (sh, L) layer pool β kits ⦃ r => Sent r b ⦄ := by
  have hp := hs.group.row
  have := hp.sizes
  have ht : T sh.group.profile = sh.group.profile.t.val := rfl
  have big := Take.usize_max W
  obtain ⟨head, eh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨rest, er, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have l0 : 0 < kits.val.length := List.length_pos_iff.2 h0
  obtain ⟨k0, e0⟩ := h _ (List.getElem_mem l0)
  unfold deposits.of_pool
  refine spec_bind (NunatakCores.Proof.small_spec' hp.cores) fun s hs' => spec_bind (powers_spec s hs') fun z hz => ?_
  refine spec_bind (placeBytes_spec W .Pool _ (by omega)) fun i hi => spec_bind (placeBytes_spec W (.Kit _) _ (by omega)) fun i2 hi2 => ?_
  simp only [lotOf, Lot.sizes, bothBytes] at hi hi2
  have : kits.val.length * i2.val ≤ 1024 * 4096 := Nat.mul_le_mul h1 (by omega)
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨k, hk0⟩
  step as ⟨k1, hk1⟩
  subst hk0 hk1
  refine spec_bind (at_pool_spec sh β hs hβ) fun x ⟨hx, ex⟩ => ?_
  refine spec_bind (send_spec (b := head) W sh L layer pool .Pool _ _ x _ hp hn hs.me hl k0.sets.1 k0.sets.2 hx (by simp) (by simp) (by simp)
    (by rw [ex]; exact e0 ▸ eh)) fun o ⟨ho, lo⟩ => ?_
  have lo' : o.val.length ≤ 8192 := by
    have := congrArg List.length ho
    simp [bytes, lo, bothBytes] at this
    omega
  unfold deposits.of_pool_loop
  refine spec_mono (items_loop _ kits _ o 4096 er ?_ ?_) fun r hr => by rw [Sent, hr, ho]; simp
  · intro y it it' o' b hy en ho' eb
    obtain ⟨ky, -⟩ := h _ (List.getElem_mem hy)
    simp only [deposits.of_pool_loop.body, en, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec kits y hy) ?_
    rintro _ rfl
    refine spec_bind (at_kit_spec sh z β _ hp hk hz hβ ky) fun x ⟨hx, ex⟩ => ?_
    refine spec_bind (send_spec (b := b) W sh L layer pool (.Kit y) _ _ x o' hp hn hs.me hl k0.sets.1 k0.sets.2 hx (by simp; omega) (by simp; omega)
      (by omega) (by rw [ex]; exact e0 ▸ eb)) fun r ⟨hr, lr⟩ => (spec_ok _).2 ⟨_, rfl, hr, ?_⟩
    rw [lr, bothBytes]; dsimp only; omega
  · intro it it' o en
    simp [deposits.of_pool_loop.body, en]
theorem of_nonces_spec (W : Words64) {S b} (sh : key.Share) (L : view.Limits) (layer : Slice (Array U8 32#usize)) (pool : Array U8 64#usize)
    (β : items.Blinds) (g : Array U8 64#usize) (nonces : Slice items.Nonce) (hs : FitShare sh) (hn : NamesKey L sh.group) (hl : layer.val.length = N sh.group.profile)
    (hβ : RedP β.1.val) (h1 : nonces.val.length ≤ 128) (h : ∀ y ∈ nonces.val, FitNonce sh.group.profile sh.me.val y ∧ y.signers.val = S)
    (e : nonceDeposits sh (keyBytes layer.val) S (bytes pool.val) (twin β) (bytes g.val) nonces.val = some b) :
    deposits.of_nonces (sh, L) layer pool β g nonces ⦃ r => Sent r b ⦄ := by
  have hp := hs.group.row
  have big := Take.usize_max W
  obtain ⟨rest, er, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold deposits.of_nonces
  refine spec_bind (placeBytes_spec W (.Nonce g _) _ (by simp)) fun i hi => ?_
  simp only [lotOf, Lot.sizes, bothBytes] at hi
  have : nonces.val.length * i.val ≤ 128 * 16384 := Nat.mul_le_mul h1 (by omega)
  step as ⟨i2, h2⟩
  unfold deposits.of_nonces_loop
  refine spec_mono (items_loop _ nonces _ _ 16384 er ?_ ?_) fun r hr => by rw [Sent, hr]; simp
  · intro y it it' o b hy en ho eb
    obtain ⟨ky, ey⟩ := h _ (List.getElem_mem hy)
    simp only [deposits.of_nonces_loop.body, en, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec nonces y hy) ?_
    rintro _ rfl
    refine spec_bind (at_nonce_spec β _ hβ ky.u.1 ky.u.2) fun x ⟨hx, ex⟩ => spec_bind (Slice.index_usize_spec nonces y hy) ?_
    rintro _ rfl
    refine spec_bind (Slice.index_usize_spec nonces y hy) ?_
    rintro _ rfl
    refine spec_bind (send_spec (b := b) W sh L layer pool (.Nonce g y) _ _ x o hp hn hs.me hl ky.sets.1 ky.sets.2 hx (by simp) (by simp)
      (by simp at ho; omega) (by rw [ex]; exact ey ▸ eb)) fun r ⟨hr, lr⟩ => (spec_ok _).2 ⟨_, rfl, hr, ?_⟩
    rw [lr, bothBytes]; simp
  · intro it it' o en
    simp [deposits.of_nonces_loop.body, en]

end Refine.Serac.Proof
