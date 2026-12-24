import Refine.FrazilLarge.Proof.Dealer.Take
import Refine.FrazilLarge.Proof.Dealer.Slots
import Refine.FrazilLarge.Proof.Dealer.Share
/-! The strings for all holders. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
open Refine.LargeEngine.Calls
namespace Proof.Dealer
open Refine.LargeEngine.Proof
open Refine.Frazil.Proof.View (flat_get below_get)

theorem need_run {α : Type} (c : Prop) (e : Abort) (f : Unit → Try α) :
    (need c e >>= f).run = if c then (f ()).run else some (.error e) := by unfold need; split <;> rfl
theorem drawn_run {α β : Type} {x : Option α} {f : α → Try β} {y} (h : (drawn x >>= f).run = some y) : ∃ a, x = some a ∧ (f a).run = some y := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem shared_shape {ρ : Ring} {p : Profile} {g : Grid} {s : Source} {y} (h : shared ρ p g s = some y) :
    y.1.length = p.terms.n.val ∧ ∀ u ∈ y.1, u.planes = coords ρ ∧ u.count = g.count := by
  obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨by simp, fun u hu => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
  split <;> exact ⟨rfl, rfl⟩
theorem remove_first {T : Type} {R : T → Grid → Prop} (v : alloc.vec.Vec T) {l : List Grid} {k : ℕ} (hk : k < l.length)
    (h : List.Forall₂ R v.val (l.drop k)) : alloc.vec.Vec.remove Global v 0#usize ⦃ x w => R x l[k] ∧ List.Forall₂ R w.val (l.drop (k + 1)) ⦄ := by
  rw [List.drop_eq_getElem_cons hk] at h
  obtain ⟨x, m, h1, h2, e⟩ := List.forall₂_cons_right_iff.1 h
  simp [alloc.vec.Vec.remove, e, h1, h2]
/-- t = A s₁ + s₂, for polynomials that hold the residues of s. -/
theorem public_eq {ρ : Bytes} {s : ℕ → Fq} {parts : List Mldsa.Poly} {t₁ t : List Mldsa.Poly} (lt : t.length = 6)
    (hp : ∀ i < 2816, (((parts[i / 256]!).val[i % 256]!).val : Fq) = s i)
    (h₁ : vq t₁ 6 = (Fips204.matrixVectorNTT (matrixOf ml65 real used ρ) ((vq (parts.take 5) 5).map Fips204.ntt)).map Fips204.intt)
    (h : ∀ j < 6, Mldsa.Red t[j]! ∧ Mldsa.rq t[j]! = Vector.zipWith (· + ·) (Mldsa.rq t₁[j]!) (Mldsa.rq parts[5 + j]!)) :
    t.flatMap (nats ·.val) = publicOf ρ s := by
  have ex : Fips204.flat (vq (parts.take 5) 5) = fun k : Fin (5 * 256) => s k := funext fun n => by
    have := n.isLt
    simp only [Fips204.flat, vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [← hp n (by omega), List.getElem!_eq_getElem?_getD (l := parts.take 5), List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD]
  rw [← nats_flat]
  refine below_get.2 ⟨by rw [(flat_get _).1, lt], fun n => ?_⟩
  have := n.isLt
  have e := congrFun (congrArg Fips204.flat h₁) n
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, ex] at e
  have e2 : (Fips204.toMat (matrixOf ml65 real used ρ)).app (fun k : Fin (5 * 256) => s k) n = ((t₁[n.val / 256]!).val[n.val % 256]!.val : Common.Fq) := by
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  obtain ⟨r1, r2⟩ := h (n.val / 256) (by omega)
  have r2 := congrArg (·[n.val % 256]'(by omega)) r2
  simp only [Mldsa.rq, Vector.getElem_zipWith, Vector.getElem_ofFn] at r2
  rw [(flat_get _).2 _ (by omega), e2, ← hp (1280 + n.val) (by omega), show (1280 + n.val) / 256 = 5 + n.val / 256 by omega,
    show (1280 + n.val) % 256 = n.val % 256 by omega, ← r2, ZMod.val_natCast, Nat.mod_eq_of_lt (r1 _ (by omega))]
theorem add_loop (parts : zeroize.Zeroizing (Array Mldsa.Poly 11#usize)) (hp : ∀ j < 11, Mldsa.Red parts.val.val[j]!)
    (t : Array Mldsa.Poly 6#usize) (ht : AllRed t.val 6) : dealer.dealt_loop1 ⟨0#usize, 6#usize⟩ parts t ⦃ r =>
      ∀ j < 6, Mldsa.Red r.val[j]! ∧ Mldsa.rq r.val[j]! = Vector.zipWith (· + ·) (Mldsa.rq t.val[j]!) (Mldsa.rq parts.val.val[5 + j]!) ⦄ := by
  unfold dealer.dealt_loop1
  refine spec_mono (fill_loop _ (fun j v => Mldsa.Red v ∧ Mldsa.rq v = Vector.zipWith (· + ·) (Mldsa.rq t.val[j]!) (Mldsa.rq parts.val.val[5 + j]!))
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (Nat.zero_le _) hj
  · intro i it it' x _ hi e _ hx
    have hi : i.val < 6 := hi
    simp only [dealer.dealt_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open_slice]
    step as ⟨a, back, ha, hb⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb'⟩
    have ea : a = t.val[i.val]! := by rw [← hx _ (.inr le_rfl), ha, getElem!_pos x.val _ (by simpa using hi)]
    have eb : b = parts.val.val[5 + i.val]! := by rw [hb', ← hj, getElem!_pos parts.val.val _ (by simp; omega)]
    step with Mldsa.add_assign_spec a b (ea ▸ ht.2 _ hi) (eb ▸ hp _ (by omega)) as ⟨c, c1, c2⟩
    step as ⟨d, hd⟩
    exact ⟨c, c1, by rw [c2, ea, eb], by rw [hb]⟩
  · intro it it' x e
    simp [dealer.dealt_loop1.body, e]

variable [W : Fact Words64]
theorem put_holds (v : Vectors) (out : alloc.vec.Vec U8) {a b c : Grid} (ha : Holds .Small v.ring a) (hb : Holds .Wide v.gamma b)
    (hc : Holds .Q v.turns c) (sa : a.planes = 8 ∧ a.count ≤ 2816) (sb : b.planes = 8 ∧ b.count = 128) (sc : c.planes = 1 ∧ c.count = 1280)
    (ho : out.val.length < 2 ^ 20) : Vectors.put v out ⦃ r =>
      bytes r.val = bytes out.val ++ a.bytes .Small 17 ++ b.bytes .Wide 64 ++ c.bytes .Q 23 ∧ r.val.length < 2 ^ 21 ⦄ := by
  unfold Vectors.put
  step with LargeEngine.Calls.Planes.encode_spec onSmall.BaseInst v.ring _ ha out 17#usize (by simp [Width]) (by omega) (by omega)
    (by rw [sa.1]; omega) as ⟨x, hx⟩
  have l1 := grown hx
  rw [grid_bytes_length, sa.1] at l1
  step with LargeEngine.Calls.Planes.encode_spec onWide.BaseInst v.gamma _ hb x 64#usize (by simp [Width]) (by omega) (by omega)
    (by simp [sb]) as ⟨y, hy⟩
  have l2 := grown hy
  rw [grid_bytes_length, sb.1, sb.2] at l2
  step with LargeEngine.Calls.Planes.encode_spec onQ.BaseInst v.turns _ hc y 23#usize (by simp [Width, bitsOf]) (by omega) (by omega)
    (by simp [sc]) as ⟨z, hz⟩
  have l3 := grown hz
  rw [grid_bytes_length, sc.1, sc.2] at l3
  exact ⟨by rw [hz, hy, hx], by omega⟩
theorem strings_loop (g : Group) (hg : FitGroup g) (n : Usize) (hn : n.val ≤ 100) {A B C : List Grid} (x y z) (hx : List.Forall₂ (Holds .Small) x.val A)
    (hy : List.Forall₂ (Holds .Wide) y.val B) (hz : List.Forall₂ (Holds .Q) z.val C) (sa : A.length = n.val ∧ ∀ u ∈ A, u.planes = 8 ∧ u.count ≤ 2816)
    (sb : B.length = n.val ∧ ∀ u ∈ B, u.planes = 8 ∧ u.count = 128) (sc : C.length = n.val ∧ ∀ u ∈ C, u.planes = 1 ∧ u.count = 1280) :
    dealer.dealt_loop3 ⟨0#usize, n⟩ g x y z (alloc.vec.Vec.with_capacity _ n) ⦃ r => r.val.map (bytes ·.val.val) = (A.zip (B.zip C)).mapIdx fun j y =>
      ended "frazil-large/string" (groupBytes g ++ le 1 j ++ y.1.bytes .Small 17 ++ y.2.1.bytes .Wide 64 ++ y.2.2.bytes .Q 23) ⦄ := by
  have := usize_big
  generalize eT : List.mapIdx _ _ = T
  have lT : T.length = n.val := by simp [← eT, sa.1, sb.1, sc.1]
  unfold dealer.dealt_loop3
  refine index_loop _ (fun k (s : _ × _ × _ × alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) => List.Forall₂ (Holds .Small) s.1.val (A.drop k) ∧
    List.Forall₂ (Holds .Wide) s.2.1.val (B.drop k) ∧ List.Forall₂ (Holds .Q) s.2.2.1.val (C.drop k) ∧ s.2.2.2.val.map (bytes ·.val.val) = T.take k)
    _ _ _ _ (by simp) ⟨hx, hy, hz, rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, y, z, o⟩ hk e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lo : o.val.length = k.val := by simpa [min_eq_left (lT ▸ hk.le)] using congrArg List.length h4
    simp only [dealer.dealt_loop3.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, group_bytes_eq, full_slice]
    step with vector_bytes_spec as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with group_encode_spec W.out g hg as ⟨v, hv, lv⟩
    step with extend_spec (alloc.vec.Vec.with_capacity U8 i3) v.deref (by simp) as ⟨x1, g1⟩
    rw [with_capacity_val, List.nil_append, deref_val] at g1
    step with alloc.vec.Vec.push_spec x1 _ (by rw [g1]; omega) as ⟨x2, g2⟩
    step with remove_first x (sa.1 ▸ hk) h1 as ⟨a, x', a1, a2⟩
    step with remove_first y (sb.1 ▸ hk) h2 as ⟨b, y', b1, b2⟩
    step with remove_first z (sc.1 ▸ hk) h3 as ⟨c, z', c1, c2⟩
    step with put_holds ⟨a, b, c⟩ x2 a1 b1 c1 (sa.2 _ (List.getElem_mem _)) (sb.2 _ (List.getElem_mem _)) (sc.2 _ (List.getElem_mem _))
      (by simp [g2, g1, lv]) as ⟨x3, g3, l3⟩
    step with ending_spec as ⟨d, hd⟩
    step with extend_spec x3 d.val.to_slice (by simp; omega) as ⟨x4, g4⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, a2, b2, c2, ?_⟩
    dsimp only
    rw [ho', List.map_append, h4, List.take_succ_eq_append_getElem (by omega)]
    congr 2
    subst eT
    rw [List.getElem_mapIdx, List.getElem_zip, List.getElem_zip, List.map_singleton, g4, bytes_append, to_slice_val, hd, deref_val, g3, g2, g1, bytes_append, hv, ← cast8]
    rfl
  · rintro it it' ⟨x, y, z, o⟩ e ⟨-, -, -, h4⟩
    simp only [dealer.dealt_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h4.trans (List.take_of_length_le lT.le)⟩
set_option maxHeartbeats 400000 in
theorem dealt_spec (p : Profile) (h : Listed p) (setup fresh : Digest) (y) (e : (dealt p (bytes setup.val) (bytes fresh.val)).run = some y) :
    dealer.dealt p setup fresh ⦃ r => Matches (fun r l => r.1.val.map (bytes ·.val.val) = l) r y ⦄ := by
  have sz := h.sizes
  unfold dealt at e
  obtain ⟨x, ex, e⟩ := drawn_run e
  unfold dealer.dealt
  simp only [bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, ct.open, Array.to_slice_mut,
    uncurry_apply_pair]
  step with encode_spec as ⟨a, ha⟩
  step with oracle_spec "frazil-large/deal" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, hs⟩
  rw [show joined _ = bytes fresh.val ++ profileBytes p ++ bytes setup.val by simp [joined, parts, Array.make, ha]] at hs
  generalize oracle "frazil-large/deal" _ = t at ex e hs
  step with alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 profile.BOTH rfl as ⟨v, _, lv⟩
  step with draw_spec t x ex st hs ⟨v⟩ (lv.trans BOTH_val) as ⟨s5, key, parts, h5, hkey, hparts⟩
  generalize es : (x.1.getD · 0) = s at hkey hparts
  have es' : ∀ i, x.1.getD i 0 = s i := congrFun es
  simp only [es'] at e
  have hkey' : IsKey key.val.deref.val s := deref_val key.val ▸ hkey
  step with correlation_spec _ s hkey' as ⟨γ, hγ⟩
  step with meets_spec γ s hγ as ⟨b, hb⟩
  rw [need_run] at e
  split
  swap
  · rw [if_neg (mt hb.2 ‹_›)] at e
    exact Option.some.inj e ▸ refused
  rw [if_pos (hb.1 ‹_›), need_run] at e
  step with squeeze_array s5 _ h5 as ⟨s8, u, hu, h8⟩
  step with squeeze_array s8 _ h8 as ⟨s11, w, hw, h11⟩
  generalize (Array.repeat 32#usize 0#u8).from_slice u = ρ at hu ⊢
  generalize (Array.repeat 64#usize 0#u8).from_slice w = salt at hw ⊢
  rw [show read t x.2 32 = bytes ρ.val from hu.symm, show read t (x.2 + 32) 64 = bytes salt.val from hw.symm] at e
  step with Mldsa.try_expand_a_exact as ⟨m, whole, m1, _, m3⟩
  split
  swap
  · rw [if_neg (m3 ▸ ‹_›)] at e
    exact Option.some.inj e ▸ refused
  have some' : (expandA ml65 real used (bytes ρ.val)).isSome := m3 ▸ ‹_›
  rw [if_pos some'] at e
  have red : ∀ j < 11, Mldsa.Red parts.val.val[j]! := fun j hj k hk => by
    have := hparts (256 * j + k) (by omega)
    rw [show (256 * j + k) / 256 = j by omega, show (256 * j + k) % 256 = k by omega] at this
    exact_mod_cast this.trans_lt (Int.emod_lt_of_pos _ (show (0 : ℤ) < (q : ℕ) by decide))
  step as ⟨s13, h13, _⟩
  have h13 : s13.val = parts.val.val.take 5 := by simpa using h13
  have r13 : AllRed s13.val 5 := ⟨by simp [h13], fun j hj => by
    rw [h13, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getElem!_eq_getElem?_getD]
    exact red j (by omega)⟩
  step with Mldsa.times_spec (k := 6) (l := 5) m _ s13 (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice m1 r13
    (by rw [to_slice_val, Array.repeat_val, List.length_replicate]; rfl) as ⟨s15, t1, t2, t3⟩
  have l15 : s15.val.length = 6 := by simpa using t3.1
  generalize eT : (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice s15 = T
  have eT : T.val = s15.val := by rw [← eT, Array.from_slice_val _ _ (by simpa using l15)]
  step with add_loop parts red T (eT ▸ t1) as ⟨T', hT'⟩
  have pub : T'.val.flatMap (nats ·.val) = publicOf (bytes ρ.val) (s ·) := public_eq (parts := parts.val.val) (t₁ := T.val) T'.property
    (fun i hi => by rw [← Int.cast_natCast, hparts i hi]; exact ZMod.intCast_mod _ _) (by rw [eT, ← h13]; exact t2) hT'
  step with group_new_spec p _ ρ T' h ⟨by simp, fun j hj => (hT' j hj).1⟩ as ⟨o, ho⟩
  cases o with
  | none => rw [ho] at some'; cases some'
  | some g =>
    obtain ⟨hg, e1, e2, e3, e4⟩ := ho
    have e2 : g.setup = setup ∧ g.kid = salt := by simpa [Array.make] using e2
    rw [← pub, ← e4, ← e3, ← e2.1, ← e2.2, ← show profileBytes g.profile = _ from congrArg _ e1, ← groupBytes] at e
    obtain ⟨A, eA, e⟩ := drawn_run e
    obtain ⟨B, eB, e⟩ := drawn_run e
    obtain ⟨C, eC, e⟩ := drawn_run e
    obtain rfl := Option.some.inj e
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply spec_bind (Pₘ := fun z : Bool × Planes large_engine.base.Small U32 × Planes large_engine.base.Q U32 =>
      z.1 = p.absent ∧ Holds .Small z.2.1 (ringSlots p s) ∧ Holds .Q z.2.2 (turnSlots p s))
    · split
      · step with single_spec _ s hkey' p ‹_› as ⟨c, h1, h2⟩
        exact ⟨by simp [*], h1, h2⟩
      · step with loaded_spec _ s hkey' h.seated (Bool.eq_false_iff.2 ‹_›) as ⟨c, h1, h2⟩
        exact ⟨by simp [*], h1, h2⟩
    rintro ⟨_, c, d⟩ ⟨rfl, hc, hd⟩
    step with LargeEngine.Calls.Planes.new_spec onWide.BaseInst 8#usize profile.GAMMA (by simp) (by simp) as ⟨high, hhigh⟩
    step with high_spec s ⟨γ⟩ hγ high (GAMMA_val ▸ hhigh) as ⟨high', hhigh'⟩
    step with share_spec onSmall.BaseInst (ρ := .Small) nofun p h.seated c _ hc (if p.absent then 1 else p.terms.slots.val) (by split <;> omega)
      (by unfold ringSlots; split <;> simp [LargeEngine.coords, Nat.mul_comm]) s11 (t, x.2 + 96) h11 A eA as ⟨first, s16, f1, h16⟩
    step with share_spec onWide.BaseInst (ρ := .Wide) nofun p h.seated high' _ hhigh' 1 (by omega) rfl s16 _ h16 B eB as ⟨second, s17, f2, h17⟩
    step with share_spec onQ.BaseInst (ρ := .Q) nofun p h.seated d _ hd (if p.absent then 1 else p.terms.slots.val) (by split <;> omega)
      (by unfold turnSlots; split <;> simp [LargeEngine.coords]) s17 _ h17 C eC as ⟨third, _, f3, _⟩
    step with strings_loop g hg p.terms.n sz.2.1 first second third f1 f2 f3
      ⟨(shared_shape eA).1, fun u hu => ⟨((shared_shape eA).2 u hu).1, ((shared_shape eA).2 u hu).2.trans_le (by unfold ringSlots; split <;> simp)⟩⟩
      (shared_shape eB) ⟨(shared_shape eC).1, fun u hu => ⟨((shared_shape eC).2 u hu).1, ((shared_shape eC).2 u hu).2.trans
        (by unfold turnSlots; split <;> rfl)⟩⟩ as ⟨out, hout⟩
    exact hout
theorem deal_spec (p : Profile) (terms) (setup fresh : Digest) (hf : p.terms.f.val < 2 ^ 62) :
    Follows (fun r l => r.val.map (bytes ·.val.val) = l) (dealer.deal p terms setup fresh) (do
      need (Listed p ∧ p.terms = terms) .Order
      need (bytes fresh.val ≠ zeros 64) .Malformed
      dealt p (bytes setup.val) (bytes fresh.val)) := by
  intro y e
  rw [need_run, need_run] at e
  unfold dealer.deal
  step with valid_spec as ⟨b, hb⟩
  split
  swap
  · rw [if_neg fun c => ‹¬ _› (hb.2 c.1)] at e
    exact Option.some.inj e ▸ refused
  step as ⟨c, hc⟩
  split
  · rw [if_neg fun d => hc.1 ‹_› d.2] at e
    exact Option.some.inj e ▸ refused
  rw [if_pos ⟨hb.1 ‹_›, not_not.1 (mt hc.2 ‹_›)⟩] at e
  simp only [lift, bind_tc_ok]
  step as ⟨d, hd⟩
  have hd : d = true ↔ bytes fresh.val = zeros 64 := by
    rw [hd, to_slice_val, to_slice_val, ← bytes_inj, show bytes (Array.repeat 64#usize 0#u8).val = zeros 64 from Pairs.zero_bytes _]
  split
  · rw [if_neg (not_not.2 (hd.1 ‹_›))] at e
    exact Option.some.inj e ▸ refused
  rw [if_pos (mt hd.2 ‹_›)] at e
  step with dealt_spec p (hb.1 ‹_›) setup fresh y e as ⟨r, hr⟩
  rcases r with ⟨v, _⟩ | a <;> rcases y with a' | l <;> try exact hr.elim
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact (spec_ok _).2 hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact (show a = a' from hr) ▸ passed _ _

end Proof.Dealer
end Refine.FrazilLarge
