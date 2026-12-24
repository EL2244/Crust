import Refine.MoulinCore.Proof.Fips.Encode
import Refine.MoulinHelped.Core.Proof.Fips.Verify
open Common Refine.Moulin Refine.Moulin.Fips Shared.Games.Strong.HintBytes
/-! # The bytes of a signature (Algorithm 26) -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core Classical Finset
open Shared.Games.Strong

def marked (h : ℕ → Bool) (k : ℕ) : List ℕ := (List.range k).filter h
theorem places_eq (h : Vec 6 Bool) (g : ℕ → Bool) (e : ∀ i : Fin (6 * 256), g i = h i) : marked g 1536 = places' h := by
  rw [places', marked, show 1536 = 6 * 256 from rfl, ← List.map_coe_finRange_eq_range, List.filter_map]
  exact congrArg _ (List.filter_congr fun i _ => e i)
theorem differing_spec {w : Slice U32} {x : Vec 6 Fq} (hw : Below q w.val x) {w1 : Slice I64} {v : Vec 6 (ZMod 16)}
    (h1 : IntsAre w1.val fun i => (v i).val) :
    fips.differing w w1 ⦃ r => nats r.val = places' fun i => decide (useHint false (x i) ≠ v i) ⦄ := by
  let g (k : ℕ) : Bool := decide (useHint false (wide x k) ≠ wide v k)
  rw [← places_eq _ g fun i => by simp only [g, wide_val]]
  unfold fips.differing fips.differing_loop
  refine range_loop _ 1536 (fun k (p : alloc.vec.Vec Usize) => nats p.val = marked g k) _ _ _ hw.length (by simp) rfl ?_ ?_
  · intro k it it' p hk e hp
    simp only [fips.differing_loop.body, e, bind_tc_ok]
    refine spec_bind (map_read hw k hk) fun f ef => spec_bind (use_hint_spec false ef) fun a ea => ?_
    refine spec_bind (map_read h1 k hk) fun b eb => ?_
    have eb : b.val = (v ⟨k, hk⟩).val := eb
    have test : (a != b) = g k.val := by
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, wide_lt x hk, wide_lt v hk, Ne, Ne, IScalar.eq_equiv, ea, eb,
        Nat.cast_inj, (ZMod.val_injective 16).eq_iff]
    have len : p.val.length ≤ k.val := by
      rw [← nats_length, hp]; exact (List.length_filter_le ..).trans List.length_range.le
    rw [test, marked, List.range_succ, List.filter_append, List.filter_singleton]
    split <;> rename_i c
    · refine spec_bind (alloc.vec.Vec.push_spec p k (by scalar_tac)) fun p' e' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [e', nats_append, hp, c]; rfl
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [eq_false_of_ne_true c, hp]; exact (List.append_nil _).symm
  · intro it p e hp
    simp only [fips.differing_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨p, rfl, hp⟩

theorem packed_spec {n : ℕ} {z : Slice I64} {x : Fin n → ℤ} (h : IntsAre z.val x) (hx : ∀ i, -524288 < x i ∧ x i < 524288) :
    fips.packed z ⦃ r => nats r.val = List.ofFn fun i => (524288 - x i).toNat ⦄ := by
  unfold fips.packed fips.packed_loop
  have hl : z.len.val = n := h.length
  refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => (524288 - x i).toNat) i) _ _ (fun k => do
    let i ← z.index_usize k; let i1 ← fips.GAMMA1; let i2 ← i1 - i; Std.lift (IScalar.hcast .U64 i2))
    (fun i it it' v e => by simp [fips.packed_loop.body, e]) (fun it v e => by simp [fips.packed_loop.body, e]) ?_)
    fun r hr => nats_eq (hr.1.trans hl) hr.2
  intro k hk
  rw [hl] at hk
  refine spec_bind (map_read h k hk) fun f ef => ?_
  have ef : f.val = x ⟨k, hk⟩ := ef
  have := hx ⟨k, hk⟩
  simp only [gamma1_eq, Std.lift, bind_tc_ok]
  step as ⟨y, e⟩
  rw [IScalar.hcast_val_eq, wide_lt _ hk, e, ef]
  simp only [UScalarTy.numBits]
  omega

theorem below_spec (p : Slice Usize) (e : Usize) :
    fips.below p e ⦃ r => r.val = (nats p.val).countP fun a => decide (a < e.val) ⦄ := by
  unfold fips.below fips.below_loop
  refine range_loop _ p.val.length (fun k (c : Usize) => c.val = ((nats p.val).take k).countP fun a => decide (a < e.val)) _ _ _ rfl
    (by simp) rfl ?_ ?_
  · intro k it it' c hk en hc
    simp only [fips.below_loop.body, en, bind_tc_ok]
    have le : c.val ≤ k.val := hc ▸ List.countP_le_length.trans (List.length_take_le ..)
    step as ⟨x, ex⟩
    have more : (nats p.val).take (k.val + 1) = (nats p.val).take k.val ++ [x.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk), ex]; simp [nats]
    rw [more, List.countP_append, List.countP_singleton, ← hc]
    split <;> rename_i d
    · step as ⟨c', e'⟩
      exact ⟨_, rfl, by rw [e', if_pos (by simpa using d)]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simpa using d)]; rfl⟩
  · intro it c en hc
    simp only [fips.below_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨c, rfl, by rwa [← nats_length, List.take_length] at hc⟩

theorem bytes_loop (body : core.ops.range.Range Usize × alloc.vec.Vec U8 →
      Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (n : Usize) (f : ℕ → Fin 256) (out : alloc.vec.Vec U8) (small : out.val.length + n.val < 2 ^ 16)
    (hs : ∀ (i : Usize) it it' v, i.val < n.val → next it = ok (some i, it') → v.val.length < 2 ^ 16 →
      body (it, v) ⦃ r => ∃ x v', r = .cont (it', v') ∧ v'.val = v.val ++ [x] ∧ Rust.byte x = f i.val ⦄)
    (hd : ∀ it v, next it = ok (none, it) → body (it, v) = ok (.done v)) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++ (List.range n.val).map f ⦄ := by
  refine range_loop _ n.val (fun k v => Rust.bytes v.val = Rust.bytes out.val ++ (List.range k).map f) _ _ _ rfl (by simp) (by simp) ?_
    fun it v e h => hd it v e ▸ (spec_ok _).2 ⟨v, rfl, h⟩
  intro i it it' v hi e h
  have l := congrArg List.length h
  simp only [Rust.bytes_length, List.length_append, List.length_map, List.length_range] at l
  refine spec_mono (hs i it it' v hi e (by omega)) ?_
  rintro _ ⟨x, v', rfl, e', hx⟩
  exact ⟨v', rfl, by rw [e', Rust.bytes_append, h, List.range_succ, List.map_append, List.append_assoc, Rust.bytes_cons, hx]; rfl⟩
theorem byte_cast' (i : Usize) : Rust.byte (UScalar.cast .U8 i) = .ofNat 256 i.val := Fin.ext (UScalar.cast_val_eq ..)
theorem write_places_spec (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 4000) (p : Slice Usize) :
    fips.write_places out p ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++
      (List.range 55).map fun j => Fin.ofNat 256 ((nats p.val).getD j 0 % 256) ⦄ := by
  unfold fips.write_places fips.write_places_loop
  rw [← omega_val]
  refine bytes_loop _ _ _ _ (by rw [omega_val]; omega) ?_ fun it v e => by simp [fips.write_places_loop.body, e]
  intro i it it' v hi e l
  have cs := consts
  simp only [fips.write_places_loop.body, e, bind_tc_ok, Std.lift, uncurry_apply_pair]
  split <;> rename_i c
  · step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨v', ev⟩
    refine ⟨_, _, rfl, ev, ?_⟩
    rw [byte_cast', ey, n_val, ex, List.getD_eq_getElem _ _ (by simpa using c)]; simp [nats]
  · step as ⟨v', ev⟩
    refine ⟨_, _, rfl, ev, ?_⟩
    rw [List.getD_eq_default _ _ (by simpa using c)]; rfl
theorem write_counts_spec (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 4000) (p : Slice Usize) :
    fips.write_counts out p ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++
      (List.range 6).map fun i => Fin.ofNat 256 ((nats p.val).countP fun a => decide (a < 256 * (i + 1))) ⦄ := by
  unfold fips.write_counts fips.write_counts_loop
  rw [← k_val]
  refine bytes_loop _ _ _ _ (by rw [k_val]; omega) ?_ fun it v e => by simp [fips.write_counts_loop.body, e]
  intro i it it' v hi e l
  have cs := consts
  simp only [fips.write_counts_loop.body, e, bind_tc_ok, Std.lift]
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  refine spec_bind (below_spec p y) fun c ec => ?_
  step as ⟨v', ev⟩
  refine ⟨_, _, rfl, ev, ?_⟩
  rw [byte_cast', ec, ey, ex, n_val]
theorem hint_bytes (P : List ℕ) : bytes' P = (List.range 55).map (fun j => Fin.ofNat 256 (P.getD j 0 % 256)) ++
    (List.range 6).map fun i => Fin.ofNat 256 (P.countP fun a => decide (a < 256 * (i + 1))) :=
  List.ext_getElem (by simp [bytes']) fun j _ _ => by
    simp only [bytes', List.getElem_ofFn, cell', List.getElem_append, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range, dite_eq_ite]

variable [X : moulin_core.Ext] {k : fips.PublicKey} {rho : Fin 32 → Fin 256} {A : Mat} {T : Vec 6 Fq}
/-- signature gives the bytes of the signature with the hints that w1 asks for, if it has at most 55 hints and the verifier accepts it, and else none. -/
theorem signature_spec (h : PublicKeyIs k rho A T) (mu : Array U8 64#usize) (c : Array U8 48#usize)
    {z : Slice I64} {x : Vec 5 ℤ} (hz : IntsAre z.val x) (hx : ∀ i, |x i| ≤ 4190208) {w1 : Slice I64} {v : Vec 6 (ZMod 16)}
    (h1 : IntsAre w1.val fun i => (v i).val) :
    fips.PublicKey.signature k mu c z w1 ⦃ r =>
      let s := hintedSig X.H ⟨rho, A, high T⟩ (Rust.bytes c.val) (modq x) v
      r.map (Rust.bytes ·.val) = if #{i | s.h i} ≤ 55 ∧ Accepts X.H ⟨rho, A, high T⟩ (Rust.bytes mu.val) s then some (sigEncode s) else none ⦄ := by
  generalize hs : hintedSig X.H ⟨rho, A, high T⟩ (Rust.bytes c.val) (modq x) v = s
  have ct : s.ct = Rust.bytes c.val := hs ▸ rfl
  have ez : centred s.z = x := hs ▸ funext fun i => (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by
    have := abs_le.1 (hx i); rw [show ((q : ℕ) : ℤ) = 8380417 from rfl]; constructor <;> omega⟩
  unfold fips.PublicKey.signature
  refine spec_bind (near_spec h c hz) fun w hw => ?_
  rw [← deref_val] at hw
  refine spec_bind (differing_spec hw h1) fun p hp => ?_
  replace hp : nats p.val = places' s.h := by rw [hp, ← hs, hintedSig]
  have count : p.len.val = #{i | s.h i} := by rw [← length_places', ← hp, nats_length]; rfl
  dsimp only
  split <;> rename_i many
  · exact (spec_ok _).2 (by rw [if_neg fun t => by have := t.1; have := omega_val; scalar_tac]; rfl)
  have few : #{i | s.h i} ≤ 55 := by have := omega_val; scalar_tac
  rw [gamma1_eq, bind_tc_ok]
  refine spec_bind (within_spec hz _ (by decide)) fun b hb => ?_
  replace hb : b = true ↔ ∀ i, -524288 < x i ∧ x i < 524288 := hb
  split <;> rename_i inside
  swap
  · refine (spec_ok _).2 (by
      rw [if_neg fun t => inside (hb.2 fun i => ?_)]
      · rfl
      · have := t.2.1
        rw [ez, size, Finset.sup_lt_iff (by decide)] at this
        have := this i (mem_univ i); omega)
  have inside := hb.1 inside
  simp only [pack.Vector.integers, Std.lift, bind_tc_ok]
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun o eo => ?_
  have eo : o.val = c.val := (congrArg Slice.val eo).symm.trans (Array.val_to_slice _)
  refine spec_bind len_l_spec fun n hn => spec_bind (packed_spec hz inside) fun y hy => ?_
  refine spec_bind (pack_spec (n := 5 * 256) n _ o (by rw [deref_val]; exact hy) hn (by decide) (by decide)
    (by rw [eo]; exact c.property.le) rfl fun i => by have := inside i; show _ < 2 ^ 20; omega) fun o1 e1 => ?_
  have l1 : o1.val.length = 3248 := by
    rw [← Rust.bytes_length, e1, List.length_append, Rust.bytes_length, eo, c.property, bitPack, List.length_ofFn]; rfl
  refine spec_bind (write_places_spec o1 (by omega) _) fun o2 e2 => ?_
  have l2 : o2.val.length = 3303 := by
    rw [← Rust.bytes_length, e2, List.length_append, Rust.bytes_length, l1, List.length_map, List.length_range]
  refine spec_bind (write_counts_spec o2 (by omega) _) fun o3 e3 => ?_
  have lc : s.ct.length = 48 := by rw [ct, Rust.bytes_length]; exact c.property
  have form := sigEncode_eq lc (fun i => by rw [ez]; have := inside i; omega) few
  have all : Rust.bytes o3.val = sigEncode s := by
    rw [e3, e2, e1, deref_val, hp, List.append_assoc _ _ (List.map ..), ← hint_bytes, form, SigBytes.sigBytes, ct, ez, eo]; rfl
  have head : (sigEncode s).take 48 = Rust.bytes c.val := by
    rw [form, SigBytes.sigBytes, List.append_assoc, List.take_left' lc, ct]
  refine spec_bind (verified_spec h mu _ (by rw [deref_val, ← Rust.bytes_length, all, sigEncode_length lc])) fun a ha => ?_
  rw [deref_val, all, sigOf_sigEncode lc (fun i => by rw [ez]; have := inside i; omega) few] at ha
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left'] at ha
  split <;> rename_i yes
  · exact (spec_ok _).2 (by rw [if_pos ⟨few, ha.1 yes⟩, ← all]; rfl)
  · exact (spec_ok _).2 (by rw [if_neg fun t => yes (ha.2 t.2)]; rfl)
end Refine.Helped.Fips
