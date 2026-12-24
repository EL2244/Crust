import Refine.GlazeLasting.Proof.Session.Gate
/-! # Project -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64)
open Refine.MoulinUnaided (secret_new secret_deref)
open MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Wire (Came coinOf unpack formOf)
open MoulinUnaided.Ring (big wrap wrap_eq)

theorem bmod_small {x : ℤ} (h : |x| < 2 ^ 126) : Int.bmod x (2 ^ 128) = x := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem hcast128 (x : I128) : ((IScalar.hcast .U128 x).val : ℤ) = x.val % 2 ^ 128 := by
  rw [IScalar.hcast_val_eq]; simp [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (340282366920938463463374607431768211456 : ℤ) ≠ 0))]
theorem hcast_up {ty} (x : UScalar ty) (h : x.val < 2 ^ 126) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact bmod_small (by rw [abs_lt]; omega)
theorem wrap_add (x y : I128) (h : |x.val + y.val| < 2 ^ 126) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.I128.wrapping_add_val_eq, IScalar.size, IScalarTy.numBits]; exact bmod_small h
theorem one_shl : (1#i128 <<< 72#u32 : Result I128) ⦃ r => r.val = 2 ^ 72 ⦄ := by
  step as ⟨a, ha⟩; rw [ha]; simp only [I128.size, I128.numBits, IScalarTy.numBits]; decide +kernel

theorem came_runs [moulin_unaided.Ext] {L l s fs n b} {i : Usize} (h : Came L l s i.val fs) (w : MoulinUnaided.Wire.Wide) (hf : fs[0]? = some (Plan.field .summed ⟨n, b, 0⟩))
    (hn : n ≤ 2 ^ 20) (hb : 64 < b ∧ b ≤ 100) (hs : s ≤ 32) {β γ} {g : _ → Result β} {t : Option γ} {R}
    (next : ∀ x : alloc.vec.Vec U128, nats x.val = unpack (b + Nat.clog 2 s) n (l.common.getD i []) → Runs (g x) t R) :
    Runs (do let v ← moulin_mpc.channel.Landed.forms L i
             let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v 0#usize
             let y ← moulin_mpc.channel.Landed.impl.common L i
             let x ← moulin_core.pack.Vector.read_wide v1 y
             g x) t R := by
  have := Runs.step (f := g) (came_sums h w hf hn hb hs (g := ok) (post := fun x => Runs (g x) t R) fun x hx => (spec_ok _).2 (next x hx))
  simpa only [LawfulMonad.bind_assoc, bind_tc_ok] using this

variable [X : glaze_lasting.Ext] (w : Words64) {s : session.Session} {σ : Sess}
theorem moved_loop (y : alloc.vec.Vec _) (m : alloc.vec.Vec I128) {Y M : List ℤ} (hy : y.val.map big = Y) (hm : m.val.map (·.val) = M)
    (ly : Y.length = 48) (lm : M.length = 48) (sy : ∀ x ∈ Y, |x| < 2 ^ 80) (sm : ∀ x ∈ M, |x| < 2 ^ 84) :
    session.Session.project_on_loop0 ⟨0#usize, params.MASKS⟩ y m 0#u64 ⦃ r => r.1.val.length = 48 ∧ (∀ i < 48, r.1.val[i]!.val = Y[i]! + M[i]! + 2 ^ 72) ∧
      (r.2.val = 0 ↔ ∀ i < 48, (-2 ^ 72 : ℤ) ≤ Y[i]! + M[i]! ∧ Y[i]! + M[i]! < 2 ^ 72) ⦄ := by
  have := masks_val; have := z_bits_val
  have l1 : y.val.length = 48 := by simpa [← hy] using ly
  have l2 : m.val.length = 48 := by simpa [← hm] using lm
  unfold session.Session.project_on_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec I128 × U64) => r.1.val.length = 48 ∧ (∀ i < 48, r.1.val[i]!.val = if i < k then Y[i]! + M[i]! + 2 ^ 72 else M[i]!) ∧
      (r.2.val = 0 ↔ ∀ i < k, (-2 ^ 72 : ℤ) ≤ Y[i]! + M[i]! ∧ Y[i]! + M[i]! < 2 ^ 72)) _ _ _ _ (by simp) ⟨l2, fun i hi => ?_, by simp⟩ ?_ ?_
  · rw [getElem!_pos m.val i (by omega), if_neg (by simp)]; exact get_of_map (f := fun x : I128 => x.val) hm _
  · rintro i it it' ⟨v, ov⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 48 := by omega
    dsimp only at h1 h2 h3
    simp only [session.Session.project_on_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut, lift]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    have ea : a.val = M[i.val]! := by have := h2 _ hi; rwa [if_neg (lt_irrefl _), getElem!_pos v.val i.val (by omega), ← ha] at this
    have eb : big b = Y[i.val]! := by rw [hb]; exact get_of_map hy _
    have s1 := abs_lt.1 (sy Y[i.val]! (by rw [getElem!_pos Y _ (by omega)]; exact List.getElem_mem _))
    have s2 := abs_lt.1 (sm M[i.val]! (by rw [getElem!_pos M _ (by omega)]; exact List.getElem_mem _))
    refine spec_bind (MoulinUnaided.Ring.low_i128_spec b) fun c hc => ?_
    rw [eb, bmod_small (by rw [abs_lt]; omega)] at hc
    step as ⟨k, hk⟩
    obtain rfl : k = 72#u32 := by scalar_tac
    refine spec_bind one_shl fun d hd => ?_
    have e1 := wrap_add a c (by rw [abs_lt]; omega)
    have e2 := wrap_add (core.num.I128.wrapping_add a c) d (by rw [abs_lt]; omega)
    generalize core.num.I128.wrapping_add (core.num.I128.wrapping_add a c) d = t at e2 ⊢
    step as ⟨u, back, hu, hback⟩
    step as ⟨t', ht'⟩
    · simp [hback]; omega
    obtain rfl : t' = t := by simp [ht', hback]
    have c128 := hcast128 t'
    step as ⟨p, hp⟩; step as ⟨k, hk⟩; step as ⟨q, hq⟩
    have eq : q.val = (IScalar.hcast .U128 t').val / 2 ^ 73 := by
      rw [hq, hp, hk, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]; simp
    have lt : (IScalar.hcast .U128 t').val < 2 ^ 128 := by scalar_tac
    have ec : (UScalar.cast .U64 q).val = q.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    refine ⟨_, rfl, by simp [hback, h1], fun j hj => ?_, ?_⟩
    · by_cases c : j = i.val
      · subst c; rw [if_pos (by omega), ← ea, ← hc]; simp [hback, h1, hi]; omega
      · have := h2 j hj
        simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
        rw [this]; simp [show j < i.val + 1 ↔ j < i.val by omega]
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, h3, ec, eq, Nat.forall_lt_succ_right]
      exact and_congr_right fun _ => by omega
  · rintro it it' ⟨v, ov⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.project_on_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by simpa [hi] using h2 i hi, by simpa using h3⟩
theorem sent_loop (m : alloc.vec.Vec I128) (z : alloc.vec.Vec I128) (hz : z.val = []) (lm : m.val.length = 48)
    (hm : ∀ i < 48, 0 ≤ m.val[i]!.val ∧ m.val[i]!.val < 2 ^ 73) :
    session.Session.project_on_loop1 ⟨0#usize, params.MASKS⟩ z m (alloc.vec.Vec.with_capacity U128 params.MASKS) ⦃ r =>
      r.1.val.map (·.val) = (List.range 48).map (fun i => m.val[i]!.val - 2 ^ 72) ∧ nats r.2.val = (List.range 48).map fun i => m.val[i]!.val.toNat ⦄ := by
  have := masks_val; have := z_bits_val
  unfold session.Session.project_on_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec I128 × alloc.vec.Vec U128) => r.1.val.map (·.val) = (List.range k).map (fun i => m.val[i]!.val - 2 ^ 72) ∧
    nats r.2.val = (List.range k).map fun i => m.val[i]!.val.toNat) _ _ _ _ (by simp) (by simp [hz, nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' ⟨v, u⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 48 := by omega
    have l1 : v.val.length = i.val := by simpa using congrArg List.length h1
    have l2 : u.val.length = i.val := by simpa [nats] using congrArg List.length h2
    simp only [session.Session.project_on_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, lift]
    step as ⟨a, ha⟩
    have ea : m.val[i.val]! = a := by rw [ha, getElem!_pos m.val i.val (by omega)]
    have r := hm _ hi; rw [ea] at r
    refine spec_bind (push_val _ _ (by omega)) fun u' hu => ?_
    step as ⟨b, hb⟩
    obtain rfl : b = a := by rw [ha, hb]
    step as ⟨k, hk⟩
    obtain rfl : k = 72#u32 := by scalar_tac
    refine spec_bind one_shl fun d hd => ?_
    step as ⟨x, hx⟩
    refine spec_bind (push_val _ _ (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simp only [hv, List.map_append, h1, List.range_succ, List.map_singleton, ea, hx, hd]
    · have := hcast128 b
      simp only [hu, List.range_succ, List.map_append, ← h2, List.map_singleton, ea, nats]
      congr 2; omega
  · rintro it it' ⟨v, u⟩ e q
    simp only [session.Session.project_on_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using q⟩

include w
theorem project_law [Matrix.Laws] [Matrix.Drawn] (t) (h : SessionIs s σ) :
    Runs (s.project t) (project σ (coinOf t)).run fun r => Goes σ 3 (Sends σ .project) r.1 r.2 := by
  have en : s.plan.opened.len.val = σ.plan.n := by rw [← h.plan]; simp [planOf, Plan.n]
  have W := wide_of w; unfold MoulinUnaided.Wire.Wide at W
  unfold session.Session.project project
  rw [go_opt, ← en]
  refine Runs.bind (Matrix.Drawn.read t _ (en ▸ h.fine.plan.2.2.1)) fun m G _ hm => ?_
  rw [en] at hm
  unfold session.Session.project_on
  refine turn_gate h.numbers.2.1 2#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 2 := st
  simp only [ended]
  refine Runs.step (spec_mono (Matrix.Laws.short hm) fun b hb => gate (check_alike _ _ hb) (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => ?_)
  have ph := h.fine.phase (by omega); have hz := h.fine.z; rw [if_pos (by omega)] at hz
  simp only [secret_deref, bind_tc_ok]
  refine Runs.step (spec_mono (Matrix.Laws.times _ hm (by rw [← ph.1, ← h.integers.1]; simp) fun a ha => ph.2.1 _ (by
    rw [← h.integers.1]; exact List.mem_map_of_mem (f := fun x : I64 => x.val) (by rwa [deref_val] at ha))) fun v ⟨hv, sv⟩ => ?_)
  rw [deref_val, h.integers.1] at hv
  have lM : (Matrix.times G σ.phase).length = 48 := by simp [Matrix.times, hm.rows.1]
  refine Runs.step (spec_mono (moved_loop _ _ h.integers.2.1 hv hz.2.1 lM hz.2.2 fun x hx => ?_) fun ⟨mv, ov⟩ ⟨l1, g1, g2⟩ => ?_)
  · rw [← hv] at hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact sv a ha
  generalize Matrix.times G σ.phase = M at *
  have eZ : List.zipWith (· + ·) σ.y M = (List.range 48).map fun i => σ.y[i]! + M[i]! :=
    List.ext_getElem (by simp [hz.2.1, lM]) fun i p q => by
      have : i < 48 := by simpa using q
      simp [hz.2.1, lM, this]
  rw [eZ]
  dsimp only at l1 g1 g2
  simp only [Std.uncurry_apply_pair]
  refine gate (check_alike _ _ (by simp only [decide_eq_true_eq, List.forall_mem_map, List.mem_range, ← g2]; scalar_tac))
    (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ ok _ => Runs.some ?_
  have ok := need_ok ok
  simp only [List.forall_mem_map, List.mem_range] at ok
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (sent_loop mv _ (by simpa [hz.1] using h.integers.2.2) l1 fun i hi => by have := ok i hi; rw [g1 i hi]; omega) fun ⟨z, sent⟩ ⟨q1, q2⟩ => ?_
  have e1 : z.val.map (·.val) = (List.range 48).map fun i => σ.y[i]! + M[i]! :=
    q1.trans (List.map_congr_left fun i hi => by rw [g1 i (List.mem_range.1 hi)]; ring)
  have e2 : nats sent.val = ((List.range 48).map fun i => σ.y[i]! + M[i]!).map fun x => (x + 2 ^ 72).toNat := by
    rw [List.map_map]; exact q2.trans (List.map_congr_left fun i hi => by rw [g1 i (List.mem_range.1 hi)]; rfl)
  unfold moulin_core.pack.Vector.integers
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (MoulinUnaided.Wire.write_wide (by simp [MoulinUnaided.Wire.Form.Fine, formOf, W]) (by simp) _ (by simpa [nats] using congrArg List.length e2) ?_
    (by simp [formOf, MoulinUnaided.Wire.Form.len, W])) fun out ho => ?_
  · intro a ha
    rw [deref_val, e2, List.map_map] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := ok i (List.mem_range.1 hi)
    show (σ.y[i]! + M[i]! + 2 ^ 72).toNat < 2 ^ params.Z_BITS.val
    rw [z_bits_val]; omega
  simp only [secret_new, lift, bind_tc_ok, spec_ok]
  have f := h.fine
  refine went ⟨by rw [one_vec, ho, ← e2]; simp [bytes], fun ps hp => ?_⟩
    { h with numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, integers := ⟨h.integers.1, rfl, e1⟩, matrix := .some hm, fine :=
      { f with keys := by simpa [st, Sess.size] using f.keys, phase := fun _ => ⟨ph.1, ph.2.1, fun _ => ph.2.2 (by omega)⟩
               z := by
                 rw [if_neg (by simp)]
                 refine ⟨by simp, fun _ => List.forall_mem_map.2 fun i hi => ?_⟩
                 have := ok i (List.mem_range.1 hi); rw [abs_le]; omega
               verdict := fun _ => f.verdict (by omega), squares := nofun } } ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Plan.fields, sent_plain (hp.symm ▸ show _ < σ.size from h.pairs.2.2.2.2.1) (.inl rfl), pack_length, MoulinUnaided.Wire.Form.len]

end Refine.GlazeLasting.Session
