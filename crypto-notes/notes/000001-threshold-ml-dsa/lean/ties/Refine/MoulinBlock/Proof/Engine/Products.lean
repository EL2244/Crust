import Refine.MoulinBlock.Proof.Engine.Projections
import Refine.MoulinUnaided.Proof.Driver
/-! # src/engine/lattice.rs: the multiply step and its reply, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
set_option maxRecDepth 4000
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
/-- A summed field of integers in a reply. -/
theorem came_sums {s L a l} (h : Came P D s L a l) (hW : Wire.Wide) {k n b} (hf : (shape D P.opened P.held s)[k]? =
    some (field .summed [⟨n, b, 0⟩])) (i : Usize) (hi : i.val = a.val + k) :
    (∀ {β} {g : _ → Result β} {post}, (∀ v, formOf v = ⟨n, b + Nat.clog 2 D.T, 0⟩ → g v ⦃ post ⦄) →
      (do let v ← channel.Landed.forms L i
          let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v 0#usize
          g v1) ⦃ post ⦄) ∧
    channel.Landed.impl.common L i ⦃ y => bytes y.val = l.common.getD (a + k) [] ∧ Fits [⟨n, b + Nat.clog 2 D.T, 0⟩] (bytes y.val) ⦄ := by
  obtain ⟨e, fit⟩ := h.fits k _ hf
  have same : (field .summed [⟨n, b, 0⟩]).common l.parties = [⟨n, b + Nat.clog 2 D.T, 0⟩] := by
    simp [field, Wire.Field.common, Wire.Form.summed, Wire.Parties.places, h.signers]
  rw [same] at fit
  refine ⟨fun next => spec_bind (forms_spec h.landed (hi ▸ e)) fun v hv => ?_,
    spec_mono (Wire.common_spec hW h.landed (hi ▸ (List.getElem?_eq_some_iff.1 e).1)) fun y hy => by rw [hy, hi]; exact ⟨rfl, fit⟩⟩
  rw [same] at hv
  have len : v.val.length = 1 := by simpa [Wire.formsOf] using congrArg List.length hv
  step as ⟨w, hw⟩
  exact next w (by simpa [Wire.formsOf, hw] using List.getElem_of_eq hv (i := 0) (by simp [Wire.formsOf, len]))
omit X in
theorem size_le_abs {x : O} {b : ℕ} : size x ≤ b ↔ ∀ i < 16384, |co x i| ≤ b := by
  rw [Moulin.Engine.size_le_iff]
  refine ⟨fun h i _ => by have := h i; rw [abs_le]; omega, fun h i => ?_⟩
  by_cases c : i < 16384
  · have := h i c; rw [abs_le] at this; omega
  · rw [co_eq_zero _ (by omega)]; simp
/-- The joint key's quotient and rest, coefficient by coefficient. -/
theorem omega_co (E : Scene G) {i : ℕ} (hi : i < 16384) : let v := Int.bmod (co (E.V (.line (.ko 0))) i) (value .Q2)
    co (E.Ω 0) i = rnd v Γ ∧ co (cen QK (E.V (.line (.ko 0))) - Γ • E.Ω 0) i = v - Γ * rnd v Γ := by
  have c : co (cen QK (E.V (.line (.ko 0)))) i = Int.bmod (co (E.V (.line (.ko 0))) i) (value .Q2) := by
    rw [co_cen, value_eq.2.1, bmod_val _ (by decide)]
  have o : co (E.Ω 0) i = rnd (Int.bmod (co (E.V (.line (.ko 0))) i) (value .Q2)) Γ := by
    rw [Scene.Ω, rounded, co_onCo, if_pos hi, c]
  exact ⟨o, by rw [co_sub, c, co_smul, o]⟩
theorem InPlace.scene {E : Scene G} (h : InPlace P D) (et : E.t = D.t) (el : E.L = D.L) : InPlace P E := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := E
  obtain rfl : t = D.t := et
  obtain rfl : L = D.L := el
  exact ⟨⟨h.laid.1, h.laid.2, h.laid.3, h.laid.4, h.laid.5, h.laid.6, h.laid.7⟩, h.2, h.3, h.4⟩
omit X in
theorem FieldsAre.of_upload {S f B B'} (h : FieldsAre D S f B) (e : ∀ y : _root_.MoulinBlock.Engine.Field G, y.step = 1 → B' y = B y) : FieldsAre D S f B' := by
  have ua (i k) := e (.line (.ua i k)) rfl
  have ub (k) := e (.line (.ub k)) rfl
  have cb (k) := e (.line (.cb k)) rfl
  have cm (k) := e (.cm k) rfl
  exact ⟨by simpa only [ua] using h.ua, e (.ka 0) rfl ▸ h.ka, e (.kb 0) rfl ▸ h.kb, by simpa only [ub] using h.ub, e (.line .ca) rfl ▸ h.ca,
    by simpa only [cb] using h.cb, by simpa only [cm] using h.cm⟩
omit X in
theorem first_congr {E F : Scene G} (x : FirstDraws G) (hs : E.s = F.s) (ht : E.t = F.t) (hl : E.L = F.L) : E.first x = F.first x := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := E
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := F
  cases hs; cases ht; cases hl
  funext y; rcases y with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem key_bound_spec (n : Usize) {T : ℕ} (hn : n.val = T) (few : T ≤ 128) : key_bound n ⦃ b => Ring.big b = 27 * 2 ^ 38 * T ⦄ := by
  unfold key_bound
  step as ⟨i, hi⟩
  have hi : i.val = T := by rw [hi, UScalar.cast_val_eq, hn]; exact Nat.mod_eq_of_lt (few.trans_lt (by decide))
  exact spec_bind bounds.2.2.1 fun b0 h0 => spec_mono (mul_u64_spec _ _) fun b hb => by
    rw [hb, h0, hi, wrap_eq (by rw [abs_lt]; clear * - few; omega)]
attribute [local irreducible] elem chain residuesIn sumsIn
include hH hP in
set_option maxHeartbeats 800000 in
theorem multiply_step : ∀ e s c L a l t d f, Is H P D 2 e s → CrsIs P D c → Came P D .jointKey L a l → KeyOf d f →
    multiply e c L a t d ⦃ r => Ends (fun b o => Is H P D 3 r.2 o.1 ∧ owned b.1.val = o.2.1 ∧ Holding b.2.val o.2.2) r.1
      (s.multiply H P.j l a (coinOf t) f) ⦄ := by
  rintro e s c L a l t d f ⟨hb, hk, hm, hph, hym, ymb⟩ hc hl hd
  have caps := hP.laid.caps; have few := hP.parties.2; have hW := hP.wide; have big := usize_big
  obtain ⟨sS, sT, sL⟩ := hb.scene
  have np : P.s.parties.val.length = D.T := by simpa [nats, (signers_facts D).1] using congrArg List.length hP.parties.1
  have eT : s.D.T = D.T := by unfold Scene.T; rw [sT]
  unfold KeyOf at hd
  unfold Held.multiply; rw [← hd]
  generalize hE : ({ took s.D l a 2 .jointKey with c1 := coin1 s.D ((coinOf t).stream H) } : Scene G) = E
  have ⟨eS, eT', eL, eC⟩ : E.s = D.s ∧ E.t = D.t ∧ E.L = D.L ∧ E.c1 = coin1 D ((coinOf t).stream H) :=
    hE ▸ ⟨sS, sT, sL, coin1_congr sT _⟩
  have eK : E.V (.line (.ko 0)) = elem 1 (fun i => 2 ^ 41 * sumsIn D.T 77 16384 (l.common.getD a []) i) 0 := by
    rw [← hE]; simp only [took, _root_.MoulinBlock.Engine.Field.step, if_true, got, add_zero, eT]
  have eV (y : _root_.MoulinBlock.Engine.Field G) (hy : y.step ≠ 2) : E.V y = s.D.V y := by rw [← hE]; exact if_neg hy
  have ph : E.phase s.x = s.D.phase s.x := by unfold Scene.phase; rw [eS, sS]
  have ET : E.T = D.T := by unfold Scene.T; rw [eT']
  obtain ⟨form, common⟩ := came_sums hl hW (k := 0) (n := 16384) (b := 77) rfl a rfl
  unfold multiply
  refine form fun v hv => spec_bind common fun y ⟨hy, fit⟩ => ?_
  have k41 : engine.params.KEY_CUT.val = 41 := by simp [engine.params.KEY_CUT]
  refine spec_bind (uncut_spec _ (.inl k41) few v (by rw [hv, k41]) y (hv ▸ fit)) fun ko hko => ?_
  rw [k41, hy, add_zero, ← eK] at hko
  refine spec_bind (key_bound_spec _ (T := D.T) (by rw [hb.setting]; simp [np]) few) fun b eb => spec_bind bounds.1 fun g hg => ?_
  refine spec_bind (split_spec (holds_one.1 hko) (by decide) g b b (.inl ⟨rfl, hg⟩) (by clear * - eb few; omega)) fun ⟨ms, ok1⟩ ⟨m1, m2⟩ => ?_
  have e1 : ok1 = true ↔ E.E1 := by
    rw [m2, hg, eb]; unfold Scene.E1
    rw [Fin.forall_fin_one, size_le_abs, size_le_abs, ET, ← forall₂_and]
    refine forall₂_congr fun i hi => ?_
    rw [(omega_co E hi).1, (omega_co E hi).2]; push_cast; rfl
  simp only [Std.uncurry_apply_pair, Wire.check_eq, bind_tc_ok] at m1 ⊢
  cases ok1
  · have : ¬ E.E1 := by simpa using e1
    simp [Wire.branch_err, Wire.asks, Wire.check, this, Ends, Bind.bind, Except.bind]
  have one : E.E1 := e1.1 rfl
  have hms : Short ms.val 1 1 (fun _ => E.Ω 0) (2 ^ 50) := ⟨⟨m1.1, fun i hi => by rw [m1.2 i hi, coefs_one _ hi, (omega_co E hi).1, hg]⟩,
    fun _ _ => in_any _, fun _ _ => (one 0).1.trans (by rw [ET]; omega)⟩
  simp only [if_true, Wire.branch_ok, bind_tc_ok, secret_deref, secret_new]
  have sc : s.D.s = D.s ∧ s.D.t = D.t ∧ s.D.L = D.L := ⟨sS, sT, sL⟩
  refine spec_bind (projections_spec hH hP (e := { e with ko := ko }) (s := s)
    ⟨hb.setting, sc, hb.bits, hb.opened, hb.gap, hb.errors, hb.e0, hb.e1, hb.committed, hb.iv⟩ hph hym ymb t) fun o ⟨y, o1, o2, o3⟩ => ?_
  have wr (i k) : s.w (.rk i k) = s.x.w (.rk i k) := hk.w _ fun _ h => nomatch h
  have ws : s.w .sk = s.x.w .sk := hk.w _ fun _ h => nomatch h
  have sg : signers E = signers D := by unfold signers; rw [eT']
  have ey : y = E.proj s.own := by
    have rk := List.forall₂_iff_get.1 hb.opened.rk
    obtain ⟨lt, ej⟩ := List.getElem?_eq_some_iff.1 hP.place
    have own := rk.2 P.s.place.val (by rw [rk.1]; exact lt) lt
    simp only [List.get_eq_getElem, ej, mem_singleton, if_true] at own
    have := proj_eq (E := E) (f := (coinOf t).stream H) (eC.trans (coin1_congr eT' _).symm) (eL ▸ caps.1) (ET ▸ hP.parties.2) (sg ▸ hP.place) s.own
      (fun i c k ne => ⟨?_, hb.errors.others i k ne⟩) ⟨fun k => ⟨?_, ?_⟩, fun k => ?_⟩
    · funext i r
      obtain ⟨a0, a1, a2⟩ := o3 r; obtain ⟨b0, b1, b2⟩ := this r
      simp only [Held.own, wr] at b0 b1 b2
      rw [eL] at b0; rw [ET] at b2
      fin_cases i
      exacts [a0.trans b0.symm, a1.trans b1.symm, a2.trans b2.symm]
    · obtain ⟨q, lq, rfl⟩ := List.getElem_of_mem ((signers_facts D).2.2 i |>.2 (eT' ▸ c))
      have := rk.2 q (by rw [rk.1]; exact lq) lq
      simp only [List.get_eq_getElem, mem_singleton, ne, if_false] at this
      exact (wr _ k).trans (this.2 k)
    · simpa only [Held.own, wr, nth, k.2, dif_pos] using own.inside k k.2
    · simpa only [Held.own, nth, k.2, dif_pos] using hb.errors.e2.inside k k.2
    · simpa only [Held.own, nth, k.2, dif_pos] using hb.errors.e3.inside k k.2
  subst ey
  refine spec_bind (write_spec o.deref (by rw [deref_val]; exact o1) fun i r => ?_) fun wr hwr => ?_
  · have := ymb i r; have := o2 i r; rw [Pi.add_apply, Pi.add_apply]; rw [abs_lt] at *; rw [abs_le] at this; omega
  by_cases two : E2 true 1 (s.x.ym + E.proj s.own)
  swap
  · simp only [Wire.check, two, if_false] at hwr
    match wr, hwr with
    | .Err _, rfl => simp [Wire.branch_err, Wire.asks, Wire.check, one, two, Ends, Bind.bind, Except.bind]
  simp only [Wire.check, two, if_true] at hwr
  match wr, hwr with
  | .Ok pr, hpr => ?_
  simp only [Wire.branch_ok, bind_tc_ok, hb.setting]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec I64 => Short v.val 1 1 (fun _ => if P.s.place.val = 0 then E.Ω 0 else 0) (2 ^ 50)) ?_ fun ad had => ?_
  · split
    · rename_i c
      have c : P.s.place.val = 0 := congrArg UScalar.val c
      rw [vec_clone' core.clone.CloneI64 fun _ => rfl]; simp only [c, if_true]; exact (spec_ok _).2 hms
    · rename_i c
      have c : ¬ P.s.place.val = 0 := fun h => c (UScalar.eq_of_val_eq h)
      simp only [c, if_false]
      exact spec_mono (zeros_spec _) fun v hv => ⟨⟨hv.1.trans n_val, fun i hi => by rw [hv.2 i (hi.trans_eq n_val.symm), coefs_one _ hi, co_zero]; rfl⟩,
        fun _ _ => in_any _, fun _ _ => by rw [Moulin.Engine.size_eq_zero.2 rfl]; exact Nat.zero_le _⟩
  have hc' : CrsIs P E c := ⟨by unfold Scene.cts; rw [eL, eS]; exact hc.a, eS ▸ hc.ka, eS ▸ hc.ca, eS ▸ hc.cb, eS ▸ hc.cm, eS ▸ hc.ae,
    eS ▸ hc.inside, by rw [eS, eT']; exact hc.escrow⟩
  have hP' : InPlace P E := hP.scene eT' eL
  have hct : CtsAre e.ct.val E := ⟨by rw [hk.ct.1, sL, eL], fun k hk' => by
    have := hk.ct.2 k (by unfold Scene.cts at hk' ⊢; rwa [sL, ← eL])
    rwa [Scene.ct, ← eV _ (by simp [_root_.MoulinBlock.Engine.Field.step])] at this⟩
  have hph' : PhasesAre e.phases.val E (s.D.phase s.x) := by unfold PhasesAre at *; rwa [eL]
  refine spec_bind (less_short had (y := e.own.lk.deref) (deref_val _ ▸ hk.lk) (by norm_num)) fun wl hwl =>
    spec_bind (pairs_new (D := E) (ph := s.D.phase s.x) _ (l := e.own.sk.deref) (l' := wl.deref) (deref_val _ ▸ hb.gap.sk)
      (deref_val _ ▸ hwl)) fun pa hpa => ?_
  refine spec_bind (send_spec hH hP' hc' d (ct := e.ct.deref) (by rwa [deref_val]) (l := e.phases.deref) (by rwa [deref_val]) hpa)
      fun ⟨pb, sh⟩ ⟨s1, s2⟩ => ?_
  simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok] at s1 s2 ⊢
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (alloc.vec.Vec U8) => owned r.val = bytes pb.val :: owned pr.val) ?_ fun da hda => ?_
  · have l3 : pr.val.length = 3 := by simpa [owned] using congrArg List.length hpr
    unfold multiply_loop
    refine push_loop (fun v : alloc.vec.Vec (alloc.vec.Vec U8) => v.val) (fun i x => x = pr.val[i]!) (fun _ => True) _ _ _ _ (by decide) trivial ?_ ?_
    · intro i it it' u _ hi e' _ len
      have hi : i.val < 3 := hi
      simp only [multiply_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨z, hz⟩
      rw [vec_clone, bind_tc_ok]
      exact spec_bind (push_val _ _ (by simp [alloc.slice.Slice.into_vec] at len; omega)) fun u' hu =>
        (spec_ok _).2 ⟨_, z, rfl, hu, by rw [hz, getElem!_pos]⟩
    · intro it it' u k e' _ h1 h2 h3
      simp only [multiply_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      have : k = pr.val := List.ext_getElem (h2.trans l3.symm) fun i p q => by
        have := h3 i (q.trans_eq l3); rwa [getElem!_pos k i p, show (0#usize : Usize).val + i = i from zero_add _, getElem!_pos _ i q] at this
      exact (spec_ok _).2 ⟨_, rfl, by simp [h1, this, owned, alloc.slice.Slice.into_vec]⟩
  refine spec_bind (Pₘ := fun c => c = t) ?_ fun c' ec => ?_
  · have cl {n} (a : Array U8 n) : core.array.CloneArray.clone core.clone.CloneU8 a = ok a := by
      obtain ⟨_, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 a fun _ _ => rfl); rw [e, h]
    simp only [toss.Coin.Insts.CoreCloneClone.clone, cl, Std.lift, bind_tc_ok, spec_ok]
  unfold moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
  step
  have ow : s.ow = fun p => E.dot p (s.D.phase s.x) (s.D.phase s.x) := by
    funext p; unfold Held.ow Scene.dot Scene.pair; rw [eL, sL]
  have lk : (fun r => s.w (.lk r)) = fun _ => s.w (.lk 0) := funext fun r => by rw [Subsingleton.elim r 0]
  simp only [Wire.check, one, two, if_true, Bind.bind, Except.bind, Pure.pure, Except.pure, Ends]
  refine ⟨⟨⟨rfl, ⟨eS, eT', eL⟩, hb.bits, hb.opened, hb.gap, hb.errors, hb.e0, hb.e1, hb.committed, hb.iv⟩,
    ⟨hk.w, hk.lk, hk.os, hk.on, hk.sums.of_upload fun y hy => eV y (by omega), hct⟩, ⟨hko, hms⟩, ?_, by rw [← ph] at hph; exact hph, t, by rw [ec]; rfl, eC⟩, ?_, ?_⟩
  · exact hm.trans (first_congr s.x (eS.trans sS.symm) (eT'.trans sT.symm) (eL.trans sL.symm)).symm
  · rw [hda, hpr, s1, ow, lk, ws]; rfl
  · exact s2
include hH hP in
theorem projected_step : ∀ e s L a l, Is H P D 3 e s → Came P D .multiply L a l →
    projected e L a ⦃ r => Ends (fun _ o => Is H P D 4 r.2 o) r.1 (s.projected l a) ⦄ := by
  rintro e s L a l ⟨hb, hk, ho, hm, hph, t, ht, hc1⟩ hl
  have few := hP.parties.2; have hW := hP.wide; have big := usize_big
  have np : e.setting.parties.val.length = D.T := by
    rw [hb.setting]; simpa [nats, (signers_facts D).1] using congrArg List.length hP.parties.1
  have eT : s.D.T = D.T := by unfold Scene.T; rw [hb.scene.2.1]
  have lt := came_few hl (k := 3) (by simp [shape])
  unfold projected projected_loop Held.projected
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec I128 => Ints v.val 768 (rows (projectionsIn s.D l a)) ∧ ∀ x ∈ v.val, |x.val| < 2 ^ 76) ?_
    fun pr ⟨p1, p2⟩ => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec I128) => Ints v.val (256 * k) (rows (projectionsIn s.D l a)) ∧ ∀ x ∈ v.val, |x.val| < 2 ^ 76)
      _ _ _ _ (by decide) ⟨⟨rfl, by simp⟩, by simp⟩ ?_ ?_
    · rintro i it it' v hi e' ⟨h1, h2⟩
      have hi : i.val < 3 := hi
      simp only [projected_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      have sh : (shape D P.opened P.held .multiply)[1 + i.val]? = some (field .summed [⟨256, prBits i, 0⟩]) := by
        simp [shape, add_comm 1, hi]
      step; step as ⟨j, hj⟩
      refine (came_sums hl hW sh j (by omega)).1 fun w hw => ?_
      step; step as ⟨j', hj'⟩
      refine spec_bind (came_sums hl hW sh j' (by omega)).2 fun y ⟨hy, fit⟩ => ?_
      have n : (alloc.vec.Vec.len e.setting.parties).val = D.T := by simp [np]
      refine spec_bind (read_spec i hi _ (by omega) w (by rw [hw, n]) y (hw ▸ fit) v h1.1) fun r ⟨u, r1, r2, r3⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_, fun x hx => (List.mem_append.1 (r1 ▸ hx)).elim (h2 x) (r2 x)⟩
      have := ints_append h1 r3
      refine ⟨by rw [r1, this.1]; ring, fun c hc => ?_⟩
      rw [r1, this.2 c (by omega)]; dsimp only; split
      · rfl
      · rw [rows, show c / 256 = i.val by omega, show c % 256 = c - 256 * i.val by omega, nth, nth, dif_pos hi, dif_pos (by omega),
          projectionsIn, hy, n, eT, add_assoc]
    · intro it it' v e' h
      simp only [projected_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  have small (i r) : |projectionsIn s.D l a i r| < 2 ^ 76 := by
    have := p1.2 (256 * i.val + r.val) (by omega)
    rw [rows, show (256 * i.val + r.val) / 256 = i by omega, show (256 * i.val + r.val) % 256 = r by omega, nth, nth, dif_pos i.2,
      dif_pos r.2, getElem!_pos _ _ (by rw [p1.1]; omega)] at this
    exact this ▸ p2 _ (List.getElem_mem _)
  rw [show e.toss = some t from ht]
  simp only [core.option.Option.take, Std.uncurry_apply_pair, Wire.due_some, Wire.branch_ok, bind_tc_ok]
  refine spec_bind (links_new t pr p1 small _ (by simp [np, few])) fun k hk' => ?_
  rw [show (alloc.vec.Vec.len e.setting.parties).val = s.D.T by simp [np, eT]] at hk'
  by_cases two : E2 true s.D.T (projectionsIn s.D l a) <;> simp only [Wire.check, two, if_true, if_false] at hk'
  · match k, hk' with
    | .Ok k, hk' =>
      simp only [Wire.branch_ok, bind_tc_ok, spec_ok]
      simp only [Wire.check, two, if_true, Bind.bind, Except.bind, Pure.pure, Except.pure, Ends]
      exact ⟨⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8, hb.9, hb.10⟩, ⟨hk.1, hk.2, hk.3, hk.4, hk.5, hk.6⟩, ⟨ho.1, ho.2⟩, hm, hph,
        _, hc1, k, rfl, hk'⟩
  · match k, hk' with
    | .Err _, rfl => simp [Wire.branch_err, Wire.asks, Wire.check, two, Ends, Bind.bind, Except.bind]
end Refine.MoulinBlock.Engine
