import Refine.MoulinUnaided.Proof.Engine.Responses
import Refine.MoulinUnaided.Proof.Engine.Bridged
/-! # src/engine/lattice.rs: the relations of the final check -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.lattice engine.relations
variable {E : Scene G} {γ : O}

theorem places_of {α : Type} [Inhabited α] {R : α → Party G → Prop} {l : List α} (h : List.Forall₂ R l (signers E)) (x : Party G) :
    l.length = E.T ∧ ∀ p < E.T, R l[p]! ((signers E).getD p x) := by
  have len := h.length_eq.trans signers_length
  refine ⟨len, fun p hp => ?_⟩
  rw [getElem!_pos l p (by omega), List.getD_eq_getElem _ _ (signers_length ▸ hp)]
  exact h.get (by omega) (signers_length ▸ hp)
theorem of_places {α : Type} [Inhabited α] {R : α → Party G → Prop} {l : List α} (x : Party G) (len : l.length = E.T)
    (h : ∀ p < E.T, R l[p]! ((signers E).getD p x)) : List.Forall₂ R l (signers E) :=
  List.forall₂_of_length_eq_of_get (len.trans signers_length.symm) fun p h1 h2 => by
    have := h p (len ▸ h1); rwa [getElem!_pos l p h1, List.getD_eq_getElem _ _ h2] at this
theorem place_facts (x : Party G) {p : ℕ} (hp : p < E.T) :
    (signers E).getD p x ∈ E.t.old ∧ (signers E).idxOf ((signers E).getD p x) = p := by
  rw [List.getD_eq_getElem _ _ (signers_length ▸ hp)]
  exact ⟨((signers_facts E).2.2 _).1 (List.getElem_mem _), (signers_facts E).2.1.idxOf_getElem _ _⟩
theorem forall_places (x : Party G) {Q : Party G → Prop} : (∀ p < E.T, Q ((signers E).getD p x)) ↔ ∀ j ∈ E.t.old, Q j := by
  refine ⟨fun h j hj => ?_, fun h p hp => h _ (place_facts x hp).1⟩
  have m := List.idxOf_lt_length_of_mem (((signers_facts E).2.2 j).2 hj)
  have := h _ (signers_length ▸ m)
  rwa [List.getD_eq_getElem _ _ m, List.getElem_idxOf] at this
theorem forall_nth {n : ℕ} {Q : O → Prop} (f : Fin n → O) (g : ℕ → O) (e : ∀ i : Fin n, g i = f i) : (∀ k < n, Q (g k)) ↔ ∀ i, Q (f i) :=
  ⟨fun h i => e i ▸ h i i.2, fun h k hk => by rw [e ⟨k, hk⟩]; exact h _⟩
theorem nth_fin {n : ℕ} (f : Fin n → O) (i : Fin n) : nth f i = f i := dif_pos i.2
theorem splits_nth {n N a b : ℕ} {g : ℤ} {τ β x : Fin n → O} (e : ∀ i, cen N (τ i + β i) = x i) :
    (∀ k < n, Splits g (cen N (nth τ k + nth β k)) a b) ↔ ∀ i, Splits g (x i) a b :=
  forall_nth (Q := fun y => Splits g y a b) x _ fun i => by rw [nth_fin, nth_fin, e]
theorem FieldsAre.same {S f} {B B' : Field G → O} (h : FieldsAre E S f B) (ua : ∀ j e, B (.line (.ua j e)) = B' (.line (.ua j e)))
    (ka : B (.ka 0) = B' (.ka 0)) (kb : B (.kb 0) = B' (.kb 0)) (ub : ∀ g, B (.line (.ub g)) = B' (.line (.ub g)))
    (ca : B (.line .ca) = B' (.line .ca)) (cb : ∀ g, B (.line (.cb g)) = B' (.line (.cb g))) (cm : ∀ g, B (.cm g) = B' (.cm g)) :
    FieldsAre E S f B' :=
  ⟨by simpa only [ua] using h.ua, ka ▸ h.ka, kb ▸ h.kb, by simpa only [ub] using h.ub, ca ▸ h.ca, by simpa only [cb] using h.cb,
    by simpa only [cm] using h.cm⟩
theorem fields_beyond {S f} (h : FieldsAre E S f ((fun y => γ * E.V y) - mapOf E (openPart (E.answer γ)) - mapOf E (gapPart (E.answer γ)))) :
    FieldsAre E S f (beyond E γ) := by
  generalize hw : E.answer γ = w at h
  have line (l : Relation G) (e : E.plain w l = E.plain (openPart w + gapPart w) l) :
      ((fun y => γ * E.V y) - mapOf E (openPart w) - mapOf E (gapPart w)) (.line l) = beyond E γ (.line l) := by
    simp only [beyond, hw, Pi.sub_apply, mapOf, e, plain_add, sub_sub]
  refine h.same (fun j e => line _ ?_) ?_ ?_ (fun g => line _ ?_) (line _ ?_) (fun g => line _ ?_) fun g => ?_
  any_goals simp only [Scene.plain, Pi.add_apply, openPart, gapPart, add_zero, zero_add]
  · simp only [beyond, hw, Pi.sub_apply, mapOf, openPart, gapPart, mul_zero, sub_zero]
  · simp only [beyond, hw, Pi.sub_apply, mapOf, openPart, gapPart, mul_zero, sub_zero, smul_zero]
  · have : E.hide w g = E.hide (openPart w + gapPart w) g := by
      simp only [Scene.hide, Pi.add_apply, openPart, gapPart, add_zero, zero_add]
    simp only [beyond, hw, Pi.sub_apply, mapOf, this, hide_add, sub_sub]
/-- The first moves, as the respond step keeps them. -/
def MovesAre (E : Scene G) (l : List ring.residues.Residues) : Prop := ∃ ua ub ca cb ko, l = ua ++ [ub, ca, cb, ko] ∧
  List.Forall₂ (fun r i => Holds r .Q3 16 6 (nth fun k => E.V (.tau (.ua i k)))) ua (signers E) ∧
  Holds ub .Q3 16 32 (nth fun g => E.V (.tau (.ub g))) ∧ Holds ca .Q3 1 1 (fun _ => E.V (.tau .ca)) ∧
  Holds cb .Q3 128 42 (nth fun g => E.V (.tau (.cb g))) ∧ Holds ko .Q2 1 1 fun _ => E.V (.tau (.ko 0))
/-- The tests of E5 but those on the claims. -/
def Related (E : Scene G) (γ : O) : Prop := E.Binds E.t.old E.T γ E.V (E.answer γ) ∧
  Splits Γ (keyErr E γ) (27 * 2 ^ 45 * E.T) (27 * 2 ^ 45 * E.T)

variable [X : Ext] {P : Signer G}
theorem relations_spec (hP : InPlace P E) {c} (hc : CrsIs P E c) {e : Lattice} (set : e.setting = P.s)
    (sums : FieldsAre E E.t.old e.sums E.V) (ko : Holds e.ko .Q2 1 1 fun _ => E.V (.line (.ko 0))) (moves : MovesAre E e.moves.val)
    {ch} (hch : ChIs ch γ) {L a l} (came : Came P E .respond L a l)
    (zrk : ∀ i k, E.V (.z (.rk i k)) = elem 16 (answered 1 6144 (l.entry a ((signers E).idxOf i))) k)
    (zck : E.V (.z .ck) = elem 1 (answered E.T 16384 (l.common.getD (a + 1) [])) 0) :
    Lattice.relations e c ch L a ⦃ r => if Related E γ then ∃ z f, r = .Ok (z, f) ∧
      OpenAre E E.t.old z (E.answer γ) (4600 * E.T) ∧ GapAre z (E.answer γ) (4600 * E.T) ∧
      Short z.lk.val 1 1 (fun _ => E.answer γ (.lk 0)) (27 * 2 ^ 45 * E.T) ∧ FieldsAre E E.t.old f (beyond E γ)
      else r = .Err .Response ⦄ := by
  have s1 : Stride 1 := .inl rfl
  have s16 : Stride 16 := .inr (.inl rfl)
  have s128 : Stride 128 := .inr (.inr rfl)
  have few := hP.parties.2
  obtain ⟨c7, cT⟩ := clog_le few
  obtain ⟨sk, uk, cn, lk, rk, ck⟩ := answer_eq E γ
  obtain ⟨f0, fit0⟩ := came.fits 0 _ rfl
  obtain ⟨f1, fit1⟩ := came.fits 1 _ rfl
  have many := came.landed.fields.few
  have lt1 : a.val + 1 < l.fields.length := (List.getElem?_eq_some_iff.1 f1).1
  have top := usize_big
  obtain ⟨ua, ub, ca, cb, mk, em, hua, hub, hca, hcb, hmk⟩ := moves
  obtain ⟨lua, hua⟩ := places_of hua P.j
  have lm : e.moves.val.length = E.T + 4 := by simp [em, lua]
  have mv (k : ℕ) (hk : k < 4) : e.moves.val[E.T + k]! = [ub, ca, cb, mk][k]! := by
    rw [em, ← lua]; exact later_get _ _ hk
  unfold Lattice.relations
  generalize hT : alloc.vec.Vec.len e.setting.parties = T
  replace hT : T.val = E.T := by
    rw [← hT, set]; simpa [nats, signers_length] using congrArg List.length hP.parties.1
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i hi => ?_
  replace hi : i.val = a.val + 1 := by simpa using hi
  refine spec_bind (forms_spec came.landed (hi ▸ f1)) fun v hv => ?_
  have common : (field .summed [⟨16384, 14, 0⟩]).common l.parties = [⟨16384, 14 + Nat.clog 2 E.T, 0⟩] := by
    simp [field, Wire.Field.common, Wire.Form.summed, Wire.Parties.places, came.signers]
  rw [common] at hv fit1
  obtain ⟨form, ev, hform⟩ : ∃ x, v.val = [x] ∧ formOf x = ⟨16384, 14 + Nat.clog 2 E.T, 0⟩ := by
    simpa [Wire.formsOf] using hv
  refine spec_bind (Prog.vec_read v (by simp [ev])) ?_
  rintro _ rfl
  rw [show v.val[(0#usize : Usize).val]! = form by simp [ev]]
  refine spec_bind (show _ ⦃ (z : Values) => z.rk.val = [] ⦄ by
    simp [Values.Insts.CoreDefaultDefault.default, moulin_core.secret.Secret.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun z hz => ?_
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i1 hi1 => ?_
  replace hi1 : i1.val = a.val + 1 := by simpa using hi1
  refine spec_bind (Wire.common_spec hP.wide came.landed (hi1 ▸ lt1)) fun y hy => ?_
  rw [hi1] at hy
  refine spec_bind (read_response_spec form T (by omega) le_rfl (hT ▸ hform) y (by rw [hform, hy]; exact fit1)) ?_
  rintro ⟨zc, h0⟩ ⟨hzc, i0⟩
  rw [hT, hy] at hzc i0
  unfold Lattice.relations_loop0
  let I (k : ℕ) (s : Values × Bool) : Prop := s.1.rk.val.length = k ∧
    (∀ p < k, Ints (s.1.rk.val[p]!).val 6144 (answered 1 6144 (l.entry a p))) ∧
    (s.2 = true ↔ h0 = true ∧ ∀ p < k, ∀ n < 6144, |answered 1 6144 (l.entry a p) n| ≤ (4600 : ℕ))
  refine spec_bind (index_loop _ I (I E.T) _ _ _ (by simp) ⟨by simp [hz], by simp, by simp⟩ ?_ ?_) ?_
  · rintro p it it' ⟨s, b⟩ hp e' ⟨len, old, iff⟩
    dsimp only at len old iff
    rw [hT] at hp
    simp only [Lattice.relations_loop0.body, e', bind_tc_ok, lengths_eq, moulin_core.pack.Vector.integers]
    step as ⟨n, hn⟩
    refine spec_bind (Wire.entry_spec hP.wide came.landed f0 trivial fit0.1 (by simp [field, Wire.Parties.places, came.signers, hp])) fun x hx => ?_
    have fm : formOf ⟨n, engine.params.RESPONSE_BITS, 0#u64⟩ = ⟨6144, 14 + Nat.clog 2 (1#usize : Usize).val, 0⟩ := by
      have e1 : n.val = 6144 := by rw [hn]; rfl
      have e2 : engine.params.RESPONSE_BITS.val = 14 := by unfold engine.params.RESPONSE_BITS; rfl
      rw [formOf, show (1#usize : Usize).val = 1 from rfl, Nat.clog_one_right]
      dsimp only
      rw [e1, e2]; rfl
    refine spec_bind (read_response_spec _ 1#usize (by decide) (by decide) fm x (by
      rw [fm, hx, show (1#usize : Usize).val = 1 from rfl, Nat.clog_one_right]; exact entry_fits f0 fit0 (came.signers ▸ hp))) ?_
    rintro ⟨r, sh⟩ ⟨hr, ir⟩
    rw [hx] at hr ir
    refine spec_bind (push_val _ _ (by omega)) fun v' ev' => spec.ret ⟨_, rfl, by simp [ev', len], fun q hq => ?_, ?_⟩
    · show Ints (v'.val[q]!).val _ _
      rw [ev']
      exact last_get (Q := fun q (u : alloc.vec.Vec I64) => Ints u.val 6144 (answered 1 6144 (l.entry a q))) len hq (old q) hr
    · show (b && sh) = true ↔ _
      rw [Bool.and_eq_true, iff, Nat.forall_lt_succ_right (n := p.val), and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ => ir
  · rintro it it' ⟨s, b⟩ e' hs
    simp only [Lattice.relations_loop0.body, e', bind_tc_ok]
    exact spec.ret ⟨_, rfl, hT ▸ hs⟩
  rintro ⟨z1, h1⟩ ⟨len, hrk, i1⟩
  dsimp only at len hrk i1
  have first : h1 = true ↔ size (E.V (.z .ck)) ≤ 4600 * E.T ∧ ∀ j ∈ E.t.old, ∀ k, size (E.V (.z (.rk j k))) ≤ 4600 := by
    rw [i1, i0, ← forall_places P.j]
    refine and_congr ?_ (forall₂_congr fun p hp => ?_)
    · have := size_coefs s1 (n := 1) (b := 4600 * E.T) fun k _ => in_elem s1 (answered E.T 16384 (l.common.getD (a + 1) [])) k
      simpa only [coefs_elem s1, zck, Nat.lt_one_iff, forall_eq] using this.symm
    · have := size_coefs s16 (n := 6) (b := 4600) fun k _ => in_elem s16 (answered 1 6144 (l.entry a p)) k
      simp only [coefs_elem s16] at this
      rw [← this]
      exact forall_nth (Q := fun x => size x ≤ 4600) _ _ fun k => by rw [zrk, (place_facts P.j hp).2]
  refine spec_bind (show _ ⦃ r => r = _ ⦄ by rw [check_is]; exact spec.ret rfl) ?_
  rintro _ rfl
  by_cases yes : h1 = true
  swap
  · simp only [if_neg fun r : Related E γ => yes (first.2 ⟨ck ▸ r.1.2.2.2.1, fun j hj k => rk j k ▸ (r.1.1 j hj k).1⟩)]
    refine spec_bind (show _ ⦃ r => r = .Break (.Err error.Abort.Response) ⦄ by rw [if_neg yes]; exact ask_err _) ?_
    rintro _ rfl
    exact pass_err _
  refine spec_bind (show _ ⦃ r => r = .Continue () ⦄ by rw [if_pos yes]; exact ask_ok _) ?_
  rintro _ rfl
  have fb : form.bits.val = 14 + Nat.clog 2 E.T := congrArg (·.bits) hform
  refine spec_bind (U32.sub_spec (by scalar_tac)) fun bits hbits => ?_
  replace hbits : bits.val = 13 + Nat.clog 2 E.T := by have := hbits.1; scalar_tac
  have nom {b : ℕ} (hb : b ≤ 2 ^ (14 + Nat.clog 2 E.T)) : Nominal bits b := ⟨by rwa [hbits, Nat.add_right_comm], by omega⟩
  have srk (p) (hp : p < E.T) {b : ℕ} : (∀ n < 6144, |answered 1 6144 (l.entry a p) n| ≤ b) →
      Short (z1.rk.val[p]!).val 16 6 (nth fun k => E.answer γ (.rk ((signers E).getD p P.j) k)) b := fun hb =>
    (short_elem s16 (hrk p hp) hb).eq s16 fun k hk => by rw [nth, dif_pos hk, rk, zrk, (place_facts P.j hp).2]
  have opened (x : Values) (e1 : x.rk = z1.rk) (e2 : x.ck = zc) (e3 : x.bits = bits) :
      OpenAre E E.t.old x (E.answer γ) (4600 * E.T) := by
    refine ⟨e3 ▸ nom (by rw [pow_add]; omega), e1 ▸ of_places P.j len fun p hp => ?_, e2 ▸ ?_⟩
    · rw [if_pos (place_facts P.j hp).1]
      exact srk p hp fun n hn => ((i1.1 yes).2 p hp n hn).trans (by exact_mod_cast (by omega : 4600 ≤ 4600 * E.T))
    · exact (short_elem s1 hzc (i0.1 (i1.1 yes).1)).eq s1 fun k hk => by rw [ck, zck, show k = 0 by omega]
  refine spec_bind (fields_times hch sums few) fun f0 hf0 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind bounds.2.2.2.1 fun B hB => spec_bind (times_bound (a := 4600) hB (by norm_num) (hT ▸ few)) fun bound hb => ?_
  rw [hT] at hb
  rw [set]
  refine spec_bind (sub_open_spec hP hc (opened _ rfl rfl rfl) hf0) fun f1 hf1 => ?_
  have err (x : Relation G) (hx : x.mod = Q0 ∧ E.b E.V x = E.V (.line x) ∧ ∀ w, E.map w x = E.plain w x) :
      cen Q0 (E.V (.tau x) + ((fun y => γ * E.V y) - mapOf E (openPart (E.answer γ))) (.line x)) = openErr E γ x := by
    rw [openErr, Scene.err, hx.1, hx.2.1, hx.2.2, open_answer, add_sub_assoc]; rfl
  obtain ⟨lf, fua⟩ := places_of hf1.ua P.j
  unfold Lattice.relations_loop1
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ h1 = true ∧ ∀ p < k, ∀ i,
      Splits Θ (openErr E γ (.ua ((signers E).getD p P.j) i)) 0 4600)
    (fun r : Bool × engine.relations.Fields => r.2 = f1 ∧ (r.1 = true ↔ h1 = true ∧ ∀ j ∈ E.t.old, ∀ i,
      Splits Θ (openErr E γ (.ua j i)) 0 4600)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro p it it' b hp e' iff
    rw [hT] at hp
    simp only [Lattice.relations_loop1.body, e', bind_tc_ok]
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind bounds.2.1 fun th hth => spec_bind bounds.2.2.2.1 fun B' hB' => ?_
    have u := fua p hp
    rw [if_pos (place_facts P.j hp).1] at u
    rw [em, Prog.prefix_get (List.prefix_append _ _) (by omega)]
    refine spec_bind (relation_spec s16 (hua p hp) u (by decide) _ _ _ (a := 0) (e := 4600) (.inr ⟨rfl, rfl, rfl⟩) hth big_zero hB'
      (by norm_num)) ?_
    rintro ⟨_, b'⟩ ⟨i', -⟩
    refine spec.ret ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, iff, Nat.forall_lt_succ_right, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => Iff.trans i'
      (splits_nth fun k => err (.ua _ k) ⟨rfl, rfl, fun _ => rfl⟩)
  · intro it it' b e' iff
    simp only [Lattice.relations_loop1.body, e', bind_tc_ok]
    exact spec.ret ⟨_, rfl, rfl, by rw [iff, hT, ← forall_places P.j]⟩
  rintro ⟨h2, _⟩ ⟨rfl, i2⟩
  have small : 4600 * E.T < 2 ^ 62 := by omega
  refine spec_bind (Prog.vec_read _ (by omega)) ?_
  rintro _ rfl
  refine spec_bind bounds.2.1 fun th hth => ?_
  rw [show e.moves.val[T.val]! = ub by rw [hT]; exact mv 0 (by decide)]
  refine spec_bind (relation_spec s16 hub hf1.ub (by decide) _ _ _ (.inr ⟨rfl, rfl, rfl⟩) hth hb hb ⟨small, small⟩) ?_
  rintro ⟨pack, bu⟩ ⟨iu, su⟩
  have eu (g : Fin 32) := err (.ub g) ⟨rfl, rfl, fun _ => rfl⟩
  replace iu := Iff.trans iu (splits_nth eu)
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i6 h6 => ?_
  replace h6 : i6.val = E.T + 1 := by simpa [hT] using h6
  refine spec_bind (Prog.vec_read _ (by omega)) ?_
  rintro _ rfl
  refine spec_bind bounds.2.1 fun th7 hth7 => ?_
  rw [show e.moves.val[i6.val]! = ca by rw [h6]; exact mv 1 (by decide)]
  refine spec_bind (relation_spec s1 hca hf1.ca (by decide) _ _ _ (a := 0) (.inr ⟨rfl, rfl, rfl⟩) hth7 big_zero hb ⟨by norm_num, small⟩) ?_
  rintro ⟨_, bc⟩ ⟨ic, -⟩
  simp only [Nat.lt_one_iff, forall_eq, err .ca ⟨rfl, rfl, fun _ => rfl⟩] at ic
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i8 h8 => ?_
  replace h8 : i8.val = E.T + 2 := by simpa [hT] using h8
  refine spec_bind (Prog.vec_read _ (by omega)) ?_
  rintro _ rfl
  refine spec_bind bounds.2.1 fun th9 hth9 => ?_
  rw [show e.moves.val[i8.val]! = cb by rw [h8]; exact mv 2 (by decide)]
  refine spec_bind (relation_spec s128 hcb hf1.cb (by decide) _ _ _ (.inr ⟨rfl, rfl, rfl⟩) hth9 hb hb ⟨small, small⟩) ?_
  rintro ⟨zn, bb⟩ ⟨ib, sb⟩
  have eb (g : Fin 42) := err (.cb g) ⟨rfl, rfl, fun _ => rfl⟩
  replace ib := Iff.trans ib (splits_nth eb)
  dsimp only at i2 iu su ic ib sb
  have binds : E.Binds E.t.old E.T γ E.V (E.answer γ) ↔ h2 = true ∧ bu = true ∧ bc = true ∧ bb = true := by
    rw [binds_iff (fun g => ?_) few, i2, first, iu, ic, ib]
    have a1 := hub.inside g g.2
    have a2 := hf1.ub.inside g g.2
    rw [nth_fin] at a1 a2
    rw [← eu]
    exact (a1.add s16.dvd a2).onCo s16.dvd (by simp)
  refine spec_bind (show _ ⦃ (b : Bool) => b = true ↔ E.Binds E.t.old E.T γ E.V (E.answer γ) ⦄ from ?_) fun all hall => ?_
  · rw [binds]; cases h2 <;> cases bu <;> cases bc <;> simp
  refine spec_bind (show _ ⦃ r => r = _ ⦄ by rw [check_is]; exact spec.ret rfl) ?_
  rintro _ rfl
  cases all
  · simp only [if_neg fun r : Related E γ => Bool.false_ne_true (hall.2 r.1)]
    refine spec_bind (ask_err error.Abort.Response) ?_
    rintro _ rfl
    exact pass_err _
  refine spec_bind (ask_ok ()) ?_
  rintro _ rfl
  obtain ⟨-, tu, -, tb⟩ := binds.1 (hall.1 rfl)
  refine spec_bind (unpack_spec (l := pack.deref) (k := packAt E γ) (by
    simpa using (su tu).eq s16 fun k hk => by rw [packAt, nth, nth, nth, dif_pos hk, dif_pos hk, dif_pos hk, eu])) ?_
  rintro ⟨s3, s4⟩ ⟨hs3, hs4⟩
  rw [← sk] at hs3
  rw [← uk] at hs4
  have gap (x : Values) (e1 : x.sk = s3) (e2 : x.uk = s4) (e3 : x.cn = zn) (e4 : x.bits = bits) : GapAre x (E.answer γ) (4600 * E.T) :=
    ⟨e4 ▸ nom (by rw [pow_add]; omega), e1 ▸ hs3, e2 ▸ hs4, e3 ▸ (sb tb).eq s128 fun k hk => by
      rw [nth, nth, nth, dif_pos hk, dif_pos hk, dif_pos hk, eb, cn]⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (times_residues_spec hch s1 ko (by decide) _ n_val) fun k0 hk0 => ?_
  refine spec_bind bounds.2.2.2.2.1 fun K hK => spec_bind (times_bound (a := 27 * 2 ^ 45) (by rw [hK]; norm_num) (by norm_num) (hT ▸ few))
    fun key hkey => ?_
  rw [hT] at hkey
  refine spec_bind (key_terms_spec sums.ka sums.kb (gap _ rfl rfl rfl rfl)) fun kt hkt => ?_
  refine spec_bind (holds_sub s1 hk0 hkt (within_refl _)) fun k1 hk1 => ?_
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i12 h12 => ?_
  replace h12 : i12.val = E.T + 3 := by simpa [hT] using h12
  refine spec_bind (Prog.vec_read _ (by omega)) ?_
  rintro _ rfl
  refine spec_bind bounds.1 fun up hup => ?_
  rw [show e.moves.val[i12.val]! = mk by rw [h12]; exact mv 3 (by decide)]
  have big' : 27 * 2 ^ 45 * E.T < 2 ^ 62 := by omega
  refine spec_bind (relation_spec s1 hmk hk1 (by decide) _ _ _ (.inl ⟨rfl, rfl, rfl⟩) hup hkey hkey ⟨big', big'⟩) ?_
  rintro ⟨zl, bk⟩ ⟨ik, sl⟩
  simp only [Nat.lt_one_iff, forall_eq] at ik sl
  refine spec_bind (show _ ⦃ r => r = _ ⦄ by rw [check_is]; exact spec.ret rfl) ?_
  rintro _ rfl
  cases bk
  · simp only [if_neg fun r : Related E γ => Bool.false_ne_true (ik.2 r.2)]
    refine spec_bind (ask_err error.Abort.Response) ?_
    rintro _ rfl
    exact pass_err _
  refine spec_bind (ask_ok ()) ?_
  rintro _ rfl
  simp only [if_pos (show Related E γ from ⟨hall.1 rfl, ik.1 rfl⟩)]
  exact spec_bind (sub_gap_spec hc (gap _ rfl rfl rfl rfl) hf1) fun f2 hf2 =>
    spec.ret ⟨_, _, rfl, opened _ rfl rfl rfl, gap _ rfl rfl rfl rfl, lk ▸ sl rfl, fields_beyond hf2⟩
end Refine.MoulinUnaided.Engine
