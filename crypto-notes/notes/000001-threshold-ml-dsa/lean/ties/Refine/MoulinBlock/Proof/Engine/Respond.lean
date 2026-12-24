import Refine.MoulinUnaided.Proof.Engine.Respond
import Refine.MoulinBlock.Proof.Engine.Answers
import Refine.MoulinUnaided.Proof.Engine.Sample
/-! # src/engine/lattice.rs: the response, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (common_sum)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
section Parts
variable {d n b b' : ℕ} {u v : ℕ → O} {γ : O}

theorem took_commit (D : Scene G) (l : Landed) (a : ℕ) : let V := (took D l a 6 .commit).V
    (∀ c, V (.line (.cl c)) = elem 128 (residuesIn (modOf c) 128 (l.common.getD (a + c) [])) 0) ∧
    (∀ c, V (.tau (.cl c)) = elem 128 (residuesIn (modOf c) 128 (l.common.getD (a + 41 + c) [])) 0) ∧
    (∀ i k, V (.tau (.ua i k)) = linesIn D l (a + 36) (a + 37) (.ua i k)) ∧
    (∀ g, V (.tau (.ub g)) = elem 16 (residuesIn .Q3 32768 (l.common.getD (a + 36 + 1) [])) g) ∧
    V (.tau .ca) = elem 1 (residuesIn .Q3 16384 (l.common.getD (a + 36 + 2) [])) 0 ∧
    (∀ g, V (.tau (.cb g)) = elem 128 (residuesIn .Q3 5376 (l.common.getD (a + 36 + 3) [])) g) ∧
    V (.tau (.ko 0)) = elem 1 (fun i => 2 ^ 47 * sumsIn D.T 71 16384 (l.common.getD (a + 40) []) i) 0 := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_, ?_, fun _ => ?_, ?_⟩ <;> rw [took_at (n := 6) rfl] <;>
    simp only [got, linesIn, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
/-- The own error of a relation is the mask of its error plus the challenge times the error. -/
theorem own_err {E : Scene G} {s : Held G} {j : Party G} {me : Relation G → O} (hγ : In 128 γ) (hm : Masked s j me) (l : Relation G)
    (h1 : ∀ c, l ≠ .cl c) (h2 : ∀ r, l ≠ .ko r) (e : ∀ w, E.map w l = s.D.plain w l) (e' : s.D.plain s.w l = s.D.plain s.x.w l)
    (hb : l.mod = Q0 ∧ E.b s.m l = s.m (.line l)) (small : size (me l + γ * s.x.e l) ≤ 8976) :
    E.err γ s.m (s.mw + γ • s.w) l = me l + γ * s.x.e l := by
  rw [Scene.err, hb.1, hb.2, e, hm.1 l h1 h2, hm.2 l h1 h2, plain_add, plain_mul _ hγ, e',
    cen_congr ((((cong_pos Q0 _).add ((Cong.refl Q0 γ).mul (cong_pos Q0 _)))).sub (Cong.refl Q0 _)),
    show s.D.plain s.mw l + me l + γ * (s.D.plain s.x.w l + s.x.e l) - (s.D.plain s.mw l + γ * s.D.plain s.x.w l) =
      me l + γ * s.x.e l by ring]
  exact cen_self (lt_of_le_of_lt (Nat.mul_le_mul_left 2 small) (by norm_num))

variable [X : Ext] {ch : engine.relations.Challenge} (hch : ChIs ch γ)
include hch
theorem response_spec (hd : Stride d) {x y : Slice I64} (hx : Short x.val d n v b) (hy : Short y.val d n u b') (hb : b ≤ 48 ∧ b' ≤ 7440)
    (deg : Usize) (hdeg : deg.val = 16384 / d) : response ch x y deg ⦃ r => Short r.1.val d n (fun k => u k + γ * v k) 8976 ∧
      Mask r.2 (¬ ∀ k < n, size (u k + γ * v k) ≤ 4600) ⦄ := by
  rw [show response = engine.lattice.response by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.response_spec hch hd hx hy hb deg hdeg
theorem leaves_spec {iv : Slice ring.int192.I192} {cu os : O} (hi : Bigs iv.val 16384 (co cu)) (small : size cu ≤ 3 * 2 ^ 47)
    {x : Slice I64} (hx : Short x.val 1 1 (fun _ => os) (2 ^ 27)) : leaves ch iv x ⦃ r =>
      Mask r (¬ ∀ i < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu - γ * os) i)) ⦄ := by
  rw [show leaves = engine.lattice.leaves by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.leaves_spec hch hi small hx
omit hch
theorem write_response_spec {z : Slice I64} {x : ℕ → ℤ} (hz : Ints z.val n x) (hn : n ≤ 16384) (small : ∀ i < n, |x i| ≤ (4600 : ℕ)) :
    write_response z ⦃ r => bytes r.val = shifted 14 n x ⦄ := by
  rw [show write_response = engine.lattice.write_response by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.write_response_spec hz hn small
end Parts

variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
include hH hP
theorem respond_step : ∀ e s L a l t, Is H P D 5 e s → Came P D .commit L a l →
    respond e L a t ⦃ r => Ends (fun b o => Is H P D 6 r.2 o.1 ∧ owned b.val = o.2) r.1 (s.respond H P.j l a (coinOf t)) ⦄ := by
  rintro e s L a l t ⟨base, keyed, opened, ⟨t1, h1, links, o, eo, ho⟩, mo, mg, ⟨me, merr, masked⟩, ivl, ivf, sl, sf⟩ came
  have s1 : Stride 1 := .inl rfl
  have s16 : Stride 16 := .inr (.inl rfl)
  have s128 : Stride 128 := .inr (.inr rfl)
  have few := hP.parties.2
  have many := came.landed.fields.few
  have top := usize_big
  have sg : signers s.D = signers D ∧ s.D.T = D.T := by simp only [signers, Scene.T, base.scene.2.1, and_self]
  have claim (b : ℕ) (hb : b = 0 ∨ b = 41) (c) (hc : c < 36) :
      a.val + b + c < l.fields.length ∧ Fits (forms (modOf c) 128) (l.common.getD (a.val + b + c) []) := by
    obtain ⟨x, y⟩ := came.fits (b + c) (field .summed (forms (modOf c) 128)) (by
      rcases hb with rfl | rfl
      · simp only [shape, Nat.zero_add, List.append_assoc]
        rw [List.getElem?_append_left (by simpa using hc)]; simp [hc]
      · simp only [shape]
        rw [List.getElem?_append_right (by simp; omega)]
        simp [show 41 + c - 40 = c + 1 by omega, hc])
    rw [common_sum, ← Nat.add_assoc] at y
    exact ⟨Nat.add_assoc .. ▸ (List.getElem?_eq_some_iff.1 x).1, y⟩
  obtain ⟨f36, fit36⟩ := came.fits 36 (field .listed (forms .Q3 6144)) rfl
  obtain ⟨f40, fit40⟩ := came.fits 40 (field .summed [⟨16384, 71, 0⟩]) rfl
  have room := (claim 41 (.inr rfl) 35 (by decide)).1
  let dOf (i : ℕ) : ℕ := if i = 1 then 16 else if i = 2 then 1 else 128
  let nOf (i : ℕ) : ℕ := if i = 1 then 32 else if i = 2 then 1 else 42
  have tail (i) (h1 : 1 ≤ i) (h4 : i < 4) : Fits (forms .Q3 (16384 / dOf i * nOf i)) (l.common.getD (a.val + 36 + i) []) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · have := (came.fits 37 (field .summed (forms .Q3 32768)) rfl).2; simpa [common_sum, dOf, nOf, Nat.add_assoc] using this
    · have := (came.fits 38 (field .summed (forms .Q3 16384)) rfl).2; simpa [common_sum, dOf, nOf, Nat.add_assoc] using this
    · have := (came.fits 39 (field .summed (forms .Q3 5376)) rfl).2; simpa [common_sum, dOf, nOf, Nat.add_assoc] using this
  unfold respond
  simp only [counts.2.2.1, bind_tc_ok, secret_deref, Std.lift, core.hint.black_box, ct.open]
  refine spec_bind (challenge_new hH t) fun ch hch => ?_
  generalize hγ : challengeOf ((coinOf t).stream H 0 0) = γ at hch
  have iγ := hch.inside
  refine spec_bind (read_claims_spec came.landed hP.wide a (claim 0 (.inl rfl))) fun cl ⟨lcl, hcl⟩ => ?_
  have add (x y : Usize) {k : ℕ} (e : x.val + y.val = k) (h : k ≤ a.val + 41) : (x + y : Result Usize) ⦃ r => r.val = k ⦄ :=
    spec_mono (Usize.add_spec (by omega)) fun r hr => by simpa [e] using hr
  refine spec_bind (add a _ (k := a + 36) rfl (by omega)) fun i1 e1 => ?_
  refine spec_bind (read_listed_spec came.landed came.signers hP.wide i1 (e1 ▸ f36) (e1 ▸ fit36) (a + 37)) fun ua hua => ?_
  have lua := (places_of hua P.j).1
  unfold respond_loop0
  let R (i : ℕ) (r : ring.residues.Residues) : Prop :=
    Holds r .Q3 (dOf i) (nOf i) (elem (dOf i) (residuesIn .Q3 (16384 / dOf i * nOf i) (l.common.getD (a.val + 36 + i) [])))
  refine spec_bind (push_loop (fun v : alloc.vec.Vec ring.residues.Residues => v.val) R (fun _ => True) _ 1#usize 4#usize ua (by decide) trivial
    (post := fun v => ∃ x y z, v.val = ua.val ++ [x, y, z] ∧ R 1 x ∧ R 2 y ∧ R 3 z)
    (fun i it it' v lo hi e' _ len => ?_) fun it it' v k e' _ ev len hk => ?_) fun v2 ⟨ub, ca, cb, ev2, hub, hca, hcb⟩ => ?_
  · replace lo : 1 ≤ i.val := lo
    replace hi : i.val < 4 := hi
    simp only [respond_loop0.body, e', bind_tc_ok, lengths_eq, counts.2.2.1]
    step as ⟨k, hk⟩
    have ek : k.val = 16384 / dOf i * nOf i ∧ Stride (dOf i) ∧ 8 ∣ k.val ∧ k.val < 2 ^ 24 := by
      rcases (show i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with c | c | c <;> simp [hk, c, dOf, nOf, Stride]
    refine spec_bind (add a _ (k := a + 36) rfl (by omega)) fun i3 e3 => spec_bind (add i3 i (k := a + 36 + i) (by rw [e3]) (by omega))
      fun i4 e4 => spec_bind (Wire.common_spec hP.wide came.landed (by omega)) fun y hy => ?_
    rw [e4] at hy
    refine spec_bind (holds_read ek.2.1 k ek.1 ek.2.2 y (by rw [hy, ek.1]; exact tail i lo hi)) fun r hr => ?_
    rw [hy, ek.1] at hr
    exact spec_bind (push_val _ _ (by simp only [len]; omega)) fun v' ev => spec.ret ⟨v', r, rfl, ev, by exact hr⟩
  · simp only [respond_loop0.body, e', bind_tc_ok]
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 len
    exact spec.ret ⟨v, rfl, x, y, z, ev, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide)⟩
  refine spec_bind (add a _ (k := a + 36) rfl (by omega)) fun i3 e3 => spec_bind (add i3 _ (k := a + 40) (by rw [e3]; rfl) (by omega))
    fun i4 e4 => spec_bind (forms_spec came.landed (e4 ▸ f40)) fun fv hfv => ?_
  have common : (field .summed [⟨16384, 71, 0⟩]).common l.parties = [⟨16384, 71 + Nat.clog 2 D.T, 0⟩] := by
    simp [field, Wire.Field.common, Wire.Form.summed, Wire.Parties.places, came.signers]
  rw [common] at hfv fit40
  obtain ⟨form, ev, hform⟩ : ∃ x, fv.val = [x] ∧ formOf x = ⟨16384, 71 + Nat.clog 2 D.T, 0⟩ := by simpa [Wire.formsOf] using hfv
  refine spec_bind (Prog.vec_read fv (by simp [ev])) ?_
  rintro _ rfl
  rw [show fv.val[(0#usize : Usize).val]! = form by simp [ev]]
  refine spec_bind (add a _ (k := a + 36) rfl (by omega)) fun i6 e6 => spec_bind (add i6 _ (k := a + 40) (by rw [e6]; rfl) (by omega))
    fun i7 e7 => spec_bind (Wire.common_spec hP.wide came.landed (by omega)) fun y hy => ?_
  rw [e7] at hy
  have cut : engine.params.KEY_MASK_CUT.val = 47 := by unfold engine.params.KEY_MASK_CUT; rfl
  refine spec_bind (uncut_spec _ (.inr cut) few form (by rw [cut]; exact hform) y (by rw [hform, hy]; exact fit40)) fun ko hko => ?_
  rw [cut, hy] at hko
  refine spec_bind (push_val _ _ (by simp [ev2, lua]; omega)) fun v5 ev5 => ?_
  refine spec_bind (add a _ (k := a + 36) rfl (by omega)) fun i9 e9 => spec_bind (add i9 _ (k := a + 41) (by rw [e9]; rfl) (by omega))
    fun i10 e10 => spec_bind (read_claims_spec came.landed hP.wide i10 (e10 ▸ claim 41 (.inr rfl))) fun cm ⟨lmv, hcm⟩ => ?_
  rw [e10] at hcm
  obtain ⟨pl, ej⟩ := List.getElem?_eq_some_iff.1 hP.place
  have ej' : (signers D).getD P.s.place.val P.j = P.j := by rw [List.getD_eq_getElem _ _ pl, ej]
  rw [signers_length] at pl
  obtain ⟨l1, own⟩ := places_of base.opened.rk P.j
  obtain ⟨l2, msk⟩ := places_of mo.rk P.j
  replace own := own _ pl
  replace msk := msk _ pl
  rw [ej', if_pos (mem_singleton_self _)] at own msk
  rw [base.setting]
  have dv {α : Type} (x : alloc.vec.Vec α) : x.deref.val = x.val := deref_val x
  have b48 : 48 ≤ 48 ∧ 7440 ≤ 7440 := ⟨le_rfl, le_rfl⟩
  have esc : ring.ESCROW.val = 16384 / 16 := by unfold ring.ESCROW; rfl
  refine spec_bind (Prog.vec_read _ (by omega)) ?_
  rintro _ rfl
  refine spec_bind (Prog.vec_read _ (by omega)) ?_
  rintro _ rfl
  refine spec_bind (response_spec hch s16 (dv _ ▸ own) (dv _ ▸ msk) b48 _ esc) ?_
  rintro ⟨rk, m1⟩ ⟨hrk, o1⟩
  refine spec_bind (response_spec hch s1 (dv _ ▸ base.opened.ck) (dv _ ▸ mo.ck) b48 _ n_val) ?_
  rintro ⟨ck, m2⟩ ⟨hck, o2⟩
  refine spec_bind (leaves_spec hch (dv _ ▸ ivl) sl (dv _ ▸ keyed.os)) fun m3 o3 => ?_
  refine spec_bind (leaves_spec hch (dv _ ▸ ivf) sf (dv _ ▸ keyed.on)) fun m4 o4 => ?_
  refine spec_bind (response_spec hch s128 (dv _ ▸ base.gap.cn) (dv _ ▸ mg.cn) b48 _ base_val) ?_
  rintro ⟨_, m5⟩ ⟨-, o5⟩
  refine spec_bind (response_spec hch s1 (dv _ ▸ base.gap.sk) (dv _ ▸ mg.sk) b48 _ n_val) ?_
  rintro ⟨_, m6⟩ ⟨-, o6⟩
  refine spec_bind (response_spec hch s1 (dv _ ▸ base.gap.uk) (dv _ ▸ mg.uk) b48 _ n_val) ?_
  rintro ⟨_, m7⟩ ⟨-, o7⟩
  have o8 := ((o3.or o4).or ((o1.or o2).or o5)).or (o6.or o7)
  dsimp only at hrk hck o8
  let dE : ℕ → ℕ := fun i => if i < 2 then 16 else if i = 2 then 1 else 128
  let nE : ℕ → ℕ := fun i => if i = 0 then 6 else if i = 1 then 32 else if i = 2 then 1 else 42
  let pick (f : Relation G → O) (i : ℕ) : ℕ → O := if i = 0 then nth fun k => f (.ua P.j k) else if i = 1 then nth fun g => f (.ub g)
    else if i = 2 then fun _ => f .ca else nth fun g => f (.cb g)
  have errs {x f b} (h : ErrorsAre x P.j f b) (i) (hi : i < 4) : Short (x.val[i]!).val (dE i) (nE i) (pick f i) b := by
    rw [getElem!_pos _ _ (by simpa using hi)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [h.e2, h.e3, h.e4, h.e5]
  generalize hA : (_ ∨ _ : Prop) = A at o8
  unfold respond_loop1
  let Q (b i : ℕ) : Prop := ∀ k < nE i, size (pick me i k + γ * pick s.x.e i k) ≤ b
  refine spec_bind (index_loop _ (fun n (m : U64) => Mask m (A ∨ ∃ i < n, ¬ Q 4600 i) ∧ ∀ i < n, Q 8976 i)
    (fun m : U64 => Mask m (A ∨ ∃ i < 4, ¬ Q 4600 i) ∧ ∀ i < 4, Q 8976 i) _ _ _ (by simp) ⟨o8.congr (by simp), by simp⟩ ?_ ?_)
    fun m ⟨hm, sm⟩ => ?_
  · rintro i it it' m hi e' ⟨hm, sm⟩
    replace hi : i.val < 4 := hi
    simp only [respond_loop1.body, e', bind_tc_ok, secret_deref, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    rw [← getElem!_pos _ _ (by simpa using hi)] at hx hy
    subst hx hy
    have ek : k.val = 16384 / dE i ∧ Stride (dE i) := by
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with c | c | c | c <;>
        simp [hk, c, dE, Stride, DEGREES, esc, n_val, base_val]
    refine spec_bind (response_spec hch ek.2 (dv _ ▸ errs base.errors i hi) (dv _ ▸ errs merr i hi) b48 k ek.1) ?_
    rintro ⟨_, m'⟩ ⟨hs, hm'⟩
    exact spec.ret ⟨_, rfl, (hm.or hm').congr (by rw [Nat.exists_lt_succ_right, or_assoc]), (Nat.forall_lt_succ_right).2 ⟨sm, hs.small⟩⟩
  · intro it it' m e' hm
    simp only [respond_loop1.body, e', bind_tc_ok]
    exact spec.ret ⟨m, rfl, hm⟩
  generalize hE : took s.D l a 6 .commit = E
  have z (y : Part G) (hy : ∀ r, y ≠ .lk r) : (s.mw + γ • s.w) y = s.mw y + γ * s.x.w y := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, keyed.w y hy]
  have plain (x : Relation G) (h2 : ∀ r, x ≠ .ko r) : s.D.plain s.w x = s.D.plain s.x.w x := by
    cases x <;> first | exact absurd rfl (h2 _) | simp [Scene.plain, keyed.w]
  have own' (x : Relation G) (h1 : ∀ c, x ≠ .cl c) (h2 : ∀ r, x ≠ .ko r) (small) : E.err γ s.m (s.mw + γ • s.w) x = me x + γ * s.x.e x :=
    own_err iγ masked x h1 h2 (fun w => by rw [← hE]; cases x <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _))
      (plain x h2) (by cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (h1 _) | exact absurd rfl (h2 _)) small
  have two {n : ℕ} (f g : Fin n → O) (b : ℕ) : (∀ k < n, size (nth f k + γ * nth g k) ≤ b) ↔ ∀ i, size (f i + γ * g i) ≤ b :=
    forall_nth (Q := fun x => size x ≤ b) _ _ fun i => by rw [nth_fin, nth_fin]
  have q (b : ℕ) : (∀ i < 4, Q b i) ↔ (∀ k, size (me (.ua P.j k) + γ * s.x.e (.ua P.j k)) ≤ b) ∧ (∀ g, size (me (.ub g) + γ * s.x.e (.ub g)) ≤ b) ∧
      size (me .ca + γ * s.x.e .ca) ≤ b ∧ ∀ g, size (me (.cb g) + γ * s.x.e (.cb g)) ≤ b := by
    rw [← two, ← two, ← two]
    exact ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide) 0 one_pos, h 3 (by decide)⟩, fun ⟨a, b, c, d⟩ i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [a, b, fun _ _ => c, d]⟩
  obtain ⟨b1, b2, b3, b4⟩ := (q _).1 sm
  have test : m = 0#u64 ↔ (∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (s.cu "lk" - γ * s.os) n) ∧
      Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (s.cu "fk" - γ * s.on) n)) ∧ E.Binds {P.j} 1 γ s.m (s.mw + γ • s.w) := by
    rw [hm.eq_zero, not_or, ← hA, show (¬ ∃ i < 4, ¬ Q 4600 i) ↔ ∀ i < 4, Q 4600 i by push_neg; rfl, q, two, two]
    simp only [not_or, not_not, Scene.Binds, mem_singleton, forall_eq, mul_one, Nat.lt_one_iff, z .sk (by simp),
      z .uk (by simp), z .ck (by simp), fun i => z (.rk P.j i) (by simp),
      fun g => z (.cn g) (by simp), fun k => own' (.ua P.j k) (by simp) (by simp) (b1 k), fun g => own' (.ub g) (by simp) (by simp) (b2 g),
      own' .ca (by simp) (by simp) b3, fun g => own' (.cb g) (by simp) (by simp) (b4 g)]
    exact ⟨fun ⟨⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩, a6, a7⟩, c1, c2, c3, c4⟩ => ⟨fun n hn => ⟨a1 n hn, a2 n hn⟩, fun i => ⟨a3 i, c1 i⟩, a6, a7, a4,
        c3, c2, fun g => ⟨a5 g, c4 g⟩⟩,
      fun ⟨a, b, a6, a7, a4, c3, c2, d⟩ => ⟨⟨⟨⟨fun n hn => (a n hn).1, fun n hn => (a n hn).2⟩, ⟨fun i => (b i).1, a4⟩, fun g => (d g).1⟩,
        a6, a7⟩, fun i => (b i).2, c2, c3, fun g => (d g).2⟩⟩
  rw [check_is, bind_tc_ok, Held.respond]
  simp only [hγ, hE, Wire.check, ← test]
  by_cases pass : m = 0#u64
  swap
  · simp only [pass, decide_false, if_false, Bool.false_eq_true]
    refine spec_bind (ask_err error.Abort.OwnResponse) ?_
    rintro _ rfl
    exact spec_bind (pass_err _) fun _ e => spec.ret (by rw [e]; rfl)
  obtain ⟨-, bind⟩ := test.1 pass
  simp only [pass, decide_true, if_true]
  refine spec_bind (ask_ok ()) ?_
  rintro _ rfl
  have zr : Short rk.val 16 6 (nth fun i => (s.mw + γ • s.w) (.rk P.j i)) 4600 :=
    have x := hrk.eq s16 (w := nth fun i => (s.mw + γ • s.w) (.rk P.j i)) fun k hk => by
      simp only [nth, dif_pos hk, z (.rk P.j _) (by simp)]
    ⟨x.ints, x.inside, fun k hk => by rw [nth, dif_pos hk]; exact (bind.1 _ (mem_singleton_self _) _).1⟩
  have zc : Short ck.val 1 1 (fun _ => (s.mw + γ • s.w) .ck) 4600 :=
    have x := hck.eq s1 (w := fun _ => (s.mw + γ • s.w) .ck) fun _ _ => (z .ck (by simp)).symm
    ⟨x.ints, x.inside, fun _ _ => by simpa using bind.2.2.2.1⟩
  refine spec_bind (write_response_spec (dv _ ▸ zr.ints) (by decide) fun i hi => coefs_le zr.small hi) fun y1 hy1 => ?_
  refine spec_bind (write_response_spec (n := 16384) (x := co ((s.mw + γ • s.w) .ck))
    (dv _ ▸ ⟨zc.ints.1, fun i hi => (zc.ints.2 i hi).trans (coefs_one _ hi)⟩) le_rfl fun i hi => by
      have := coefs_le zc.small (d := 1) (i := i) hi; rwa [coefs_one _ hi] at this) fun y2 hy2 => ?_
  subst hE
  obtain ⟨v1, v2, v3, v4, v5', v6, v7⟩ := took_commit s.D l a
  simp only [R, dOf, nOf, if_true, if_false, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceMul] at hub hca hcb
  refine spec.ret ⟨⟨{ base with setting := rfl }, { keyed with sums := { keyed.sums with } }, { opened with },
    ⟨t1, h1, links, o, eo, ho.later fun f hf => if_neg (by omega)⟩, ⟨ch, rfl, hch⟩,
    ⟨lcl, fun c => ?_⟩, ⟨lmv, fun c => ?_⟩, ua.val, ub, ca, cb, ko, by simp [ev5, ev2], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hcl c c.2).eq s128 fun _ _ => (v1 c).symm
  · exact (hcm c c.2).eq s128 fun _ _ => (v2 c).symm
  · rw [e1] at hua
    refine hua.imp fun r i h => h.eq s16 fun k hk => ?_
    rw [nth, nth, dif_pos hk, dif_pos hk, v3]
    simp only [linesIn, sg.1]
  · exact Holds.eq s16 hub fun k hk => by rw [nth, dif_pos hk, v4]
  · exact Holds.eq s1 hca fun k hk => by rw [v5', show k = 0 by omega]
  · exact Holds.eq s128 hcb fun k hk => by rw [nth, dif_pos hk, v6]
  · exact hko.eq s1 fun _ _ => by rw [v7, sg.2]
  · simp [owned, sent, hy1, hy2, alloc.slice.Slice.into_vec]
end Refine.MoulinBlock.Engine
