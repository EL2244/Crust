import Refine.PingoHelped.Proof.Dealt.Own.Attempt
import Refine.PingoHelped.Proof.Dealt.Own.Score
import Refine.PingoHelped.Proof.Dealt.Own.Nonce
import Refine.PingoHelped.Proof.Dealt.Own.Shape
import Refine.Pingo.Proof.Steering.Own
import Refine.Glaze.Main
/-! # The code's own calls meet the premises of the steps on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo glaze_helped
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs)
open Refine.Pingo.Dr Dealt
open _root_.Pingo.Squares (Vectors)

theorem variances : Variances := by unfold Variances; decide +kernel
theorem drawing : Dealt.Drawing := ⟨Base.rounds, variances, shapes, nonces⟩

theorem ok_one {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
instance : Nonempty dealt.attempt.Fixed := ⟨⟨Classical.arbitrary _, default⟩⟩
instance : Nonempty Vectors := ⟨⟨0⟩⟩
theorem fixed_eq' {x y} (h : IsFixed' x y) : x = epsilon (IsFixed' · y) := by
  have h' := epsilon_spec (p := (IsFixed' · y)) ⟨x, h⟩
  generalize epsilon (IsFixed' · y) = z at h'
  obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := z
  congr 1
  exacts [(fixed_eq h.1).trans (fixed_eq h'.1).symm,
    Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h.2.trans h'.2.symm))]

attribute [local irreducible] fixAt latentAt nonceAt dither Dealt.cellsOf
section
variable [glaze_helped.Ext]
def ownFix (f : Flow) : Dealt.Dr dealt.attempt.Fixed := fun i => onStream f i ((fixOf f i).map fun y => (epsilon (IsFixed' · y.1), y.2))
def Gave (tr : Bytes) (b k q : ℕ) (w : dealt.attempt.Twist) : Prop :=
  ∃ (a : Digest) (x y z : Usize), bytes a.val = tr ∧ x.val = b ∧ y.val = k ∧ z.val = q ∧ dealt.attempt.twist a x y z = ok w
def ownTwist (tr : Bytes) (b k q : ℕ) : Option dealt.attempt.Twist := if h : ∃ w, Gave tr b k q w then some h.choose else none
def vecOf (w : dealt.attempt.Twist) : Vectors := epsilon (IsRotation w.rotation.rotation)
def ranked (x : dealt.attempt.Fixed) (l : ℕ) : dealt.attempt.Fixed := { x with base := { x.base with u := ⟨BitVec.ofNat 64 (Scores.start l - 1)⟩ } }
def ownLatent (x : dealt.attempt.Fixed) (w : dealt.attempt.Twist) (f : Flow) : Dealt.Dr (glaze.latent.Latent × dealt.attempt.Fixed) := fun i =>
  let l := shellOf (nats x.u.val) (nats w.shifts.val)
  onStream f i ((latentAt (fun t => (x.base.direction.val[t.val]!).val) (Scores.start l - 1) 0 (vecOf w) f i).map fun y =>
    ((epsilon (IsLatent · y.1), ranked x l), y.2))
def ownNonce (l : Line) (S : Shaped) (A : Common.Mat) (x : glaze.latent.Latent) (f : Flow) : Dealt.Dr (Common.Vec 5 Fq × List ℕ) := fun i =>
  (nonceAt (shaping l) S A (fun t => (x.g.val[t.val]!).val) f i).map fun y =>
    ((fun k => y.1 (k.castLE (by decide)), cellsOf l.cell (Common.image A (JointTest.parts y.1))), y.2)
def ownSteer (T : glaze.steer.Table) (mu : Bytes) (l : List ℕ) : Option glaze.steer.Pick :=
  if h : ∃ c, ∃ (m : Digest) (x : Slice (Std.Array U16 256#usize)), bytes m.val = mu ∧ x.val.flatMap (nats ·.val) = l ∧
    glaze.steer.steer T m x 25#usize = ok (some c) then some h.choose else none
def ownScore (r : Coin.Row) (κ : Fin 128 → ℤ) (c : glaze.steer.Pick) (l : glaze.latent.Latent) (f : Flow) : Dealt.Dr (Option ℤ) := fun i =>
  let y (t : Fin 256) := (c.c.val[t.val]!).val
  if ∑ t, Relation.spin y (Relation.whole κ) t ^ 2 ≤ (r.Bt : ℤ) ^ 2 then (dither f i).map fun u =>
    (some (Squares.scored (Scores.unitsOf r κ y fun t => (l.g.val[t.val]!).val) u.1.1 u.1.2.1 u.1.2.2), u.2) else some (none, i)

theorem gave_code {a : Digest} {x y z : Usize} {w} (h : Gave (bytes a.val) x.val y.val z.val w) : dealt.attempt.twist a x y z = ok w := by
  obtain ⟨a', x', y', z', h1, h2, h3, h4, e⟩ := h
  obtain rfl : a' = a := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes a'.val, h1, unbytes_bytes])
  rwa [UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h4] at e
theorem twist_has (hp : Proposes) (hw : Words64) {a x y z w} (e : dealt.attempt.twist a x y z = ok w) : (∀ s ∈ w.shifts.val, s.val < 2 ^ 17) ∧
    w.rotation.shift.val = 0 ∧ IsRotation w.rotation.rotation (vecOf w) ∧ ∃ v, dealt.attempt.Twist.void w = ok v := by
  have r := twists hp hw a x y z
  dsimp only at r
  rw [e] at r
  generalize vectorsAt _ = o at r
  rcases o with _ | T
  · have : (ok w : Result _) ⦃ _ => True ⦄ := (spec_ok _).2 trivial
    rw [show ok w = div from r] at this
    exact (spec_div.1 this).elim
  · obtain ⟨h1, h2, h3, h4⟩ := (spec_ok _).1 r
    refine ⟨fun s hs => ?_, h2, epsilon_spec (p := IsRotation w.rotation.rotation) ⟨T, h3⟩, _, h4⟩
    have : s.val ∈ nats w.shifts.val := List.mem_map_of_mem hs
    rw [h1] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
theorem own_twist (hp : Proposes) (hw : Words64) (tr b k q) :
    Runs (dealt.attempt.twist tr b k q) (ownTwist (bytes tr.val) b.val k.val q.val) fun r y => r = y ∧ dealt.attempt.twist tr b k q = ok r := by
  unfold ownTwist
  split
  · rename_i h
    rw [gave_code h.choose_spec]
    exact .ok ⟨rfl, rfl⟩
  · rename_i h
    have q := twists hp hw tr b k q
    dsimp only at q
    generalize vectorsAt _ = o at q
    rcases o with _ | T
    · exact q
    · obtain ⟨w, e, -⟩ := spec_imp_exists q
      exact absurd ⟨w, tr, b, k, _, rfl, rfl, rfl, rfl, e⟩ h

theorem fix_has (hw : Words64) {f i x j} (e : ownFix f i = some (x, j)) :
    ∃ hat : Fin 257 → ℤ, IntsAre x.base.direction.val hat ∧ ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 := by
  obtain ⟨⟨d, hd⟩, e⟩ := of_stream (show onStream f i _ = _ from e)
  obtain ⟨y, e, e1⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨r, h1, -, h2, -⟩ := runs_some (fixes hw d f i hd) e
  rw [← (Prod.mk.inj e1).1, ← fixed_eq' h1]
  exact ⟨y.1.1.1, h1.1.1, h2⟩
theorem twist_is (hp : Proposes) (hw : Words64) {tr b k q w} (e : ownTwist tr b k q = some w) :
    w.rotation.shift.val = 0 ∧ IsRotation w.rotation.rotation (vecOf w) := by
  unfold ownTwist at e
  split at e
  · rename_i h
    obtain ⟨a, x, y, z, -, -, -, -, g⟩ := h.choose_spec
    rw [Option.some.inj e] at g
    exact ⟨(twist_has hp hw g).2.1, (twist_has hp hw g).2.2.1⟩
  · cases e
theorem latent_has (hw : Words64) {x w f i l y j} {hat : Fin 257 → ℤ} (h1 : IntsAre x.base.direction.val hat) (h2 : ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2)
    (h4 : w.rotation.shift.val = 0) (h5 : IsRotation w.rotation.rotation (vecOf w)) (e : ownLatent x w f i = some ((l, y), j)) :
    ∃ g : Fin 257 → ℤ, IntsAre l.g.val g ∧ ∑ t, g t ^ 2 < 2 ^ 170 := by
  obtain ⟨⟨d, hd⟩, e⟩ := of_stream (show onStream f i _ = _ from e)
  obtain ⟨z, e, e1⟩ := Option.map_eq_some_iff.1 e
  rw [fn_of h1] at e
  obtain ⟨r, a1, -, -, -, -, -, a5⟩ := runs_some (latents hw d f i x w hat _ hd h1 h2 h4 h5) e
  rw [← (Prod.mk.inj (Prod.mk.inj e1).1).1, ← latent_eq a1]
  exact ⟨z.1.2.2, a1.2.2, a5⟩
end
theorem of_nat (n : ℕ) : (⟨BitVec.ofNat 64 n⟩ : U64).val = n % 2 ^ 64 := BitVec.toNat_ofNat _ _
theorem own_latent (hw : Words64) {d f i} {x : dealt.attempt.Fixed} {w : dealt.attempt.Twist} (hg : Gives d f i) {hat : Fin 257 → ℤ}
    (h1 : IntsAre x.base.direction.val hat) (h2 : ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2) (h4 : w.rotation.shift.val = 0)
    (h5 : IsRotation w.rotation.rotation (vecOf w)) : Runs (dealt.attempt.draw d x w) (ownLatent x w f i) fun r y =>
    (r.1, r.2.2) = y.1 ∧ Gives r.2.1 f y.2 ∧ r.2.2.base.a = x.base.a ∧ r.2.2.u = x.u ∧ r.1.g.length = 257 ∧ r.1.shell.val < 16 ∧ |r.1.rho.val| < 2 ^ 119 := by
  have := latents hw d f i x w hat _ hg h1 h2 h4 h5
  rw [← fn_of h1] at this
  simp only [ownLatent, on_stream hg]
  refine runs_map (this.mono fun r y _ ⟨a1, a2, a3, a4, ⟨u, hu, eu⟩, a6, _⟩ => ⟨Prod.ext (latent_eq a1) ?_, a4, by rw [eu], by rw [eu],
    len_of a1.2.2, by rw [a1.1, a2]; exact a3, by rw [a1.2.1]; exact a6⟩)
  have st : ∀ j < 16, 1 ≤ Scores.start j ∧ Scores.start j ≤ 2 ^ 32 := by decide
  have := st _ a3
  show r.2.2 = ranked _ _
  rw [eu, ranked]
  refine congrArg (fun v => { x with base := { x.base with u := v } }) (UScalar.eq_of_val_eq ?_)
  rw [of_nat]
  omega
theorem own_nonce (hq : Prompt) (hw : Words64) {l} (hl : l ∈ dealtLines) {s p A t Sh} (hs : Dealt.Samples s l p A) (ht : IsShape t (shaping l) Sh) {d f i}
    {x : glaze.latent.Latent} {g : Slice I128} (hg : Gives d f i) (e : g.val = x.g.val.take 256) {γ : Fin 257 → ℤ} (hγ : IntsAre x.g.val γ)
    (bγ : ∑ t, γ t ^ 2 < 2 ^ 170) : Runs (nonce.build d s p t g) (ownNonce l Sh (Fips204.toMat A) x f i) fun r y =>
      Gives r.2 f y.2 ∧ 5 ≤ r.1.y.length ∧ r.1.cells.length = 6 ∧ (∀ p ∈ r.1.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49) ∧
      r.1.cells.val.flatMap (nats ·.val) = y.1.2 ∧ y.1.1 = fun x => (((r.1.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq) := by
  obtain ⟨q1, q2⟩ := (nonces hw l hl).2 _ _ A _ Sh d f i g γ hs ht hg (by rw [e, ← show ints x.g.val = _ from hγ]; exact List.map_take) bγ
  simp only [ownNonce, fn_of hγ]
  refine runs_map ?_
  rcases e2 : nonceAt (shaping l) Sh (Fips204.toMat A) γ f i with _ | z
  · exact q1 hq e2
  refine Runs.some (spec_mono (q2 z e2) ?_)
  rintro ⟨r', d''⟩ ⟨b1, b2, b3, b4, b5, b6⟩
  refine ⟨b1, b2.ge.trans' (by norm_num), b5, fun p' hp v hv => ?_, by dsimp only; exact b6, funext fun k => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
    have ha' : a < 11 := by scalar_tac
    have hc' : c < 256 := by simpa using hc
    have := b4 ⟨256 * a + c, by omega⟩
    rw [← b3, joined] at this
    dsimp only at this
    rw [show (256 * a + c) / 256 = a by omega, show (256 * a + c) % 256 = c by omega, getElem!_pos r'.y.val a ha,
      getElem!_pos (r'.y.val[a]).val c hc] at this
    exact this.trans (by norm_num)
  · rw [← b3]; rfl
theorem own_steer {p A' dev cell T} (tin : Glaze.TableIn p A' dev cell) (tnew : glaze.steer.Table.new p dev cell = ok T) (mu)
    (cells : Slice (Std.Array U16 256#usize)) : glaze.steer.steer T mu cells 25#usize ⦃ r =>
      r = ownSteer T (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, ∀ v ∈ c.c.val, |v.val| ≤ 1 ⦄ := by
  have hs := (Glaze.steering.1 _ A' _ cell tin).1
  rw [tnew] at hs
  obtain ⟨r, e, hr⟩ := spec_imp_exists ((spec_ok _).1 hs mu cells 25#usize (by simp))
  rw [e]
  refine (spec_ok _).2 ⟨?_, fun c hc v hv => ?_⟩
  · have same {c} (h : ∃ (m : Digest) (x : Slice (Std.Array U16 256#usize)), bytes m.val = bytes mu.val ∧
        x.val.flatMap (nats ·.val) = cells.val.flatMap (nats ·.val) ∧ glaze.steer.steer T m x 25#usize = ok (some c)) : r = some c := by
      obtain ⟨m, x, h1, h2, h3⟩ := h
      obtain rfl : m = mu := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes m.val, h1, unbytes_bytes])
      obtain rfl : x = cells := Slice.ext _ _ (Ow.rows_inj (N := 256#usize) (by simp) _ _ h2)
      exact ok_one (e.symm.trans h3)
    unfold ownSteer
    split
    · exact same (Exists.choose_spec ‹_›)
    · rename_i h
      rcases r with _ | c
      exacts [rfl, absurd ⟨c, mu, cells, rfl, rfl, e⟩ h]
  · obtain rfl : r = some c := hc
    have := (Glaze.steering.2.1 _ _ _ _ _ _ _ _ _ _ hr.symm).1.2.2.2.1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj' : j < 256 := by simpa using hj
    have := this (Glaze.ip c.c)[j] (Vector.getElem_mem hj')
    rw [Glaze.ip_get, getElem!_pos c.c.val j hj] at this
    omega
theorem own_score {l} (hl : l ∈ dealtLines) {D} (hr : IsRow D l.base) {k : Std.Array I64 256#usize} {κ : Fin 128 → ℤ} (hk : IntsAre k.val (Relation.whole κ))
    (bk : ∀ t, |κ t| ≤ 2 ^ 18) {d f i} {c : glaze.steer.Pick} {x : glaze.latent.Latent} (hg : Gives d f i) (hc : ∀ v ∈ c.c.val, |v.val| ≤ 1)
    {γ : Fin 257 → ℤ} (hγ : IntsAre x.g.val γ) (bγ : ∑ t, γ t ^ 2 < 2 ^ 170) :
    Runs (pingo.score.rounded d D k c.c x) (ownScore l.base κ c x f i) fun r y =>
      r.1.map (·.val) = y.1 ∧ Gives r.2 f y.2 ∧ ∀ n ∈ y.1, |n| < 2 ^ 40 := by
  have ic : IntsAre c.c.val fun t : Fin 256 => (c.c.val[t.val]!).val := Refine.Pingo.Dr.ints_of (by simp) fun _ => rfl
  have := Base.rounded_runs (Base.on_base hl hr) hg k c.c x κ _ γ hk
    (fun t => (bk t).trans_lt (by norm_num)) ic (fun t => by
      rw [getElem!_pos c.c.val _ (by simp)]; exact hc _ (List.getElem_mem _)) hγ fun t => by
      have := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans_lt bγ
      exact abs_lt_of_sq_lt_sq (this.trans (by norm_num)) (by norm_num)
  simp only [ownScore, fn_of hγ]
  split_ifs at this ⊢
  · refine runs_map (this.mono fun r y _ ⟨a1, a2, a3⟩ => ⟨a1, a2, fun n hn => ?_⟩)
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 (a1.trans hn)
    exact e ▸ a3 v hv
  · rw [this]; exact .ok ⟨rfl, hg, fun _ h => by cases h⟩

theorem ownCalls : Dealt.OwnCalls := by
  rintro _ hp hq hw key S O live hk ⟨⟨l, hl, el, -, A, Sh, hs, ht⟩, A', cell, -, tin, tnew⟩ hd hm
  let O' : Dealt.Outside := ⟨O.start, O.step, O.last, O.make, O.drafts, ownFix, ownTwist, fun w => decide (dealt.attempt.Twist.void w = ok true),
    O.matrix, ownLatent, ownNonce l Sh (Fips204.toMat A), ownSteer key.steering, ownScore l.base S.κ⟩
  have drew {x w} (h : O'.Drew x w) : (∃ hat : Fin 257 → ℤ, IntsAre x.base.direction.val hat ∧ ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2) ∧
      w.rotation.shift.val = 0 ∧ IsRotation w.rotation.rotation (vecOf w) := by
    obtain ⟨⟨f, i, j, e⟩, tr, b, k, q, e'⟩ := h
    exact ⟨fix_has hw e, twist_is hp hw e'⟩
  have gave {x} (h : O'.Gave x) : ∃ g : Fin 257 → ℤ, IntsAre x.g.val g ∧ ∑ t, g t ^ 2 < 2 ^ 170 := by
    obtain ⟨x0, w, f, i, y, j, h, e⟩ := h
    obtain ⟨⟨hat, h1, h2⟩, h4, h5⟩ := drew h
    exact latent_has hw h1 h2 h4 h5 e
  refine ⟨O'.fix, O'.twist, O'.void, O'.latent, O'.nonce, O'.steer, O'.score, ⟨hd.start, hd.last, hd.step, hd.make, hd.drafts⟩,
    fun d f i hg => ?_, fun tr b k q => ?_, fun d f i x w hg h => ?_, fun d f i x g hg e h => ?_, fun mu cells _ _ => ?_,
    fun d f i c x hg hc h => ?_⟩
  · show Runs _ (ownFix f i) _
    simp only [ownFix, on_stream hg]
    exact runs_map ((fixes hw d f i hg).mono fun r y _ ⟨h1, h2, _, h4⟩ => ⟨fixed_eq' h1, h2, h4⟩)
  · refine (own_twist hp hw tr b k q).mono fun r y _ ⟨e, g⟩ => ?_
    obtain ⟨h1, -, -, v, hv⟩ := twist_has hp hw g
    have ev : O'.void r = v := by 
      show decide (_ = _) = v
      rw [hv]
      cases v
      exacts [decide_eq_false (fun h => by cases ok_one h), decide_eq_true rfl]
    refine ⟨e, hv.trans (congrArg ok ev.symm), fun c => spec_mono (hm tr b k q r g (hv.trans (congrArg ok (ev.symm.trans c)))) fun m h => ⟨h.1, h.2, h1⟩⟩
  · obtain ⟨⟨hat, h1, h2⟩, h4, h5⟩ := drew h
    exact own_latent hw hg h1 h2 h4 h5
  · obtain ⟨γ, hγ, bγ⟩ := gave h
    exact own_nonce hq hw hl hs ht hg e hγ bγ
  · exact own_steer tin tnew mu cells
  · obtain ⟨γ, hγ, bγ⟩ := gave h
    exact own_score hl (el ▸ hk.group.row.1) hk.turn.2.1 hk.turn.2.2 hg hc hγ bγ

end Refine.PingoHelped.Far
