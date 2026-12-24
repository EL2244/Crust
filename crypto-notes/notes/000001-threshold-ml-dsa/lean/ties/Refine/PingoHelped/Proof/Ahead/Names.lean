import Refine.PingoHelped.Proof.Ahead.NamesRead
import Refine.PingoHelped.Proof.Ahead.Fold
/-! # Helpers ahead: the check of a view -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
variable {Γ : Family}

theorem holds_cut {l : List field.Fe} {v : List F} (h : Holds l v) (a b : ℕ) : Holds (l.slice a b) ((v.drop a).take (b - a)) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), by rw [← h.2, List.slice, List.map_take, List.map_drop]⟩
theorem rel_get {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) (i : ℕ) (h1 : i < l.length) (h2 : i < m.length) : R l[i] m[i] :=
  (List.forall₂_iff_get.1 h).2 i h1 h2
theorem shown_of (O : Outside) {Z q y} (hq : IsProof Z q y) {nm : alloc.vec.Vec U8} {c : Std.Array I64 256#usize} {x : Fin 256 → ℤ} {s m w} {sent : U16} {o : ℕ}
    (ht : TwistIs O (s, m) w) (hc : IntsAre c.val x) (h1 : ∀ k, |x k| ≤ 1) (ln : nm.length < 2 ^ 16) (hs : sent.val = o) (ho : o < 2 ^ 13) :
    IsShown ⟨⟨nm.deref, c, m.deref, s, sent⟩, q.masked.deref, q.chi, q.folding.deref⟩ ⟨Signer.publicOf O x w o, bytes nm.val, y.masked, y.chi, y.v⟩ := by
  obtain ⟨-, -, p3, p4, p5, -, p7, p8, -⟩ := hq
  refine ⟨?_, by rw [deref_val]; exact p3, p7, p8, p4, by rw [deref_val]; exact p5⟩
  unfold IsPublic Signer.publicOf
  dsimp only
  refine ⟨by rw [deref_val], ?_, hc, h1, by rw [deref_val]; exact ht.2.1, ht.2.2, by rw [show s = w.shift from ht.1], hs.trans (ZMod.val_cast_of_lt ho).symm⟩
  show nm.deref.val.length < _
  rw [deref_val]; exact lt_trans ln (by norm_num)
variable (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) {Z : Form} {z : Sizes} (hz : IsSizes z Γ Z)
include hw hd hz
/-- apply gives the check of a view. -/
theorem apply_spec (O : Outside) (v : View) {x proofs twists w second u κ one} (b) (hb : Z.coin = true → IsBasis b) (hc : IsCall Γ v.call x)
    (hs : v.series.val = x.b / Z.blocks) (parties : List ℕ) (hp : (nats v.parties.val).take Γ.row.active = parties) (lp : Γ.row.active ≤ v.parties.length)
    (hq : List.Forall₂ (IsProof Z) v.proofs.val proofs) (lq : proofs.length = Γ.row.active) (ht : List.Forall₂ (TwistIs O) v.twists.val twists)
    (lt : twists.length = Γ.row.active) (hγ : Holds v.weights.val w) (lγ : Γ.row.active ≤ w.length)
    (h2 : Z.coin = true → bytes v.first.val = second.1 ∧ Is v.coin second.2.1 ∧ second.2.2.length = Γ.row.active ∧
      List.Forall₂ (fun a y => Holds a.val y ∧ y.length = 11) v.second.val second.2.2)
    (y k : Slice field.Fe) (hu : Holds y.val u) (lu : u.length = Z.ofSeries Γ) (hk : Holds k.val κ) (lk : κ.length = 128 * Γ.row.active) (o) (ho : Is o one) :
    View.apply v d z b y k o ⦃ r => Is r (applied Γ Z O (bytes v.pid.val) x parties proofs twists w second u κ one) ⦄ := by
  have m := hw.max
  have t := row_facts hd
  have l1 := hq.length_eq
  have l2 := ht.length_eq
  have l3 := hγ.length
  have l4 := hu.length
  have l5 := hk.length
  have lp' : Γ.row.active ≤ v.parties.val.length := lp
  have pl : Z.places ≤ 343 := by unfold Form.places; split <;> omega
  have kk : params.KAPPA.val = 128 := by simp [params.KAPPA]
  let g (a : ℕ) (p : Proof × latent.Twist) : F :=
    let s : Shown := ⟨Signer.publicOf O x.c p.2 x.scores[a]!, Refine.Pingo.statement (input (bytes v.pid.val) [x.b, parties[a]!]) x.ct x.k x.hash ++
      two (x.b / Z.blocks) ++ two p.1.chi, p.1.masked, p.1.chi, p.1.v⟩
    let own := (u.drop (Z.places * a)).take Z.places; let κ := (κ.drop (128 * a)).take 128
    if Z.coin then applyCoin Γ.row s second.2.1 (secondStart second.1 second.2.1 parties[a]!) second.2.2[a]! own κ one else applyPlain Γ.row s own κ one
  have form (a : Usize) (ha : a.val < Γ.row.active) : View.form v d z b a y k o ⦃ r => Is r (g a.val (proofs[a.val], twists[a.val])) ⦄ := by
    have pq := rel_get hq a.val (by omega) (by omega)
    obtain ⟨-, -, -, p4, -, -, -, -, p9⟩ := id pq
    obtain ⟨t1, t2⟩ := rel_get ht a.val (by omega) (by omega)
    obtain ⟨-, -, -, -, c5, c6, c7, c8, c9⟩ := id hc
    have ls : v.call.scores.val.length = Γ.row.active := by rw [← c8, ← c6, nats_length]
    have pa : parties[a.val]! = (v.parties.val[a.val]'(by omega)).val := by
      rw [← hp, getElem!_pos _ _ (by simp; omega)]; simp [nats]
    have sc : x.scores[a.val]! = (v.call.scores.val[a.val]'(by omega)).val := by
      rw [← c6, getElem!_pos _ _ (by simp; omega)]; simp [nats]
    have os : x.scores[a.val]! < 2 ^ 13 := by rw [getElem!_pos _ _ (by omega)]; exact c9 _ (List.getElem_mem _)
    have b1 : Z.places * (a.val + 1) ≤ u.length := by rw [lu, Form.ofSeries, Nat.mul_comm]; exact Nat.mul_le_mul ha (by omega)
    have b2 : Z.places * (a.val + 1) ≤ 343 * 17 := Nat.mul_le_mul pl (by omega)
    have b3 : Z.places * (a.val + 1) = Z.places * a.val + Z.places := Nat.mul_succ ..
    unfold View.form
    step as ⟨q, hq'⟩
    subst hq'
    step as ⟨i, hi⟩
    step with statement_spec hw v.pid hc i v.series as ⟨nm, hn, ln⟩
    step as ⟨w1, w2, hw1⟩
    step as ⟨w3, w4, hw3⟩
    step as ⟨sc', hsc⟩
    step with places_eq hw hz as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with places_eq hw hz as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    rw [e3] at e4
    rw [e5, e6] at e7
    step as ⟨own, eo, _⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    rw [kk] at e8
    rw [kk, e9] at e10
    step as ⟨ka, ek, _⟩
    have ho' : Holds own.val ((u.drop (Z.places * a.val)).take Z.places) := by
      have := holds_cut hu i4.val i7.val
      rwa [← eo, e4, e7, show Z.places * (a.val + 1) - Z.places * a.val = Z.places by omega] at this
    have hk' : Holds ka.val ((κ.drop (128 * a.val)).take 128) := by
      have := holds_cut hk i8.val i10.val
      rwa [← ek, e8, e10, show 128 * (a.val + 1) - 128 * a.val = 128 by omega] at this
    have lo : ((u.drop (Z.places * a.val)).take Z.places).length = Z.places := by rw [List.length_take, List.length_drop]; omega
    have lk' : ((κ.drop (128 * a.val)).take 128).length = 128 := by rw [List.length_take, List.length_drop]; omega
    rw [← hw1] at t2
    rw [← hw3] at t1
    replace t1 : w3 = _ := t1
    replace t2 : MatrixIs O w2.val _ := t2
    have sh := shown_of O (nm := nm) (c := v.call.c) (sent := sc') (o := x.scores[a.val]!) pq ⟨t1, t2⟩ c5 c7 (by omega) (hsc ▸ sc.symm) os
    rw [hn, hi, ← pa, hs] at sh
    conv at sh => rhs; rw [p4]
    simp only [g]
    rw [hz.1]
    cases e : Z.coin <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact plain_spec hw hd sh (p9.trans (by simp [Form.shown, e])) own ka ho' (lo.trans (by simp [Form.places, e])) hk' lk' ho
    · obtain ⟨s1, s2, s3, s4⟩ := h2 e
      have l6 := s4.length_eq
      obtain ⟨r1, r2⟩ := rel_get s4 a.val (by omega) (by omega)
      step as ⟨j, hj⟩
      step with start_spec hw v.first s2 j as ⟨h, hh⟩
      step as ⟨s, hs'⟩
      rw [pa, ← hj, ← s1, ← hh, getElem!_pos second.2.2 _ (by omega)]
      have := check_spec hw hd (hb e) sh (p9.trans (by simp [Form.shown, e])) s2 h s.deref own ka (by rw [deref_val, hs']; exact r1) r2 ho'
        (lo.trans (by simp [Form.places, e])) hk' lk' ho
      rwa [pa, ← hj] at this
  unfold View.apply View.apply_loop
  have lz : (proofs.zip twists).length = Γ.row.active := by simp [lq, lt]
  refine index_loop _ (fun n (r : field.Fe) => Is r (((proofs.zip twists).take n).mapIdx fun a p => w[a]! * g a p).sum) _ _ _ _ (by simp) zero_is ?_ ?_
  · intro a it it' r ha e q
    have ha : a.val < Γ.row.active := by simpa [l1, lq] using ha
    simp only [View.apply_loop.body, e, bind_tc_ok]
    step as ⟨f1, e1⟩
    step with form a ha as ⟨f2, e2⟩
    step with mul_is (e1 ▸ hγ.get a.val (by omega)) e2 as ⟨f3, e3⟩
    step with add_is q e3 as ⟨f4, e4⟩
    refine ⟨_, rfl, e4.congr ?_⟩
    rw [List.take_succ_eq_append_getElem (show a.val < (proofs.zip twists).length by omega), List.mapIdx_concat, List.sum_append, List.getElem_zip, List.length_take, min_eq_left (by omega), List.sum_singleton]
  · intro it it' r e q
    simp only [View.apply_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [l1, lq, lt])] at q

end Refine.PingoHelped.Ahead
