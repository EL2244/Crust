import Refine.RimeEarned.Proof.Session.Late.Tools
import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Pick
import Refine.RimeEarned.Proof.Admit
import Refine.RimeEarned.Proof.Fit
import Refine.RimeEarned.Proof.Test
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Proof.Respond
/-! # Sign -/
noncomputable section
namespace Refine.RimeEarned.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer} {y : process.Process} {p : Process}

/-- The attempt j, if its flag is set. -/
def flagOf (φ : Fns) (g : Group) (d : Revealed) (seeds : Bytes) (pads : (ℕ → ℤ) × (ℕ → ℤ)) (j : ℕ) (k : Kept) : Option Ready := do
  let y ← g.picks φ d.mu d.vw seeds d.base pads j k.o k.I k.S'
  if Admits g.ρ k.I y.c ∧ Accepts (g.ρ.exponent d.formed.X y.c k.y k.n k.I) (number (φ.stream d.tk 4 j 0 0 12))
  then some ⟨k.y, y.c, y.ctilde⟩ else none
/-- The bounds of block j among K blocks of n values. -/
theorem block_spec (n j : Usize) {K : ℕ} (hn : n.val ≤ 2048) (hj : j.val < K) (hK : K ≤ 129) {β : Type} (f : Usize → Usize → Result β)
    {Q : β → Prop} (h : ∀ s e : Usize, s.val = n.val * j.val → e.val = n.val * j.val + n.val → e.val ≤ n.val * K → f s e ⦃ Q ⦄) :
    (do let s ← n * j; let i ← j + 1#usize; let e ← n * i; f s e) ⦃ Q ⦄ := by
  have big := usize_big
  have c1 : n.val * (j.val + 1) ≤ n.val * K := Nat.mul_le_mul_left _ hj
  have c2 : n.val * K ≤ 2048 * 129 := Nat.mul_le_mul hn hK
  have c3 : n.val * (j.val + 1) = n.val * j.val + n.val := Nat.mul_succ _ _
  refine spec_bind (Usize.mul_spec (by omega)) fun s hs => ?_
  step as ⟨i, hi⟩
  refine spec_bind (Usize.mul_spec (by rw [hi]; omega)) fun e he => ?_
  rw [hi] at he
  exact h s e hs (by omega) (by omega)
theorem flag_spec (C : Laws φ) (hg : IsGroup gx g) {u d} (hu : IsRevealed u d) (eρ : g.ρ = d.owner.ρ) {hx pads}
    (hh : IsHighs g.ρ hx pads) (seeds : Slice U8) (ls : seeds.length ≤ 2 ^ 20) (j : Usize) (hj : j.val < g.ρ.K) {k z v}
    (hv : u.r.d.nonces.val[j.val]? = some v) (hk : IsKept g.ρ True k v z) :
    session.flag gx u hx seeds j k ⦃ (Option.Rel (IsReady g.ρ) · (flagOf φ g d (bytes seeds.val) pads j.val z)) ⦄ := by
  have hρ := hg.row
  have Z := hρ.sizes
  have big := usize_big
  have ⟨_, k2⟩ := Z.K
  have nP := Z.nP
  have nR := Z.nR
  obtain ⟨⟨-, htk, -, -, ⟨b1, b2, b3⟩, -, -, -, hvw, hX, -, hb, -⟩, hmu⟩ := hu
  rw [← eρ] at b2 b3 hX hb
  obtain ⟨⟨t1, t2⟩, f1, f2⟩ := hh
  obtain ⟨lv, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  have lb : u.r.base.val.length = g.ρ.nP * g.ρ.K := by rw [← b2, ← b1, nats_length]
  have t1 : hx.top.val.length = g.ρ.nP * g.ρ.K := t1
  have f1 : hx.fine.val.length = g.ρ.nR * g.ρ.K := f1
  unfold session.flag flagOf
  step as ⟨v, ev⟩
  refine spec_bind (row_refined_spec hρ) fun count hc => ?_
  refine spec_bind (row_places_spec hρ) fun pl hp => ?_
  refine block_spec pl j (by omega) hj k2 _ fun i1 i4 h1 h4 h4' => ?_
  rw [hp] at h1 h4 h4'
  refine spec_bind (late_vec_range _ i1 i4 (by omega) (by omega)) fun s1 ⟨e1, l1⟩ => ?_
  refine block_spec pl j (by omega) hj k2 _ fun i6 i9 h6 h9 h9' => ?_
  rw [hp] at h6 h9 h9'
  refine spec_bind (late_vec_range _ i6 i9 (by omega) (by omega)) fun s2 ⟨e2, l2⟩ => ?_
  refine block_spec count j (by omega) hj k2 _ fun i10 i12 h10 h12 h12' => ?_
  rw [hc] at h10 h12 h12'
  refine spec_bind (late_vec_range _ i10 i12 (by omega) (by omega)) fun s4 ⟨e4, l4⟩ => ?_
  rw [show i4.val - i1.val = g.ρ.nP by omega] at e1 l1
  rw [show i9.val - i6.val = g.ρ.nP by omega] at e2 l2
  rw [show i12.val - i10.val = g.ρ.nR by omega] at e4 l4
  have es : nats (alloc.vec.Vec.deref k.sum).val = z.S' := by rw [deref_val, hk.sum.1]
  refine spec_bind (point_spec (g := g) hρ s1 s2 _ s4 _ (B := d.base) (pads := pads) (j := j.val) (O := z.o) (I := z.I)
    ⟨l1, fun p hp => ?_⟩ ⟨l2, fun p hp => ?_⟩ ⟨?_, es ▸ (hk.sum.2 trivial).2⟩ ⟨l4, fun p hp => ?_⟩ hk.places
    (by rw [deref_val]; exact hk.o)) fun pt hpt => ?_
  · have := b3 (g.ρ.nP * j.val + p) (by omega)
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp] at this
    exact ⟨by rw [e1, late_part_get _ _ _ _ hp, h1, ← b1, late_nats_get], this⟩
  · rw [e2, late_part_get _ _ _ _ hp, h6]; exact t2 _ (by omega)
  · show _root_.List.length _ = _
    rw [← nats_length, es]; exact (hk.sum.2 trivial).1
  · rw [e4, late_part_get _ _ _ _ hp, h10]; exact f2 _ (by omega)
  refine spec_bind (label_spec C _ seeds j ls (by omega)) fun lab hlab => ?_
  rw [es] at hpt
  refine spec_bind (pick_spec C hg u.mu lab _ (by rw [Slice.length, deref_val]; exact hpt) hk.places) fun r hr => ?_
  rw [hmu, hlab, hvw] at hr
  unfold Group.picks
  generalize g.pick φ d.mu _ _ _ = o' at hr
  cases hr with
  | none => simp
  | @some ch y' hch =>
  simp only [branch_some, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  refine spec_bind (admits_spec hg _ hch.fit.1.2.1 hch.fit.1.2.2.2 hk.places) fun ad had => ?_
  split
  swap
  · next h => rw [if_neg fun e => h (had.2 e.1)]; exact (spec_ok _).2 .none
  next h =>
  have p2 := had.1 h
  refine spec_bind (exponent_spec (Y := z.y) (N := z.n) hρ _ (by rw [deref_val]; exact hX) hb hch.fit.1.1 _ _ (by rw [deref_val, ev]; exact hk.y)
    (by rw [deref_val, ev]; exact hk.n) hk.places) fun e ⟨he, be⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (bytes_spec C _ _ _ _ _ _) fun w1 ⟨q1, q2⟩ => ?_
  refine spec_bind (accept_spec e _ (by show _root_.List.length _ = _; rw [deref_val]; exact q2) be) fun ac hac => ?_
  have ej : (UScalar.cast .U16 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [deref_val, q1, he, htk, ej, show frame.COIN.val = 4 by unfold frame.COIN; rfl] at hac
  step as ⟨b2', hb2⟩
  split
  swap
  · next h => rw [if_neg fun e => h (hb2 ▸ hac.2 e.2)]; exact (spec_ok _).2 .none
  next h =>
  rw [if_pos ⟨p2, hac.1 (hb2 ▸ h)⟩]
  obtain ⟨v5, e5, r5⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec (core.clone.CloneArray 256#usize core.clone.CloneI32)
    (alloc.vec.Vec.deref v.y) fun t _ => by
      obtain ⟨t', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 t fun _ _ => rfl); exact e)
  rw [e5, bind_tc_ok]
  step as ⟨w2, hw2⟩
  have ey : w2.val = v.y.val := by rw [hw2, ← deref_val v.y, r5]; rfl
  have := Z.shape
  have := hch.ctilde.2
  exact .some ⟨⟨by rw [ey, ev]; exact hk.y.1, hk.y.2⟩, hch.fit.1.1, hch.ctilde.1, by show y'.ctilde.length ≤ 64; omega⟩
theorem map_range_succ {α : Type} (f : ℕ → α) (n : ℕ) : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
  rw [List.range_succ, List.map_append]; rfl
theorem sign_step_spec (C : Laws φ) (hy : IsProcess y p) (account : Bytes) {u d} (b : Slice U8)
    (hu : IsRevealed u d) (hf : Fit p d.owner) : session.sign_step u y b ⦃ r => ∃ s,
      d.sign φ p account (bytes b.val) = d.owner.runs p account s ∧ Gives (Leaves IsFlagged) r s ⦄ := by
  refine spec_mono (P₀ := fun r => Gives (Leaves IsFlagged) r _) ?_ fun r hr => ⟨_, rfl, hr⟩
  have big := usize_big
  unfold session.sign_step
  refine spec_bind (name_fits_spec hy hu.1.owner step_vals.2.2.2.2.1 b) fun r hr => ?_
  rcases gives_cases hr with ⟨e, rfl, h1⟩ | ⟨sx, a, rfl, h1, hs⟩
  · simp only [late_try_err, bind_tc_ok, late_residual, spec_ok, h1]; rfl
  obtain ⟨eρ, -, ei, -⟩ := of_fits hy hf h1
  have hρ := hs.group.row
  have Z := hρ.sizes
  have ⟨k1, k2⟩ := Z.K
  have ⟨T1, T2⟩ := Z.T
  have ts : a.g.ρ.tagLen ≤ 32 := by unfold Row.tagLen; split <;> omega
  have tt : a.g.ρ.tagLen * (a.g.ρ.T - 1) ≤ 32 * 16 := Nat.mul_le_mul ts (by omega)
  have hS := quorum_of hu.1.set eρ ei
  have eK := hρ.k
  have eT := hρ.t
  have sd := SEED_val
  simp only [late_try_ok, bind_tc_ok, h1, head_val, Resp.still_ok hs, seated_ok hs hu.1.set hu.1.mirror eρ ei]
  refine spec_bind (Usize.mul_spec (by rw [sd, eT]; omega)) fun i1 h1' => ?_
  rw [sd, eT] at h1'
  step as ⟨i2, h2⟩
  refine spec_bind (tag_len_spec hρ) fun tl tv => ?_
  step as ⟨i3, h3'⟩
  refine spec_bind (Usize.mul_spec (by rw [tv, h3', eT]; omega)) fun i4 h4' => ?_
  rw [tv, h3', eT] at h4'
  step as ⟨i5, h5'⟩
  show _ ⦃ r => Gives _ r (need ((bytes b.val).length = 73 + 48 * a.g.ρ.T + a.g.ρ.tagLen * (a.g.ρ.T - 1)) .malformed >>= _) ⦄
  split
  · next h => rw [need_neg (by simp only [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next h =>
  have l1 : b.val.length = 73 + 48 * a.g.ρ.T + a.g.ρ.tagLen * (a.g.ρ.T - 1) := by scalar_tac
  rw [need_pos (by simp only [bytes_length]; omega)]
  refine spec_bind (late_range b _ i2 (by simp; omega) (by omega)) fun s2 ⟨e2, l2⟩ => ?_
  refine spec_bind (members_spec hρ u.r.set) fun mem hmem => ?_
  rw [show i2.val - (73#usize).val = 48 * a.g.ρ.T by simp; omega] at e2 l2
  have el : bytes (alloc.vec.Vec.deref u.r.list).val = d.list := by rw [deref_val]; exact hu.1.list.1
  refine spec_bind (highs_spec C hs.group _ _ s2 ?_ ?_ l2) fun r hr => ?_
  · show _root_.List.length _ = _
    rw [deref_val, ← nats_length, hmem, hS.1.2]
  · show _root_.List.length _ = _
    rw [← bytes_length, el, hu.1.list.2, eρ]
  rw [el, deref_val, hmem, hu.1.set.1] at hr
  refine spec_bind (relayed_spec hr) fun r hr => ?_
  have es : part (bytes b.val) 73 (48 * a.g.ρ.T) = bytes s2.val := by rw [e2, late_bytes_part]; rfl
  show _ ⦃ r => Gives _ r ((a.g.highs φ (a.g.ρ.members d.set) d.list (part (bytes b.val) 73 (48 * a.g.ρ.T))).mapError Why.relayed >>= _) ⦄
  rw [es]
  rcases gives_cases hr with ⟨e, rfl, h3⟩ | ⟨hx, pads, rfl, h3, hh⟩
  · simp only [late_try_err, bind_tc_ok, late_residual, spec_ok]; erw [h3]; rfl
  erw [h3]
  simp only [late_try_ok, bind_tc_ok]
  refine spec_bind (late_from b i2 (by omega)) fun s4 e4 => ?_
  refine spec_bind (tagged_spec C hs _ hS u.r.vw s4 (by show s4.val.length = _; rw [e4, List.length_drop]; omega)) fun tg htg => ?_
  rw [e4, bytes_drop, hu.1.vw, hu.1.set.1, show i2.val = 73 + 48 * a.g.ρ.T by omega] at htg
  show _ ⦃ r => Gives _ r (need ((bytes b.val).drop (73 + 48 * a.g.ρ.T) = a.expects φ d.set d.vw) .nobody >>= _) ⦄
  split
  swap
  · next h => rw [need_neg fun e => h (htg.2 e)]; exact (spec_ok _).2 rfl
  next h =>
  rw [need_pos (htg.1 h)]
  obtain ⟨q1, q2, q3⟩ := hu.1.kept
  rw [← eρ] at q1 q2 q3
  have q1 : u.r.kept.val.length = a.g.ρ.K := q1
  have q2 : u.r.d.nonces.val.length = a.g.ρ.K := q2
  let F (j : ℕ) : Option Ready := (d.kept j).bind (flagOf φ a.g d (bytes s2.val) pads j)
  unfold session.sign_step_loop
  refine spec_bind (index_loop _ (fun n (s : alloc.vec.Vec (Option session.Ready) × alloc.vec.Vec Bool) =>
    s.1.val.length = n ∧ (∀ j, ∀ o ∈ s.1.val[j]?, Option.Rel (IsReady a.g.ρ) o (F j)) ∧ s.2.val = (List.range n).map (F · |>.isSome))
    (fun s => s.1.val.length = a.g.ρ.K ∧ (∀ j, ∀ o ∈ s.1.val[j]?, Option.Rel (IsReady a.g.ρ) o (F j)) ∧
      s.2.val = (List.range a.g.ρ.K).map (F · |>.isSome)) _ _ _ (by simp) ⟨rfl, by simp, rfl⟩ ?_ ?_) fun ⟨ready, flags⟩ ⟨g1, g2, g3⟩ => ?_
  · rintro j it it' ⟨ready, flags⟩ hj e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    rw [eK] at hj
    unfold session.sign_step_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o1, ho1⟩
    have hk := q3 j.val (by omega) (by omega)
    rw [← ho1] at hk
    refine spec_bind (Pₘ := fun r => Option.Rel (IsReady a.g.ρ) r (F j.val)) ?_ fun r hr => ?_
    · simp only [F]
      generalize d.kept j.val = k at hk
      cases hk with
      | none => exact (spec_ok _).2 .none
      | some hk =>
        exact flag_spec C hs.group hu eρ hh s2 (by show s2.val.length ≤ _; omega) j hj (List.getElem?_eq_getElem (by omega)) hk
    have lf : flags.val.length = j.val := by simp [a3]
    step as ⟨flags1, hf1⟩
    step as ⟨ready1, hr1⟩
    refine ⟨_, rfl, by simp [hr1, a1], fun i o ho => ?_, ?_⟩
    · rw [hr1] at ho
      by_cases ci : i < j.val
      · rw [List.getElem?_append_left (by omega)] at ho; exact a2 i o ho
      · have := (List.getElem?_eq_some_iff.1 ho).1
        obtain rfl : i = j.val := by simp [a1] at this; omega
        rw [← a1, List.getElem?_concat_length] at ho
        cases ho; exact hr
    · rw [hf1, a3, map_range_succ]
      generalize F j.val = z at hr
      cases hr <;> rfl
  · rintro it it' ⟨ready, flags⟩ e h
    unfold session.sign_step_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eK ▸ h⟩
  simp only [uncurry_apply_pair]
  dsimp only at g1 g2 g3
  have lf : flags.val.length = a.g.ρ.K := by simp [g3]
  simp only [lift, bind_tc_ok]
  refine spec_bind (bare_reply C b _ (by omega) (by simp)) fun o0 ⟨o1, o2⟩ => ?_
  refine spec_bind (put_bits_spec _ _ (by simp [bitsLen, lf]; omega)) fun out ho => ?_
  refine (spec_ok _).2 ⟨⟨hu.1.owner, ⟨by rw [← eρ]; exact g1, fun j p => ?_⟩, hu.1.set, hu.1.mirror, hu.1.vw,
    ⟨hu.1.formed.2.1, hu.1.formed.2.2.2⟩, rfl, Nat.zero_le _⟩, ?_⟩
  · rw [← eρ]; exact g2 j _ (List.getElem?_eq_getElem p)
  · show bytes out.val = _
    rw [ho, o1, deref_val, g3]; rfl
end Refine.RimeEarned.Late
