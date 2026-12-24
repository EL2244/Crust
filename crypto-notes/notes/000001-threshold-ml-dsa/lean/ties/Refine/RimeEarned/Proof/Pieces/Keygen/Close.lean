import Refine.RimeEarned.Proof.Pieces.Keygen.Tests
/-! # The close of a round -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

variable {e : ℕ → Bytes × Bytes}
theorem map_at {α : Type} [Inhabited α] (f : ℕ → α) {T a : ℕ} (h : a < T) : ((List.range' 1 T).map f)[a]! = f (a + 1) := by
  rw [getElem!_pos _ _ (by simpa)]; simp [Nat.add_comm]
theorem range_step {α : Type} (f : ℕ → α) (k : ℕ) : (List.range' 1 (k + 1)).map f = (List.range' 1 k).map f ++ [f (k + 1)] := by
  rw [List.range'_concat, List.map_append]; simp [Nat.add_comm]
/-- The n polynomials hold the values Z mod q. -/
def Sums (n : ℕ) (v : List Poly) (Z : ℕ → ℤ) : Prop := (v.length = n ∧ AllRed v n) ∧ vq v n = modq (polys n Z)
theorem add_image_spec (sum : Slice Poly) {n Z} (hs : Sums n sum.val Z) (b : Slice U8) (hb : 736 * n ≤ b.length)
    (hq : ∀ p < 256 * n, unpacked 23 (bytes b.val) p < q) :
    transcript.add_image sum b ⦃ r => Sums n r.val fun p => Z p + unpacked 23 (bytes b.val) p ⦄ := by
  unfold transcript.add_image transcript.add_image_loop
  refine spec_bind (unpacked_spec b _ (by simpa using hs.1.1) hb) fun z hz => ?_
  have lz : z.val.length = n := hz.1
  have rz := (red_iff lz hz.2).2 hq
  have ls := hs.1.1
  refine spec_mono (fill_list (·.val) _ (fun l (w : Poly) => Red w ∧ rq w = Vector.zipWith (· + ·) (rq sum.val[l]!) (rq z.val[l]!))
    _ _ sum (by simp) (by simp [ls, lz]) ?_ ?_) ?_
  · intro i it it' s _ hi en hl _ h2
    have hi : i.val < n := by simpa [lz] using hi
    unfold nextOf at en
    simp only [transcript.add_image_loop.body, en, bind_tc_ok]
    step as ⟨a, back, e1, e2⟩
    have ea : a = sum.val[i.val]! := by rw [← h2 _ (.inr le_rfl), e1, getElem!_pos]
    refine spec_bind (vec_index z i (by omega)) fun a1 e3 => ?_
    refine spec_bind (Mldsa.add_assign_spec a a1 (ea ▸ hs.1.2.2 _ hi) (e3 ▸ rz.2 _ hi)) fun a2 r => (spec_ok _).2 ?_
    exact ⟨back a2, a2, r.1, by rw [← ea, ← e3]; exact r.2, by rw [e2]; simp, rfl⟩
  · intro it it' s en
    unfold nextOf at en
    simp [transcript.add_image_loop.body, en]
  · rintro r ⟨hl, h1, -⟩
    refine ⟨⟨hl.trans ls, (hl.trans ls).ge, fun l h => (h1 l (by simp) (by simpa [lz] using h)).1⟩, Mldsa.vq_ext fun l h => ?_⟩
    have e1 : rq sum.val[l]! = (modq (polys n Z))[l] := by rw [← hs.2, Mldsa.vq_getElem]
    rw [(h1 l (by simp) (by simpa [lz] using h)).2, e1]
    refine Vector.ext fun j hj => ?_
    have := hz.2 (256 * l + j) (by omega)
    rw [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at this
    simp only [modq, toRq, polys, rq, Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn, ← this]
    push_cast; rfl
theorem bodies_spec (h : IsBoard φ bx t) {l : Slice transcript.Entry} (hl : IsEntries t l.val e) :
    transcript.bodies l ⦃ v => owned v.val = t.d.parties.map (e · |>.1) ⦄ := by
  unfold transcript.bodies transcript.bodies_loop
  have := usize_big; have := h.N
  have n : l.len.val = t.d.ρ.N := by simpa using hl.1
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map (e · |>.1)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [transcript.bodies_loop.body, en, bind_tc_ok]
    refine spec_bind (entry_at hl a (by omega)) fun y hy => ?_
    rw [vec_clone' core.clone.CloneU8 fun _ => rfl, bind_tc_ok]
    have lo : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [range_step, ← ho, ho', ← hy.1]; simp [owned]⟩
  · intro it it' o en ho
    unfold nextOf at en
    simp only [transcript.bodies_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, n]; rfl⟩
theorem concat_spec (l : Slice (alloc.vec.Vec U8)) (h : (owned l.val).flatten.length ≤ 2 ^ 31) :
    transcript.concat l ⦃ r => bytes r.val = (owned l.val).flatten ⦄ := by
  unfold transcript.concat transcript.concat_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = ((owned l.val).take k).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hk e ho
    have hk : i.val < l.val.length := by simpa using hk
    unfold nextOf at e
    simp only [transcript.concat_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hk' : i.val < (owned l.val).length := by simpa [owned]
    have hv : bytes v.val = (owned l.val)[i.val] := by rw [hv]; simp [owned]
    have e1 : ((owned l.val).take (i.val + 1)).flatten = ((owned l.val).take i.val).flatten ++ (owned l.val)[i.val] := by
      rw [List.take_succ_eq_append_getElem hk', List.flatten_append, List.flatten_singleton]
    have e2 := congrArg (List.length ·.flatten) (List.take_append_drop (i.val + 1) (owned l.val))
    simp only [List.flatten_append, List.length_append, e1] at e2
    refine spec_bind (extend_bytes ho (deref_bytes hv) (by omega)) fun o' ho' => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho', e1]⟩
  · intro it it' o e ho
    unfold nextOf at e
    simp only [transcript.concat_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [owned])]⟩
theorem toss_spec (C : Computes φ) (h : IsBoard φ bx t) (h4 : t.round = 4) {l : Slice transcript.Entry} (hl : IsEntries t l.val e) (a) :
    transcript.Transcript.toss { bx with view := a } l ⦃ x' =>
      let both := φ.HW "salt" [t.d.did φ, t.view 1, (t.d.parties.map (e · |>.1)).flatten] 96
      bytes x'.salt.val = both.take 64 ∧ bytes x'.rho.val = both.drop 64 ∧
        x' = { bx with view := a, fourth := a, salt := x'.salt, rho := x'.rho } ⦄ := by
  unfold transcript.Transcript.toss
  have := h.N
  refine spec_bind (bodies_spec h hl) fun v hv => ?_
  have lf : (t.d.parties.map (e · |>.1)).flatten.length = 32 * t.d.ρ.N := by
    rw [← List.flatMap_def]; exact flat_length fun j _ _ => by rw [hl.fill (by omega) (by omega), h4]; rfl
  refine spec_bind (concat_spec _ (by rw [deref_val, hv, lf]; omega)) fun v1 h1 => ?_
  refine spec_bind (C.salt _ _ _) fun both hb => ?_
  rw [h.d.did, (h.first (by omega)).1, deref_bytes h1, deref_val, hv] at hb
  have hb : bytes both.val = φ.HW "salt" [t.d.did φ, t.view 1, (t.d.parties.map (e · |>.1)).flatten] 96 := hb
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (digest_at_spec _ _ (by simp)) fun s hs => ?_
  step as ⟨s4, e4⟩
  step as ⟨s5, e5⟩
  refine spec_bind (matrix_seed_spec _ _) fun a2 e6 => (spec_ok _).2 ?_
  subst e6
  rw [← hb]
  refine ⟨?_, ?_, rfl⟩
  · rw [hs, ← bytes_take]; simp [part]
  · rw [Array.from_slice_val _ _ (by simp [e5, e4]), e5, e4, ← bytes_drop]; simp
/-- The record of the bodies B of round 7. -/
def recordOf (φ : Fns) (t : Board) (B : List Bytes) : Bytes :=
  let sum : Vector Rq t.d.ρ.k := modq (polys t.d.ρ.k fun p => (B.map (unpacked 23 · p)).sum)
  t.d.bytes.take 68 ++ pkEncode t.d.ρ.P (t.rho φ) (sum.map (·.map fun r => (power2Round r).1)) ++
    packed 13 t.d.ρ.k (fun p => 4096 - (power2Round (sum[p / 256]!)[p % 256]!).2) ++ t.salt φ ++ t.d.did φ ++ B.flatMap (φ.HW "opening" [·])
theorem publish_spec (C : Computes φ) (h : IsBoard φ bx t) (h7 : t.round = 7) {l : Slice transcript.Entry} (hl : IsEntries t l.val e)
    (hq : ∀ j, 1 ≤ j → j ≤ t.d.ρ.N → ∀ p < t.d.ρ.nP, unpacked 23 (e j).1 p < q) (a) :
    transcript.Transcript.publish { bx with view := a } l ⦃ x' => let z := recordOf φ t (t.d.parties.map (e · |>.1))
      Same x'.record z ∧ z.length = t.d.recordLen ∧ bytes x'.kid.val = t.d.kid φ (t.view 1) z ∧
        x' = { bx with view := a, record := x'.record, kid := x'.kid } ⦄ := by
  unfold transcript.Transcript.publish transcript.Transcript.publish_loop
  have := h.N
  have n : l.len.val = t.d.ρ.N := by simpa using hl.1
  have lo (k : ℕ) : (((List.range' 1 k).map (e · |>.1)).flatMap (φ.HW "opening" [·])).length = 64 * k := by
    rw [List.flatMap_map]; exact flat_length fun _ _ _ => HW_length ..
  have pl := Rec.places h.row
  refine spec_bind (k2_spec h.d.row.first) fun k hk => ?_
  step as ⟨v, v1, v2⟩
  · obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 256#usize 0#u32) fun _ _ => rfl)
    rw [← e'] at e; exact e
  have v2 : v.val.length = t.d.ρ.k := v2.trans hk
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec Poly × alloc.vec.Vec U8) =>
    Sums t.d.ρ.k x.1.val (fun p => (((List.range' 1 k).map (e · |>.1)).map (unpacked 23 · p)).sum) ∧
      bytes x.2.val = ((List.range' 1 k).map (e · |>.1)).flatMap (φ.HW "opening" [·]))
    (fun x => Sums t.d.ρ.k x.1.val (fun p => ((t.d.parties.map (e · |>.1)).map (unpacked 23 · p)).sum) ∧
      bytes x.2.val = (t.d.parties.map (e · |>.1)).flatMap (φ.HW "opening" [·])) _ _ _ (by simp) ⟨?_, rfl⟩ ?_ ?_) ?_
  · have z (i : ℕ) (hi : i < t.d.ρ.k) : v.val[i]! = Array.repeat 256#usize 0#u32 := by
      rw [v1, getElem!_pos _ _ (by rw [List.length_replicate, hk]; exact hi), List.getElem_replicate]
    refine ⟨⟨v2, v2.ge, fun i hi j hj => ?_⟩, Mldsa.vq_ext fun i hi => Vector.ext fun j hj => ?_⟩
    · rw [z i hi, Mldsa.repeat_get _ _ _ hj]; decide
    · simp only [z i hi, modq, toRq, polys, rq, Vector.getElem_map, Vector.getElem_ofFn]
      rw [Mldsa.repeat_get _ _ _ hj]; simp
  · rintro i it it' ⟨s, o⟩ hi en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.Transcript.publish_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (entry_at hl i (by omega)) fun y hy => ?_
    have lb := hl.fill (show 1 ≤ i.val + 1 by omega) (by omega)
    rw [h7] at lb
    have := length_of (deref_bytes hy.1)
    refine spec_bind (add_image_spec _ a1 _ (by rw [Slice.length, this, lb]; exact Nat.le_add_right _ _)
      (by rw [deref_bytes hy.1]; exact hq _ (by omega) (by omega))) fun s2 h2 => ?_
    refine spec_bind (entry_at hl i (by omega)) fun y' hy' => spec_bind (C.opening _) fun d hd => ?_
    rw [deref_bytes hy'.1] at hd
    refine spec_bind (extend_bytes a2 (arr_bytes hd) (by rw [lo, HW_length]; simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [deref_bytes hy.1] at h2
      simpa only [range_step, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton, vec_mk_val] using h2
    · rw [range_step, List.flatMap_append, List.flatMap_singleton]; exact ho'
  · rintro it it' ⟨s, o⟩ en hx
    unfold nextOf at en
    simp only [transcript.Transcript.publish_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [n] at hx; exact hx⟩
  rintro ⟨s, o⟩ ⟨a1, a2⟩
  have l2 : o.val.length = 64 * t.d.ρ.N := by rw [length_of a2]; exact lo _
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (record_spec h.d bx.rho _ bx.salt _ a1.1.2 (by rw [Slice.length, deref_val, l2]; omega)) ?_
  rintro ⟨r, _⟩ ⟨r1, r2⟩
  have f := h.fourth (by omega)
  have r2 : Same r (recordOf φ t (t.d.parties.map (e · |>.1))) := by
    rw [f.2.1, f.2.2, deref_bytes a2, show vq s.slice.val t.d.ρ.k = _ from a1.2] at r2; exact r2
  have r1 : r.val.length = t.d.saltAt + 128 + 64 * t.d.ρ.N := by rw [← l2, ← deref_val o]; exact r1
  refine spec_bind (identifier_spec C h.d _ _ (by rw [Slice.length, deref_val, r1]; omega)) fun k hk => (spec_ok _).2 ⟨r2, ?_, ?_, rfl⟩
  · rw [← length_of r2, r1, Description.recordLen]
  · rw [hk, (h.first (by omega)).1, deref_bytes r2]
theorem get_left {α : Type} [Inhabited α] (l : List α) (x : α) {k : ℕ} (h : k < l.length) : (l ++ [x])[k]! = l[k]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem get_last {α : Type} [Inhabited α] (l : List α) (x : α) {k : ℕ} (h : k = l.length) : (l ++ [x])[k]! = x := by
  subst h; simp
theorem close_spec (C : Computes φ) (h : IsBoard φ bx t) (hr : t.round ≤ 8) (all : Slice U8) (v : Slice transcript.Entry) {e}
    (hv : IsEntries t v.val e) : transcript.Transcript.close bx all v ⦃ r bx' =>
      Gives (fun _ t' => IsBoard φ bx' t' ∧ IsClosed t' v.val ∧ t'.d = t.d ∧ t'.round = t.round + 1) r (t.close φ (bytes all.val) e) ∧
      ∀ w, r = .Err w → bx' = bx ⦄ := by
  generalize hV : φ.HW "view" [t.view (t.round - 1), le 1 t.round, bytes all.val] = V
  generalize hB : t.d.parties.map (e · |>.1) = B
  generalize ht : (⟨t.d, t.views ++ [V], t.bodies ++ [B]⟩ : Board) = t'
  have ec : t.close φ (bytes all.val) e = (blame t.d.ρ.N fun j => t.Passes φ j (e j).1) >>= fun _ => pure t' := by
    rw [← ht, ← hB, ← hV]; rfl
  obtain ⟨r0, r1, -, r2⟩ := h.round
  have lv : t.views.length = t.round := rfl
  have d' : t'.d = t.d := by rw [← ht]
  have rd : t'.round = t.round + 1 := by rw [← ht]; simp [Board.round]
  have vo {k} (hk : k < t.round) : t'.view k = t.view k := by rw [← ht]; exact get_left _ _ hk
  have vn : t'.view t.round = V := by rw [← ht]; exact get_last _ _ rfl
  have bo {k} (hk : k + 1 < t.round) : t'.bodies[k]! = t.bodies[k]! := by rw [← ht]; exact get_left _ _ (by omega)
  have bn : t'.bodies[t.round - 1]! = B := by rw [← ht]; exact get_last _ _ (by omega)
  have so (c : 4 < t.round) : t'.toss φ = t.toss φ := by rw [Board.toss, d', vo (by omega), bo (by omega)]; rfl
  have last {j} (j1 : 1 ≤ j) (j2 : j ≤ t.d.ρ.N) : t'.body t.round j = (e j).1 := by
    rw [Board.body, bn, ← hB, Description.parties, map_at _ (by omega), Nat.sub_add_cancel j1]
  have fin (z : transcript.Transcript) (a0 : z.d = bx.d ∧ z.holders = bx.holders ∧ z.round = bx.round) (a1 : bytes z.view.val = V)
      (a2 : bytes z.first.val = t'.view 1 ∧ owned z.pledges.val = t'.bodies[0]!)
      (a3 : 4 ≤ t.round → bytes z.fourth.val = t'.view 4 ∧ bytes z.salt.val = t'.salt φ ∧ bytes z.rho.val = t'.rho φ)
      (a4 : 5 ≤ t.round → owned z.commitments.val = t'.bodies[4]!)
      (a5 : 7 ≤ t.round → Same z.record (t'.record φ) ∧ (t'.record φ).length = t.d.recordLen ∧
        bytes z.kid.val = t.d.kid φ (t'.view 1) (t'.record φ)) :
      (do let i ← z.round + 1#u8; ok ((.Ok () : Res Unit), { z with round := i })) ⦃ r bx' =>
        Gives (fun _ t' => IsBoard φ bx' t' ∧ IsClosed t' v.val ∧ t'.d = t.d ∧ t'.round = t.round + 1) r (.ok t') ∧
        ∀ w, r = .Err w → bx' = bx ⦄ := by
    have : z.round.val = t.round := by rw [a0.2.2, r0]
    step as ⟨i, hi⟩
    refine ⟨⟨⟨by rw [d', a0.1]; exact h.d, by rw [d', a0.2.1]; exact h.holders, ⟨by rw [rd, hi, this], by omega, by omega, ?_⟩,
      by rw [rd, Nat.add_sub_cancel, vn]; exact a1, fun _ => a2, fun c => a3 (by omega), fun c => a4 (by omega),
      fun c => by rw [d']; exact a5 (by omega), fun r q1 q2 => ?_⟩, ⟨by rw [d']; exact hv.1, fun a ha => ?_⟩, d', rd⟩,
      fun _ c => by cases c⟩
    · rw [rd, ← ht]; simp [r2]
    · rw [d']
      by_cases c : r = t.round
      · subst c
        exact ⟨by rw [bn, ← hB]; simp [Description.parties], fun j j1 j2 => by rw [last j1 j2, hv.fill j1 j2]⟩
      · simp only [Board.body]; rw [bo (by omega)]; exact h.lens r q1 (by omega)
    · rw [rd, Nat.add_sub_cancel, last (by omega) (by have := hv.1; omega)]; exact (hv.2 a ha).1
  have k2 (c : 1 < t.round) : bytes bx.first.val = t'.view 1 ∧ owned bx.pledges.val = t'.bodies[0]! := by
    rw [vo c, bo c]; exact h.first c
  have k3 (c : 4 < t.round) : bytes bx.fourth.val = t'.view 4 ∧ bytes bx.salt.val = t'.salt φ ∧ bytes bx.rho.val = t'.rho φ := by
    rw [vo c, Board.salt, Board.rho, so c]; exact h.fourth c
  have k4 (c : 5 < t.round) : owned bx.commitments.val = t'.bodies[4]! := by rw [bo c]; exact h.commitments c
  have rec' (c : 4 < t.round) : t'.record φ = recordOf φ t t'.bodies[6]! := by
    rw [Board.record, recordOf, Board.salt, Board.rho, so c, d']; rfl
  have k5 (c : 7 < t.round) : Same bx.record (t'.record φ) ∧ (t'.record φ).length = t.d.recordLen ∧
      bytes bx.kid.val = t.d.kid φ (t'.view 1) (t'.record φ) := by
    rw [rec' (by omega), bo c, vo (by omega)]; exact h.record c
  unfold transcript.Transcript.close
  rw [ec]
  refine spec_bind (failing_spec C h hv) fun w hw => spec_bind (require_spec hw) fun r hr => ?_
  rcases cases_of hr with ⟨p, z, rfl, ez, -⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
  have hz (c : t.round = 7) j j1 j2 := ((blame_ok ez j j1 j2).2 c).2
  simp only [branch_ok, bind_tc_ok, ok_bind, pure_ok]
  refine spec_bind (C.view _ _ _) fun a ha => ?_
  have ha : bytes a.val = V := by rw [ha, h.view, r0, ← hV]; rfl
  split
  · next c =>
    have c : t.round = 1 := by rw [← r0, c]; rfl
    simp only [bind_assoc, bind_tc_ok]
    refine spec_bind (bodies_spec h hv) fun b hb => fin { bx with view := a, first := a, pledges := b } ⟨rfl, rfl, rfl⟩ ha
      ⟨?_, ?_⟩ (by omega) (by omega) (by omega)
    · rw [← c, vn]; exact ha
    · rw [show 0 = t.round - 1 by omega, bn, ← hB]; exact hb
  · next c =>
    have c : t.round = 4 := by rw [← r0, c]; rfl
    refine spec_bind (toss_spec C h c hv a) fun z ⟨z1, z2, z3⟩ => ?_
    have e : t'.toss φ = φ.HW "salt" [t.d.did φ, t.view 1, B.flatten] 96 := by
      rw [Board.toss, d', vo (by omega), show 3 = t.round - 1 by omega, bn]
    rw [hB, ← e] at z1 z2
    refine fin z (by rw [z3]; exact ⟨rfl, rfl, rfl⟩) (by rw [z3]; exact ha) (by rw [z3]; exact k2 (by omega))
      (fun _ => ⟨?_, z1, z2⟩) (by omega) (by omega)
    rw [z3, ← c, vn]; exact ha
  · next c =>
    have c : t.round = 5 := by rw [← r0, c]; rfl
    simp only [bind_assoc, bind_tc_ok]
    refine spec_bind (bodies_spec h hv) fun b hb => fin { bx with view := a, commitments := b } ⟨rfl, rfl, rfl⟩ ha
      (k2 (by omega)) (fun _ => k3 (by omega)) (fun _ => ?_) (by omega)
    rw [show 4 = t.round - 1 by omega, bn, ← hB]; exact hb
  · next c =>
    have c : t.round = 7 := by rw [← r0, c]; rfl
    refine spec_bind (publish_spec C h c hv (hz c) a) fun z ⟨z1, z2, z3, z4⟩ => ?_
    have e : t'.record φ = recordOf φ t B := by rw [rec' (by omega), show 6 = t.round - 1 by omega, bn]
    rw [hB, ← e] at z1 z2 z3
    exact fin z (by rw [z4]; exact ⟨rfl, rfl, rfl⟩) (by rw [z4]; exact ha) (by rw [z4]; exact k2 (by omega))
      (fun _ => by rw [z4]; exact k3 (by omega)) (fun _ => by rw [z4]; exact k4 (by omega))
      fun _ => ⟨z1, z2, by rw [vo (by omega)]; exact z3⟩
  · next c1 c4 c5 c7 =>
    have c1 : ¬ t.round = 1 := fun x => c1 (UScalar.eq_of_val_eq (r0.trans x))
    have c4 : ¬ t.round = 4 := fun x => c4 (UScalar.eq_of_val_eq (r0.trans x))
    have c5 : ¬ t.round = 5 := fun x => c5 (UScalar.eq_of_val_eq (r0.trans x))
    have c7 : ¬ t.round = 7 := fun x => c7 (UScalar.eq_of_val_eq (r0.trans x))
    rw [bind_tc_ok]
    exact fin { bx with view := a } ⟨rfl, rfl, rfl⟩ ha (k2 (by omega)) (fun _ => k3 (by omega)) (fun _ => k4 (by omega))
      fun _ => k5 (by omega)
end Refine.RimeEarned.Pieces.Keygen
