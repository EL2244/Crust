import Refine.FrazilRobust.Proof.Coordinator.Position
/-! # The bodies of one message open -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem flag_step (x : Bool) (U : ℕ) (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (y : ℕ × ℕ) (e : x = f y) (h : U = setOf ((l.filter f).map (·.1))) :
    U ||| (if x then 2 ^ y.1 else 0) = setOf (((l ++ [y]).filter f).map (·.1)) := by
  rw [List.filter_append, List.map_append, setOf_append, h, List.filter_singleton, ← e]
  cases x <;> simp [setOf]
theorem position_spec (G : Ground g t) (hr : IsCourse r c) {n} (hc : FitCourse g c n True) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) (d : Digest)
    (i a : Usize) (hd : bytes d.val = c.tale.d) (hi : i.val = c.opened) (h16 : c.opened < 16)
    (hl : ∀ j ∈ c.all, a.val + Course.each g ≤ ((gotIn got.val).at j).length) :
    Run.position r g.profile (d, i) got a ⦃ u r' => let y := c.position g (gotIn got.val) i.val a.val; IsCourse r' y.1 ∧ outcome u = y.2 ⦄ := by
  unfold Run.position
  have sz := hc.sizes; have lv := hr.2.1.length_eq; have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  have gs := G.sizes; have M := G.max; have bl := bodyBytes_le G.served G.robust
  dsimp only
  step with members_spec as ⟨all, ha⟩
  rw [hr.reads.signers] at ha
  have la : all.val.length = c.all.length := by simpa [Course.all] using congrArg List.length ha
  step with two_tags as ⟨i1, h1⟩
  step with each_spec G as ⟨i2, h2, _⟩
  have : i1.val + i2.val ≤ Usize.max := by omega
  step as ⟨each, he⟩
  have ee : each.val = Course.each g := by omega
  step with cut_parts_spec G.words got all.deref a each (by rw [deref_val]; omega) (by
    rw [deref_val, ha, ee]; exact fun j m => ⟨lg ▸ rising_lt hc.signers_lt m, hl j m⟩) as ⟨parts, hp⟩
  rw [deref_val, ha, ee] at hp
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO g.profile.t rfl as ⟨keys, hk, _⟩
  rw [position_eq]
  generalize gotIn got.val = y at *
  set Z := c.voices.zip c.all with hZ
  have lz : Z.length = g.profile.t.val := by simp [hZ]; omega
  have inZ (k) (hk : k < Z.length) : Z[k].1 ∈ c.voices ∧ Z[k].2 ∈ c.all := List.of_mem_zip (List.getElem_mem hk)
  have lpart (j) (m : j ∈ c.all) : (partOf g y a.val j).length = Course.each g := by have := hl j m; simp [partOf]; omega
  have each32 : Course.each g = 32 + bodyBytes g.profile := rfl
  let whole (x : Voice × ℕ) := (partOf g y a.val x.2).take 32 ++ bodyIn g c y i.val a.val x
  let sums (k : ℕ) := (List.range g.profile.t.val).map fun m => (((Z.take k).map (termsIn g c y i.val a.val)).map (·.getD m 0)).sum
  refine spec_bind (Pₘ := fun x : Run × Strings × alloc.vec.Vec seed_engine.k.K => x.1 = { r with signers := x.1.signers } ∧
    List.Forall₂ IsVoice x.1.signers.val (Z.map (termed g c y i.val a.val)) ∧ owned x.2.1.val = Z.map whole ∧ elsK x.2.2.val = sums Z.length) ?_ ?_
  · unfold Run.position_loop0
    refine index_loop _ (fun k (x : Run × Strings × alloc.vec.Vec seed_engine.k.K) => x.1 = { r with signers := x.1.signers } ∧
      List.Forall₂ IsVoice x.1.signers.val (changedTo k (fun _ => termed g c y i.val a.val) (·.1) Z) ∧
      owned x.2.1.val = changedTo k (fun _ => whole) (partOf g y a.val ·.2) Z ∧ elsK x.2.2.val = sums k) _ _ _ _ (by simp)
      ⟨rfl, by rw [changedTo_zero, zip_fst (by omega)]; exact hr.2.1, by
        rw [changedTo_zero, hp, show (fun x : Voice × ℕ => partOf g y a.val x.2) = partOf g y a.val ∘ Prod.snd from rfl, ← List.map_map,
          List.map_snd_zip (by omega)]; rfl, by simp [hk, elsK, sums]⟩ ?_ ?_
    · rintro j it it' ⟨s, ps, ks⟩ hj e ⟨k1, k2, k3, k4⟩
      have hj : j.val < Z.length := by simp at hj; omega
      simp only [Run.position_loop0.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
      dsimp only at k1 k2 k3 k4
      have lp : j.val < ps.val.length := by have := congrArg List.length k3; simp [owned] at this; omega
      have ls : j.val < s.signers.val.length := by rw [k2.length_eq]; simpa using hj
      have lk : ks.val.length = g.profile.t.val := by simpa [elsK, sums] using congrArg List.length k4
      step as ⟨p, back, ep, hb⟩
      have bp : bytes p.val = partOf g y a.val Z[j.val].2 := by rw [ep, owned_at, k3, changedTo_at hj]
      have sv := (rel_at k2 _ ls).says
      rw [changedTo_at hj] at sv
      step with unwrap_spec G.words d i j p.slice ks.slice ls sv (by rw [(hc.voice (inZ _ hj).1).1]; omega) (by show ks.val.length ≤ _; omega)
        (by show _ + _ * ks.val.length ≤ p.val.length; rw [← bytes_length p.val, bp, lpart _ (inZ _ hj).2]; omega) as ⟨s', p', ks', z, u1, u2, u3, u4⟩
      change _ = (bytes p.val).take 32 ++ wrapped _ _ _ ((bytes p.val).drop 32) at u3
      change Says _ { Z[j.val].1 with terms := _ ++ [(elementsIn ((wrapped _ _ _ ((bytes p.val).drop 32)).take (32 * ks.val.length)), _)] } at u2
      change _ = (elsK ks.val).mapIdx fun m w => w + (elementsIn ((wrapped _ _ _ ((bytes p.val).drop 32)).take (32 * ks.val.length))).getD m 0 at u4
      rw [bp, hd] at u2 u3 u4
      rw [lk] at u2 u4
      refine ⟨_, rfl, by rw [u1, k1], ?_, ?_, ?_⟩
      · rw [changedTo_succ hj, u1]; exact alloc.vec.Vec.set_val_eq .. ▸ rel_set k2 _ u2.voice
      · rw [changedTo_succ hj, hb, ← k3, alloc.vec.Vec.set_val_eq, owned, List.map_set]; exact congrArg _ u3
      · refine u4.trans (List.ext_getElem (by simp [sums, elsK, lk]) fun m _ _ => ?_)
        simp only [List.getElem_mapIdx, k4, sums, List.getElem_map, take_step Z hj, List.map_append, List.sum_append, List.getElem_range]
        simp only [List.map_singleton, List.sum_singleton]; rfl
    · rintro it it' ⟨s, ps, ks⟩ e ⟨k1, k2, k3, k4⟩
      simp only [Run.position_loop0.body, e, bind_tc_ok, spec_ok]
      rw [changedTo_all (by simp; omega), mapIdx_const] at k2 k3
      exact ⟨_, rfl, k1, k2, k3, by rwa [show Z.length = all.len.val by simp; omega]⟩
  rintro ⟨r1, ps, ks⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4 ⊢
  have lk : ks.val.length = g.profile.t.val := by simpa [elsK, sums] using congrArg List.length k4
  have lp : ps.val.length = Z.length := by simpa [owned] using congrArg List.length k3
  have bp (k) (hk : k < Z.length) : bytes ps.val[k].val = whole Z[k] := by rw [owned_at, k3, getElem!_pos _ k (by simpa using hk), List.getElem_map]
  have lw (k) (hk : k < Z.length) : ps.val[k].val.length = Course.each g := by
    have := lpart _ (inZ k hk).2
    rw [← bytes_length, bp k hk]; simp only [whole, bodyIn, wrapped, under_length, List.length_append, List.length_take, List.length_drop]; omega
  have ez (k) (hk : k < Z.length) : all.val[k].val = Z[k].2 := (map_at ha k _).trans (by simp [hZ, Course.all])
  refine spec_bind (Pₘ := fun x : Array U32 2#usize × Run => x.2 = { r with signers := x.2.signers } ∧
    List.Forall₂ IsVoice x.2.signers.val (Z.mapIdx (keyed g c y i.val a.val)) ∧ nats x.1.val = [fittingAt g c y i.val a.val 0, fittingAt g c y i.val a.val 1]) ?_ ?_
  · unfold Run.tags Run.tags_loop
    refine spec_bind (index_loop _ (fun k (x : Run × U32 × U32) => x.1 = { r with signers := x.1.signers } ∧
      List.Forall₂ IsVoice x.1.signers.val (changedTo k (keyed g c y i.val a.val) (termed g c y i.val a.val) Z) ∧
      x.2.1.val = setOf (((c.all.zipIdx.take k).filter (fitsAt g c y i.val a.val 0)).map (·.1)) ∧
      x.2.2.val = setOf (((c.all.zipIdx.take k).filter (fitsAt g c y i.val a.val 1)).map (·.1)))
      (fun x : Run × U32 × U32 => x.1 = { r with signers := x.1.signers } ∧ List.Forall₂ IsVoice x.1.signers.val (Z.mapIdx (keyed g c y i.val a.val)) ∧
        x.2.1.val = fittingAt g c y i.val a.val 0 ∧ x.2.2.val = fittingAt g c y i.val a.val 1) _ _ _ (by simp) ⟨k1, by rwa [changedTo_zero], rfl, rfl⟩ ?_ ?_)
      fun x k => (spec_ok _).2 ⟨k.1, k.2.1, by simp [nats, k.2.2.1, k.2.2.2]⟩
    · rintro j it it' ⟨s, U, W⟩ hj e ⟨u1, u2, u3, u4⟩
      have hj : j.val < Z.length := by simp at hj; omega
      simp only [Run.tags_loop.body, e, bind_tc_ok, Std.lift]
      dsimp only at u1 u2 u3 u4
      have ls : j.val < s.signers.val.length := by rw [u2.length_eq]; simpa using hj
      have : j.val < all.deref.length ∧ j.val < ks.deref.length ∧ j.val < ps.deref.length := by simp only [Slice.length, deref_val]; omega
      obtain ⟨_, _, _⟩ := this
      step as ⟨v, back, ev, hb⟩
      step as ⟨h, eh⟩
      step as ⟨k, ek⟩
      step as ⟨p, ep⟩
      simp only [deref_val] at eh ek ep
      have sv := (rel_at u2 _ ls).says
      rw [changedTo_at hj, ← ev] at sv
      have lt := (hc.voice (inZ _ hj).1).1
      have l32 := lpart _ (inZ _ hj).2
      step with key_spec G.words sv d i h k p.deref (by simp [termed]; omega) (by rw [deref_val, ep, lw _ hj]; omega) as ⟨b0, b1, v', w1, w2⟩
      have kk : kBytes (elK k) = keyIn g c y i.val a.val j.val := by
        rw [ek, map_at k4, keyIn]; simp only [sums, List.take_length, List.getElem_map, List.getElem_range]; rfl
      have h32 : h.val < 32 := (mem_rising.1 (eh ▸ ez _ hj ▸ (inZ _ hj).2)).1
      have eh' : h.val = (c.all.zipIdx[j.val]'(by simp; omega)).1 := by rw [eh, ez _ hj]; simp [hZ]
      rw [deref_val, ep, bp _ hj, kk, hd] at w1
      simp only [whole, List.take_append_of_le_length (show 16 ≤ ((partOf g y a.val Z[j.val].2).take 32).length by simp; omega),
        List.drop_append_of_le_length (show 16 ≤ ((partOf g y a.val Z[j.val].2).take 32).length by simp; omega), List.drop_take, List.take_take,
        List.take_append_of_le_length (show 16 ≤ (((partOf g y a.val Z[j.val].2).drop 16).take (32 - 16)).length by simp; omega), Prod.mk.injEq] at w1
      step as ⟨h3, eh3⟩
      obtain rfl : h3 = h := by simpa [eh] using eh3
      step with flag_spec b0 h3 h32 as ⟨f0, e0⟩
      step as ⟨h6, eh6⟩
      obtain rfl : h6 = h3 := by simpa [eh] using eh6
      step with flag_spec b1 h6 h32 as ⟨f1, e1⟩
      rw [kk, show (termed g c y i.val a.val Z[j.val]).terms[i.val]!.2 = chOf Z[j.val].1 by simp [termed, hi, ← lt]] at w2
      refine ⟨_, rfl, by rw [u1], ?_, ?_, ?_⟩
      · rw [changedTo_succ hj, hb]; exact alloc.vec.Vec.set_val_eq .. ▸ rel_set u2 _ w2.voice
      · rw [UScalar.val_or, e0, take_step _ (by simp; omega), eh']
        exact flag_step _ _ _ _ _ (by rw [w1.1, fitsAt, ← eh', eh, ez _ hj]; simp) u3
      · rw [UScalar.val_or, e1, take_step _ (by simp; omega), eh']
        exact flag_step _ _ _ _ _ (by rw [w1.2, fitsAt, ← eh', eh, ez _ hj]; simp) u4
    · rintro it it' ⟨s, U, W⟩ e ⟨u1, u2, u3, u4⟩
      simp only [Run.tags_loop.body, e, bind_tc_ok, spec_ok]
      rw [changedTo_all (by simp; omega)] at u2
      rw [List.take_of_length_le (by simp; omega)] at u3 u4
      exact ⟨_, rfl, u1, u2, u3, u4⟩
  rintro ⟨shown, r2⟩ ⟨u1, u2, u3⟩
  dsimp only at u1 u2 u3 ⊢
  have es : r2.story.signers.val = c.tale.signers := by rw [u1]; exact hr.reads.signers
  step as ⟨one, h1'⟩
  have e1 : one.val = fittingAt g c y i.val a.val 1 := h1' ▸ map_at u3 1 _
  have keep {v V} (k : List.Forall₂ IsVoice v.val V) : Reads { r2 with signers := v } { c with voices := V } := by rw [u1]; exact { hr.reads with voices := k }
  split
  · rw [if_pos (by rw [← e1, ‹one = _›, es])]
    refine spec_bind (Pₘ := fun v : alloc.vec.Vec Signer => List.Forall₂ IsVoice v.val (Z.mapIdx (pointed g c y i.val a.val))) ?_
      fun v k => (spec_ok _).2 ⟨(keep k).course, rfl⟩
    unfold Run.position_loop1
    refine index_loop _ (fun k (x : alloc.vec.Vec Signer × Strings) => List.Forall₂ IsVoice x.1.val
      (changedTo k (fun _ z => pointed g c y i.val a.val z.2 z.1) (fun z => keyed g c y i.val a.val z.2 z.1) Z.zipIdx) ∧ x.2.val.length = ps.val.length ∧
      ∀ m, k ≤ m → x.2.val[m]? = ps.val[m]?) _ _ _ _ (by simp) ⟨by rwa [changedTo_zero, ← List.mapIdx_eq_zipIdx_map], rfl, fun _ _ => rfl⟩ ?_ ?_
    · rintro j it it' ⟨s, qs⟩ hj e ⟨w1, w2, w3⟩
      have hj : j.val < Z.length := by simp at hj; omega
      have hj' : j.val < Z.zipIdx.length := by simpa using hj
      simp only [Run.position_loop1.body, e, bind_tc_ok]
      dsimp only at w1 w2 w3
      have ls : j.val < s.val.length := by rw [w1.length_eq]; simpa using hj
      have : j.val < all.val.length ∧ j.val < qs.val.length := by omega
      obtain ⟨_, lq⟩ := this
      step as ⟨v, back, ev, hb⟩
      step as ⟨h, eh⟩
      step as ⟨p, back1, ep, hb1⟩
      have ep' : p = ps.val[j.val] := by have := w3 _ le_rfl; simpa [ep, lq, show j.val < ps.val.length by omega] using this
      step with two_tags as ⟨n2, hn2⟩
      have : (32#usize).val * g.profile.t.val ≤ Usize.max := by simp; omega
      step as ⟨n3, hn3⟩
      have e3 : n3.val = 32 * g.profile.t.val := by simpa using hn3
      have : n2.val + n3.val ≤ Usize.max := by omega
      step as ⟨n4, hn4⟩
      have : n4.val ≤ p.length := by show _ ≤ p.val.length; rw [ep', lw _ hj]; omega
      step as ⟨z, back2, hz, _, _⟩
      have sv := (rel_at w1 _ ls).says
      rw [changedTo_at hj', ← ev] at sv
      step with unlock_spec G sv d i h z as ⟨v', z', w4⟩
      have l32 := lpart _ (inZ _ hj).2
      rw [hz, bytes_drop, ep', bp _ hj, hn4, hn2, e3, hd, eh, ez _ hj, ← List.drop_drop, List.drop_left' (by simp; omega)] at w4
      refine ⟨_, rfl, ?_, by simp [hb1, w2], fun m hm => ?_⟩
      · rw [changedTo_succ hj', hb]; exact alloc.vec.Vec.set_val_eq .. ▸ rel_set w1 _ (by
          simp only [List.getElem_zipIdx, Nat.zero_add] at w4 ⊢; exact w4.voice)
      · rw [hb1, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]; exact w3 m (by omega)
    · rintro it it' ⟨s, qs⟩ e ⟨w1, -⟩
      simp only [Run.position_loop1.body, e, bind_tc_ok, spec_ok]
      rw [changedTo_all (by simp; omega), mapIdx_const, ← List.mapIdx_eq_zipIdx_map] at w1
      exact ⟨_, rfl, w1⟩
  · rw [if_neg fun k => ‹¬ _› (UScalar.eq_of_val_eq (by rw [e1, k, es]))]
    step as ⟨zero, h0⟩
    have e0 : zero.val = fittingAt g c y i.val a.val 0 := h0 ▸ map_at u3 0 _
    split
    · rw [if_neg fun k => by rw [UScalar.eq_of_val_eq (e0.trans (k.trans es.symm)), bne_self_eq_false] at *; contradiction, spec_ok]
      exact ⟨Reads.course { keep u2 with shown := by simp [u3] }, rfl⟩
    · rw [if_pos (by rename_i k; rw [← e0, ← es, bne_eq_false_iff_eq.1 (Bool.eq_false_iff.2 k)]), spec_ok]
      exact ⟨(keep u2).course, rfl⟩

end Refine.FrazilRobust.Proof.Bureau
