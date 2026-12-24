import Refine.StatelessKeygen.Proof.SeedsMake3
import Refine.StatelessKeygen.Proof.SeedsTakeBase
/-! # Taking contributions -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open ControlFlow
namespace Take
variable [Outside]

omit [Outside] in
theorem deal_body_const : keygen.seeds.DEAL_BODY ⦃ n => n.val = 96 ⦄ := by
  unfold keygen.seeds.DEAL_BODY; step; omega

omit [Outside] in
theorem pairs_at {l : List (Usize × Usize)} {k : ℕ} (h : k < l.length) :
    (toPairs l).take (k + 1) = (toPairs l).take k ++ [((l[k]).1.val, (l[k]).2.val)] := by
  rw [List.take_add_one]; simp [toPairs, List.getElem?_eq_getElem h]
omit [Outside] in
theorem pairs_mem {l : List (Usize × Usize)} {k : ℕ} (h : k < l.length) : ((l[k]).1.val, (l[k]).2.val) ∈ toPairs l :=
  List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩
theorem take_forwarded_spec (body : Slice U8) (keys : Slice (Usize × Usize)) (held) (hk : ∀ x ∈ toPairs keys.val, x.1 < 4 ∧ x.2 < 4)
    (hn : keys.val.length ≤ 16) (hb : body.val.length = 32 * keys.val.length) (g : GoodHeld held) :
    keygen.seeds.take_forwarded body keys held ⦃ r =>
      toHeld r = (toHeld held).putAll (toPairs keys.val) (bytes body.val) ∧ GoodHeld r ⦄ := by
  unfold keygen.seeds.take_forwarded keygen.seeds.take_forwarded_loop
  have big := usize_big
  refine index_loop _ (fun k x => toHeld x = (toHeld held).putAll ((toPairs keys.val).take k) (bytes body.val) ∧ GoodHeld x)
    _ 0#usize keys.len held (by simp) ⟨by simp [Held.putAll], g⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi' : i.val < keys.val.length := by simpa using hi
    have lt := hk _ (pairs_mem hi')
    simp only [keygen.seeds.take_forwarded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨s, back, e1, e2⟩
    step as ⟨a, ea⟩
    step as ⟨a1, ea1⟩
    step as ⟨a2, ea2⟩
    step as ⟨s1, es1, ls1⟩
    step as ⟨s2, es2⟩
    step as ⟨p, q, ep⟩
    step as ⟨p', q', ep'⟩
    have hp : p = (keys.val[i.val]).1 := by rw [← ep]
    have hq : q' = (keys.val[i.val]).2 := by rw [← ep']
    step with bytes_put_spec x p q' (back s2) (hp ▸ lt.1) (hq ▸ lt.2) as ⟨y, ey, gy⟩
    rw [Stateless.array_wipe]
    refine (spec_ok _).2 ⟨y, rfl, ?_, gy h2⟩
    rw [pairs_at hi', putAll_snoc, ey, h1, hp, hq, e2, from_slice_val' _ _ (by scalar_tac), es2, es1, ea2, ea, ea1, block_slice]
    simp [toPairs, hi'.le]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keygen.seeds.take_forwarded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨x, rfl, ?_, h2⟩
    rw [h1, List.take_of_length_le (by simp [toPairs])]
theorem take_dealt_spec (body : Slice U8) (i me : Usize) (held) (hi : i.val < 4) (hb : body.val.length = 96) (g : GoodHeld held) :
    keygen.seeds.take_dealt body i me held ⦃ r =>
      toHeld r = (toHeld held).putAll ((others i.val me.val).map (i.val, ·)) (bytes body.val) ∧ GoodHeld r ⦄ := by
  unfold keygen.seeds.take_dealt keygen.seeds.take_dealt_loop
  have h4 := parties
  refine index_loop _ (fun k (x : keygen.seeds.Bytes × Usize) => toHeld x.1 = (toHeld held).putAll ((othersTo i.val me.val k).map (i.val, ·))
      (bytes body.val) ∧ GoodHeld x.1 ∧ x.2.val = (othersTo i.val me.val k).length)
    _ 0#usize params.PARTIES (held, 0#usize) (by simp) ⟨by simp [Held.putAll, othersTo], g, by simp [othersTo]⟩ ?_ ?_
  · rintro l it it' ⟨x, k⟩ hl e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [keygen.seeds.take_dealt_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [othersTo_succ]
    by_cases c1 : l.val = i.val
    · have : ¬ (l != i) = true := by simp [UScalar.eq_equiv, c1]
      rw [if_neg this]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [c1] using h1, h2, by simpa [c1] using h3⟩
    have : (l != i) = true := by simp [UScalar.eq_equiv, c1]
    rw [if_pos this]
    by_cases c2 : l.val = me.val
    · have : ¬ (l != me) = true := by simp [UScalar.eq_equiv, c2]
      rw [if_neg this]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [c2] using h1, h2, by simpa [c2] using h3⟩
    have : (l != me) = true := by simp [UScalar.eq_equiv, c2]
    rw [if_pos this]
    have k2 := othersTo_lt (b := me.val) hi (show l.val < 4 by omega) c1
    step as ⟨s, back, e1, e2⟩
    step as ⟨a, ea⟩
    step as ⟨a1, ea1⟩
    step as ⟨a2, ea2⟩
    step as ⟨s1, es1, ls1⟩
    step as ⟨s2, es2⟩
    step with bytes_put_spec x i l (back s2) hi (by omega) as ⟨y, ey, gy⟩
    rw [Stateless.array_wipe]
    step as ⟨k1, ek1⟩
    refine ⟨_, rfl, ?_, gy h2, by simp [c1, c2, ek1, h3]⟩
    rw [if_pos ⟨c1, c2⟩, List.map_append, List.map_singleton, putAll_snoc, ey, h1, e2, from_slice_val' _ _ (by scalar_tac),
      es2, es1, ea2, ea, ea1, block_slice, List.length_map, h3]
  · rintro it it' ⟨x, k⟩ e ⟨h1, h2, -⟩
    simp only [keygen.seeds.take_dealt_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h4] at h1; exact h1, h2⟩

theorem take_part_spec (body : Slice U8) (header : keygen.seeds.Header) (held : keygen.seeds.Held) (hi : header.from.val < 4) :
    keygen.seeds.take_part body header held ⦃ r => r.list = held.list ∧ r.bytes = held.bytes ∧ toParts r.parts =
      if (bytes body.val).length = 96 then (toParts held.parts).keep header.from.val ⟨header.draw.val, (bytes body.val).drop 64⟩
      else toParts held.parts ⦄ := by
  unfold keygen.seeds.take_part
  step with deal_body_const as ⟨n, en⟩
  split
  · rename_i c
    have c' : body.val.length = 96 := by scalar_tac
    step as ⟨s, back, e1, e2⟩
    step with deal_body_const as ⟨n2, en2⟩
    step as ⟨a, ea⟩
    step as ⟨s1, es1, ls1⟩
    step as ⟨s2, es2⟩
    step with keep_part_spec held.parts header.from ⟨header.draw, back s2⟩ hi as ⟨b, p, ep, _⟩
    rw [Stateless.array_wipe]
    refine (spec_ok _).2 ⟨rfl, rfl, ?_⟩
    rw [if_pos (by simpa using c'), ep, toPart, e2, from_slice_val' _ _ (by scalar_tac), es2, es1, bytes_drop]
    congr 3; omega
  · rename_i c
    exact (spec_ok _).2 ⟨rfl, rfl, by rw [if_neg (by simp only [bytes_length]; scalar_tac)]⟩
theorem lacking_spec (list : alloc.vec.Vec keygen.seeds.Header) (me : Usize) (held) (hf : (toList list).Fits) :
    keygen.seeds.lacking list me held ⦃ r => toPairs r.val = lacking (toList list) me.val (toHeld held) ⦄ := by
  unfold keygen.seeds.lacking
  step with needed_spec list me (by simpa [toList] using hf.1) as ⟨need, en, ln⟩
  unfold keygen.seeds.lacking_loop
  have big := usize_big
  refine index_loop _ (fun k (x : alloc.vec.Vec (Usize × Usize)) => x.val.length ≤ k ∧
      toPairs x.val = ((toPairs need.val).take k).filter fun y => toHeld held y.1 y.2 = none)
    _ 0#usize need.len _ (by simp) ⟨by simp, by simp [toPairs]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi' : i.val < need.val.length := by simpa using hi
    have lt := Take.needed_lt hf (en ▸ pairs_mem hi')
    simp only [keygen.seeds.lacking_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨p, q, ep⟩
    have hp : p = (need.val[i.val]).1 := by rw [← ep]
    step
    step as ⟨p', q', ep'⟩
    have hq : q' = (need.val[i.val]).2 := by rw [← ep']
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    rw [pairs_at hi', List.filter_append, ← h2, List.filter_singleton, toHeld_of lt.1 lt.2, ← hp, ← hq]
    have eb' : b = (held.held.val[p.val]!).val[q'.val]! := by
      rw [eb, ea, getElem!_pos held.held.val p.val (by scalar_tac), getElem!_pos _ q'.val (by scalar_tac)]
    rw [← eb']
    cases b
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨z, ez⟩
      step as ⟨m, em⟩
      exact ⟨_, rfl, by simp [em]; omega, by simp [em, toPairs, ez, hp, hq]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by simp⟩
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keygen.seeds.lacking_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨x, rfl, ?_⟩
    rw [h2, List.take_of_length_le (by simp [toPairs]), en, lacking]

omit [Outside] in
theorem cell {T : Type} [Inhabited T] {a : Std.Array (Std.Array T 4#usize) 4#usize} {i l : Usize} (hi : i.val < 4) (hl : l.val < 4)
    {r : Std.Array T 4#usize} {x : T} {h1 h2} (e1 : r = a.val[i.val]'h1) (e2 : x = r.val[l.val]'h2) :
    x = (a.val[i.val]!).val[l.val]! := by
  subst e1
  rw [e2, getElem!_pos a.val i.val h1, getElem!_pos _ l.val h2]
/-- Step 2 on the places keys. -/
def earlierOn (E : Setting) (L : Listed) (keys : List (ℕ × ℕ)) (h prior : Held) : Held := fun i l =>
  (h i l).or (if (i, l) ∈ keys then (prior i l).filter (E.Meets L (i, l) ·) else none)
omit [Outside] in
theorem earlierOn_snoc (E : Setting) (L : Listed) (keys : List (ℕ × ℕ)) (x : ℕ × ℕ) (h prior : Held) :
    earlierOn E L (keys ++ [x]) h prior = if ∃ b ∈ prior x.1 x.2, earlierOn E L keys h prior x.1 x.2 = none ∧ E.Meets L x b then
      (earlierOn E L keys h prior).put x ((prior x.1 x.2).getD []) else earlierOn E L keys h prior := by
  funext i l
  by_cases e : (i, l) = x
  · subst e
    cases hp : prior i l <;> cases hh : h i l <;> by_cases m : (i, l) ∈ keys <;>
      simp [earlierOn, hp, hh, m, Held.put, Option.filter, ite_apply]
  · split <;> simp [earlierOn, Held.put, e]
variable {E : Setting} (law : Laws E.toCalls)
include law
theorem take_contribution_spec (sigma purpose) (header : keygen.seeds.Header) (me l : Usize) (held) (hp : bytes purpose.val = E.π)
    (hm : me.val < 4) (hl : l.val < 4) (g : GoodHeld held) :
    keygen.seeds.take_contribution sigma purpose header me l held ⦃ r => GoodHeld r ∧ toHeld r =
      let b := E.contribution (bytes sigma.val) l.val
      if E.entry me.val l.val b = (toHeader header).table[l.val]! then (toHeld held).put (me.val, l.val) b else toHeld held ⦄ := by
  unfold keygen.seeds.take_contribution
  step with contribution_spec law sigma l as ⟨b, eb⟩
  step with entry_spec law purpose me l b hp as ⟨a, ea⟩
  step as ⟨s, es⟩
  step as ⟨a1, ea1⟩
  step as ⟨s1, es1⟩
  step as ⟨c, ec⟩
  have t : (toHeader header).table[l.val]! = bytes s1.val := by
    rw [table_at header hl, es1, ea1, getElem!_pos _ l.val (by scalar_tac)]; simp
  rw [t, ← eb, ← ea, show bytes a.val = bytes s.val by simp [es]]
  cases c
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, Stateless.array_wipe]
    exact (spec_ok _).2 ⟨g, (if_neg fun x => by simpa using ec.2 x).symm⟩
  · simp only [if_true]
    step with bytes_put_spec held me l b hm hl as ⟨y, ey, gy⟩
    rw [Stateless.array_wipe]
    exact (spec_ok _).2 ⟨gy g, by rw [if_pos (ec.1 rfl), ey]⟩
theorem take_own_spec (sigma purpose list) (me : Usize) (held) (hp : bytes purpose.val = E.π) (hm : me.val < 4)
    (hL : (toList list).Pairwise (·.src < ·.src)) (g : GoodHeld held) (h0 : toHeld held = fun _ _ => none) :
    keygen.seeds.take_own sigma purpose list me held ⦃ r =>
      toHeld r = E.ownBytes (bytes sigma.val) me.val (toList list) ∧ GoodHeld r ⦄ := by
  unfold keygen.seeds.take_own
  step with listed_at_spec list me as ⟨o, eo⟩
  cases o with
  | none =>
    refine (spec_ok _).2 ⟨?_, g⟩
    funext i l
    rw [h0, Setting.ownBytes, if_neg]
    rintro ⟨rfl, -, -, h, hh, e, -⟩
    exact eo h hh e
  | some a =>
    obtain ⟨ha, ea, -⟩ := eo
    have mem : toHeader list.val[a.val] ∈ toList list := List.mem_map.2 ⟨_, List.getElem_mem ha, rfl⟩
    have src : (toHeader list.val[a.val]).src = me.val := by rw [← ea]; rfl
    have h4 := parties
    unfold keygen.seeds.take_own_loop
    refine index_loop _ (fun k x => GoodHeld x ∧ toHeld x = fun i l =>
        if i = me.val ∧ l < k ∧ l ≠ me.val ∧ E.Meets (toList list) (i, l) (E.contribution (bytes sigma.val) l) then
          some (E.contribution (bytes sigma.val) l) else none)
      _ 0#usize params.PARTIES held (by simp) ⟨g, by simp [h0]⟩ ?_ ?_
    · rintro l it it' x hl e ⟨h1, h2⟩
      simp only [keygen.seeds.take_own_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · rename_i c
        have c' : l.val ≠ me.val := by simpa [UScalar.eq_equiv] using c
        step as ⟨h, eh⟩
        step with take_contribution_spec law sigma purpose h me l x hp hm (by omega) h1 as ⟨y, gy, ey⟩
        refine ⟨_, rfl, gy, ?_⟩
        have key := meets_iff (E := E) hL mem l.val (E.contribution (bytes sigma.val) l.val)
        rw [src, ← eh] at key
        simp only [ey, ← key, h2]
        funext i j
        by_cases q : (i, j) = (me.val, l.val)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
          split <;> simp_all [Held.put]
        · have : (i = me.val ∧ j < l.val + 1 ∧ j ≠ me.val ∧ E.Meets (toList list) (i, j) (E.contribution (bytes sigma.val) j)) ↔
              (i = me.val ∧ j < l.val ∧ j ≠ me.val ∧ E.Meets (toList list) (i, j) (E.contribution (bytes sigma.val) j)) := by
            refine and_congr_right fun hi => and_congr_left fun _ => ?_
            have : j ≠ l.val := fun hj => q (by rw [hi, hj])
            omega
          split <;> simp only [Held.put, if_neg q, this]
      · rename_i c
        have c' : l.val = me.val := by simpa [UScalar.eq_equiv] using c
        refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
        rw [h2]; funext i j
        congr 1
        refine propext (and_congr_right fun _ => ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by have := h.2.1; omega, h.2⟩⟩)
    · rintro it it' x e ⟨h1, h2⟩
      simp only [keygen.seeds.take_own_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨x, rfl, by rw [h2, h4]; rfl, h1⟩
theorem take_prior_spec (purpose list) (me : Usize) (prior held) (hp : bytes purpose.val = E.π) (hf : (toList list).Fits)
    (hL : (toList list).Pairwise (·.src < ·.src)) (g : GoodHeld held) :
    keygen.seeds.take_prior purpose list me prior held ⦃ r =>
      toHeld r = E.earlier me.val (toList list) (toHeld held) (toHeld prior) ∧ GoodHeld r ⦄ := by
  unfold keygen.seeds.take_prior
  step with needed_spec list me (by simpa [toList] using hf.1) as ⟨need, en, ln⟩
  unfold keygen.seeds.take_prior_loop
  refine index_loop _ (fun k x => GoodHeld x ∧
      toHeld x = earlierOn E (toList list) ((toPairs need.val).take k) (toHeld held) (toHeld prior))
    _ 0#usize need.len held (by simp) ⟨g, by funext i l; simp [earlierOn]⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk' : k.val < need.val.length := by simpa using hk
    have mem := en ▸ pairs_mem hk'
    have lt := Take.needed_lt hf mem
    simp only [keygen.seeds.take_prior_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, l, ep⟩
    rw [pairs_at hk', earlierOn_snoc, ← h2]
    rw [← ep] at mem lt ⊢
    dsimp only at mem lt ⊢
    step with listed_at_spec list i as ⟨o, eo⟩
    cases o with
    | none => obtain ⟨⟨h, hh, c⟩, -⟩ := Take.mem_needed.1 mem; exact absurd c (eo h hh)
    | some a =>
      obtain ⟨ha, ea, -⟩ := eo
      have mem : toHeader list.val[a.val] ∈ toList list := List.mem_map.2 ⟨_, List.getElem_mem ha, rfl⟩
      have src : (toHeader list.val[a.val]).src = i.val := by rw [← ea]; rfl
      rw [toHeld_of (b := prior) lt.1 lt.2, toHeld_of (b := x) lt.1 lt.2]
      dsimp only
      step as ⟨r1, er1⟩
      step as ⟨b, eb⟩
      rw [← cell lt.1 lt.2 er1 eb]
      cases b
      · exact (spec_ok _).2 ⟨_, rfl, h1, by simp⟩
      simp only [if_true]
      step as ⟨r2, er2⟩
      step as ⟨b1, eb1⟩
      rw [← cell lt.1 lt.2 er2 eb1]
      cases b1
      swap
      · exact (spec_ok _).2 ⟨_, rfl, h1, by simp⟩
      simp only [Bool.false_eq_true, if_false]
      step as ⟨r3, er3⟩
      step as ⟨v, ev⟩
      rw [← cell lt.1 lt.2 er3 ev]
      step with entry_spec law purpose i l v hp as ⟨a4, ea4⟩
      step as ⟨s, es⟩
      step as ⟨h, eh⟩
      step as ⟨a5, ea5⟩
      step as ⟨s1, es1⟩
      step as ⟨c, ec⟩
      have key := meets_iff (E := E) hL mem l.val (bytes v.val)
      have t : (toHeader h).table[l.val]! = bytes s1.val := by
        rw [table_at h lt.2, es1, ea5, getElem!_pos _ l.val (by scalar_tac)]; simp
      rw [src, ← eh, t, ← ea4, show bytes a4.val = bytes s.val by simp [es], ← ec] at key
      cases c
      · exact (spec_ok _).2 ⟨_, rfl, h1, by simp [key]⟩
      simp only [if_true]
      step as ⟨r6, er6⟩
      step as ⟨v', ev'⟩
      step with bytes_put_spec x i l v' lt.1 lt.2 as ⟨y, ey, gy⟩
      refine ⟨_, rfl, gy h1, ?_⟩
      rw [ey, cell lt.1 lt.2 er6 ev', ← cell lt.1 lt.2 er3 ev]
      simp [key]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keygen.seeds.take_prior_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨x, rfl, ?_, h1⟩
    rw [h2, List.take_of_length_le (by simp [toPairs]), en]; rfl

theorem take_priors_spec (purpose list) (me : Usize) (prior : Slice keygen.seeds.Bytes) (held) (hp : bytes purpose.val = E.π)
    (hf : (toList list).Fits) (hL : (toList list).Pairwise (·.src < ·.src)) (g : GoodHeld held) :
    keygen.seeds.take_priors purpose list me prior held ⦃ r =>
      toHeld r = (prior.val.map toHeld).foldl (E.earlier me.val (toList list)) (toHeld held) ∧ GoodHeld r ⦄ := by
  unfold keygen.seeds.take_priors keygen.seeds.take_priors_loop
  refine index_loop _ (fun k x => GoodHeld x ∧
      toHeld x = ((prior.val.map toHeld).take k).foldl (E.earlier me.val (toList list)) (toHeld held))
    _ 0#usize prior.len held (by simp) ⟨g, by simp⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk' : k.val < prior.val.length := by simpa using hk
    simp only [keygen.seeds.take_priors_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, eb⟩
    step with take_prior_spec law purpose list me b x hp hf hL h1 as ⟨y, ey, gy⟩
    refine ⟨_, rfl, gy, ?_⟩
    rw [List.take_add_one, List.foldl_append, ← h2, ey, eb]
    simp [List.getElem?_eq_getElem hk']
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keygen.seeds.take_priors_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h2, List.take_of_length_le (by simp)], h1⟩
theorem holds_spec (purpose list) (me : Usize) (stored) (hp : bytes purpose.val = E.π) (hf : (toList list).Fits)
    (hL : (toList list).Pairwise (·.src < ·.src)) : keygen.seeds.holds purpose list me stored ⦃ r => r = true ↔
      ∀ x ∈ needed (toList list) me.val, ∃ y ∈ toHeld stored x.1 x.2, E.Meets (toList list) x y ⦄ := by
  unfold keygen.seeds.holds
  step with bytes_default_spec as ⟨t, et, gt⟩
  step with take_prior_spec law purpose list me stored t hp hf hL gt as ⟨u, eu, _⟩
  step with needed_spec list me (by simpa [toList] using hf.1) as ⟨need, en, ln⟩
  unfold keygen.seeds.holds_loop
  refine spec_mono (all_loop _ (fun k => ∀ h : k < need.val.length, toHeld u (need.val[k]).1.val (need.val[k]).2.val ≠ none)
    0#usize need.len true (by simp) ?_ ?_) ?_
  · rintro k it it' x - hk e
    have hk' : k.val < need.val.length := by simpa using hk
    have lt := Take.needed_lt hf (en ▸ pairs_mem hk')
    simp only [keygen.seeds.holds_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    cases x
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    simp only [if_true]
    step as ⟨p, q, ep⟩
    have hp : p = (need.val[k.val]).1 := by rw [← ep]
    step
    step as ⟨p', q', ep'⟩
    have hq : q' = (need.val[k.val]).2 := by rw [← ep']
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [← hp, ← hq] at lt
    simp only [← hp, ← hq, toHeld_of lt.1 lt.2, ← cell lt.1 lt.2 ea eb, hk']
    cases b <;> simp
  · rintro it it' x e
    simp [keygen.seeds.holds_loop.body, e]
  · intro r hr
    rw [hr]
    have val (x : ℕ × ℕ) (hx : x ∈ needed (toList list) me.val) :
        toHeld u x.1 x.2 ≠ none ↔ ∃ y ∈ toHeld stored x.1 x.2, E.Meets (toList list) x y := by
      rw [eu, et, Setting.earlier, if_pos hx]
      cases toHeld stored x.1 x.2 <;> simp [Option.filter]
    simp only [true_and, ← en] at val ⊢
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact (val _ hx).1 (h k (by simp) (by simpa using hk) hk)
    · intro h k _ _ hk
      exact (val _ (pairs_mem hk)).2 (h _ (pairs_mem hk))

end Take
end Refine.StatelessKeygen
