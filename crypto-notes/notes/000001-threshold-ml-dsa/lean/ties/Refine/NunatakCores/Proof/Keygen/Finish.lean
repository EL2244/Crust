import Refine.NunatakCores.Proof.Keygen.Steps
import Refine.NunatakCores.Proof.Keys.Record
import Refine.SeedEngine.Proof.Setup
/-! # The start of a holder, and its share at a pass -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

theorem zero_polys (n : ℕ) : AllRed (List.replicate n (Array.repeat 256#usize 0#u32)) n ∧
    vq (List.replicate n (Array.repeat 256#usize 0#u32)) n = polys n [] := by
  have z {l : ℕ} (h : l < 256 * n) : wd (List.replicate n (Array.repeat 256#usize 0#u32)) l = 0 := by
    have h1 : l / 256 < n := by omega
    have h2 : l % 256 < 256 := by omega
    have one {α : Type} [Inhabited α] (n i : ℕ) (x : α) (h : i < n) : (List.replicate n x)[i]! = x := by simp [h]
    rw [wd, one _ _ _ h1, Array.repeat_val, one (256#usize).val _ _ h2]; rfl
  exact ⟨red_of_wd (by simp) fun l hl => by rw [z hl]; norm_num, vq_polys fun l hl => by rw [z hl]; rfl⟩
theorem clonePoly (a : Mldsa.Poly) : (core.clone.CloneArray 256#usize core.clone.CloneU32).clone a = .ok a := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (Array.clone_spec (clone := core.clone.CloneU32.clone) (s := a) fun _ _ => rfl)
  exact e

theorem new_spec (W : Words64) (p : Profile) (k : Keys) (o h) (fresh : Array U8 96#usize) (hk : Either k) (few : FewKeys h)
    (prog : keygen.program p k.terms ⦃ r => match r with
      | .Ok a => Planned p k.terms a.1 a.2
      | .Err e => e = .Order ∧ ¬ (Row p ∧ Serves k.terms p) ⦄) : keygen.Keygen.new p (k, o, h) fresh ⦃ r => match r with
  | .Ok a => OnRecord k o h ∧ k.«seal» = none ∧ p.sealed = false ∧ ∃ P s, Stands a.1 P ⟨some (s, P), none, polys 5 [], polys 6 []⟩ ∧ a.1.profile = p ∧ a.1.terms = k.terms ∧ a.1.me = k.me ∧
      bytes a.1.setup.val = sealOf k ∧ bytes a.1.fresh.val = (bytes fresh.val).drop 64 ∧ bytes s.kid.val = standIn p k.terms ∧
      (s.setup = k.«name» ↔ ∃ x ∈ fresh.val.take 64, x.val ≠ 0) ∧ s.print = none ∧ a.2.val = s.bytes.val ∧ bytes s.bytes.val =
        digest "seed-engine/salt" ((bytes fresh.val).take 64 ++ standIn p k.terms ++ bytes k.«name».val ++ le 1 k.me.val)
  | .Err e => e = .Order ∧ ¬ (OnRecord k o h ∧ k.«seal» = none ∧ p.sealed = false ∧ Row p ∧ Serves k.terms p) ⦄ := by
  unfold keygen.Keygen.new
  simp only [Std.uncurry_apply_pair, recorded_eq W k o few, bind_tc_ok, sealed_eq, family_eq, family_empty,
    show k.tag.digest.val = [] from hk.fit.tag.1]
  by_cases eo : OnRecord k o h
  swap
  · rw [if_pos (by simp [eo])]
    exact (spec_ok _).2 ⟨rfl, fun c => eo c.1⟩
  by_cases ez : k.«seal» = none
  swap
  · rw [if_pos (by simp [Option.isSome_iff_ne_none.2 ez])]
    exact (spec_ok _).2 ⟨rfl, fun c => ez c.2.1⟩
  replace hk : Fit k := by have := hk.fit; rwa [← ez] at this
  rw [if_neg (by simp [eo, ez])]
  refine spec_bind prog fun r hr => ?_
  cases r with
  | Err e => simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; exact ⟨hr.1, fun c => hr.2 c.2.2.2⟩
  | Ok a =>
    obtain ⟨P, L⟩ := a
    have lf : fresh.val.length = 96 := fresh.property
    simp only [Roots.branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · exact (spec_ok _).2 ⟨rfl, fun c => by simp_all⟩
    step as ⟨s, back, hs, hback⟩
    step as ⟨s1, hs1⟩
    have l1 : s1.val.length = 64 := by rw [hs1]; simp
    step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by show s.val.length = s1.val.length; rw [hs, l1]; simp) as ⟨s2, hs2⟩
    refine spec_bind (stand_in_spec p k.terms hr.1 hk.valid) fun kid hkid => ?_
    refine spec_bind (drawSalt_spec k kid _) fun salt ⟨q1, q2, q3, q4⟩ => ?_
    rw [hback, hs2, Array.from_slice_val _ _ l1, hs1, hkid, List.slice, List.drop_zero, to_slice_val, bytes_take] at q3
    replace q2 : salt.setup = k.«name» ↔ ∃ x ∈ fresh.val.take 64, x.val ≠ 0 := by
      rw [hback, hs2, Array.from_slice_val _ _ l1, hs1, List.slice, List.drop_zero, to_slice_val] at q2
      split_ifs at q2 with c
      exacts [iff_of_true q2 c, iff_of_false q2.1 c]
    step as ⟨a1, ha1⟩
    step as ⟨s3, hs3⟩
    step as ⟨out, hout⟩
    refine spec_bind (Store.digest_spec W k hk) fun z hz => ?_
    step as ⟨a2, ha2⟩
    refine spec_bind (fromElem_spec _ _ (clonePoly _) _) fun v hv => ?_
    refine spec_bind (fromElem_spec _ _ (clonePoly _) _) fun v1 hv1 => ?_
    step as ⟨s4, back1, hs4, hback1⟩
    step as ⟨s5, hs5⟩
    have l5 : s5.val.length = 32 := by rw [hs5]; simp
    step with core.slice.Slice.copy_from_slice.step_spec _ s4 s5 (by show s4.val.length = s5.val.length; rw [hs4, l5]; simp) as ⟨s6, hs6⟩
    refine ⟨eo, ez, by simp_all, P, salt, ⟨⟨hr, hk.me⟩, ⟨rfl, ?_⟩, ⟨.none, fun _ h => nomatch h⟩, ⟨by simp [hv], hv ▸ zero_polys 5⟩, by simp [hv1], hv1 ▸ zero_polys 6⟩,
      ha2 ▸ hz, ?_, q1 ▸ hkid, q2, q4, by rw [hout, hs3, ha1, to_slice_val], q3⟩
    · rintro _ ⟨⟩; exact ⟨rfl, rfl⟩
    · show bytes (back1 s6).val = _
      rw [hback1, hs6, Array.from_slice_val _ _ l5, hs5, bytes_drop, to_slice_val]

section
variable (W : Words64) {r : seed_engine.run.Run} {pk vk : Wire → List K} {pf : Wire → List F} {ok : Wire → Prop}
  (hk : ∀ w, ok w → seed_engine.run.Run.k r w ⦃ l => elsK l.val = pk w ⦄ ∧ seed_engine.run.Run.known_k r w ⦃ l => elsK l.val = vk w ⦄ ∧
    (pk w).length ≤ 64 ∧ (vk w).length ≤ 64)
include W hk
theorem inner_loop (tags : alloc.vec.Vec (Wire × alloc.vec.Vec Wire)) (n v : Usize) (a b : alloc.vec.Vec seed_engine.k.K)
    (hv : v.val < tags.val.length) (hn : (tags.val[v.val]).2.val.length = n.val) (h16 : n.val ≤ 16) (ho : ∀ w ∈ (tags.val[v.val]).2.val, ok w)
    (ha : a.val.length < 2 ^ 20) (hb : b.val.length < 2 ^ 20) :
    keygen.Keygen.finish_loop0_loop0 ⟨0#usize, n⟩ tags r a b v ⦃ a' b' => elsK a'.val = elsK a.val ++ (tags.val[v.val]).2.val.flatMap vk ∧
      elsK b'.val = elsK b.val ++ (tags.val[v.val]).2.val.flatMap pk ∧ a'.val.length ≤ a.val.length + 1024 ∧
      b'.val.length ≤ b.val.length + 1024 ⦄ := by
  unfold keygen.Keygen.finish_loop0_loop0
  have big := umax W
  refine index_loop _ (fun i (x : alloc.vec.Vec seed_engine.k.K × alloc.vec.Vec seed_engine.k.K) =>
    elsK x.1.val = elsK a.val ++ ((tags.val[v.val]).2.val.take i).flatMap vk ∧ elsK x.2.val = elsK b.val ++ ((tags.val[v.val]).2.val.take i).flatMap pk ∧
    x.1.val.length ≤ a.val.length + 64 * i ∧ x.2.val.length ≤ b.val.length + 64 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨I1, I2, I3, I4⟩
    dsimp only at I1 I2 I3 I4
    simp only [keygen.Keygen.finish_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨t, u, hu⟩
    have eu : u = (tags.val[v.val]).2 := by rw [← hu]
    subst eu
    step as ⟨w, hw⟩
    obtain ⟨k1, k2, k3, k4⟩ := hk w (ho w (hw ▸ List.getElem_mem _))
    refine spec_bind k1 fun s hs => ?_
    have ls : s.val.length ≤ 64 := by rw [← hs] at k3; simpa [elsK] using k3
    refine spec_bind (extend_spec' _ cloneK y s (by omega)) fun y' hy' => ?_
    step as ⟨t', u', hu'⟩
    have eu : u' = (tags.val[v.val]).2 := by rw [← hu']
    subst eu
    step as ⟨w', hw'⟩
    obtain rfl : w' = w := hw'.trans hw.symm
    refine spec_bind k2 fun s' hs' => ?_
    have ls' : s'.val.length ≤ 64 := by rw [← hs'] at k4; simpa [elsK] using k4
    refine spec_bind (extend_spec' _ cloneK x s' (by omega)) fun x' hx' => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · rw [hx', List.take_add_one, List.getElem?_eq_getElem (by omega), ← hw, List.flatMap_append, ← List.append_assoc, ← I1]
      simp [elsK, ← hs']
    · rw [hy', List.take_add_one, List.getElem?_eq_getElem (by omega), ← hw, List.flatMap_append, ← List.append_assoc, ← I2]
      simp [elsK, ← hs]
    · rw [hx', List.length_append]; omega
    · rw [hy', List.length_append]; omega
  · rintro it it' ⟨x, y⟩ e ⟨I1, I2, I3, I4⟩
    dsimp only at I1 I2 I3 I4
    simp only [keygen.Keygen.finish_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le hn.le] at I1 I2
    exact ⟨_, rfl, I1, I2, show x.val.length ≤ _ by omega, show y.val.length ≤ _ by omega⟩

theorem outer_loop {okf : Wire → Prop}
    (hf : ∀ w, okf w → seed_engine.run.Run.f r w ⦃ l => RedF l.val ∧ elsF l.val = pf w ⦄ ∧ (pf w).length ≤ 256)
    (tags : alloc.vec.Vec (Wire × alloc.vec.Vec Wire)) (sigmas : alloc.vec.Vec Wire) (n m : Usize)
    (a c : alloc.vec.Vec seed_engine.k.K) (b d : alloc.vec.Vec seed_engine.fq.F) (ha : a.val = []) (hb : b.val = []) (hc : c.val = [])
    (hd : d.val = []) (h1 : tags.val.length = n.val) (h2 : sigmas.val.length = n.val) (h31 : n.val ≤ 31) (h16 : m.val ≤ 16)
    (ht : ∀ v ∈ tags.val, okf v.1 ∧ v.2.val.length = m.val ∧ ∀ w ∈ v.2.val, ok w) (hs : ∀ w ∈ sigmas.val, okf w) :
    keygen.Keygen.finish_loop0 ⟨0#usize, n⟩ m tags sigmas r a b c d ⦃ a' b' c' d' =>
      elsK a'.val = (tags.val.flatMap fun v => v.2.val.flatMap vk) ∧ (RedF b'.val ∧ elsF b'.val = tags.val.flatMap fun v => pf v.1) ∧
      elsK c'.val = (tags.val.flatMap fun v => v.2.val.flatMap pk) ∧ RedF d'.val ∧ elsF d'.val = sigmas.val.flatMap pf ⦄ := by
  unfold keygen.Keygen.finish_loop0
  have big := umax W
  have red {u v : List seed_engine.fq.F} (hu : RedF u) (hv : RedF v) : RedF (u ++ v) := fun x hx => (List.mem_append.1 hx).elim (hu x) (hv x)
  refine index_loop _ (fun i (x : alloc.vec.Vec seed_engine.k.K × alloc.vec.Vec seed_engine.fq.F × alloc.vec.Vec seed_engine.k.K ×
      alloc.vec.Vec seed_engine.fq.F) => (elsK x.1.val = ((tags.val.take i).flatMap fun v => v.2.val.flatMap vk) ∧
    (RedF x.2.1.val ∧ elsF x.2.1.val = (tags.val.take i).flatMap fun v => pf v.1) ∧
    elsK x.2.2.1.val = ((tags.val.take i).flatMap fun v => v.2.val.flatMap pk) ∧ RedF x.2.2.2.val ∧
    elsF x.2.2.2.val = (sigmas.val.take i).flatMap pf) ∧ x.1.val.length ≤ 1024 * i ∧ x.2.1.val.length ≤ 256 * i ∧
    x.2.2.1.val.length ≤ 1024 * i ∧ x.2.2.2.val.length ≤ 256 * i) _ _ _ _ (by simp)
    (by simp [ha, hb, hc, hd, elsK, elsF, RedF]) ?_ ?_
  · rintro i it it' ⟨x, y, z, u⟩ hi e ⟨⟨I1, ⟨I2, I3⟩, I4, I5, I6⟩, J1, J2, J3, J4⟩
    dsimp only at I1 I2 I3 I4 I5 I6 J1 J2 J3 J4
    simp only [keygen.Keygen.finish_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w, t, hw⟩
    obtain ⟨t1, t2, t3⟩ := ht _ (List.getElem_mem (show i.val < tags.val.length by omega))
    have ew : w = (tags.val[i.val]).1 := by rw [← hw]
    subst ew
    refine spec_bind (hf _ t1).1 fun s ⟨rs, es⟩ => ?_
    have ls : s.val.length ≤ 256 := by have := (hf _ t1).2; rw [← es] at this; simpa [elsF] using this
    refine spec_bind (extend_spec' _ cloneF y s (by omega)) fun y' hy' => ?_
    refine spec_bind (inner_loop W hk tags m i x z (by omega) t2 h16 t3 (by omega) (by omega)) fun ⟨x', z'⟩ ⟨q1, q2, q3, q4⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨w1, hw1⟩
    have o1 := hs w1 (hw1 ▸ List.getElem_mem _)
    refine spec_bind (hf _ o1).1 fun s1 ⟨rs1, es1⟩ => ?_
    have ls1 : s1.val.length ≤ 256 := by have := (hf _ o1).2; rw [← es1] at this; simpa [elsF] using this
    refine spec_bind (extend_spec' _ cloneF u s1 (by omega)) fun u' hu' => (spec_ok _).2
      ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · rw [q1, I1, List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append]; simp
    · rw [hy']; exact red I2 rs
    · rw [hy', List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append, ← I3]; simp [elsF, ← es]
    · rw [q2, I4, List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append]; simp
    · rw [hu']; exact red I5 rs1
    · rw [hu', List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append, ← I6, ← hw1]; simp [elsF, ← es1]
    · omega
    · rw [hy', List.length_append]; omega
    · omega
    · rw [hu', List.length_append]; omega
  · rintro it it' ⟨x, y, z, u⟩ e ⟨I, -⟩
    simp only [keygen.Keygen.finish_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le h1.le, List.take_of_length_le h2.le] at I
    exact ⟨_, rfl, I⟩
end

theorem sum_steps (f : ℕ → ℕ) (hf : Monotone f) {α : Type} (l : List α) (g : α → ℕ) (a : ℕ)
    (h : ∀ w ∈ l.zipIdx a, g w.1 = f (w.2 + 1) - f w.2) : (l.map g).sum = f (a + l.length) - f a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih (a + 1) fun w hw => h w (by simp [hw]), h (x, a) (by simp), List.length_cons]
    have := hf (show a ≤ a + 1 by omega)
    have := hf (show a + 1 ≤ a + 1 + l.length by omega)
    rw [show a + (l.length + 1) = a + 1 + l.length by omega]
    dsimp only; omega
theorem flatMap_one {α β : Type} (l : List α) (g : α → List β) (j : ℕ) (hj : j < l.length) (h : ∀ v ∈ l.zipIdx, v.2 ≠ j → g v.1 = []) :
    l.flatMap g = g l[j] := by
  have nil (m : List α) (hm : ∀ v ∈ m, g v = []) : m.flatMap g = [] := List.flatMap_eq_nil_iff.2 hm
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.flatMap_append, List.flatMap_cons, nil, nil, List.nil_append, List.append_nil]
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [List.getElem_drop]
    exact h (_, j + 1 + i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _)) (by dsimp only; omega)
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [List.getElem_take]
    exact h (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _)) (by simp at hi; dsimp only; omega)
theorem flatMap_length {α β : Type} {l : List α} {g : α → List β} {c : ℕ} (h : ∀ v ∈ l, (g v).length = c) : (l.flatMap g).length = l.length * c := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]

set_option maxHeartbeats 400000 in
theorem finish_spec (W : Words64) (E : Engine) {g : keygen.Keygen} {P : Plan} {x : Holder} (ok : RunOk P) (H : Stands g P x) (b : Slice U8) {o}
    (e : finish (names g.layout) x g.me.val (bytes b.val) = .ok o) :
    keygen.Keygen.finish g b ⦃ r => Matches (fun sh a => Gives g x a sh) r o ⦄ := by
  have F := H.plan.1.facts
  have row := H.plan.1.1
  obtain ⟨sn, -, ss⟩ := H.plan.1.2.1
  have sn' := congrArg UScalar.val sn
  have ss' := congrArg UScalar.val ss
  have hr := H.run.1
  unfold keygen.Keygen.finish
  unfold finish at e
  cases hy : x.run <;> cases hg : g.run <;> rw [hy, hg] at hr <;> cases hr <;> rw [hy] at e
  · cases e
    simp only [core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok, Roots.branch_err, Roots.residual, spec_ok]
    rfl
  rename_i y r hr
  obtain rfl := H.run.2 y hy
  simp only [core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok, Roots.branch_ok]
  refine spec_bind ((E.finishes W r y ok hr).2.2 b) fun ⟨a, r1⟩ ⟨h1, h2⟩ => ?_
  have p1 := (finish_stays y (bytes b.val)).1
  dsimp only at e
  generalize y.finish (bytes b.val) = z at e h1 h2 p1
  obtain ⟨o1, y1⟩ := z
  dsimp only at e h1 h2 p1
  rw [← p1] at F ok
  cases a <;> cases o1 <;> try exact h1.elim
  swap
  · cases e; cases h1
    simp only [Std.uncurry_apply_pair, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
    rfl
  rename_i d _ last
  obtain rfl : bytes d.val = last := h1
  obtain ⟨u, n, e⟩ := bind_ok e
  obtain ⟨⟨t1, t2⟩, ts, tt⟩ := need_ok n
  obtain ⟨-, -, -, -, tell⟩ := E.tells W r1 y1 ok h2
  simp only [Std.uncurry_apply_pair, Roots.branch_ok, bind_tc_ok]
  have big := umax W
  obtain ⟨-, n31, s1, s16, -, w400⟩ := Keys.sizes row
  have me : g.me.val < g.profile.n.val := sn ▸ H.plan.2
  refine spec_bind (words_spec W row) fun v hv => ?_
  have lv : v.val.length = g.profile.slots.val + 1 := by simpa using congrArg List.length hv
  step as ⟨ws, hws⟩
  have ews : ws.val = allWords g.profile := by
    have := List.getElem_of_eq hv (i := g.terms.slots.val) (by simp; omega)
    rw [hws, allWords, ← ss']
    simpa [nats] using this
  obtain ⟨a1, a2, a3, -⟩ : IsShown y1.plan g.layout.rho.val .Bit 256 := F.rho.1
  refine spec_bind ((tell _).2.1 a1).1 fun s hs => ?_
  rw [AsBits, if_pos ⟨a2, t1⟩, a3] at hs
  rcases hL : g.layout.t with ⟨w, p⟩
  have ep : (names g.layout).t = p := by simp [names, hL]
  have Ft := F.t.1
  rw [ep] at Ft t2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind ((tell p).2.1 Ft.1).2.1 fun t kt => ?_
  obtain ⟨rt, et⟩ := as_q (public_has h2 Ft t2) kt
  refine spec_bind (group_spec _ _ d s t row ok.plain.degree hs (by simpa [(public_has h2 Ft t2).2] using congrArg List.length et) rt et)
    fun o1 ho => ?_
  cases o1 with
  | none =>
    rw [if_pos (show expandA ml65 real used (seed (y1.mem.publics (names g.layout).rho.val)) = none from ho)] at e
    cases e
    simp only [bind_tc_ok, Roots.branch_err, Roots.residual, spec_ok]
    rfl
  | some G =>
    rw [if_neg (show expandA ml65 real used (seed (y1.mem.publics (names g.layout).rho.val)) ≠ none from ho.2)] at e
    cases e
    simp only [bind_tc_ok, Roots.branch_ok]
    refine spec_bind (toVec_spec _ clonePoly _) fun v1 e1 => spec_bind (toVec_spec _ clonePoly _) fun v2 e2 => ?_
    rw [deref_val] at e1 e2
    obtain ⟨lt, Ft⟩ := F.tags
    have lt' : g.layout.tags.val.length = g.profile.n.val := by simpa [names] using lt
    have at' {v} (h : v ∈ g.layout.tags.val) : ∃ i, ((v.1, v.2.val), i) ∈ (names g.layout).tags.zipIdx := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, List.mk_mem_zipIdx_iff_getElem?.2 (by simp [names, hi])⟩
    step as ⟨w, ws', hw⟩
    have mem : ((w, ws'.val), g.me.val) ∈ (names g.layout).tags.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.2 (by simp only [names, List.getElem?_map]; rw [List.getElem?_eq_getElem (by omega), ← hw]; rfl)
    have Fw := (Ft _ mem).1.1
    refine spec_bind ((tell w).1 Fw.1).2.2.2.2.2.2.2.1 fun s2 ⟨r2, es2⟩ => spec_bind (toVec_spec _ cloneF _) fun v3 e3 => ?_
    have := Keys.slots_val
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have cap {s : ℕ} (h : s < g.profile.slots.val) : words g.profile (s + 1) - words g.profile s ≤ 64 := by
      have := words_mono g.profile (show s + 1 ≤ g.profile.slots.val by omega)
      have := row.words_le.2
      omega
    have part {v i w} (h : (v, i) ∈ (names g.layout).tags.zipIdx) (hw : w ∈ v.2) : ∃ c ≤ 64, IsWire y1.plan w.val .K c := by
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw
      exact ⟨_, cap ((Ft _ h).2.1 ▸ hs), ((Ft _ h).2.2 (_, s) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hs))).1⟩
    have nil {v : Vec} (h : ¬ v.There) : v.ks = [] := by rw [not_not.1 h]; rfl
    refine spec_bind (outer_loop W (r := r1) (pk := fun w => (y1.mem.points w.val).ks) (vk := fun w => (y1.mem.values w.val).ks)
      (pf := fun w => (y1.mem.points w.val).fs) (ok := fun w => (y1.mem.points w.val).There ∧ ∃ c ≤ 64, IsWire y1.plan w.val .K c)
      (okf := fun w => (y1.mem.points w.val).There ∧ IsWire y1.plan w.val .F 256) ?_ ?_ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (by omega)
      (by simpa [names, sn] using F.sigmas.1) (by omega) (by omega) ?_ ?_) fun ⟨v8, v9, v10, v11⟩ ⟨q1, ⟨q2, q3⟩, q4, q5, q6⟩ => ?_
    · rintro w ⟨t, c, hc, hw⟩
      refine ⟨spec_mono ((tell w).1 hw.1).2.2.2.2.1 fun l hl => by rw [hl, if_pos hw.2.1],
        spec_mono ((tell w).1 hw.1).2.2.2.2.2.1 fun l hl => by rw [hl, if_pos hw.2.1], (point_has h2 hw t).2 ▸ hc, ?_⟩
      by_cases t' : (y1.mem.values w.val).There
      · exact (value_has h2 hw t').2 ▸ hc
      · simp [nil t']
    · rintro w ⟨t, hw⟩
      exact ⟨((tell w).1 hw.1).2.2.2.2.2.2.1, (point_has h2 hw t).2.le⟩
    · intro v hv
      obtain ⟨i, h⟩ := at' hv
      exact ⟨⟨(tt _ h v.1 (by simp)).1, (Ft _ h).1.1⟩, ss ▸ (Ft _ h).2.1, fun w hw => ⟨(tt _ h w (by simp [hw])).1, part h hw⟩⟩
    · exact fun w hw => ⟨ts w hw, (F.sigmas.2 w hw).1⟩
    have sum {v i} (h : (v, i) ∈ (names g.layout).tags.zipIdx) (m : ℕ → Vec) (hm : ∀ w ∈ v.2, ∀ c, IsWire y1.plan w.val .K c → (m w.val).Has .K c) :
        (v.2.flatMap fun w => (m w.val).ks).length = allWords g.profile := by
      rw [List.length_flatMap, sum_steps (words g.profile) (words_mono _) _ (fun w : Wire => (m w.val).ks.length) 0 fun w hw =>
        (hm _ (List.fst_mem_of_mem_zipIdx hw) _ ((Ft _ h).2.2 w hw).1).2, (Ft _ h).2.1]
      simp [allWords, words_zero]
    have own : (g.layout.tags.val.flatMap fun v => v.2.val.flatMap fun w => (y1.mem.values w.val).ks) =
        ws'.val.flatMap fun w => (y1.mem.values w.val).ks := by
      rw [flatMap_one _ _ g.me.val (by omega), ← hw]
      rintro ⟨v, i⟩ hv c
      have h : ((v.1, v.2.val), i) ∈ (names g.layout).tags.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (by
        simp only [names, List.getElem?_map]; rw [List.mk_mem_zipIdx_iff_getElem?.1 hv]; rfl)
      exact List.flatMap_eq_nil_iff.2 fun w hw => nil fun t => c ((tt _ h w (by simp [hw])).2.1 t)
    rw [own] at q1
    obtain ⟨⟨g1, g2, g3⟩, -⟩ := ho
    have fit (a : Array U8 32#usize) : FitShare ⟨G, g.me, v1, v2, v3, v8, v9, v10, v11, a, .Run, Array.repeat 64#usize 0#u8⟩ := by
      refine ⟨g1, g2 ▸ me, e1 ▸ ⟨H.s₁.1, H.s₁.2.1⟩, e2 ▸ ⟨H.s₂.1, H.s₂.2.1⟩, ⟨?_, e3 ▸ r2⟩, ?_, ⟨?_, q2⟩, ?_, ?_, q5⟩ <;> dsimp only <;> try rw [g2]
      · have := (value_has h2 Fw ((tt _ mem w (by simp)).2.2 rfl)).2
        rw [← es2] at this
        simpa [elsF, e3] using this
      · have := sum mem y1.mem.values fun w hw c hc => value_has h2 hc ((tt _ mem w (by simp [hw])).2.2 rfl)
        rw [← q1] at this
        simpa [elsK] using this
      · have := flatMap_length (l := g.layout.tags.val) (g := fun v => (y1.mem.points v.1.val).fs) (c := 256) fun v hv => by
          obtain ⟨i, h⟩ := at' hv
          exact (point_has h2 (Ft _ h).1.1 (tt _ h v.1 (by simp)).1).2
        rw [← q3, lt'] at this
        simpa [elsF, mul_comm] using this
      · have := flatMap_length (l := g.layout.tags.val) (g := fun v => v.2.val.flatMap fun w => (y1.mem.points w.val).ks) fun v hv => by
          obtain ⟨i, h⟩ := at' hv
          exact sum h y1.mem.points fun w hw c hc => point_has h2 hc (tt _ h w (by simp [hw])).1
        rw [← q4, lt'] at this
        simpa [elsK] using this
      · have := flatMap_length (l := g.layout.sigmas.val) (g := fun w => (y1.mem.points w.val).fs) (c := 256) fun w hw =>
          (point_has h2 (F.sigmas.2 w hw).1 (ts w hw)).2
        rw [← q6, show g.layout.sigmas.val.length = _ from F.sigmas.1] at this
        simpa [elsF, mul_comm] using this
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Keys.vector_bytes_spec W _ row) fun i3 _ => ?_
    refine spec_bind (put_vectors_spec W _ _ (fit _) (by simp)) fun held eh => ?_
    refine spec_bind (own_key_spec _ _ _ _ (by omega)) fun a2 ha2 => ?_
    refine spec_bind (Pₘ := fun _ => True) (by simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, Setup.each_zero]) fun _ _ => ?_
    rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) g.setup () =
      .ok g.setup.to_slice from rfl, bind_tc_ok]
    refine spec_bind (bind_spec W _ (fit a2) .Run _) fun sh ⟨es, eb⟩ => (spec_ok _).2 ?_
    rw [to_slice_val] at eb
    generalize sh.setup = z at es eb
    subst es
    refine ⟨⟨fit_with (fit a2) .Run z, rfl, rfl, eb⟩, ⟨g1, g2, by rw [hL]; exact g3⟩, ⟨e1 ▸ H.s₁.2.2, e2 ▸ H.s₂.2.2⟩, fun v hv => ?_,
      ⟨by simpa [names, List.flatMap_map] using q3, by simpa [names, List.flatMap_map] using q4, q6⟩, ?_⟩
    · rw [List.mk_mem_zipIdx_iff_getElem?.1 mem] at hv
      cases hv
      exact ⟨e3 ▸ es2, q1⟩
    · rw [ha2, deref_val, eh]; rfl

end Refine.NunatakCores.Keygen
