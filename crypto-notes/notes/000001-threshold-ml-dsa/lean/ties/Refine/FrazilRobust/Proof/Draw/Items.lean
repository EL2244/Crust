import Refine.FrazilRobust.Proof.Draw.Slot
/-! # The whole draw -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable [X : Ext] {aes : Cipher} {p : Profile}

theorem task_new (R : Sound aes) {k : seed_engine.keys.Keys} (rid : Digest) (G : Good (ofBatch aes k (bytes rid.val)) p) :
    draw.Task.new k p rid ⦃ Ready (ofBatch aes k (bytes rid.val)) p ⦄ := by
  obtain ⟨l2, l9, -⟩ := G.sizes
  have hl := Frazil.Proof.lanes_on G.row.tabled
  have big := usize_big
  unfold draw.Task.new
  refine spec_bind (name_spec rid) fun nm hn => ?_
  refine spec_bind ((Sources.hands G.words X.toSeedEngine aes R.cipher k G.fit).1 nm) fun pc hp => ?_
  refine spec_bind hl fun L eL => ?_
  step
  refine spec_bind hl fun L1 eL1 => ?_
  step as ⟨n, hn'⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec frazil.sources.OverQ => v.val.length = lanes p + 1 ∧
    ∀ s (h : s < v.val.length), WeighsQ k s v.val[s]) ?_ fun v hv => ?_
  · unfold draw.Task.new_loop
    refine index_loop _ (fun g (v : alloc.vec.Vec frazil.sources.OverQ) => v.val.length = g ∧
      ∀ s (h : s < v.val.length), WeighsQ k s v.val[s]) _ _ _ _ (by simp) ⟨rfl, fun s h => absurd h (by simp)⟩ ?_ ?_
    · rintro s it it' v hs nx ⟨lq, pq⟩
      simp only [draw.Task.new_loop.body, nx, bind_tc_ok]
      refine spec_bind (overQ_new (X := X.toFrazil) G.words _ G.fit s (by omega)) fun w hw => ?_
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, lq], fun t ht => ?_⟩
      by_cases c : t < v.val.length
      · simpa [ev, List.getElem_append_left c] using pq t c
      · obtain rfl : t = v.val.length := by simp [ev] at ht; omega
        have hw : WeighsQ k s.val w := hw
        simpa [ev, lq] using hw
    · rintro it it' v nx h
      simp only [draw.Task.new_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hn', eL1] at h⟩
  refine spec_bind inP.1 fun l hl' => ?_
  refine spec_bind (new_spec G.words l (by rw [hl']; decide) (by rw [hl']; decide)) fun y hy => ?_
  rw [places_spec, bind_tc_ok]
  step as ⟨j, hj⟩
  refine spec_bind (fromElem_spec _ _ (cloneArray core.clone.CloneU32 (fun _ => rfl) _) j) fun x hx => ?_
  refine spec_bind hl fun L2 eL2 => spec_bind (overP_new (X := X.toFrazil) G.words _ G.fit) fun o ho => ?_
  rw [hn] at hp; rw [hl'] at hy
  exact (spec_ok _).2 ⟨eL2, hp, hy, hv, ho, by rw [hx, List.length_replicate]; simpa using hj⟩

theorem items_spec : Draws := by
  intro aes R k p rid κ a b hk hp hs h0 hκ hn hy σ
  have G : Good σ p := ⟨R.words, hk.seeded, hp, hs⟩
  have lt (l : List Usize) (h : ∀ y ∈ l, y.val < 2 ^ 20) : ∀ i < (nats l).length, (nats l)[i]! < 2 ^ 20 := fun i hi => by
    rw [nats_at, getElem!_pos l i (by simpa using hi)]; exact h _ (List.getElem_mem _)
  have few : Few (nats a.val) (nats b.val) := ⟨by simpa using hn, lt _ fun y h => hy y (List.mem_append_left _ h),
    lt _ fun y h => hy y (List.mem_append_right _ h)⟩
  have big := usize_big
  unfold draw.items
  refine spec_bind (task_new R rid G) fun t ht => ?_
  refine spec_bind (Pₘ := fun _ => True) (by simp [draw.OfKit.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]) fun z _ => ?_
  refine spec_bind (fromElem_spec _ _ rfl _) fun e he => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun d : alloc.vec.Vec draw.OfAttempt => d.val.length = a.val.length) ?_ fun d hd => ?_
  · unfold draw.items_loop0
    refine index_loop _ (fun g (d : alloc.vec.Vec draw.OfAttempt) => d.val.length = g) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro g it it' d hg nx h1
      have hg : g.val < a.val.length := by simpa using hg
      simp only [draw.items_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, draw.OfAttempt.Insts.CoreDefaultDefault.default,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default]
      step as ⟨v, hv⟩
      exact ⟨_, rfl, by simp [hv, h1]⟩
    · rintro it it' d nx h
      simp only [draw.items_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold draw.items_loop1
  refine index_loop _ (fun s (x : draw.Task × alloc.vec.Vec draw.OfAttempt × zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)) => Ready σ p x.1 ∧
    Filled κ.val s 0 (nats a.val) (DrewAttempt σ p κ.val) x.2.1.val ∧ Filled κ.val s 0 (nats b.val) (DrewKit σ κ.val) x.2.2.val.val) _ _ _ _ (by simp)
    ⟨ht, ⟨by simpa using hd, fun _ _ h => by simp at h⟩, by simp [he], fun _ _ h => by simp at h⟩ ?_ ?_
  · rintro s it it' ⟨t1, d', e'⟩ hs nx ⟨h1, h2, h3⟩
    simp only [draw.items_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, mut_eq, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (slot_new G κ s a b few hs hκ) fun x hx => ?_
    exact spec_bind (slot_spec R rfl G few t1 h1 x hx d'.slice e'.val.slice h2 h3) fun ⟨t2, _, d2, e2⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨t1, d', e'⟩ nx ⟨-, h2, h3⟩
    simp only [draw.items_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2.all h0, h3.all h0⟩

end Refine.FrazilRobust.Proof.Values
