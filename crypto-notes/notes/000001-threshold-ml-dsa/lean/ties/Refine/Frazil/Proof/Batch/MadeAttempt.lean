import Refine.Frazil.Proof.Batch.MadeScale
/-! # The attempts of a batch -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
variable {p : Profile}

/-- The lengths and ranges of the sources of attempt y. -/
structure Shape (p : Profile) (j τ y : ℕ) (d : draw.OfAttempt) : Prop where
  mask : Sized 1280 q d.mask.val
  packed : Sized (bundles p) q d.packed.val
  u : Sized 256 (m₀ p) d.u.val
  scaled : Sized (ifTwo p 128) (M₀ p) d.scaled.val
  labels : Sized (ifTwo p (52 * (p.f.val + 1))) (M₀ p) d.labels.val
  own : Sized (if (garblers p τ y).testBit j then ifTwo p 52 else 0) (M₀ p) d.own.val
theorem M₀_pos (p : Profile) : 0 < M₀ p := by have := M₀_le p; omega
theorem m₀_pos (p : Profile) : 0 < m₀ p := by have := m₀_le p; omega
theorem shape_of {σ : Source} {τ y : ℕ} {d : draw.OfAttempt} (h : σ.DrewAttempt p τ y d) : Shape p σ.me τ y d :=
  ⟨sized_of (by decide) h.mask, sized_of (by decide) h.packed, sized_of (m₀_pos p) h.u, sized_of (M₀_pos p) h.scaled,
    sized_of (M₀_pos p) h.labels, sized_of (M₀_pos p) h.own⟩
theorem sized_planes {m n count : ℕ} (hm : Degree m) (h1 : 1 ≤ n) {y : ℕ → GR m n} {l : List U64} (h : nats l = planes count y) :
    Sized (m * count) (2 ^ n) l :=
  ⟨by rw [← nats_length, h, planes_length], fun x hx => planes_lt hm h1 y _ (by rw [← h]; exact List.mem_map_of_mem hx)⟩
theorem take_vec {T : Type} (v : alloc.vec.Vec T) :
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) v = ok (v, alloc.vec.Vec.new T) := by
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]

variable [X : Ext]
theorem attempt_spec (W : Words64) (B : batch.Batch) (y : Usize) (out : Made) (h : Loose p) (ho : Admits p B.order)
    (hy : y.val < B.order.attempts.val) (S : Shaped p B.order B.layout) (R : Passed p B.order B.layout B.run) (F : Formed p B)
    {d : draw.OfAttempt} (hd : B.drawn.attempts.val[y.val]? = some d) {j : ℕ} (sh : Shape p j B.order.turn.val y.val d)
    (hout : out.nonces.val.length < 2 ^ 30 ∧ out.attempts.val.length < 2 ^ 30) :
    batch.Batch.attempt B p y out ⦃ B' out' => ∃ d' x z, B' = { B with drawn.attempts := B.drawn.attempts.set y d' } ∧
      out' = { out with nonces := out'.nonces, attempts := out'.attempts } ∧ out'.nonces.val = out.nonces.val ++ [x] ∧
      out'.attempts.val = out.attempts.val ++ [z] ∧ MadeAttempt p B B.run y.val d x z ∧ FitNonce p j B.order.turn.val y.val x ∧
      FitAttempt p z ⦄ := by
  obtain ⟨s1, s2, s3⟩ := slot_of h hy
  have sz := h.sizes
  have rb := ringBits_le p
  have a128 := ho.1
  have bg := big
  obtain ⟨v, hv⟩ : ∃ v, B.x.val.val[y.val % p.slots.val]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by rw [F.1, S.slots.1]; omega)⟩
  have vl := F.2 _ (List.mk_mem_zipIdx_iff_getElem?.2 hv)
  dsimp only [tries] at vl
  have yl := (List.getElem?_eq_some_iff.1 hd).1
  unfold batch.Batch.attempt
  step with small_on h.toTabled as ⟨E, hE⟩
  have em : E.m.val = deg p := hE.2.1
  have dm : Degree E.m.val := em ▸ hE.1
  step as ⟨slot, hslot⟩
  step as ⟨t, ht⟩
  step with in_slot_on B.order.attempts slot h.toTabled (by omega) (by omega) as ⟨c, hc⟩
  rw [hslot] at hc
  apply spec_bind (scale_spec W B y h hy S R hd sh.u sh.scaled)
  rintro _ ⟨u, g, rfl, hu, hg⟩
  step as ⟨xs, exs⟩
  subst xs
  step with at_eq _ slot (hslot ▸ hv) as ⟨a, ea⟩
  subst a
  rw [SeedEngine.Proof.Gr.aget v 0#usize (by simp), bind_tc_ok]
  step with places_spec 0#usize (by simp) as ⟨l0, hl0⟩
  step as ⟨n0, hn0⟩
  step with part_spec (v.val[(0#usize).val]!).deref t c l0 E.m n0 dm (by omega) (by omega) (by have := places_le 0; omega)
    (by rw [em, hl0, hc, Rust.deref_val]; exact vl 0 (by omega)) as ⟨first, h1⟩
  step as ⟨xs, exs⟩
  subst xs
  step with at_eq _ slot (hslot ▸ hv) as ⟨a, ea⟩
  subst a
  rw [SeedEngine.Proof.Gr.aget v 1#usize (by simp), bind_tc_ok]
  step with places_spec 1#usize (by simp) as ⟨l1, hl1⟩
  step as ⟨n1, hn1⟩
  step with part_spec (v.val[(1#usize).val]!).deref t c l1 E.m n1 dm (by omega) (by omega) (by have := places_le 1; omega)
    (by rw [em, hl1, hc, Rust.deref_val]; exact vl 1 (by omega)) as ⟨second, h2⟩
  step with at_mut (B.drawn.attempts.set y { d with u := u, scaled := g }) y (x := { d with u := u, scaled := g })
    (by simp [yl]) as ⟨oa, back, eo, eb⟩
  subst oa back
  simp only [take_vec, bind_tc_ok]
  step as ⟨v6, h6⟩
  step as ⟨v11, h11⟩
  have k1 : nats first.val = planes (places 0) fun i => laneG (deg p) (ringBits p 0)
      (places 0 * tries p B.order (y.val % p.slots.val)) (v.val[0]!).val (places 0 * (y.val / p.slots.val) + i) := by
    revert h1; rw [em, hl0, hn0, hc, ht, Rust.deref_val]; exact id
  have k2 : nats second.val = planes (places 1) fun i => laneG (deg p) (ringBits p 1)
      (places 1 * tries p B.order (y.val % p.slots.val)) (v.val[1]!).val (places 1 * (y.val / p.slots.val) + i) := by
    revert h2; rw [em, hl1, hn1, hc, ht, Rust.deref_val]; exact id
  obtain ⟨l, hl⟩ : ∃ l, B.layout.nonces.val[y.val % p.slots.val]? = some l :=
    ⟨_, List.getElem?_eq_getElem (by rw [S.slots.1]; omega)⟩
  refine ⟨{ d with mask := .new _, packed := .new _, u := .new _, scaled := .new _, labels := .new _, own := .new _ }, _, _, ?_, h6, h11,
    ⟨hslot, fun a ha v' hv' => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, hu, hg⟩, ⟨hslot, fun a ha => ?_, sh.mask, sh.own⟩,
    ⟨sh.packed, sized_of (m₀_pos p) (hu l hl), ?_, by rw [h.late]; exact sh.labels⟩⟩
  · congr 2
    exact alloc.vec.Vec.ext _ _ (by simp)
  · obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact k1
    · exact k2
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact sized_planes h.degree.1 (by omega) k1
    · exact sized_planes h.degree.1 (by omega) k2
  · by_cases c3 : Three p
    · rw [List.getElem?_eq_none (by rw [S.slots.2.2, ifTwo, if_pos c3]; omega)] at hg
      rw [ifTwo, if_pos c3]
      have : g.val = [] := List.map_eq_nil_iff.1 hg
      exact ⟨by simp [this], by simp [this]⟩
    · rw [List.getElem?_eq_getElem (by rw [S.slots.2.2, ifTwo, if_neg c3]; exact hy)] at hg
      rw [ifTwo, if_neg c3]
      rw [Option.elim_some, plusScaled] at hg
      exact sized_of (M₀_pos p) hg

end Refine.Frazil.Batch
