import Refine.SeedEngine.Proof.Numbers
import Refine.SeedEngine.Proof.Draw.Pointed
/-! # The claims on draws -/
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine

theorem drawsAll_holds : DrawsAll := fun W _ _ A L _ _ _ _ u rid hp ho hk ht h =>
  have := Fact.mk L
  Draw.draw_spec W A u rid hp ho hk ht h fun _ C => Num.wide_calls W A C
theorem drawsOutside_holds : DrawsOutside := fun W _ _ A L P _ id hp ho hk ht hc hs h1 h2 hg => by
  have := Fact.mk L
  refine spec_mono (Num.outside_spec W A id hp ho hk ht hc hs h1 h2 hg) fun o h w hw => ?_
  have p : store.Store.point o.store w = .ok o.store.points.val[w.val]! := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (cell_spec o.store.points w (h.points.1 ▸ hw)); exact e
  have v : store.Store.value o.store w = .ok o.store.values.val[w.val]! := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (cell_spec o.store.values w (h.values.1 ▸ hw)); exact e
  have a := Draw.stands_point h hw
  have b := Draw.stands_value h hw
  simp only [draw.Outside.k, draw.Outside.f, draw.Outside.p, draw.Outside.known_k, draw.Outside.known_f, draw.Outside.known_p, p, v, bind_tc_ok]
  exact ⟨fun e => ⟨Num.read_k (e ▸ a), Num.read_k (e ▸ b)⟩, ⟨Num.read_f a, Num.read_f b⟩, fun e => ⟨Num.read_p (e ▸ a), Num.read_p (e ▸ b)⟩,
    fun e => Num.read_large (e ▸ a)⟩
theorem drawsAmong_holds : DrawsAmong := fun W _ _ A L _ _ _ _ u id a b rid hp hk ht h hb hc =>
  have := Fact.mk L
  Draw.draw_among_spec W A u id a b rid hp hk ht h hb (fun _ C => Num.wide_calls W A C) hc
theorem pointed_holds : Pointed := Draw.pointed

end Refine.SeedEngine.Batch.Proof
