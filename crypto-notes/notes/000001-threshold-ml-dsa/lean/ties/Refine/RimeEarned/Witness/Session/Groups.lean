import Refine.RimeEarned.Witness.Session.Group
import Refine.RimeEarned.Proof.Groups.Store
/-! # A signer on small groups

Its rests rest on draws from cSHAKE256 itself, which this file does not evaluate. So it does not show that the signer forms a rest. -/
noncomputable section
namespace Refine.RimeEarned.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Plain
set_option maxRecDepth 100000

/-- Row 13, and the bytes of a store: eighteen unlike pair keys, and then ones. -/
def thirteen : Row := rows[6]'(by decide)
def store : Bytes := ((List.range 576).map fun t => .ofNat 256 (t / 32 + 1)) ++ List.replicate 9520 1
def ones : ℕ := (256 ^ 4592 - 1) / 255
theorem store_fit : Groups.Fit thirteen store := by
  have e : Pack.number (store.drop (32 * (thirteen.N + Groups.seeds thirteen))) = ones := by decide +kernel
  have key : ∀ l < 7, (∀ c < 256, ones / 2 ^ (20 * (256 * l + c)) % 2 ^ 20 < prime) ∧ ones / 2 ^ (20 * (256 * l + 0)) % 2 ^ 20 ≠ 0 := by
    decide +kernel
  refine ⟨fun l hl => ?_, by decide +kernel⟩
  simp only [unpacked, bitsToInteger_part, e]
  exact ⟨fun c hc => Int.ofNat_lt.2 ((key l hl).1 c hc), 0, by norm_num, Int.natCast_ne_zero.2 (key l hl).2⟩
variable [rime_earned.Ext]
open Groups in
/-- A store in memory for party 0 that passes the tests on its share, its keys, its tag and its seal. Drawn is not tested. -/
theorem stored {φ : Fns} (C : Computes φ) {x g} (hx : IsGroup x g) (k : g.ρ.kind = .groups) {b : Bytes} (hb : b.length = storeLen g.ρ)
    (fit : Groups.Fit g.ρ b) : ∃ p a, IsSigner p a ∧ a.g = g ∧ ∃ s, p.secret = .Groups s ∧ groups.store.Store.serves s p.g p.i = ok true := by
  obtain ⟨o, -, hc⟩ := spec_imp_exists (class_of_spec hx.row)
  obtain ⟨c, -, hc⟩ := (if_pos k).mp hc
  obtain ⟨-, -, -, small⟩ := spec_imp_exists (size_spec hc)
  have nums := hc.three.nums
  let y : Record := ⟨⟨[], g.ρ, false⟩, Z 262⟩
  have arr (N : Usize) (b : Bytes) (h : b.length = N.val) : ∃ a : Array U8 N, bytes a.val = b := ⟨_, toArray_bytes h⟩
  obtain ⟨z, ez⟩ := arr 64#usize (Z 64) (Z_length _)
  obtain ⟨s, -, hs⟩ := spec_imp_exists (source_new hc z z)
  have es : bytes (toSlice b).val = b := toSlice_bytes (big (by omega))
  obtain ⟨v, -, hv⟩ := spec_imp_exists (body_read hc 0#usize (show 0 < _ by omega) (toSlice b) (by rw [Slice.length, ← bytes_length, es, hb]))
  rw [es] at hv
  rw [ez] at hs
  obtain ⟨title, e1⟩ := arr 64#usize y.name (first_length ..)
  obtain ⟨tag, e2⟩ := arr 32#usize (y.tag 0 (b.take (storeLen g.ρ - 48))) (first_length ..)
  obtain ⟨own, e4⟩ := arr 32#usize (φ.H "own" [bytes x.gid.val, le 2 0, b.take (32 * (g.ρ.N - 1))] 32) (first_length ..)
  obtain ⟨mark, e3⟩ := arr 32#usize (φ.H "held" [bytes x.gid.val, le 2 0, bytes s.sid.val, bytes s.salt.val, bytes own.val,
    g.ρ.record ++ listedOf s.class, g.ρ.record] 32) (first_length ..)
  have S : IsStore φ ⟨x.gid, 0#usize, title, tag, s, v, own, mark⟩ y b :=
    ⟨by rwa [show y.sid = Z 64 from part_Z (by omega), show y.salt = Z 64 from part_Z (by omega)], show 0 < g.ρ.N by omega, hv, e1, e2,
      fit, small, e3, e4⟩
  exact ⟨⟨x, 0#u16, .Groups _⟩, ⟨g, 0, bytes own.val, fun l => φ.H "pair" [bytes x.gid.val, le 2 (min 0 l), le 2 (max 0 l),
    part b (32 * if l < 0 then l else l - 1) 32] 32, (y.held 0 b).form (y.share b)⟩,
    ⟨hx, ⟨rfl, show g.ρ.base ≤ 0 by omega, show 0 < g.ρ.base + g.ρ.N by omega⟩, (spec_ok _).2 rfl,
      fun _ l _ (h2 : _ < g.ρ.base + g.ρ.N) h3 => pair_spec C S l (show _ < g.ρ.N by omega) h3,
      fun set hq hm => form_spec C S hx.row _ rfl rfl set hq hm, store_paired C S hx.row 0#u16 rfl rfl⟩, rfl, _, rfl, by
      obtain ⟨r, e, rfl⟩ := spec_imp_exists (store_serves C S hx.row 0#u16 rfl rfl); exact e⟩
theorem groups_signer {φ : Fns} (C : Computes φ) : ∃ p a, IsSigner p a ∧ a.g.ρ.number = 13 ∧
    ∃ s, p.secret = .Groups s ∧ groups.store.Store.serves s p.g p.i = ok true := by
  obtain ⟨x, hx⟩ := zero_group 13#u8 (ρ := thirteen) rfl (n := 2592) (m := 0) (by decide +kernel) rfl
  obtain ⟨p, a, h, e, s⟩ := stored C hx rfl (b := store) (by decide +kernel) store_fit
  exact ⟨p, a, h, by rw [e]; rfl, s⟩
end Refine.RimeEarned.Witness
