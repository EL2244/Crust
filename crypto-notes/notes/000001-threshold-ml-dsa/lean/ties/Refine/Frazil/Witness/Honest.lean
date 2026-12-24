import Refine.Frazil.Witness.Keys
import Refine.Frazil.Proof.Honest.Base
/-! # Holders on dealt keys, and a team of signers -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Honest
open Refine.SeedEngine.Witness (zeroKeys)
open seed_engine.keys (Keys)

theorem zero_keys (n : ℕ) (h : n ≤ Usize.max) : keyList (zeroKeys n h) = List.replicate n (List.replicate 32 0) := by
  simp [keyList, zeroKeys, bytes]
  exact .inr rfl
theorem zero_at (n : ℕ) (h : n ≤ Usize.max) {i : ℕ} (hi : i < n) : (keyList (zeroKeys n h))[i]! = List.replicate 32 0 := by
  rw [zero_keys]; simp [hi]
/-- Keys of zeros for holder j. -/
theorem zero_fit (t : seed_engine.keys.Terms) (h : Valid t) (j : ℕ) (hj : j < t.n.val) : ∃ k : Keys, Fit k ∧ k.terms = t ∧
    k.«name» = Array.repeat 64#usize 0#u8 ∧ k.me.val = j ∧ keyList k.seeds = List.replicate k.sets.val.length (List.replicate 32 0) ∧
    ∀ l < t.n.val, (keyList k.pairs)[l]! = List.replicate 32 0 := by
  have big := @usize_big
  have hn := h.2.2.1
  obtain ⟨k, fit, e1, e2⟩ := SeedEngine.Witness.fits t h (.ofNatCore j (by scalar_tac)) (by simpa using hj)
  have me : k.me.val = j := by rw [e2]; simp
  have b : t.n.val ≤ Usize.max := by omega
  let z := Array.repeat 64#usize 0#u8
  refine ⟨{ k with «name» := z, pairs := zeroKeys t.n.val b, seeds := zeroKeys _ k.sets.property, origin := .Run, salt := z },
    ⟨fit.valid, fit.me, by simp [zeroKeys, e1], zero_at _ b (me ▸ hj), fit.sets, by simp [zeroKeys], fit.crews, fit.covers, fit.tag,
      by simp [NameFits, bytes, z]; rfl, fit.plain⟩,
    e1, rfl, me, zero_keys _ k.sets.property, fun l hl => zero_at _ b hl⟩

/-- **On all valid terms** some keys are dealt. -/
theorem dealt_met (t : seed_engine.keys.Terms) (h : Valid t) : ∃ all k, Dealt all k ∧ all.terms = t := by
  have big := @usize_big
  have hn := h.2.2.1
  have p : 2 ^ t.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
  have l : (sets t.n.val t.f.val 0).length ≤ 2 ^ t.n.val := (List.length_filter_le ..).trans (by simp)
  obtain ⟨s, -, hs⟩ := spec_imp_exists (words_spec .U32 (sets t.n.val t.f.val 0) (by omega) fun x hx => by
    have := (mem_sets.1 hx).1
    show _ < 2 ^ 32
    omega)
  choose k hk using zero_fit t h
  have h0 : 0 < t.n.val := by have := h.2.1; omega
  let key (j : ℕ) : Keys := if c : j < t.n.val then k j c else k 0 h0
  have e : ∀ j (c : j < t.n.val), key j = k j c := fun j c => dif_pos c
  refine ⟨⟨t, 0#usize, Array.repeat 64#usize 0#u8, .new _, s, zeroKeys _ s.property, .new _, .new _, (k 0 h0).tag, .Run, (k 0 h0).salt, none⟩, key, ⟨hs, fun j hj => ?_, fun j hj l hl => ?_⟩, rfl⟩
  · obtain ⟨fit, a, b, c, d, -⟩ := hk j hj
    rw [e j hj]
    refine ⟨fit, a, b, c, fun x hx => ?_⟩
    rw [d] at hx
    obtain ⟨U, y⟩ := x
    have hU := (List.of_mem_zip hx).1
    rw [fit.sets, a, mem_sets] at hU
    have m : U ∈ nats s.val := by rw [hs, mem_sets]; exact ⟨hU.1, hU.2.1, Nat.and_zero _⟩
    rw [List.eq_of_mem_replicate (List.of_mem_zip hx).2, zero_keys]
    show _ ∈ (nats s.val).zip _
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have hi' : i < s.val.length := by simpa [nats] using hi
    exact List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip, List.length_replicate]; omega, by simp only [List.getElem_zip, List.getElem_replicate]⟩
  · rw [e j hj, e l hl, (hk j hj).2.2.2.2.2 l hl, (hk l hl).2.2.2.2.2 j hj]

/-- **Under each row** the first T holders form a team. -/
theorem team_met [X : Ext] (W : Words64) (p : profile.Profile) (h : Listed p) : ∃ g all S s d o, Team g all S s d o ∧ g.profile = p := by
  have sz := h.sizes
  obtain ⟨all, k, dealt, terms⟩ := dealt_met _ (valid h (Array.repeat 64#usize 0#u8))
  obtain ⟨sh, k₀, -, -, -, row, -⟩ := shares_met W p h 0#usize (by simp; omega)
  let word (j : ℕ) : Usize := if c : j < 32 then .ofNatCore j (by scalar_tac) else 0#usize
  have lt : 2 ^ p.t.val - 1 < 2 ^ p.n.val :=
    (Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) sz.2.2.2.1)
  refine ⟨sh.group, all, 2 ^ p.t.val - 1, fun j => ⟨{ sh with me := word j }, k j, ⟨.new _⟩, ⟨.new _⟩, ⟨.new _⟩, none, (0#u64, 0#u64), none⟩, [],
    fun _ => ⟨([], 0), [], 2 ^ p.t.val - 1, [], [], [], 0, [], [], [], [], [], [], false, 0, false, []⟩,
    ⟨⟨row ▸ h, by rw [terms, row]; exact ⟨rfl, rfl, rfl⟩⟩, dealt, ⟨?_, row ▸ lt⟩, fun j hj => ⟨rfl, ?_, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩, row⟩
  · have := rising_everyone (p := { p with n := p.t }) (by show p.t.val ≤ 32; omega)
    rw [row, show 2 ^ p.t.val - 1 = everyone { p with n := p.t } from rfl, this, List.length_range]
  · have := (SeedEngine.Proof.mem_members.1 hj).1
    simp [word, this]

end Refine.Frazil.Witness
