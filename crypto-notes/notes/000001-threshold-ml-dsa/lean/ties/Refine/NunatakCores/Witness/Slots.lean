import Refine.NunatakCores.Witness.Batch
/-! # A holder joins a batch on slots -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.NunatakCores.Witness Refine.SeedEngine.Batch.Proof

/-- Three of seven in the exact form, on three slots, with one block. -/
def onSlots : profile.Profile := ⟨.Exact, 7#usize, 2#usize, 1#usize, 20#usize, 15#usize, 14#usize, 0#usize,
  Array.make 4#usize [288#usize, 1#usize, 18#usize, 1#usize], 3#usize, 0#usize, false⟩
theorem onSlots_row : Row onSlots := ⟨by simp [onSlots, table, constants, nats], by simp [onSlots, Nat.choose], by simp [onSlots], by simp [onSlots],
  by simp [onSlots]⟩
/-- One attempt of holders 0, 1 and 2, with a new nonce and a new block. -/
def slotOrder : items.Order := ⟨7#u32, 0#u32, one (copies 2 none (by omega))⟩
theorem accepts_slots {t} (h : Serves t onSlots) : Accepts onSlots t 127#u32 slotOrder :=
  ⟨onSlots_row, h, by simp [attempts, slotOrder, one_val],
    ⟨by show (members 7).card = 3; decide +kernel, by show (members 127).card = 7; decide +kernel, by show members 7 ⊆ members 127; decide +kernel,
      by show 127 < 2 ^ 7; omega⟩, by simp [slotOrder, one_val, copies_val, onSlots]⟩
theorem slot_new : carries slotOrder = [[false, false]] := by simp [carries, slotOrder, one_val, copies_val]

/-- **Holder 0 of seven joins a batch on three slots.** -/
theorem joins_on_slots (W : Words64) (aes : Cipher) : ∃ sh b y, sh.group.profile.slots.val = 3 ∧ FitShare sh ∧ Prepares sh b y ∧ Reaches aes sh y := by
  obtain ⟨sh, k, hs, hk, ⟨⟨sv, -, me, on⟩, -⟩, hp, hj, -⟩ := share onSlots onSlots_row 0#usize (by decide)
  have big := @usize_big
  let s : seed_engine.name.Salt := ⟨sh.group.kid, k.«name», zero64, none⟩
  let q : seed_engine.name.Request := ⟨s.kid, k.«name», 127#u32, 0#u32, .new U8, copies 7 zero64 (by omega)⟩
  obtain ⟨⟨l, P⟩, e⟩ := Pass.new_passes W (accepts_slots (hp ▸ sv)) (by simp [attempts, slotOrder, one_val])
  obtain ⟨l', e', h⟩ := laid W onSlots k.terms 127#u32 slotOrder (by simp [attempts, slotOrder, one_val])
  obtain rfl : l' = .Ok (l, P) := by rw [e] at e'; exact (by simpa using e' : _ = l').symm
  obtain ⟨tm, L, -, -, ga⟩ := h l P rfl
  rw [hp] at on
  have plain : k.«seal» = none := by simpa [onSlots] using on.symm
  have tg : targets q = members 127 := by ext i; simp [targets, q, members_zero]
  have k0 : k.me.val = 0 := by rw [me, hj]; rfl
  have A : Admits q k s := by
    refine ⟨⟨rfl, rfl, rfl, by simp [q, members_zero], fun i a => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [tg] at a; rw [sv.1, hp]; revert i; decide +kernel
    · rw [tg, k0]; decide +kernel
    · rw [sv.2.1, hp]; show 5 ≤ (members 127).card; decide +kernel
    · rw [tg]; simp only [q, copies_val, List.length_replicate]; decide +kernel
    · rw [Refine.SeedEngine.place, k0]; simp [q, s, copies_val]
  have st : ∃ a, start sh k s q slotOrder [] (bytes (Array.repeat 48#usize 0#u8).val) (.Ok (l, P)) = .ok a := by
    unfold start
    dsimp only
    rw [if_neg, if_neg, Batch.start, if_pos ⟨A, tm, L.accepts.2.2.1, L.accepts.2.2.2, by simp [printOf, saltPrint, plain, s], ga k on⟩]
    · have c : ¬ (slotOrder.signers.val.testBit sh.me.val ∧ sh.group.profile.form = .Coarse) := by rw [hp]; simp [onSlots]
      simp only [c, if_false]
      exact ⟨_, rfl⟩
    · simp [tally, slot_new, entries, q, s, me]
    · rintro ⟨a, ha, i, hi, n, -⟩
      obtain rfl : a = 0 := by simpa [attempts, slotOrder, one_val] using ha
      rw [hp] at hi
      have : i = 0 ∨ i = 1 := by simp [onSlots] at hi; omega
      rcases this with rfl | rfl <;> simp [origins, slot_new, isNew_origin] at n
  obtain ⟨⟨y, out⟩, st⟩ := st
  obtain ⟨r, -, l', e', m⟩ := spec_imp_exists (starts_holds W sh k s q slotOrder (.from [] (by simp)) (.from [] (by simp)) (Array.repeat 48#usize 0#u8)
    hk (by simp [q]) (by simp [attempts, slotOrder, one_val]) (by simp) (by simp))
  obtain rfl : l' = .Ok (l, P) := by rw [hp, e] at e'; exact (by simpa using e' : _ = l').symm
  simp only [Slice.from_val, List.filterMap_nil, st] at m
  cases r with
  | Err _ => exact m.elim
  | Ok a => exact ⟨sh, a.1, y, by rw [hp]; rfl, hs, m.1, .start k s q slotOrder [] _ _ y out hk (by simp [q]) (by simp [attempts, slotOrder, one_val]) (by simp)
      (hp ▸ e) st⟩

end Refine.NunatakCores.Prep
