-- Written by elements.py. Do not edit.
import NistP.GoSmall.Words.ElementsMain
import NistP.GoSmall.Words.PlanesSound
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Elements
open Isa
variable {arm : Bool}

/-- STATUS: `element384.scan` gives the entry out of 32. -/
theorem scan384_32_acts : Acts (textOn arm) job.scan384_32.sum (Scans 6 32) :=
  Acts.of checkedOn job.scan384_32.mem fun F hF _ _ _ e ht hi => by
    rw [hF _ code.scan384_32 rfl, e]
    exact scans_sound (g := code.scan384_32) (place := fun i j => i / 4 * 4 * 6 + 4 * j + i % 4) (column := fun a => a % 24 / 4) (by kernel_decide) F ht hi fun _ _ => by omega

/-- STATUS: `element384.scan` gives the entry out of 64. -/
theorem scan384_64_acts : Acts (textOn arm) job.scan384_64.sum (Scans 6 64) :=
  Acts.of checkedOn job.scan384_64.mem fun F hF _ _ _ e ht hi => by
    rw [hF _ code.scan384_64 rfl, e]
    exact scans_sound (g := code.scan384_64) (place := fun i j => i / 4 * 4 * 6 + 4 * j + i % 4) (column := fun a => a % 24 / 4) (by kernel_decide) F ht hi fun _ _ => by omega

/-- STATUS: `element521.scan` gives the entry out of 16. -/
theorem scan521_16_acts : Acts (textOn arm) job.scan521_16.sum (Scans 9 16) :=
  Acts.of checkedOn job.scan521_16.mem fun F hF _ _ _ e ht hi => by
    rw [hF _ code.scan521_16 rfl, e]
    exact scans_sound (g := code.scan521_16) (place := fun i j => i / 4 * 4 * 9 + 4 * j + i % 4) (column := fun a => a % 36 / 4) (by kernel_decide) F ht hi fun _ _ => by omega

/-- STATUS: `element521.scan` gives the entry out of 32. -/
theorem scan521_32_acts : Acts (textOn arm) job.scan521_32.sum (Scans 9 32) :=
  Acts.of checkedOn job.scan521_32.mem fun F hF _ _ _ e ht hi => by
    rw [hF _ code.scan521_32 rfl, e]
    exact scans_sound (g := code.scan521_32) (place := fun i j => i / 4 * 4 * 9 + 4 * j + i % 4) (column := fun a => a % 36 / 4) (by kernel_decide) F ht hi fun _ _ => by omega

/-- STATUS: `element521.scan` gives the entry out of 64. -/
theorem scan521_64_acts : Acts (textOn arm) job.scan521_64.sum (Scans 9 64) :=
  Acts.of checkedOn job.scan521_64.mem fun F hF _ _ _ e ht hi => by
    rw [hF _ code.scan521_64 rfl, e]
    exact scans_sound (g := code.scan521_64) (place := fun i j => i / 4 * 4 * 9 + 4 * j + i % 4) (column := fun a => a % 36 / 4) (by kernel_decide) F ht hi fun _ _ => by omega

/-- STATUS: `element384.pick` gives the entry out of 4, with the sign of the digit. -/
theorem pick384_4_acts : ActsOn (textOn arm) job.pick384_4.sum (Digit 6 4) (Picks 6 4 Negates384) :=
  ActsOn.of checkedOn job.pick384_4.mem fun F hF x hx => by
    have := picks_sound (g := code.pick384_4) (id := code.negate384.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate384 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick384_4_fault rfl]; exact noFault_sound (first := 2 * 6 * 4) (k := 1) (most := 2 * 4 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick384_4 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate384 rfl]; exact negate384_eval F _

/-- STATUS: `element521.pick` gives the entry out of 4, with the sign of the digit. -/
theorem pick521_4_acts : ActsOn (textOn arm) job.pick521_4.sum (Digit 9 4) (Picks 9 4 Negates521) :=
  ActsOn.of checkedOn job.pick521_4.mem fun F hF x hx => by
    have := picks_sound (g := code.pick521_4) (id := code.negate521.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate521 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick521_4_fault rfl]; exact noFault_sound (first := 2 * 9 * 4) (k := 1) (most := 2 * 4 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick521_4 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate521 rfl]; exact negate521_eval F _

/-- STATUS: `element384.pick` gives the entry out of 32, with the sign of the digit. -/
theorem pick384_32_acts : ActsOn (textOn arm) job.pick384_32.sum (Digit 6 32) (Picks 6 32 Negates384) :=
  ActsOn.of checkedOn job.pick384_32.mem fun F hF x hx => by
    have := picks_sound (g := code.pick384_32) (id := code.negate384.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate384 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick384_32_fault rfl]; exact noFault_sound (first := 2 * 6 * 32) (k := 1) (most := 2 * 32 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick384_32 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate384 rfl]; exact negate384_eval F _

/-- STATUS: `element384.pick` gives the entry out of 128, with the sign of the digit. -/
theorem pick384_128_acts : ActsOn (textOn arm) job.pick384_128.sum (Digit 6 128) (Picks 6 128 Negates384) :=
  ActsOn.of checkedOn job.pick384_128.mem fun F hF x hx => by
    have := picks_sound (g := code.pick384_128) (id := code.negate384.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate384 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick384_128_fault rfl]; exact noFault_sound (first := 2 * 6 * 128) (k := 1) (most := 2 * 128 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick384_128 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate384 rfl]; exact negate384_eval F _

/-- STATUS: `element384.pick` gives the entry out of 256, with the sign of the digit. -/
theorem pick384_256_acts : ActsOn (textOn arm) job.pick384_256.sum (Digit 6 256) (Picks 6 256 Negates384) :=
  ActsOn.of checkedOn job.pick384_256.mem fun F hF x hx => by
    have := picks_sound (g := code.pick384_256) (id := code.negate384.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate384 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick384_256_fault rfl]; exact noFault_sound (first := 2 * 6 * 256) (k := 1) (most := 2 * 256 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick384_256 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate384 rfl]; exact negate384_eval F _

/-- STATUS: `element384.pick` gives the entry out of 512, with the sign of the digit. -/
theorem pick384_512_acts : ActsOn (textOn arm) job.pick384_512.sum (Digit 6 512) (Picks 6 512 Negates384) :=
  ActsOn.of checkedOn job.pick384_512.mem fun F hF x hx => by
    have := picks_sound (g := code.pick384_512) (id := code.negate384.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate384 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick384_512_fault rfl]; exact noFault_sound (first := 2 * 6 * 512) (k := 1) (most := 2 * 512 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick384_512 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate384 rfl]; exact negate384_eval F _

/-- STATUS: `element521.pick` gives the entry out of 32, with the sign of the digit. -/
theorem pick521_32_acts : ActsOn (textOn arm) job.pick521_32.sum (Digit 9 32) (Picks 9 32 Negates521) :=
  ActsOn.of checkedOn job.pick521_32.mem fun F hF x hx => by
    have := picks_sound (g := code.pick521_32) (id := code.negate521.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate521 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick521_32_fault rfl]; exact noFault_sound (first := 2 * 9 * 32) (k := 1) (most := 2 * 32 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick521_32 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate521 rfl]; exact negate521_eval F _

/-- STATUS: `element521.pick` gives the entry out of 128, with the sign of the digit. -/
theorem pick521_128_acts : ActsOn (textOn arm) job.pick521_128.sum (Digit 9 128) (Picks 9 128 Negates521) :=
  ActsOn.of checkedOn job.pick521_128.mem fun F hF x hx => by
    have := picks_sound (g := code.pick521_128) (id := code.negate521.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate521 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick521_128_fault rfl]; exact noFault_sound (first := 2 * 9 * 128) (k := 1) (most := 2 * 128 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick521_128 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate521 rfl]; exact negate521_eval F _

/-- STATUS: `element521.pick` gives the entry out of 256, with the sign of the digit. -/
theorem pick521_256_acts : ActsOn (textOn arm) job.pick521_256.sum (Digit 9 256) (Picks 9 256 Negates521) :=
  ActsOn.of checkedOn job.pick521_256.mem fun F hF x hx => by
    have := picks_sound (g := code.pick521_256) (id := code.negate521.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate521 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick521_256_fault rfl]; exact noFault_sound (first := 2 * 9 * 256) (k := 1) (most := 2 * 256 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick521_256 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate521 rfl]; exact negate521_eval F _

/-- STATUS: `element521.pick` gives the entry out of 512, with the sign of the digit. -/
theorem pick521_512_acts : ActsOn (textOn arm) job.pick521_512.sum (Digit 9 512) (Picks 9 512 Negates521) :=
  ActsOn.of checkedOn job.pick521_512.mem fun F hF x hx => by
    have := picks_sound (g := code.pick521_512) (id := code.negate521.id) (t := .nil) (by kernel_decide) F hx
      fun y => by rw [hF _ code.negate521 rfl]; exact List.length_map ..
    refine ⟨fun g e => by cases e; rw [hF _ code.pick521_512_fault rfl]; exact noFault_sound (first := 2 * 9 * 512) (k := 1) (most := 2 * 512 - 1) (by kernel_decide) F fun j hj => by obtain rfl : j = 0 := (by omega); exact Nat.le_sub_one_of_lt hx.2,
      fun _ => ⟨_, (hF _ code.pick521_512 rfl x).trans this, ?_⟩⟩
    simp only [decide_eq_true_eq]; rw [hF _ code.negate521 rfl]; exact negate521_eval F _

def secretSizes : String → List Nat | "384" => [32, 64] | "521" => [16, 32, 64] | _ => []

def publicSizes : String → List Nat | "384" => [4, 32, 128, 256, 512] | "521" => [4, 32, 128, 256, 512] | _ => []

end NistP.GoSmall.Words.Elements
