import NistP.GoSmall.Seam.Lagged
import NistP.GoSmall.Seam.Targets
import NistP.GoSmall.Trace.Link.TieNeon
/-! # The inversions, with units that run on the processor -/
namespace NistP.GoSmall.Seam
open Isa Isa.Core Isa.X86 Asm Words
set_option maxRecDepth 100000

theorem loadable : ∀ p ∈ [ifma, avx2, armv8], ∃ env, Loaded env p := fun p hp =>
  (Isa.Witness.realizable_met (p := p) (c := ⟨0, [], [], [], [], .any, []⟩) (by revert p; kernel_decide)).imp fun _ ⟨_, h, _⟩ => h

theorem either {p} (env : Env) {e0} (l0 : Loaded e0 p) : ∃ e, Loaded e p ∧ (Loaded env p → env = e) := by
  by_cases h : Loaded env p
  exacts [⟨env, h, fun _ => rfl⟩, ⟨e0, l0, fun x => absurd x h⟩]

theorem flags {w : W} (h : w ||| 0x3f = 0x1fbf) : ∃ m < 64, w = .ofNat 64 (0x1f80 + m) := by
  have a := congrArg (fun x : BitVec 64 => x >>> 6) (show (w ||| 0x3f : BitVec 64) = 0x1fbf from h)
  simp only [BitVec.ushiftRight_or_distrib] at a
  have b := congrArg BitVec.toNat a
  simp only [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at b
  norm_num at b
  exact ⟨w.toNat % 64, by omega, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)⟩

def Posts (p : Isa.Core.Program) (c : Contract) (n k args : ℕ) (outs : List ℕ) : Prop := k ≤ 8 ∧
  (∀ r ∈ c.regions, r.base = p.data.length ∧ r.hi ≤ 8 * (k + 1 + (args + 1)) ∧ (r.w → r.hi ≤ 8 * k) ∨ ∃ i < 1, r.base = p.data.length + 1 + i ∧ r.hi ≤ 8 * n) ∧
  ((Place.reg 4, Val.ptr p.data.length (.ofNat 64 (8 * k + 8))) ∈ c.post ∧ (Place.reg 5, Val.inp n) ∈ c.post ∧ (Place.reg Loc.mxcsr, Val.c 0x1fbf) ∈ c.post ∧
    ∀ r < 16, ∀ l < 8, 2 ≤ l → (Place.reg (Loc.v r l), Val.c 0) ∈ c.post) ∧
  (∀ i < n, ∃ r ∈ c.regions, r.base = p.data.length + 1 ∧ r.lo ≤ 8 * i ∧ 8 * i + 8 ≤ r.hi) ∧
  ∀ i < n, if i ∈ outs then (Place.cell (p.data.length + 1) i, Val.out (outs.idxOf i)) ∈ c.post else ∀ e ∈ c.post, e.1 ≠ .cell (p.data.length + 1) i
set_option synthInstance.maxSize 1024 in
instance {p c n k args outs} : Decidable (Posts p c n k args outs) := by unfold Posts; infer_instance

theorem Divides.of {p c c' n k mx args outs} {nums : List ℕ} (h : Posts p c' n k args outs) (a : nums.length = args) (r : c.regions = c'.regions) (q : c.post = c'.post) (al : c.aligns = [])
    (pre : c.pre = [(.reg 4, .ptr p.data.length (.ofNat 64 (8 * k))), (.reg Loc.mxcsr, .c (.ofNat 64 mx)), (.cell p.data.length (k + 1), .ptr (p.data.length + 1) 0)] ++
      nums.zipIdx.map (fun e => (.cell p.data.length (k + 2 + e.2), .c (.ofNat 64 e.1))) ++
      ((List.range n).map (Place.cell (p.data.length + 1)) ++ [Place.reg 5, .cell p.data.length k]).zipIdx.map fun e => (e.1, .inp e.2))
    (exit : c.exit = .inp (n + 1)) : Divides p c n k mx nums outs :=
  ⟨h.1, r ▸ a ▸ h.2.1, al, pre, exit, q ▸ h.2.2.1, r ▸ h.2.2.2.1, q ▸ h.2.2.2.2⟩

theorem ifma_acts {b X} (S : Serving (amd64 b) Ifma.package X) : ∀ v ∈ Ifma.moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)],
    ActsWith Ifma.text X (Modulus.unitsCall (f.1 ++ v.1)) (Modulus.Inverse v.2.1 v.2.2) := fun v hv f hf => by
  obtain ⟨env, S⟩ := S
  obtain ⟨e0, l0⟩ := loadable ifma (by simp)
  have fd : ∀ x ∈ ["divide", "update"], (amd64 b).texts.find? (fun p => (p.labels.lookup ("Lgo_" ++ String.toLower x)).isSome) = some ifma := fun x hx => by
    have : ∀ x ∈ ["divide", "update"], (ifma.labels.lookup ("Lgo_" ++ String.toLower x)).isSome = true := by decide +kernel
    have := this x hx
    exact List.find?_cons_of_pos this
  have low : "Lgo_" ++ "divide".toLower = "Lgo_divide" ∧ "Lgo_" ++ "update".toLower = "Lgo_update" := by decide +kernel
  have Sd : Serves false (env "divide") _ X "divide" _ := S Ifma.«divide» (by simp [Ifma.package]) rfl _ (fd _ (.head _))
  have Su : Serves false (env "update") _ X "update" _ := S Ifma.«update» (by simp [Ifma.package]) rfl _ (fd _ (.tail _ (.head _)))
  obtain ⟨ed, ld, xd⟩ := either (env "divide") l0
  obtain ⟨eu, lu, xu⟩ := either (env "update") l0
  obtain ⟨e, he, d⟩ := divide_ok ld
  obtain ⟨e', he', u⟩ := update_ok lu
  choose! divide d d' using d
  choose! update u u' using u
  have far : ∀ x ∈ ["divide", "update"], Ifma.text.funcs.lookup x = none := by rw [Ifma.text_eq]; decide +kernel
  have pd : ∀ N ∈ [22, 29], ∀ b, Posts ifma (divideCall ifma.data.length 0 0 N b) 105 4 2 (List.range 48 ++ List.range' 96 8) := by decide +kernel
  have pu : ∀ l ∈ [0, 2 ^ 47], Posts ifma (updateCall ifma.data.length 0 0 l) 105 3 1 (List.range 48) := by decide +kernel
  refine (Ifma.served d' u' v hv f hf).2.2.2 X fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  · refine one_object (far _ (by simp)) (by decide +kernel) (fun _ => .cons (show x < _ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) .nil) Su (by simp [Ifma.after]) fun σ w A kept changed E hA own ho stored loaded hs => ?_
    obtain ⟨m, hm, mx⟩ := flags (E.mxcsr rfl)
    obtain ⟨σ', r, res⟩ := division (c := updateCall ifma.data.length e' (0x1f80 + m) x) (.of (pu x hx) rfl rfl rfl rfl rfl rfl) (by rw [xu E.loaded]; exact u x hx m hm) E hA (by rw [low.2]; exact he') mx w ho hs
    refine ⟨σ', r, fun i hi => ?_⟩
    rw [res i hi]
    simp only [Ifma.after, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    interval_cases i <;> rfl
  · refine one_object (nums := [x, f.2.toNat]) (far _ (by simp)) (by decide +kernel) (fun _ => .cons (show x < _ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) (.cons (show _ < _ by cases f.2 <;> decide) .nil)) Sd (by simp [Ifma.after]) fun σ w A kept changed E hA own ho stored loaded hs => ?_
    obtain ⟨m, hm, mx⟩ := flags (E.mxcsr rfl)
    obtain ⟨σ', r, res⟩ := division (c := divideCall ifma.data.length e (0x1f80 + m) x f.2) (.of (pd x hx f.2) rfl rfl rfl rfl rfl rfl) (by rw [xd E.loaded]; exact d x hx f.2 m hm) E hA (by rw [low.1]; exact he) mx w ho hs
    refine ⟨σ', r, fun i hi => ?_⟩
    rw [res i hi]
    simp only [Ifma.after, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    interval_cases i <;> rfl

theorem avx2_acts {b X} (S : Serving (amd64 b) Avx2.package X) : ∀ v ∈ Avx2.moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)],
    ActsWith Avx2.text X (Modulus.unitsCall (f.1 ++ v.1)) (Modulus.Inverse v.2.1 v.2.2) := fun v hv f hf => by
  obtain ⟨env, S⟩ := S
  obtain ⟨e0, l0⟩ := loadable avx2 (by simp)
  have fd : ∀ x ∈ ["divide30", "update30"], (amd64 b).texts.find? (fun p => (p.labels.lookup ("Lgo_" ++ String.toLower x)).isSome) = some avx2 := fun x hx => by
    have : ∀ x ∈ ["divide30", "update30"], (ifma.labels.lookup ("Lgo_" ++ String.toLower x)).isSome = false ∧ (avx2.labels.lookup ("Lgo_" ++ String.toLower x)).isSome = true := by decide +kernel
    have := this x hx
    exact (List.find?_cons_of_neg (a := ifma) (Bool.eq_false_iff.1 this.1)).trans (List.find?_cons_of_pos (a := avx2) this.2)
  have low : "Lgo_" ++ "divide30".toLower = "Lgo_divide30" ∧ "Lgo_" ++ "update30".toLower = "Lgo_update30" := by decide +kernel
  have Sd : Serves false (env "divide30") _ X "divide30" _ := S Avx2.«divide30» (by simp [Avx2.package]) rfl _ (fd _ (.head _))
  have Su : Serves false (env "update30") _ X "update30" _ := S Avx2.«update30» (by simp [Avx2.package]) rfl _ (fd _ (.tail _ (.head _)))
  obtain ⟨ed, ld, xd⟩ := either (env "divide30") l0
  obtain ⟨eu, lu, xu⟩ := either (env "update30") l0
  obtain ⟨e, he, d⟩ := divide30_ok ld
  obtain ⟨e', he', u⟩ := update30_ok lu
  choose! divide d d' using d
  choose! update u u' using u
  have far : ∀ x ∈ ["divide30", "update30"], Avx2.text.funcs.lookup x = none := by rw [Avx2.text_eq]; decide +kernel
  have pd : ∀ N ∈ [43, 58], ∀ b, Posts avx2 (divide30Call avx2.data.length 0 0 N b) 168 4 2 (List.range 80 ++ List.range' 156 8) := by decide +kernel
  have pu : ∀ l ∈ [0, 2 ^ 29], Posts avx2 (update30Call avx2.data.length 0 0 l) 168 3 1 (List.range 80) := by decide +kernel
  refine (Avx2.served d' u' v hv f hf).2.2.2 X fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  · refine one_object (far _ (by simp)) (by decide +kernel) (fun _ => .cons (show x < _ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) .nil) Su (by simp [Avx2.after]) fun σ w A kept changed E hA own ho stored loaded hs => ?_
    obtain ⟨m, hm, mx⟩ := flags (E.mxcsr rfl)
    obtain ⟨σ', r, res⟩ := division (c := update30Call avx2.data.length e' (0x1f80 + m) x) (.of (pu x hx) rfl rfl rfl rfl rfl rfl) (by rw [xu E.loaded]; exact u x hx m hm) E hA (by rw [low.2]; exact he') mx w ho hs
    refine ⟨σ', r, fun i hi => ?_⟩
    rw [res i hi]
    simp only [Avx2.after, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    interval_cases i <;> rfl
  · refine one_object (nums := [x, f.2.toNat]) (far _ (by simp)) (by decide +kernel) (fun _ => .cons (show x < _ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) (.cons (show _ < _ by cases f.2 <;> decide) .nil)) Sd (by simp [Avx2.after]) fun σ w A kept changed E hA own ho stored loaded hs => ?_
    obtain ⟨m, hm, mx⟩ := flags (E.mxcsr rfl)
    obtain ⟨σ', r, res⟩ := division (c := divide30Call avx2.data.length e (0x1f80 + m) x f.2) (.of (pd x hx f.2) rfl rfl rfl rfl rfl rfl) (by rw [xd E.loaded]; exact d x hx f.2 m hm) E hA (by rw [low.1]; exact he) mx w ho hs
    refine ⟨σ', r, fun i hi => ?_⟩
    rw [res i hi]
    simp only [Avx2.after, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    interval_cases i <;> rfl

theorem neon_acts {b X} (S : Serving (arm64 b) Neon.package X) : ∀ v ∈ Neon.moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)],
    ActsWith Neon.text X (Modulus.unitsCall (f.1 ++ v.1)) (Modulus.Inverse v.2.1 v.2.2) := fun v hv f hf => by
  obtain ⟨env, S⟩ := S
  obtain ⟨e0, l0⟩ := loadable armv8 (by simp)
  have low : "Lgo_" ++ "divideNEON".toLower = "Lgo_divideneon" := by decide +kernel
  obtain ⟨ed, ld, xd⟩ := either (env "divideNEON") l0
  obtain ⟨e, he, d⟩ := divideNEON_ok ld
  have Sd := S Neon.«divideNEON» (by simp [Neon.package]) rfl armv8 (by show List.find? _ (armv8 :: _) = _; rw [List.find?_cons_of_pos]; show (armv8.labels.lookup ("Lgo_" ++ "divideNEON".toLower)).isSome = true; rw [low, he]; rfl)
  choose! divide d d' using d
  have far : ∀ b, Neon.text.funcs.lookup (Neon.lagCall 0 b).name = none := by rw [Neon.text_eq]; decide +kernel
  refine (Neon.served d' v hv f hf).2.2.2 X fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  exact lag_acts (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) (far f.2) (low ▸ he) Sd fun l => xd l ▸ d x hx f.2

end NistP.GoSmall.Seam
