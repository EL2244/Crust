import Signer.MasksD
/-! The table of the points that depend on ξ, ρ' and K. -/
namespace MlDsa.Signer.Sd.Mk
open Skel Skel.Q Skel.Dist Classical
open Problems (Y bytesOf draws tab unifNat)
open Problems.PF (E_one)
open Orc (octets chunk)
variable {P : Type}

theorem iid_point {α : Type} [DecidableEq α] (d : Dist α) {p : Rat} (h0 : 0 ≤ p) (hp : ∀ x, d.E (fun s => if x = s then 1 else 0) ≤ p) :
    ∀ (n : Nat) (w : List α), (iid d n).E (fun l => if w = l then 1 else 0) ≤ p ^ n
  | 0, w => by
    rw [iid, E_pure, Rat.pow_zero]
    split <;> decide
  | n + 1, [] => by
    simp only [iid, E_bind, E_map, reduceCtorEq, if_false, E_zero]
    exact Rat.pow_nonneg h0
  | n + 1, x :: w => by
    simp only [iid, E_bind, E_map]
    have a : ∀ s, (iid d n).E (fun l => if x :: w = s :: l then 1 else 0) ≤ (if x = s then 1 else 0) * p ^ n := fun s => by
      by_cases c : x = s
      · rw [if_pos c, Rat.one_mul]
        exact Rat.le_trans (le_of_eq' (E_congr _ fun l => by simp [c])) (iid_point d h0 hp n w)
      · rw [if_neg c, Rat.zero_mul]
        exact le_of_eq' ((E_congr _ fun l => by simp [c]).trans (E_zero _))
    refine Rat.le_trans (E_mono _ a) ?_
    rw [E_mul_right, Rat.pow_succ, Rat.mul_comm (p ^ n)]
    exact Rat.mul_le_mul_of_nonneg_right (hp x) (Rat.pow_nonneg h0)
theorem octets_point (n : Nat) (w : Bytes) : (octets n).E (fun b => if w = b then 1 else 0) ≤ (1 / 256) ^ n := by
  refine iid_point _ (by decide +kernel) (fun x => ?_) n w
  rw [unifNat, E_unif, List.length_range]
  by_cases c : x ∈ List.range 256
  · rw [lsum_ite_eq List.nodup_range c fun _ => 1]; decide +kernel
  · rw [lsum_congr (g := fun _ => 0) fun s hs => if_neg fun (e : x = s) => c (e ▸ hs), lsum_zero]; decide +kernel

/-- ξ, ρ' and K; the bytes of ρ, the streams of ExpandS and the seeds of the calls. -/
abbrev Hidden := Bytes × Bytes × Bytes
abbrev Visible (P : Type) := Bytes × (Nat → Bytes) × (P → Y)
def hidLaw : Dist Hidden := (octets 32).bind fun ξ => (octets 64).bind fun b => (octets 32).map fun K => (ξ, b, K)
noncomputable def visLaw (u : List P) : Dist (Visible P) :=
  (octets 32).bind fun a => (draws (octets 512) [] 15).bind fun W => (seedLaw u).map fun Φ => (a, W, Φ)
def tbl1 (ξ x : Bytes) : Table XQ Y := (List.range 2).map fun i => ((.shake256, ξ ++ [8, 7], i), chunk x i)
def tbl2 (b : Bytes) (W : Nat → Bytes) : Table XQ Y :=
  (List.range 15).flatMap fun r => (List.range 8).map fun i => ((.shake256, b ++ [r, 0], i), chunk (W r) i)
def tbl3 (enc : P → Bytes) (u : List P) (K : Bytes) (Φ : P → Y) : Table XQ Y := u.flatMap fun p => [(hpt (K ++ enc p), Φ p)]
def tblB (enc : P → Bytes) (u : List P) (c : Hidden) (d : Visible P) : Table XQ Y :=
  tbl1 c.1 (d.1 ++ (c.2.1 ++ c.2.2)) ++ (tbl2 c.2.1 d.2.1 ++ tbl3 enc u c.2.2 d.2.2)
variable {enc : P → Bytes} {u : List P} {c : Hidden} {d : Visible P}
theorem mem_tblB {e} : e ∈ tblB enc u c d ↔
    (∃ i, i < 2 ∧ (((.shake256, c.1 ++ [8, 7], i) : XQ), chunk (d.1 ++ (c.2.1 ++ c.2.2)) i) = e) ∨
    (∃ r, r < 15 ∧ ∃ i, i < 8 ∧ (((.shake256, c.2.1 ++ [r, 0], i) : XQ), chunk (d.2.1 r) i) = e) ∨
    ∃ p ∈ u, e = (hpt (c.2.2 ++ enc p), d.2.2 p) := by
  simp only [tblB, tbl1, tbl2, tbl3, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton]
theorem hid_supp (h : hidLaw.Supp c) : (octets 32).Supp c.1 ∧ (octets 64).Supp c.2.1 ∧ (octets 32).Supp c.2.2 := by
  obtain ⟨ξ, a, h⟩ := supp_bind h
  obtain ⟨b, a', h⟩ := supp_bind h
  obtain ⟨K, a'', rfl⟩ := supp_map h
  exact ⟨a, a', a''⟩
theorem hid_mass : hidLaw.mass = 1 := by
  simp only [Dist.mass, hidLaw, E_bind, E_map, E_one (Orc.octets_mass _)]
theorem vis_mass (u : List P) : (visLaw u).mass = 1 := by
  simp only [Dist.mass, visLaw, E_bind, E_map, E_one (Orc.octets_mass _), E_one (seed_mass u),
    E_one (Problems.PF.draws_mass (Orc.octets_mass 512) [] 15)]

theorem same_entry {α β : Type} {p p' x : α} {v v' y y' : β} (e : (p, v) = (x, y)) (e' : (p', v') = (x, y')) (h : p' = p → v' = v) :
    y' = y := by
  cases e; cases e'; exact h rfl
theorem tblB_one (inj : ∀ p p', enc p = enc p' → p = p') (long : ∀ p, 96 ≤ (enc p).length) (l1 : c.1.length = 32)
    (l2 : c.2.1.length = 64) (l3 : c.2.2.length = 32) {x : XQ} {y y' : Y} (m : (x, y) ∈ tblB enc u c d) (m' : (x, y') ∈ tblB enc u c d) :
    y' = y := by
  have len : ∀ {a b : Bytes} {i j : Nat}, ((Dom.shake256, a, i) : XQ) = (.shake256, b, j) → a.length = b.length :=
    fun z => congrArg (fun p : XQ => p.2.1.length) z
  rcases mem_tblB.1 m with ⟨i, _, e⟩ | ⟨r, _, i, _, e⟩ | ⟨p, _, e⟩ <;>
    rcases mem_tblB.1 m' with ⟨i', _, e'⟩ | ⟨r', _, i', _, e'⟩ | ⟨p', _, e'⟩
  · exact same_entry e e' fun z => by rw [show i' = i from congrArg (·.2.2) z]
  · exact same_entry e e' fun z => by have := len z; simp at this; omega
  · exact same_entry e e'.symm fun z => by have := len z; have := long p'; simp at *; omega
  · exact same_entry e e' fun z => by have := len z; simp at this; omega
  · exact same_entry e e' fun z => by
      have a : [r', 0] = [r, 0] := List.append_cancel_left (congrArg (·.2.1) z : c.2.1 ++ [r', 0] = c.2.1 ++ [r, 0])
      rw [show i' = i from congrArg (·.2.2) z, (List.cons.inj a).1]
  · exact same_entry e e'.symm fun z => by have := len z; have := long p'; simp at *; omega
  · exact same_entry e.symm e' fun z => by have := len z; have := long p; simp at *; omega
  · exact same_entry e.symm e' fun z => by have := len z; have := long p; simp at *; omega
  · exact same_entry e.symm e'.symm fun z => by
      rw [inj _ _ (List.append_cancel_left (congrArg (·.2.1) z : c.2.2 ++ enc p' = c.2.2 ++ enc p))]

theorem hid_point (long : ∀ p, 96 ≤ (enc p).length) (d : Visible P) (x : XQ) :
    hidLaw.Pr (fun c => (look (tblB enc u c d) x).isSome) ≤ 1 / 2 ^ 256 := by
  have hit : ∀ c, hidLaw.Supp c → ∀ y, look (tblB enc u c d) x = some y → (x.2.1.length = 34 ∧ x.2.1.take 32 = c.1) ∨
      (x.2.1.length = 66 ∧ x.2.1.take 64 = c.2.1) ∨ (128 ≤ x.2.1.length ∧ x.2.1.take 32 = c.2.2) := fun c hc y e => by
    obtain ⟨a, b, k⟩ := hid_supp hc
    have l1 := (Orc.octets_supp a).1
    have l2 := (Orc.octets_supp b).1
    have l3 := (Orc.octets_supp k).1
    rcases mem_tblB.1 (look_in e) with ⟨i, _, z⟩ | ⟨r, _, i, _, z⟩ | ⟨p, _, z⟩
    · rw [← show c.1 ++ [8, 7] = x.2.1 from congrArg (·.1.2.1) z]
      exact .inl ⟨by simp [l1], List.take_left' l1⟩
    · rw [← show c.2.1 ++ [r, 0] = x.2.1 from congrArg (·.1.2.1) z]
      exact .inr (.inl ⟨by simp [l2], List.take_left' l2⟩)
    · rw [show x.2.1 = c.2.2 ++ enc p from congrArg (·.1.2.1) z]
      exact .inr (.inr ⟨by have := long p; rw [List.length_append]; omega, List.take_left' l3⟩)
  have bound : ∀ (w : Bytes) (f : Hidden → Bytes), (∀ c, hidLaw.Supp c → ∀ y, look (tblB enc u c d) x = some y → w = f c) →
      hidLaw.Pr (fun c => (look (tblB enc u c d) x).isSome) ≤ hidLaw.E fun c => if w = f c then 1 else 0 := fun w f h =>
    E_mono_supp fun c hc => by
      dsimp only
      cases e : look (tblB enc u c d) x with
      | none => show ind false ≤ _; split <;> decide +kernel
      | some y => rw [if_pos (h c hc y e)]; exact ind_le_one _
  have m := fun n => @E_one _ _ (Orc.octets_mass n)
  have e1 : ∀ F : Bytes → Rat, hidLaw.E (fun c => F c.1) = (octets 32).E F := fun F => by simp only [hidLaw, E_bind, E_map, m]
  have e2 : ∀ F : Bytes → Rat, hidLaw.E (fun c => F c.2.1) = (octets 64).E F := fun F => by simp only [hidLaw, E_bind, E_map, m]
  have e3 : ∀ F : Bytes → Rat, hidLaw.E (fun c => F c.2.2) = (octets 32).E F := fun F => by simp only [hidLaw, E_bind, E_map, m]
  by_cases c1 : x.2.1.length = 34
  · refine Rat.le_trans (bound (x.2.1.take 32) (·.1) fun c hc y e => ?_) ?_
    · rcases hit c hc y e with a | a | a
      · exact a.2
      · omega
      · omega
    · exact Rat.le_trans (le_of_eq' (e1 fun b => if x.2.1.take 32 = b then 1 else 0))
        (Rat.le_trans (octets_point 32 _) (by decide +kernel))
  by_cases c2 : x.2.1.length = 66
  · refine Rat.le_trans (bound (x.2.1.take 64) (·.2.1) fun c hc y e => ?_) ?_
    · rcases hit c hc y e with a | a | a
      · omega
      · exact a.2
      · omega
    · exact Rat.le_trans (le_of_eq' (e2 fun b => if x.2.1.take 64 = b then 1 else 0))
        (Rat.le_trans (octets_point 64 _) (by decide +kernel))
  · refine Rat.le_trans (bound (x.2.1.take 32) (·.2.2) fun c hc y e => ?_) ?_
    · rcases hit c hc y e with a | a | a
      · omega
      · omega
      · exact a.2
    · exact Rat.le_trans (le_of_eq' (e3 fun b => if x.2.1.take 32 = b then 1 else 0))
        (Rat.le_trans (octets_point 32 _) (by decide +kernel))

attribute [local irreducible] MlDsa.hash List.range in
theorem seeds_gives {h : XQ → Y} {ξ a b K : Bytes} {W : Nat → Bytes} (ha : (octets 32).Supp a) (hb : (octets 64).Supp b)
    (hK : (octets 32).Supp K) (hW : ∀ r < 15, (octets 512).Supp (W r))
    (e1 : ∀ i < 2, h (.shake256, ξ ++ [8, 7], i) = chunk (a ++ (b ++ K)) i)
    (e2 : ∀ r < 15, ∀ i < 8, h (.shake256, b ++ [r, 0], i) = chunk (W r) i) : Gives h (seedsOf ξ) (rhoOf a, K, tab 15 W) := by
  obtain ⟨l1, v1⟩ := Orc.octets_supp ha
  obtain ⟨l2, v2⟩ := Orc.octets_supp hb
  obtain ⟨l3, v3⟩ := Orc.octets_supp hK
  have g1 : Gives h (hash .shake256 (ξ ++ [8, 7]) 128) (a ++ (b ++ K)) := hash_chunks (k := 2) (by simp [l1, l2, l3])
    (fun v m => by
      rcases List.mem_append.1 m with m | m
      · exact v1 v m
      · exact (List.mem_append.1 m).elim (v2 v) (v3 v)) e1
  have t1 : (a ++ (b ++ K)).take 32 = a := List.take_left' l1
  have t2 : ((a ++ (b ++ K)).drop 32).take 64 = b := by rw [List.drop_left' l1, List.take_left' l2]
  have t3 : (a ++ (b ++ K)).drop 96 = K := by rw [← List.append_assoc, List.drop_left' (by simp [l1, l2])]
  have g2 : Gives h ((List.range 15).mapM fun r => hash .shake256 (((a ++ (b ++ K)).drop 32).take 64 ++ [r, 0]) 512)
      ((List.range 15).map W) := Orc.gives_mapM _ fun r hr => by
    have hr := List.mem_range.1 hr
    rw [t2]
    exact hash_chunks (k := 8) (Orc.octets_supp (hW r hr)).1 (Orc.octets_supp (hW r hr)).2 (e2 r hr)
  have g3 := g2.map fun ss => (rhoOf ((a ++ (b ++ K)).take 32), (a ++ (b ++ K)).drop 96, ss)
  have g4 := g1.bind (f := fun x => ((List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512).map fun ss =>
    (rhoOf (x.take 32), x.drop 96, ss)) g3
  have e : seedsOf ξ = (hash .shake256 (ξ ++ [8, 7]) 128).bind fun x =>
      ((List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512).map fun ss =>
        (rhoOf (x.take 32), x.drop 96, ss) := rfl
  rw [t1, t3] at g4
  rw [e, tab]
  exact g4
end MlDsa.Signer.Sd.Mk
