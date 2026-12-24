import Refine.StatelessKeygen.Witness.Run
/-! # Calls under which pair keys and their names are not zero, and a repair that leaves a pair key -/
noncomputable section
namespace Refine.StatelessKeygen.Witness.Named
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical nunatak_stateless
open Refine.Stateless (ascii)

/-- Ones under the purpose of a name, and zeros under any other. -/
@[irreducible] def hash (p : Bytes) : Fin 64 → Fin 256 := if p = ascii "pair-name" then 1 else 0
theorem hash_name : hash (ascii "pair-name") = 1 := by unfold hash; exact if_pos rfl
theorem hash_other {p : Bytes} (h : p ≠ ascii "pair-name") : hash p = 0 := by unfold hash; exact if_neg h
/-- The calls of Witness/Calls, with names of ones. -/
def callsN : Calls := { calls with view := fun _ p _ => hash p }
@[reducible] def outsideN : Outside :=
  { outside with toSigning := { outside.toSigning with
      oracle_view := fun p _ => ok (arr 64#usize (hash (bytes p.val)))
      oracle_view_at := fun _ p _ => ok (arr 64#usize (hash (bytes p.val))) } }
theorem lawsN : @Laws outsideN callsN := by
  obtain ⟨a, -, -, d, e, f, g, h, i, j, k, l, m, n, o, p, r, s⟩ := laws
  have one (p : Slice U8) : (ok (arr 64#usize (hash (bytes p.val))) : Result _) ⦃ r =>
      bytes r.val = List.ofFn (hash (bytes p.val)) ⦄ := (spec_ok _).2 (bytes_arr 64#usize _)
  exact @Laws.mk outsideN callsN a (fun _ p _ _ _ => one p) (fun p _ _ _ => one p) d e f g h i j k l m n o p r s
abbrev envN : Setting := callsN.env purpose

theorem Gat_zero (v x) {p : String} (h : ascii p ≠ ascii "pair-name" := by decide) : callsN.Gat v p x = zeros 64 :=
  (congrArg List.ofFn (hash_other h)).trans (ofFn_zero 64)
theorem signed_iff (i k x s) : envN.Signed i k x s ↔ i < 4 := by simp [Setting.Signed, Calls.env, callsN, calls]
theorem sig_eq (sk i k x) : envN.sig sk i k x = .ok (zeros 3309) := rfl
theorem entry_eq (i l b) : envN.entry i l b = zeros 64 := Gat_zero ..
theorem itemHash_eq (x) : envN.itemHash x = zeros 64 := Gat_zero ..
theorem keyHash_eq (x) : envN.keyHash x = zeros 64 := Gat_zero ..
/-- Each pair key that a party holds, and its name, differ from zeros. -/
theorem not_zero (d f i) : ∀ key ∈ envN.signingPair d f i, key ≠ zeros 32 ∧ envN.pairName d f i ≠ zeros 64 := by
  intro key h
  simp only [Setting.signingPair, Setting.pairKey, Option.map_map, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨x, e, rfl⟩ := h
  rw [Setting.pairName, e]
  exact ⟨(by decide : Mldsa.read (fun _ => 1) 0 32 ≠ zeros 32),
    fun n => absurd ((congrArg List.ofFn hash_name).symm.trans n) (by decide)⟩

theorem valid_header {i : ℕ} (h : i < 4) : envN.ValidHeader (header i) :=
  ⟨Nat.zero_lt_succ _, table_at i h, (by decide : 1 < 4), (signed_iff ..).2 h⟩
theorem valid_list : envN.ValidList list := by
  refine ⟨le_rfl, by decide, fun h m => ?_, by simp [list, header]⟩
  simp only [list, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact valid_header (by decide)
theorem true_deal (b : Bytes) (h : b.length = 96) : envN.TrueDeal (header 1) 0 b := by
  refine ⟨h, fun x m => ?_⟩
  have : x.1 < 4 := by
    have := List.fst_mem_of_mem_zipIdx m
    simp only [others, List.mem_filter, List.mem_range] at this; exact this.1
  rw [entry_eq, table_at _ this]
theorem enough {n : ℕ} {l : List ℕ} (k x) (h : ∀ i ∈ l, i < 4) (d : l.Nodup) (hn : n ≤ l.length) :
    envN.Enough n k x (sigs l) := by
  refine ⟨⟨fun y m => ?_, by simpa [sigs, Function.comp_def] using d⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; exact h i hi
  · rw [List.countP_eq_length.2 fun y m => ?_]
    · simpa [sigs] using hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; simpa [signed_iff] using h i hi
theorem drawn (sk f : Bytes) : callsN.drawn 0 purpose sk 0 f = .ok (fresh sk (zeros 64)) := by
  have e : callsN.digest purpose = zeros 64 := Gat_zero ..
  have s : callsN.purposeSeed sk (zeros 64) 0 f = zeros 64 := Gat_zero ..
  rw [Calls.drawn, Calls.on, if_pos ⟨by decide, serves_purpose, rfl, rfl, rfl, rfl⟩, e, s]; rfl
theorem meets {i l : ℕ} (hi : i < 2) (hl : l < 4) (b) : envN.Meets list (i, l) b :=
  ⟨header i, by interval_cases i <;> simp [list], rfl, by rw [entry_eq, table_at _ hl]⟩
theorem gathered (σ : Bytes) : let f := envN.gather σ 0 0 list deals [] []
    f.stop list 0 = none ∧ (f.parts 1).isSome := by
  obtain ⟨b, e, l⟩ : ∃ b, envN.openDeal σ 0 0 (header 1) (item 96) = some b ∧ b.length = 96 :=
    ⟨_, if_pos ⟨⟨(by decide : 1 ≠ 0), rfl, (keyHash_eq _).symm⟩, valid_header (by decide), by simp [header, itemHash_eq]⟩,
      by simp [item]⟩
  have u : Under list (header 1) := ⟨header 1, by simp [list], rfl, rfl⟩
  have n : needed list 0 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] := by decide
  have o : (others 1 0).map (1, ·) = [(1, 2), (1, 3)] := by decide
  have s : (header 1).src = 1 := rfl
  simp only [Setting.gather, deals, List.foldl_cons, List.foldl_nil, Setting.takeDeal, e, l, u, true_deal b l, if_true,
    not_true, if_false, Found.stop, Option.map_none, Option.none_or, lacking, n, s, o]
  refine ⟨?_, by simp [Parts.keep]⟩
  rw [if_pos]
  simp [Held.putAll, Held.put, Setting.ownBytes, meets]
theorem derived {v : List Fq} (h : v.length = 20) (b) : ∃ f, envN.derive list b (replies v) = .ok f ∧ f.ρ = rhoOf v := by
  obtain ⟨f, e⟩ := factors_ones (n := 5635) (by norm_num)
  have t : (replies v)[2]!.take 5635 = .replicate 5635 1 := List.take_left' List.length_replicate
  have d : (replies v)[2]!.drop 5635 = v := List.drop_left' List.length_replicate
  simp only [Setting.derive, replies_fit h, not_true, if_false, t, d, e]
  exact ⟨_, rfl, rfl⟩
/-- A noted part of party 1 is written on a fresh disk. -/
theorem kept_part (sk σ : Bytes) (s : Parts) (h : (s 1).isSome) : (((fresh sk σ).keep s).disk.parts 1).isSome := by
  have o : others 0 0 = [1, 2, 3] := by decide
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 h
  have stay (t : Parts) (i : ℕ) (ne : i ≠ 1) (g : (t 1).isSome) : (((s i).elim t (t.keep i)) 1).isSome := by
    cases s i
    · exact g
    · simp only [Option.elim, Parts.keep]
      split_ifs
      exacts [by rw [Function.update_of_ne ne.symm]; exact g, g]
  show (((others 0 0).foldl (fun (t : Parts) i => (s i).elim t (t.keep i)) fun _ => none) 1).isSome
  rw [o]
  exact stay _ 3 (by decide) (stay _ 2 (by decide) (by simp [e, Parts.keep]))

/-- A repair ends party 0 with three final signatures and the part of party 1. -/
theorem repaired (sk σ : Bytes) {v : List Fq} (h : v.length = 20) :
    let y := envN.onRepair (fresh sk σ) list deals [] (replies v) (sigs [1, 2]) (sigs [0, 1, 2])
    (∃ r, y.1 = .ok r) ∧ y.2.disk.me = 0 ∧ (y.2.disk.parts 1).isSome ∧
      ∃ f ∈ y.2.final, f.ρ = rhoOf v ∧ ∃ l ∈ y.2.disk.last, l.finals = sigs [0, 1, 2] := by
  have e : ¬ envN.Elsewhere (fresh sk σ) (envN.lambda list) := by simp [Setting.Elsewhere, fresh, Disk.start]
  have g : (envN.gather (fresh sk σ).disk.σ (fresh sk σ).disk.me (fresh sk σ).disk.draw list deals []
    (fresh sk σ).prior).stop list (fresh sk σ).disk.me = none := (gathered σ).1
  obtain ⟨f, d, r⟩ := derived h (envN.gather (fresh sk σ).disk.σ (fresh sk σ).disk.me (fresh sk σ).disk.draw list deals []
    (fresh sk σ).prior).held
  have a (x) : envN.Enough 3 "commit" x (sigs [0, 1, 2]) := enough _ _ (by simp) (by simp) le_rfl
  have c (x) : envN.Enough 2 "final" x (sigs [1, 2]) := enough _ _ (by simp) (by simp) le_rfl
  simp only [Setting.onRepair, valid_list, replies_fit h, e, a, c, g, d, not_true, and_self, if_false, Setting.ending, sig_eq]
  rw [if_neg (by simp [Party.keep, fresh])]
  refine ⟨⟨_, rfl⟩, rfl, kept_part sk σ _ (gathered σ).2, f, rfl, r, _, rfl, ?_⟩
  simp [Setting.addFinals, sigs, Party.keep, fresh, Disk.start, signed_iff]
/-- A last delivery notes the end, and leaves the parts and the final state. -/
theorem noted (t : RoundTrips) {p : Party} {f l} (hf : p.final = some f) (hl : p.disk.last = some l) (h : l.finals.length = 3)
    (e : Expands f.ρ) : let y := envN.finish p (Delivery.bytes ⟨[], [], true⟩)
    y.1 = .ok () ∧ (envN.stored y.2).isSome ∧ y.2.final = some f ∧ y.2.disk.me = p.disk.me ∧ y.2.disk.parts = p.disk.parts := by
  have r : Delivery.read.all (unstamped (Delivery.bytes ⟨[], [], true⟩)) = some ⟨[], [], true⟩ := by
    have := t.delivery ⟨[], [], true⟩ ⟨⟨by simp, by simp⟩, by simp, by simp⟩ []
    rw [List.append_nil] at this
    rw [t.stamps.2.2 _ ⟨⟨by simp, by simp⟩, by simp, by simp⟩]
    simp [Reads.all, this]
  simp only [Setting.finish, r, hf, hl, Setting.addFinals, List.foldl_nil, h, lt_irrefl, if_false, not_true, false_and]
  simp [Setting.stored, hf, e]

end Refine.StatelessKeygen.Witness.Named
