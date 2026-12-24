import ExactSeeds.Prep.Witness.MixedOrder
import ExactSeeds.Prep.Proof.Top
/-! # A picker that reads the mix off the outputs and addresses of a program -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Mixed
open Classical Finset Function Batch Design
open Common (q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)

variable (κ : Key)
/-- A number as an index. -/
def line (a : ℕ) : Fin 49161 := Fin.ofNat 49161 a
theorem line_val {a : ℕ} (h : a < 49161) : (line a).val = a := Nat.mod_eq_of_lt h
/-- The number of the outputs `o 0, .., o 31` that the program has. -/
def outs (P : (design κ).setting.Program) (s : Ring) (o : ℕ → Out 49161) : ℕ := #{a ∈ range 32 | P.out s (o a) ≠ none}
def index : Out 49161 → ℕ | .part _ i _ => i | _ => 0
/-- The mix that a program names: the numbers of its new kept parts, gates and attempts from its outputs, and each carried part from the
address of its first coefficient. -/
def read (P : (design κ).setting.Program) : Mix :=
  let new := outs κ P .large fun i => .part false (line i) 0
  ⟨new, outs κ P .large fun g => .gate (line (1536 * g)),
    (List.range (outs κ P .bit (fun a => .w1 (line (1536 * a)) 0) - new)).map fun j =>
      ((P.reads .large (line (new + j), 0)).map fun a => (a.rid, index a.tag)).getD 0⟩
/-- It reads the mix, and refuses a program that this mix does not give. -/
def picker : (design κ).Picker where
  get P := if (read κ P).Valid ∧ program (order κ (read κ P)) = P then some (order κ (read κ P)) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    exact ⟨order_ok κ h.1, h.2⟩

theorem outs_eq {P s o} {n : ℕ} (le : n ≤ 32) (h : ∀ a < 32, P.out s (o a) ≠ none ↔ a < n) : outs κ P s o = n := by
  rw [outs, filter_congr fun a ha => h a (mem_range.1 ha)]
  exact (congrArg card (Finset.ext fun a => by simp only [mem_filter, mem_range]; omega)).trans (card_range n)
theorem out_iff (x : Mix) (s o) : (program (order κ x)).out s o ≠ none ↔ Makes (D := design κ) x.request o ∧ outForm (order κ x) s o ≠ none := by
  change (outWire (order κ x) s o).map _ ≠ none ↔ _
  rw [Ne, Option.map_eq_none_iff, outWire]
  split_ifs with c
  exacts [(and_iff_right c).symm, iff_of_false (not_not.2 rfl) fun a => c a.1]
variable {x : Mix}
theorem carries_iff (c : Fin 49161 × Fin 1280) : Carries (order κ x) c ↔ c.1.val < x.size ∧ ¬ c.1.val < x.new ∧ c.2.val < 768 := by
  unfold Carries
  rw [show (order κ x).r = x.request from rfl, x.length_eq]
  refine and_congr_right fun h => ?_
  rw [Mix.attempt h, Mix.part]
  split_ifs <;> simp_all
variable (h : x.Valid)
include h
theorem address_eq {c : Fin 49161 × Fin 1280} (hc : Carries (order κ x) c) : address (order κ x) c =
    some ⟨(x.held c.1).1, .part false (line (x.held c.1).2) ⟨c.2 % 768, Nat.mod_lt _ (by decide)⟩, (0 : Fin 1), ∅⟩ := by
  obtain ⟨a, b, t⟩ := (carries_iff κ c).1 hc
  have lt : (x.held c.1).2 < 49161 := (h.2.2.1 _ (Mix.held_mem a b)).trans (by decide)
  simp only [address, show (order κ x).r = x.request from rfl, Mix.attempt a, Mix.part, if_neg b, t, if_true, dif_pos lt,
    decide_eq_false t.not_ge]
  exact congrArg some (congrArg₂ (fun r i => (⟨r, Out.part false i _, _, ∅⟩ : (design κ).setting.Address)) (Mix.name_eq a b)
    (Fin.ext (line_val lt).symm))
theorem reads_eq {c : Fin 49161 × Fin 1280} (hc : Carries (order κ x) c) : (program (order κ x)).reads .large c =
    some ⟨(x.held c.1).1, .part false (line (x.held c.1).2) ⟨c.2 % 768, Nat.mod_lt _ (by decide)⟩, (0 : Fin 1), ∅⟩ :=
  (if_pos ⟨rfl, hc⟩).trans (address_eq κ h hc)
theorem read_order : read κ (program (order κ x)) = x := by
  have size := h.1
  have le : x.new ≤ x.size := Nat.le_add_right ..
  have new : outs κ (program (order κ x)) .large (fun i => .part false (line i) 0) = x.new :=
    outs_eq κ (by omega) fun a ha => (out_iff ..).trans ((and_iff_left (Option.some_ne_none _)).trans
      (show (line a).val < x.new ↔ _ by rw [line_val (by omega)]))
  have gates : outs κ (program (order κ x)) .large (fun g => .gate (line (1536 * g))) = x.gates := by
    refine outs_eq κ h.2.1 fun a ha => (out_iff ..).trans ((and_iff_left_of_imp fun c => ?_).trans
      (show (line (1536 * a)).val < 1536 * x.gates ↔ _ by rw [line_val (by omega)]; omega))
    exact (if_pos c).trans_ne (Option.some_ne_none _)
  have all : outs κ (program (order κ x)) .bit (fun a => .w1 (line (1536 * a)) 0) = x.size :=
    outs_eq κ size fun a ha => (out_iff ..).trans ((and_iff_left (Option.some_ne_none _)).trans
      (show (line (1536 * a)).val < 1536 * x.request.attempts.length ↔ _ by rw [line_val (by omega), x.length_eq]; omega))
  simp only [read, new, gates, all]
  refine congrArg (Mix.mk _ _) (List.ext_getElem (by simp [Mix.size]) fun j a b => ?_)
  have lt : x.new + j < x.size := Nat.add_lt_add_left b _
  have v : (line (x.new + j)).val = x.new + j := line_val (by omega)
  have held : x.held (x.new + j) = x.carried[j] := by
    rw [Mix.held, Nat.add_sub_cancel_left]
    exact List.getD_eq_getElem ..
  rw [List.getElem_map, List.getElem_range, reads_eq κ h ((carries_iff κ _).2 ⟨v.trans_lt lt, by simp [v], (by decide : 0 < 768)⟩)]
  simp only [v, held, Option.map_some, Option.getD_some, index]
  rw [line_val ((h.2.2.1 _ (List.getElem_mem b)).trans (by decide))]
theorem get_order : (picker κ).get (program (order κ x)) = some (order κ x) := by
  simp only [picker, read_order κ h, h, true_and, if_true]
omit h
theorem rings : (design κ).setting.Rings 256 (profile κ).used := ⟨.inl rfl, fun r => r.elim⟩
theorem least : ∀ c ∈ (profile κ).used, q ^ 11 ≤ SeedEngine.residues ((design κ).setting.ring c).Λ :=
  SeedEngine.Proof.least_paired (paired κ) (rings κ)
theorem card_fields {S : Setting} (y : S.Request) (T : Finset S.Dg) (h : ∀ s c, (y.source s c).1 ∈ T) :
    #y.fields ≤ Fintype.card S.H + #T :=
  (card_union_le _ _).trans (add_le_add (card_image_le.trans (card_le_univ _)) (card_le_card fun _ hg =>
    let ⟨s, c, _, e⟩ := (mem_filter.1 hg).2; e ▸ h s c))
theorem serves : (picker κ).Serves (profile κ) := by
  refine ⟨(by decide : 2 ≤ 42), ⟨.two, mem_univ _⟩, Subset.rfl, fun i z e => ?_⟩
  obtain ⟨h, rfl⟩ := parsed e
  refine ⟨(card_fields (S := (design κ).setting) _ (insert 0 (i.2.2.2.map Prod.snd).toFinset) fun s c => ?_).trans ?_,
    (get_order κ h).trans_ne (Option.some_ne_none _), shape κ h, separates _ _⟩
  · rw [mem_insert, List.mem_toFinset]
    dsimp only
    rw [List.getD_eq_getElem?_getD]
    cases e : i.2.2.2[c.1 - (Input.mix i).new]? with
    | none => exact .inl rfl
    | some a => exact .inr (List.mem_map_of_mem (List.mem_of_getElem? e))
  · have a := (card_insert_le 0 _).trans (Nat.add_le_add_right (List.toFinset_card_le (i.2.2.2.map Prod.snd)) 1)
    have b := h.1
    simp only [Mix.size, Input.mix, List.length_map] at a b
    exact (Nat.add_le_add (Fintype.card_fin 9).le a).trans (show _ ≤ 42 by omega)
end ExactSeeds.Prep.Witness.Mixed
