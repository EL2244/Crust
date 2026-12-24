import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Met
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Starts
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Making
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MovingTask
/-! # Starts of key generation, and what the caller and the code refuse -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Laid Formed part keyHashAt ShareIs)
variable {G : Setup}
set_option exponentiation.threshold 2100
open Refine.Helped (slice)
open Start
theorem short_key (hS : Laid G) (X : Tables) (ρ y) : (keyTask G X ρ y).length < 2 ^ 60 ∧ part (keyTask G X ρ y) 1 = [1] := by
  have c := hS.card_le ρ
  have l : (keyTask G X ρ y).length < 2 ^ 60 := by
    have each : ∀ p ∈ written (G := G) (fun _ => List.ofFn (X.hashOf "cohort" [y])) [] [] (.keygen ρ), p.length ≤ 300 := fun p m => by
      simp only [written, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (rw [List.length_ofFn]; norm_num) | (rw [Sealed.OnBytes.counted_length, List.length_map, length_sort]; omega) | decide +kernel
    exact (encoded_length _ each).trans_lt (by simp [written])
  exact ⟨l, by rw [Refine.Helped.part, keyTask, Byte.decode_encode _ (l.trans (Nat.pow_lt_pow_right (by decide) (by decide)))]; rfl⟩
theorem starts_empty (mk : MakingPart) (X : Tables) (seeds : Party G → Dig) (hedge i) (y y' : Bytes) (period u) (hS : Suits G X.K) (hc : i ∉ G.corrupt)
    (tk : Takes (fun j => (X.K.gen (seeds j)).1) X.K i (.keygen (G.committee i)) (y, y)) :
    ∃ w n, step X (fun j => (X.K.gen (seeds j)).1) i (seeds i) hedge {} (.inr (.open 0 (keyTask G X (G.committee i) y) period u none y y')) = some w ∧ w.1.word = .nonce n := by
  let M := machine X seeds i hedge
  have hM : M.Ok := ⟨hS, hc⟩
  have ls := ((Machine.takes_iff hM).1 tk).1
  obtain ⟨sl, n1⟩ := short_key hS.laid X (G.committee i) y
  obtain ⟨At, -, hv⟩ := mk G M hM
  have go (z) (sz : List.length z < 2 ^ 60) := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 (wallet X seeds i hedge) {} {} 0 _ period u none y z ⟨sl, nofun, ls.brief hS.laid, sz⟩
    (by rw [Machine.kindOf, if_neg (by rw [n1]; simp), if_pos n1]) ⟨rfl, rfl⟩ ⟨rfl, .nil, fun _ => .none⟩
  replace go := go [] (by decide)
  have ok : (MoulinHelped.Task.keygen M.home : MoulinHelped.Task G).Ok := ⟨subset_rfl, ⟨i, M.at_home⟩, max_le_iff.2 (Machine.sizes hS.laid M.at_home).2.1, trivial⟩
  dsimp only at go
  rw [Machine.order_make sl n1, if_pos ⟨rfl, tk⟩, Machine.runs_make hM ⟨rfl, rfl⟩ _ ls, if_pos ⟨rfl, ok⟩] at go
  obtain ⟨w, e₁, e₂, -⟩ := go ⟨fun a ha c hc e => by
      obtain ⟨j, -, u⟩ := List.mem_flatMap.1 ha; obtain ⟨k, -, v⟩ := List.mem_flatMap.1 hc
      unfold Machine.gained at u v
      split_ifs at u v <;> simp only [List.not_mem_nil, List.mem_singleton] at u v
      subst u v; obtain rfl : j = k := congrArg (·.1) e; rfl,
    fun a ha c hc _ => by
      simp only [Machine.learnt, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hc
      rw [ha, hc]⟩
  refine ⟨w, _, Eq.trans ?_ e₁, congrArg (·.word) e₂⟩
  simp only [step, opens, if_pos n1]; rfl
theorem after_congr {β γ γ' δ : Type} (r : Aeneas.Std.Result β) (f : β → Option γ) (f' : β → Option γ') (g : γ → δ) (g' : γ' → δ) (h : ∀ x, (f x).map g = (f' x).map g') :
    (MoulinHelpedSealed.after r f).map g = (MoulinHelpedSealed.after r f').map g' := by
  unfold MoulinHelpedSealed.after
  split_ifs
  · exact h _
  · rfl
theorem any_bench (X : Tables) (pk i seed hedge) (d : Bench G) (p task period u old new) (h1 : part task 1 = [1]) (free : d.procs p = none) :
    (opens X pk i seed hedge d p task period u none old new).map (·.1) = (opens X pk i seed hedge {} 0 task period u none old new).map (·.1) := by
  unfold opens
  dsimp only
  rw [if_neg (by simp [free])]; erw [if_neg (show ¬ ((none : Option (Seat G)) ≠ none) by simp)]
  refine after_congr _ _ _ _ _ fun source => ?_
  rw [if_pos h1, if_pos h1, reading, reading]
  by_cases a : ¬ Approved pk old (G.committee i)
  · rw [if_pos a, if_pos a]; rfl
  rw [if_neg a, if_neg a]
  refine after_congr _ _ _ _ _ fun o => ?_
  cases o with
  | none => dsimp only; split_ifs <;> rfl
  | some c =>
    refine after_congr _ _ _ _ _ fun z => ?_
    cases z with
    | Err => rfl
    | Ok z => dsimp only; split_ifs <;> rfl
theorem starts_all_of (mk : MakingPart) : StartsAll := fun G X seeds hedge i y y' period u d p h hi tk free => by
  obtain ⟨w, n, e, hw⟩ := starts_empty mk X seeds hedge i y y' period u h hi tk
  have q := any_bench X (fun j => (X.K.gen (seeds j)).1) i (seeds i) hedge d p _ period u y y' (short_key h.laid X (G.committee i) y).2 free
  have e' : opens X (fun j => (X.K.gen (seeds j)).1) i (seeds i) hedge {} 0 (keyTask G X (G.committee i) y) period u none y y' = some w := e
  rw [e'] at q
  obtain ⟨w', a, b⟩ := Option.map_eq_some_iff.1 q
  exact ⟨w', n, a, by rw [b]; exact hw⟩
theorem after_map {β γ : Type} (r : Aeneas.Std.Result β) (f f' : β → Option γ) (g : γ → γ) (h : ∀ x, f' x = (f x).map g) : after r f' = (after r f).map g := by
  unfold after
  split_ifs
  · exact h _
  · rfl
theorem again_holds : Again := fun G X pk i seed hedge d l p task period u old new h1 => by
  unfold opens
  dsimp only
  by_cases c : d.procs p ≠ none
  · rw [if_pos c, if_pos c]; rfl
  rw [if_neg c, if_neg c]
  refine after_map _ _ _ _ fun source => ?_
  rw [if_pos h1, if_pos h1, reading, reading]
  by_cases a : ¬ Approved pk old (G.committee i)
  · rw [if_pos a, if_pos a]; rfl
  rw [if_neg a, if_neg a]
  refine after_map _ _ _ _ fun o => ?_
  cases o with
  | none => dsimp only; split_ifs <;> rfl
  | some c =>
    refine after_map _ _ _ _ fun z => ?_
    cases z with
    | Err => rfl
    | Ok z => dsimp only; split_ifs <;> rfl
theorem full_holds : AtFullSize := fun wide => by
  refine ⟨trine, ⟨.ofNat 256⟩, Refine.Helped.Witness.scheme, ⟨⟨trine_ok, fun ρ => ?_⟩, Refine.Helped.Witness.sized, fun _ => List.length_replicate, wide⟩, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_, rfl,
    fun ρ h => ⟨(trine_card ρ h).1, rfl, rfl, (trine_card ρ h).2⟩, ⟨⟨trine_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, trine]⟩, by norm_num [own, trine]⟩⟩
  · by_cases h : ρ < 3
    · interval_cases ρ <;> decide +kernel
    · rw [show trine.members ρ = ∅ from eq_empty_of_forall_notMem fun j m => by have := trine_mem.1 m; have : j.val < 384 := j.2; omega]; simp
  · have := trine_mem.1 hi; have := trine_mem.1 hj; have : i.val < 384 := i.2; have : j.val < 384 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
abbrev at8 (n : ℕ) (h : n < 8 := by decide) : Party eight := ⟨n, h⟩
theorem key_takes {K : MoulinHelped.Kem} {pk : Party eight → Bytes} (h : ∀ j ∉ eight.corrupt, pk j = List.replicate 1568 (.ofNat 256 j.val)) (z) (i)
    (k : ∀ j ∈ (eight.members 0).erase i, K.key (keyAt (four 0 z) j)) : Takes pk K i (.keygen 0) (four 0 z, four 0 z) := by
  refine ⟨four_lists h zero_le_one z, four_lists h zero_le_one z, fun a ha c hc e => ?_, k⟩
  have e : keyAt (four 0 z) a = keyAt (four 0 z) c := ((congrArg (Making.keyAt · a) (ite_self _)).symm.trans e).trans (congrArg (Making.keyAt · c) (ite_self _))
  have u : a.val / 4 = 0 := (mem_union.1 (mem_coe.1 ha)).elim (fun m => (mem_filter.1 m).2) fun m => (mem_filter.1 m).2
  have v : c.val / 4 = 0 := (mem_union.1 (mem_coe.1 hc)).elim (fun m => (mem_filter.1 m).2) fun m => (mem_filter.1 m).2
  rw [four_key, four_key] at e
  have := rep_inj (by omega) (by omega) e
  exact Fin.ext (by omega)
theorem split_of (s : StartsAll) : TwoStarts := fun wide => ⟨eight, Refine.Helped.Witness.scheme, seedsAt, at8 1, at8 2, four 0 0, four 0 1, eight_suits wide, by decide, by decide, by decide, rfl,
  fun e => absurd (List.append_inj' (List.append_cancel_left e) rfl).2 (by decide), fun r d hedge x m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;>
      exact s eight (tablesOf _ r d) seedsAt hedge _ _ [] 0 0 {} 0 (eight_suits wide) (by decide) (key_takes honest_seeds _ _ fun j _ => by rw [four_key]; exact List.length_replicate) rfl⟩
theorem after_some {β γ : Type} {r : Aeneas.Std.Result β} {f : β → Option γ} {y : γ} (h : after r f = some y) : ∃ x, r = .ok x ∧ f x = some y := by
  unfold after at h
  split_ifs at h with c
  exact ⟨_, c.choose_spec, h⟩
theorem read_some {β : Type} {pk : Party G → Bytes} {y ρ} {a b : β} {f} (h : reading pk y ρ (some a) f = some b) (n : a ≠ b) : ∃ c, moulin_helped.committee.read (slice y) = .ok (some c) ∧ f c = some b := by
  unfold reading at h
  by_cases a : ¬ Approved pk y ρ
  · rw [if_pos a] at h; exact (n (Option.some.inj h)).elim
  rw [if_neg a] at h
  obtain ⟨o, e, h⟩ := after_some h
  cases o with
  | none => dsimp only at h; split_ifs at h; exact (n (Option.some.inj h)).elim
  | some c => exact ⟨c, e, h⟩
/-- Seeds under which the bytes list the true keys of machines 1 and 5 alone. -/
def others (j : Party eight) : Dig := fun _ => if j.val = 1 ∨ j.val = 5 then .ofNat 256 j.val else 99
theorem answers_of (s : StartsAll) (t : Starts) : Answers := fun wide => by
  have bad (k : Party eight) (n : k ∉ ({at8 1, at8 5} : Finset _)) : keyAt (if eight.committee k = eight.committee (at8 1) then four 0 else four 4) k ≠ (Refine.Helped.Witness.scheme.gen (others k)).1 := fun e => by
    have := (List.replicate_right_inj (by omega)).1 ((both_keys k).symm.trans e)
    revert this n; fin_cases k <;> decide
  have no₁ : ¬ Approved (fun j => (Refine.Helped.Witness.scheme.gen (others j)).1) (four 0) (eight.committee (at8 1)) := fun h => by
    have := h.2.2.2 (at8 2) (by decide)
    rw [four_key] at this
    exact absurd ((List.replicate_right_inj (by omega)).1 this) (by decide)
  have no₂ : ¬ Approved (fun j => (Refine.Helped.Witness.scheme.gen (others j)).1) (four 4) (eight.committee (at8 5)) := fun h => by
    have := h.2.2.2 (at8 6) (by decide)
    rw [four_key] at this
    exact absurd ((List.replicate_right_inj (by omega)).1 this) (by decide)
  refine ⟨eight, Refine.Helped.Witness.scheme, others, at8 1, at8 5, four 0, four 4, ⟨0, 0, 0, 0, 0⟩, eight_suits wide, by decide, by decide, fun e => absurd (rep_inj (a := 0) (b := 4) (by omega) (by omega) (((four_key 0 0 (at8 0)).symm.trans (congrArg (Making.keyAt · (at8 0)) e)).trans (four_key 4 0 (at8 0)))) (by decide), by decide, bad, no₁, no₂, fun r d hedge => ?_⟩
  intro X
  letI := X.ext
  obtain ⟨w, n, e, hw⟩ := s eight X seedsAt hedge (at8 1) (four 0) (four 4) 0 0 {} 0 (eight_suits wide) (by decide) (by exact key_takes (K := Refine.Helped.Witness.scheme) honest_seeds 0 (at8 1) fun j _ => by rw [four_key]; exact List.length_replicate) rfl
  have n1 := (short_key eight_laid X (eight.committee (at8 1)) (four 0)).2
  have ne {w : Said eight × Bench eight} {n d} (h : w.1.word = .nonce n) : (({} : Said eight), d) ≠ w := by rintro rfl; cases h
  simp only [step, opens, ne_eq, not_true_eq_false, if_false] at e
  obtain ⟨source, e₁, e⟩ := after_some e
  rw [if_pos n1] at e
  obtain ⟨c, e₂, e⟩ := read_some e (ne hw)
  obtain ⟨z, e₃, e⟩ := after_some e
  obtain ⟨c', e₄⟩ : ∃ c', moulin_helped.committee.read (slice (four 4)) = .ok (some c') := by
    let M := machine X seedsAt (at8 5) hedge
    have hM : M.Ok := ⟨eight_suits wide, (by decide : at8 5 ∉ eight.corrupt)⟩
    obtain ⟨c', -, -, u⟩ := (Machine.reading_cases hM (y := four 4) (by rw [four_size]; norm_num) 1 (some false) fun _ => some true).resolve_right fun v =>
      v.1 ((Machine.move_takes_iff (M := M) (S := eight.members 0) (key := ⟨0, 0, 0, 0, 0⟩) hM zero_ne_one).1 (move_takes 0 0 _)).2.1
    exact (read_some u nofun).imp fun _ v => v.1
  refine ⟨source, c, c', e₁, e₂, e₄, ?_, fun differ => ?_⟩
  · cases z with
    | Err a => exact (ne hw (Option.some.inj e)).elim
    | Ok z =>
      refine ⟨_, z.1, z.2, e₃, ?_⟩
      simp only [opens, ne_eq, not_true_eq_false, if_false]
      rw [after_ok e₁, if_pos n1, reading, if_pos no₁]
  · obtain ⟨y, w, _, _, n, e, hy, -⟩ := (t eight X seedsAt hedge (eight.members 0) ⟨0, 0, 0, 0, 0⟩ 1 (List.replicate 64 0) (four 0) (four 4) (at8 5) 0 0 (eight_suits wide) (by decide) (move_ok ..)
      (move_takes ..) new_alone differ List.length_replicate).1 (by decide)
    simp only [step, opens, ne_eq, not_true_eq_false, if_false] at e
    rw [after_ok e₁] at e
    split_ifs at e with n3
    swap; · exact (ne (w := (y, w)) hy (Option.some.inj e)).elim
    obtain ⟨a, f₁, e⟩ := read_some e (ne (w := (y, w)) hy)
    obtain ⟨b, f₂, e⟩ := read_some e (ne (w := (y, w)) hy)
    obtain rfl : a = c' := Option.some.inj (Result.ok_injective (f₁.symm.trans e₄))
    have hb : b = c := Option.some.inj (Result.ok_injective (f₂.symm.trans e₂))
    unfold sharing at e
    obtain ⟨A, -, e⟩ := after_some e
    obtain ⟨k, -, e⟩ := after_some e
    obtain ⟨z, f₃, e⟩ := after_some e
    cases z with
    | Err a => exact (ne (w := (y, w)) hy (Option.some.inj e)).elim
    | Ok z =>
      refine ⟨_, _, z.1, z.2, ?_, f₃, ?_⟩
      · exact hb
      simp only [opens, ne_eq, not_true_eq_false, if_false]
      rw [after_ok e₁, if_pos n3, reading, if_pos no₂]
theorem source_ok {X : Tables} {pk : Party G → Bytes} {i seed hedge} {d : Bench G} {task period u joins old new z} (hd : d.procs 0 = none)
    (h : step X pk i seed hedge d (.inr (.open 0 task period u joins old new)) = some z) :
    ∃ x, (letI := X.ext; sealed.Source.new (arr _ u) (arr _ hedge) ⟨BitVec.ofFin period⟩) = .ok x := by
  by_contra hn
  simp only [step, opens, after] at h
  rw [if_neg (by simp [hd]), dif_neg hn] at h
  cases h
theorem guard_of (starts : Starts) : GuardIsCaller := fun G X seeds hedge S key ρ named old new i period u hs hi ht hT h1 h2 h3 hρ j hj truth hne => by
  obtain ⟨y, w, s, b, n, e, hw, -⟩ := (starts G X seeds hedge S key ρ named old new i period u hs hi ht hT h1 h2 h3).1 hρ
  have no : ¬ Approved truth new (G.committee i) := fun a => by
    rw [show G.committee i = ρ from (mem_filter.1 hρ).2] at a
    exact hne ((a.2.2.2 j hj).symm.trans (hT.2.1.2.2.2.2 j hj))
  refine ⟨⟨y, w, n, e, hw⟩, ?_⟩
  simp only [step, opens, after, reading]
  rw [if_neg (by simp), dif_pos (source_ok rfl e)]
  simp only [no, not_false_eq_true, if_true]
  split_ifs <;> rfl
theorem guard_old_of (starts : Starts) : GuardIsCallerOld := fun G X seeds hedge S key ρ named old new i period u hs hi ht hT h1 h2 h3 hS truth hne => by
  obtain ⟨x, y, w, s, b, n, e, hw, hc, -⟩ := (starts G X seeds hedge S key ρ named old new i period u hs hi ht hT h1 h2 h3).2 hS
  refine ⟨x, ⟨y, w, n, e, hw, hc⟩, ?_⟩
  have n3 : part (moveTask X S key ρ named old new) 1 = [3] := by
    rw [Refine.Helped.part, moveTask]
    erw [(short (M := machine X seeds i hedge) hs.laid.ok ht h3 fun r => X.hashOf "cohort" [if r = ρ then new else old]).2]; rfl
  have hf : (univ.filter fun j => Approved truth new (G.committee j)) = ∅ := by ext j; simp [hne j]
  simp only [step, opens, after]
  rw [if_neg (by simp), dif_pos (source_ok rfl e), if_neg (by rw [n3]; decide)]
  split
  · rfl
  · rw [if_pos n3, hf]; rfl
/-- A KEM that refuses one string of full length. -/
def strict : MoulinHelped.Kem := { Refine.Helped.Witness.scheme with
  gen := fun d => (List.replicate 1568 (max (d 0) 1), []), key := fun y => y.length = 1568 ∧ y ≠ List.replicate 1568 0 }
theorem refused_of (mk : MakingPart) : RefusedByCode := fun wide => by
  have hS : Suits eight strict := ⟨eight_laid, ⟨fun _ => List.length_replicate, fun _ _ _ => List.length_replicate, fun _ => Iff.rfl⟩, fun x => ⟨List.length_replicate, fun e => by
    have := (List.replicate_right_inj (by omega)).1 e
    have h : (1 : Fin 256) ≤ max (x 0) 1 := le_max_right ..
    rw [this] at h; exact absurd h (by decide)⟩, wide⟩
  have hon (j) (n : j ∉ eight.corrupt) : (strict.gen (seedsAt j)).1 = List.replicate 1568 (.ofNat 256 j.val) := by
    refine congrArg (List.replicate 1568) ?_
    revert n; fin_cases j <;> decide
  have tk := key_takes (K := Refine.Helped.Witness.scheme) hon 0 (at8 1) fun j _ => by rw [four_key]; exact List.length_replicate
  have fm := (Machine.formed_iff (ρ := 0) (y := four 0) eight_laid).2 ⟨tk.1.2.2.1, by rw [four_size]; decide, fun a ha c hc e => tk.2.2.1 (mem_union_left _ ha) (mem_union_left _ hc)
    (((congrArg (Making.keyAt · a) (ite_self _)).trans e).trans (congrArg (Making.keyAt · c) (ite_self _)).symm)⟩
  refine ⟨eight, strict, seedsAt, at8 1, four 0, hS, by decide, ?_⟩
  show Approved _ (four 0) 0 ∧ Formed (eight.threshold 0) #(eight.members 0) (eight.f 0) (four 0) ∧ _
  refine ⟨Machine.approved_of (M := machine Refine.Helped.Witness.tables seedsAt (at8 1) 0) (ρ := 0) (four_lists honest_seeds zero_le_one 0) |>.imp_right (·.imp_right (·.imp_right fun _ => tk.1.2.2.2.2)), fm,
    ⟨at8 0, by decide, by rw [four_key]; exact List.length_replicate, fun k => k.2 (four_key 0 0 (at8 0))⟩, fun r d hedge task period u sl n1 => ?_⟩
  let M := machine (tablesOf strict r d) seedsAt (at8 1) hedge
  have hM : M.Ok := ⟨hS, (by decide : at8 1 ∉ eight.corrupt)⟩
  obtain ⟨At, -, hv⟩ := mk eight M hM
  have go := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 (wallet (tablesOf strict r d) seedsAt (at8 1) hedge) {} {} 0 task period u none (four 0) [] ⟨sl, nofun, by rw [four_size]; norm_num, by decide⟩
    (by rw [Machine.kindOf, if_neg (by rw [n1]; simp), if_pos n1]) ⟨rfl, rfl⟩ ⟨rfl, .nil, fun _ => .none⟩
  dsimp only at go
  rw [Machine.order_make sl n1, if_neg fun v => (v.2.2.2.2 (at8 0) (show at8 0 ∈ mates (at8 1) (.keygen (eight.committee (at8 1))) by decide)).2 (four_key 0 0 (at8 0)), M.runs_self] at go
  obtain ⟨w, e₁, e₂, e₃, -⟩ := go ⟨nofun, nofun⟩
  refine ⟨w.2, e₁.trans (congrArg some (Prod.ext e₂ rfl)), ?_⟩
  have := e₃.procs 0
  generalize w.2.procs 0 = q at this
  cases this; rfl
end Refine.MoulinHelpedSealed.ChosenMoves
