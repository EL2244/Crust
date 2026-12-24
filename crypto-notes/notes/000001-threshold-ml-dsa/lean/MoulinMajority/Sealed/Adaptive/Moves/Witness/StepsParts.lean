import MoulinMajority.Sealed.Adaptive.Moves.Witness.StepsBase
import MoulinMajority.Proof.ByteEncode
/-! # The hashes that a machine reads, and the parts of the two tasks -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Byte (le_length lenBytes encode_cons decode_encode)
set_option exponentiation.threshold 2100
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i : Party G} {x : Party G → Dig} {t : Task G} {y : List Bytes} {name : Bytes} {pk : Party G → Bytes}

/-! ## Points that one call answers -/
theorem at_input {z : Spot G} {f} (v : T.value pk z = (T.input pk z).elim (.ask (.inr (.inr (.inl z))) .ret) fun f => (fun y => cutSpot z (bytesOf f y)) <$> fn f) (e : T.input pk z = some f) :
    pointAt T o pk (.inl (.inr z)) = cutSpot z (bytesOf f (o (.inr (.inl f)))) := by
  show eval o (T.value pk z) = _
  rw [v, e]; rfl
theorem at_further {z : More G} {f} (v : ∀ cx, valueMore pk cx z = (further pk cx z).elim (.ask (.inr (.inr (.inr z))) .ret) fun f => (fun y => cutMore z (bytesOf f y)) <$> fn f)
    (e : further pk (eval o (T.cohorts pk)) z = some f) : pointAt T o pk (.inr z) = cutMore z (bytesOf f (o (.inr (.inl f)))) := by
  show eval o (valueMore pk _ z) = _
  rw [v, e]; rfl
theorem at_hash {r f} (e : T.input pk (.hash r) = some f) : pointAt T o pk (.inl (.inr (.hash r))) = lead o 64 f := at_input (z := .hash r) rfl e
theorem brief_of {l : List Bytes} {n m : ℕ} (a : l.length ≤ n) (b : ∀ p ∈ l, p.length ≤ m) (c : n < 2 ^ 64 := by norm_num) (d : m < 2 ^ 64 := by norm_num) : Brief l :=
  ⟨a.trans_lt c, fun p u => (b p u).trans_lt d⟩
theorem brief_one {p : Bytes} (h : p.length < 2 ^ 64) : Brief [p] := ⟨by simp, List.forall_mem_singleton.2 h⟩
theorem hashes (s : Store G) : Hashes o (answers T K o i s) where
  ora _ _ := rfl
  part _ _ _ w h := at_hash (r := .part w.bytes) (if_pos (brief_one h))
  cts c h := at_hash (r := .part c.bytes) (if_pos (brief_one h))
  view _ th _ l a b := at_hash (r := .view th l.common l.row) (if_pos ⟨by simp, List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 (by
    rw [List.length_flatMap]; simp only [List.length_ofFn, List.map_const', List.sum_replicate_nat]; omega)⟩⟩)
  rid _ _ u a b c d := at_hash (r := .rid u.parts u.row) (if_pos ⟨brief_of (n := 265) (m := 300) (by rw [List.length_append, List.length_map]; omega) fun p m =>
    (List.mem_append.1 m).elim (b p) fun m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp, c⟩)

/-! ## The hashes of the committees -/
theorem few (hG : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn
  simpa using this
theorem cohorts_at {ρ} (ne : (G.members ρ).Nonempty) : eval o (T.cohorts (keysOf K x)) ρ = hashAt T K o x ρ := by
  obtain ⟨j, m⟩ := ne
  obtain ⟨b, e⟩ := min_of_mem m
  unfold Site.cohorts
  rw [eval_map]
  erw [eval_each]
  rw [e, hashAt, lead_hash, ← (mem_filter.1 (mem_of_min e)).2]; rfl
theorem cohorts_own (j : Party G) : eval o (T.cohorts (keysOf K x)) (G.committee j) = hashAt T K o x (G.committee j) := cohorts_at ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
theorem key_length (ev : T.Even K) (j : Party G) : (keysOf K x j).length = 1568 := ev.2 _
theorem at_cohort (hG : G.Fit) (ev : T.Even K) {ρ} (ne : (G.members ρ).Nonempty) : List.ofFn (pointAt T o (keysOf K x) (.inl (.inr (.hash (cohort (G := G) ρ).raw)))) = hashAt T K o x ρ := by
  have b : Brief [T.bytes (keysOf K x) ρ] := brief_one (by
    have := few hG ρ
    rw [Site.bytes, List.length_append, List.length_append, List.length_flatMap, ev.1]
    simp only [key_length ev, List.map_const', List.sum_replicate_nat, length_sort, List.length_map, List.length_cons, List.length_nil]; omega)
  have n : [List.replicate ρ (0 : Fin 256)].getLast? ≠ some (text "sealed") := fun e => by
    have : (115 : Fin 256) ∈ List.replicate ρ 0 := by rw [show List.replicate ρ (0 : Fin 256) = text "sealed" from Option.some.inj e]; decide +kernel
    exact absurd (List.eq_of_mem_replicate this) (by decide)
  refine congrArg List.ofFn (at_hash (r := .rid [List.replicate ρ 0] []) ((if_neg fun c => n c.2).trans ?_))
  simp only [List.headD_cons, List.length_replicate]
  exact if_pos ⟨trivial, trivial, ne, b⟩

/-! ## The parts -/
theorem hash_length {key w} (e : fixed o (keyHash key) = .pure w) : w.length = 64 := eval_of e ▸ List.length_ofFn
theorem parts_short (hG : Ready G) (p : Parts T K o x t y name) : Kind t ∧ y.length ≤ 9 ∧ (∀ u ∈ y, u.length ≤ 300) ∧ y.getLast? = some (text "sealed") := by
  have n : (points G).length ≤ 128 := by rw [points, List.length_map, length_sort]; exact few hG.1 0
  have l (k) : ((points G).flatMap (le k)).length = (points G).length * k := by rw [List.length_flatMap]; simp [le_length]
  have a (ρ) : (hashAt T K o x ρ).length = 64 := List.length_ofFn
  have v : (text "moulin-m-1").length = 10 ∧ (text "sealed").length = 6 := by decide +kernel
  cases p with
  | one => exact ⟨.inl rfl, by simp [bornParts], by simp [bornParts, counted, l, a, v, le_length]; omega, rfl⟩
  | two key name w home hn hw => exact ⟨.inr ⟨key, home, rfl⟩, by simp [handedParts], by simp [handedParts, l, a, v, le_length, hn, hash_length hw]; omega, rfl⟩
theorem parts_brief (hG : Ready G) (p : Parts T K o x t y name) : Brief y ∧ Brief [encode y] ∧ decodeParts (encode y) = some y := by
  obtain ⟨-, a, b, -⟩ := parts_short hG p
  have all (l : List Bytes) (h : ∀ y ∈ l, y.length ≤ 300) : (encode l).length ≤ l.length * 700 := by
    induction l with
    | nil => simp [encode_form]
    | cons p l ih =>
      have a := ih fun q m => h q (.tail _ m); have b := h p (.head _)
      have c : lenBytes p.length ≤ p.length + 1 := by have := Nat.log2_le_self (8 * p.length); unfold lenBytes; omega
      rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length]; omega
  have := all y b
  exact ⟨brief_of a b, brief_one (by omega), decode_encode _ (lt_of_le_of_lt (b := 2 ^ 13) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))⟩
theorem parts_shape (p : Parts T K o x t y name) : shape y t.committee (target t) = some (bare t, name) := by
  have all (k) (a : Bytes) (u : a.length = 1) : ((G.members 0).filter fun i => (a ++ (points G).flatMap (le (k + 1))).tail.contains (.ofNat 256 (G.point i))) = G.members 0 :=
    filter_true_of_mem fun j m => by
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 u
      rw [List.singleton_append, List.tail_cons, List.contains_iff_mem]
      exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨j, (mem_sort _).2 m, rfl⟩, List.mem_map.2 ⟨0, by simp, by simp⟩⟩
  cases p with
  | one =>
    have s := all 0 (le 1 (points G).length) (le_length ..)
    show shape (G := G) [text "moulin-m-1", [1], [0], _, le 1 (points G).length ++ (points G).flatMap (le 1), [], text "sealed"] 0 0 = _
    exact (if_pos ⟨rfl, by rw [s]; rfl⟩).trans (if_pos ⟨rfl, rfl, s, rfl⟩)
  | two key name w home hn hw =>
    obtain ⟨_, _, ρ, _, _⟩ := key
    obtain rfl : ρ = 0 := home
    have s := all 1 (le 1 (points G).length) (le_length ..)
    show shape (G := G) [text "moulin-m-1", [3], [0], _, le 1 (points G).length ++ (points G).flatMap (le 2), name, _, w, text "sealed"] 0 1 = _
    refine (if_pos ⟨rfl, by rw [s]; rfl⟩).trans ((if_pos ⟨rfl, hn, rfl⟩).trans ?_)
    rw [s]; rfl
theorem parts_names (hG : Ready G) (p : Parts T K o x t y name) : Names (eval o (T.cohorts (keysOf K x))) (bare t) y := by
  obtain ⟨a, b, -⟩ := parts_brief hG p
  have s := parts_shape p
  cases p with
  | one => exact ⟨a, b, congrArg (Option.map (·.1)) s, hG.2.1, hG.2.1, (cohorts_at hG.2.1).symm, nofun⟩
  | two key name w home hn hw =>
    obtain ⟨_, _, ρ, _, _⟩ := key
    obtain rfl : ρ = 0 := home
    exact ⟨a, b, congrArg (Option.map (·.1)) s, hG.2.1, hG.2.2.1, (cohorts_at hG.2.1).symm, fun _ => (cohorts_at hG.2.2.1).symm⟩
theorem parts_ok (hG : Ready G) (p : Parts T K o x t y name) : t.Ok := by
  have p₀ := (hG.1.2 0).2.2.resolve_left hG.2.1.ne_empty
  have p₁ := (hG.1.2 1).2.2.resolve_left hG.2.2.1.ne_empty
  cases p with
  | one => exact ⟨subset_rfl, hG.2.1, p₀.2.1, trivial⟩
  | two key name w home =>
    show G.members 0 ⊆ G.members key.committee ∧ _ ∧ G.threshold key.committee ≤ _ ∧ 1 ≠ key.committee ∧ G.params 1 = G.params key.committee ∧ _
    rw [home]; exact ⟨subset_rfl, hG.2.1, p₀.2.1, one_ne_zero, p₁.2.2.trans p₀.2.2.symm, hG.2.2.1⟩
/-- The hash that enters the names of the keys. -/
theorem context_at (hG : Ready G) (_ev : T.Even K) (p : Parts T K o x t y name) {s : Store G} (pk : s.2.pk = keysOf K x) :
    eval (answers T K o i s) (contextOf t y) = if t matches .reshare .. then lead o 64 (hashIn "task" y) else block 64 (y.getD 3 []) 0 := by
  have n := parts_names hG p
  cases p with
  | one => rfl
  | two key name w home hn hw =>
    show pointAt T o s.2.pk (.inr (.context _ key.committee 1)) = _
    rw [pk]
    exact at_further (z := .context _ key.committee 1) (fun _ => rfl) (if_pos ⟨_, ⟨0, 0, key.committee, 0, 0⟩, rfl, n⟩)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
