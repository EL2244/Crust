import Refine.RimeWider.Witness.Session
/-! # The rounds of key generation on zeros -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt Picked)
open Rime (Strings gaussianSample xorBytes)
open Rime.Live (fine)
open AllLive (coef)
attribute [local irreducible] gaussianSample Rime.cells AllLive.Row.choose w1Encode Common.sampleInBall fine

variable {ρ : Row}
/-! ## The description -/
def descr (ρ : Row) : Bytes := ρ.title ++ zeros 64 ++ enrolments.flatten
def d₀ (ρ : Row) (β := false) : Description := ⟨ρ, descr ρ, β⟩
theorem part_flatten {n : ℕ} : ∀ {l : List Bytes}, (∀ b ∈ l, b.length = n) → ∀ k < l.length, part l.flatten (n * k) n = l[k]!
  | [], _, _, h => nomatch h
  | a :: l, h, 0, _ => by rw [part, Nat.mul_zero, List.drop_zero, List.flatten_cons, List.take_left' (h a List.mem_cons_self)]; rfl
  | a :: l, h, k + 1, hk => by
    rw [part, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.flatten_cons, List.drop_left' (h a List.mem_cons_self)]
    exact part_flatten (fun b hb => h b (List.mem_cons_of_mem _ hb)) k (by simpa using hk)
theorem enrolled_length : ∀ b ∈ enrolments, b.length = 4160 := fun b hb => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb; exact List.length_replicate
theorem enrolments_length : enrolments.flatten.length = 41600 := by
  rw [List.length_flatten, List.map_congr_left (g := fun _ => 4160) enrolled_length]; rfl
section
variable (h : Calm ρ)
include h
theorem head_length : (ρ.title ++ zeros 64).length = 69 := by rw [List.length_append, (tame h.listed).title.1, List.length_replicate]
theorem descr_length : (descr ρ).length = 41669 := by rw [descr, List.length_append, head_length h, enrolments_length]
theorem enrolment₀ {j : ℕ} (hj : j ∈ ρ.parties) : (d₀ ρ).enrolment j = enrolled j := by
  have := mem_parties.1 hj
  have n := h.sizes.1
  rw [← enrolments_get this.1 (by omega), ← part_flatten enrolled_length _ (show _ < 10 by omega)]
  show part (descr ρ) _ _ = _
  rw [part, ← List.drop_drop, descr, List.drop_left' (head_length h)]; rfl
theorem describe₀ (h9 : ρ ∈ nine) : Description.read (toy ρ) (descr ρ) = .ok (d₀ ρ) := by
  have n := h.sizes.1
  have t := (tame h.listed).title
  refine need_then (by rw [descr_length h]; omega) (must_then (a := ρ) ?_ (need_then ?_ (need_then (by rw [descr_length h, n])
    (ok_then (forM_ok fun j hj => need_then rfl (need_ok fun l hl => ?_)) rfl))))
  · rw [descr, List.append_assoc, List.take_left' t.1, t.2 h9]
  · rw [Row.digest, H_mute "row", descr, List.append_assoc, part, List.drop_left' t.1, List.take_left' List.length_replicate]
  · have := mem_parties.1 hj
    have := Finset.mem_Ico.1 hl
    show ¬ Alike ((d₀ ρ).enrolment j) ((d₀ ρ).enrolment l)
    rw [enrolment₀ h hj, enrolment₀ h (mem_parties.2 (by omega))]
    exact apart (by omega) (by omega) (by omega)
end

/-! ## Entries and replies -/
abbrev len (ρ : Row) (r j : ℕ) : ℕ := ρ.bodyLen (toy ρ) r j
/-- The reply of round r, and the replies of the rounds up to n. -/
def reply₀ (ρ : Row) (r : ℕ) : Bytes := zeros (ρ.entryAt (toy ρ) r (ρ.N + 1))
def replies₀ (ρ : Row) (n : ℕ) : List Bytes := (List.range' 1 n).map (reply₀ ρ)
theorem entryAt_le (φ : Fns) (r : ℕ) {j n : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) :
    ρ.entryAt φ r j + ρ.bodyLen φ r j + 4627 ≤ ρ.entryAt φ r (n + 1) := by
  have s (k : ℕ) (hk : 1 ≤ k) : ρ.entryAt φ r (k + 1) = ρ.entryAt φ r k + ρ.bodyLen φ r k + 4627 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Row.entryAt, Nat.add_sub_cancel, List.range'_1_concat, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_comm 1 k]
    omega
  induction h2 with
  | refl => exact (s j h1).ge
  | step h ih => rw [s _ (by omega)]; omega
/-- The run u has seen the replies of the rounds up to n. -/
structure Seen (β : Bool) (ρ : Row) (i n : ℕ) (u : Run) : Prop where (d : u.d = d₀ ρ β) (party : u.i = i) (replies : u.replies = replies₀ ρ n)
variable {β : Bool}
namespace Seen
variable {i n : ℕ} {u : Run} (s : Seen β ρ i n u)
include s
theorem row : u.d.ρ = ρ := by rw [s.d]; rfl
theorem row' : u.d.row = (d₀ ρ β).row := by rw [s.d]
theorem round : u.round = n + 1 := by rw [Run.round, s.replies, replies₀, List.length_map, List.length_range']
theorem body {r j : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n) (hj : j ∈ ρ.parties) : u.body (toy ρ) r j = zeros (len ρ r j) := by
  have := mem_parties.1 hj
  have := entryAt_le (ρ := ρ) (toy ρ) r this.1 this.2
  rw [Run.body, s.row, s.replies, replies₀, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range',
    show 1 + 1 * (r - 1) = r by omega]
  exact part_zeros (by omega)
theorem next : Seen β ρ i (n + 1) { u with replies := u.replies ++ [reply₀ ρ (n + 1)] } :=
  ⟨s.d, s.party, by simp only [s.replies, replies₀, List.range'_1_concat, List.map_append, Nat.add_comm 1 n]; rfl⟩
theorem opening (h : 7 ≤ n) {j : ℕ} (hj : j ∈ ρ.parties) : u.opening (toy ρ) j = zeros (352 * ρ.grid + 4416 + len ρ 7 j) := by
  rw [Run.opening, Run.pad, H_mute "contribution-pad", s.body (by omega) (by omega) hj, s.body (by omega) h hj, s.row,
    List.drop_replicate, show len ρ 5 j - 64 = 352 * ρ.grid + 4416 by show 64 + 352 * ρ.grid + 4416 - 64 = _; omega, xor_zeros]
  exact (List.replicate_add ..).symm
theorem record (h : 7 ≤ n) : u.record (toy ρ) = rec₀ (d₀ ρ β).row (64 * ρ.N) := by
  have e : ρ.parties.map (u.opening (toy ρ)) = ρ.parties.map fun j => zeros (352 * ρ.grid + 4416 + len ρ 7 j) :=
    List.map_congr_left fun j hj => s.opening h hj
  have z : pairOf (fun _ => ((0 : ℕ) : ℤ)) = 0 := rfl
  unfold Run.record
  simp only [s.row, s.row', e, List.map_map, Function.comp_def, unpackAt_zeros, unpackQ_zeros, List.map_const', List.sum_replicate, smul_zero,
    Nat.zero_mod, z, Common.image_zero, sub_zero, Run.rho, Run.salt, Run.toss, H_mute "salt", Description.did, H_mute "description-for-pads",
    H_mute "opening", flatMap_const, List.length_map, List.drop_replicate, List.take_replicate]
  rw [show ρ.parties.length = ρ.N from List.length_range']
  cases β
  exacts [record_zero _ fun _ => rfl, record_zero (ρ := ρ.mark) _ fun _ => rfl]
end Seen
theorem Seen.opens {i : ℕ} {u : Run} (s : Seen β ρ i 7 u) {j : ℕ} (hj : j ∈ ρ.parties) : u.Opens (toy ρ) j := by
  rw [Run.Opens, H_mute "contribution", s.body (by omega) (by omega) hj, s.opening le_rfl hj, List.take_replicate,
    Nat.min_eq_left (show 64 ≤ len ρ 5 j by show _ ≤ 64 + 352 * ρ.grid + 4416; omega)]
  exact ⟨rfl, fun p _ => by rw [unpackAt_zeros]; decide⟩
theorem view₀ (u : Run) (r : ℕ) : u.view (toy ρ) r = zeros 64 := by cases r <;> exact H_mute ..
theorem draw₀ (u : Run) (t x) : u.draw (toy ρ) t x = zeros 32 := H_mute ..
theorem entry₀ (u : Run) (n : ℕ) : u.entry (toy ρ) (zeros n) = .ok ({ u with mine := zeros n }, zeros (n + 4627)) := by
  rw [show zeros (n + 4627) = zeros n ++ zeros 4627 from List.replicate_add ..]; rfl
theorem with_body {x : Run × Bytes} {b : Bytes} (h : x.2 = b) : (pure x : Except Why _) = .ok (x.1, b) := by rw [← h]; rfl

/-! ## The rounds -/
/-- The run u of party i waits for the reply of round n + 1. -/
structure At (β : Bool) (ρ : Row) (i n : ℕ) (u : Run) : Prop extends Seen β ρ i n u where
  mine : u.mine = zeros (len ρ (n + 1) i)
  seeds : n = 0 → u.seeds = fun _ => zeros 32
  signer : n = 7 → u.signer.isSome
variable (h : Calm ρ) {i : ℕ} (hi : i ∈ ρ.parties)
include hi
theorem others_length : (ρ.parties.erase i).length = ρ.N - 1 := by
  rw [List.length_erase_of_mem hi, Row.parties, List.length_range']
theorem second₀ {u : Run} (s : Seen β ρ i 1 u) (e : u.seeds = fun _ => zeros 32) : (u.second (toy ρ)).2 = zeros (len ρ 2 i) := by
  have n : ρ.dealt (toy ρ) i i = [] := List.filter_eq_nil_iff.2 fun _ _ k => (of_decide_eq_true k).1 rfl
  have p := (List.perm_cons_erase hi).map fun l => (ρ.dealt (toy ρ) i l).length
  simp only [Run.second, Run.sealed, Run.others, H_mute "seal", e, xor_zeros, flatMap_const, flatMap_zeros, s.row, s.party]
  rw [List.sum_map_mul_left]
  refine congrArg (fun n => zeros (32 * n)) ?_
  have := p.sum_eq
  rw [List.map_cons, List.sum_cons, n, List.length_nil, Nat.zero_add] at this
  exact this.symm
include h
theorem begin₀ (fresh : Bytes) :
    ∃ u, Run.begin (toy ρ) (d₀ ρ β) (seedOf i) i fresh = .ok (u, zeros (len ρ 1 i + 4627)) ∧ At β ρ i 0 u := by
  have go {w : Run} {F : Except Why (Run × Bytes)} (e : Seen β ρ i 0 w) (a : w.seeds = fun _ => zeros 32)
      (k : F = .ok ({ w with mine := zeros (len ρ 1 i) }, zeros (len ρ 1 i + 4627))) :
      ∃ u, F = .ok (u, zeros (len ρ 1 i + 4627)) ∧ At β ρ i 0 u :=
    ⟨_, k, ⟨e.d, e.party, e.replies⟩, rfl, fun _ => a, fun k => absurd k (by decide)⟩
  have c : (ρ.parties.erase i).flatMap (fun _ => zeros 1568) = zeros (1568 * (ρ.N - 1)) := by rw [flatMap_const, others_length hi]
  let u : Run := ⟨d₀ ρ β, seedOf i, i, (toy ρ).H "run" [seedOf i, (d₀ ρ β).did (toy ρ), fresh], [], default, default, [], none⟩
  refine go (w := { u with pair := fun _ => zeros 32, seeds := u.draw (toy ρ) "seed" }) ⟨rfl, rfl, rfl⟩ (funext (draw₀ _ _))
    (need_then ⟨hi, (enrolment₀ h hi).trans (enrol₀ i).symm⟩ ?_)
  show Run.entry _ _ (_ ++ (ρ.parties.erase i).flatMap fun _ => zeros 1568) = _
  rw [c, H_mute "coin-commitment", ← List.replicate_add]
  exact entry₀ ..
theorem start₀ (h9 : ρ ∈ nine) (fresh : Bytes) :
    ∃ u, Run.start (toy ρ) (seedOf i) i (descr ρ) fresh = .ok (u, zeros (len ρ 1 i + 4627)) ∧ At false ρ i 0 u :=
  have ⟨u, e, a⟩ := begin₀ h hi fresh
  ⟨u, ok_then (describe₀ h h9) e, a⟩
theorem agrees₀ {u : Run} (t : Seen β ρ i 3 u) : u.Agrees (toy ρ) := by
  intro m hm l hl
  rw [Run.held, t.row, t.party] at hm
  rw [t.row] at hl ⊢
  have m1 := (mem_holding.1 hm).1
  have u1 := (holders_mem (fills ρ h.listed) h.listed (show _ ∈ ρ.holders (toy ρ) by
    rw [getElem!_pos _ m m1]; exact List.getElem_mem _)).2 hl
  have z {j : ℕ} (k : m ∈ ρ.held (toy ρ) j) : part (zeros (len ρ 3 j)) (64 * (ρ.held (toy ρ) j).idxOf m) 64 = zeros 64 :=
    part_zeros (by have := List.idxOf_lt_length_of_mem k; show _ ≤ 64 * _; omega)
  dsimp only
  rw [t.party, t.body (by omega) le_rfl (mem_parties.2 (Finset.mem_Icc.1 u1)), t.body (by omega) le_rfl hi, z hm,
    z (mem_holding.2 ⟨m1, Finset.singleton_subset_iff.2 hl⟩)]
omit hi in
theorem fifth₀ {u : Run} (s : Seen β ρ i 4 u) : u.fifth (toy ρ) = .ok (u, zeros (len ρ 5 i)) := by
  refine ok_then (blame_ok fun j hj => ?_) (must_then (every_zero fun m => by rw [s.row]; exact piece₀ h ..) ?_)
  · rw [s.row] at hj
    rw [H_mute "coin-commitment", s.body le_rfl (by omega) hj, List.take_replicate, Nat.min_eq_left (show 64 ≤ len ρ 1 j from Nat.le_add_right ..)]
  · simp only [sum_none, H_mute "keygen-mask", H_mute "contribution", Run.pad, H_mute "contribution-pad", num_zeros, tens_zeros, coef_zero, smul_zero, Nat.cast_zero,
      mul_zero, List.map_const', List.sum_replicate, add_zero, Common.image_zero, Int.zero_emod, Int.toNat_zero,
      packed_zero _ _ fun _ => rfl, packed_zero 23 6 (entry_zero 6), s.row, ← List.replicate_add]
    rw [show 32 * ρ.grid * 11 = 352 * ρ.grid by ring, xor_zeros, ← List.replicate_add, ← Nat.add_assoc]; rfl
omit hi in
theorem eighth₀ (h' : Calm (d₀ ρ β).row) {u : Run} (s : Seen β ρ i 7 u) :
    u.eighth (toy ρ) = .ok ({ u with signer := some (signer₀ (d₀ ρ β).row i) }, []) := by
  refine ok_then (blame_ok fun j hj => ?_) (ok_then (a := group₀ (d₀ ρ β).row)
    (by rw [s.record le_rfl, s.row']; cases β <;> exact on₀ h'.listed) (ok_then (by rw [s.party]; cases β <;> exact assemble₀ h' ..) rfl))
  exact s.opens (s.row ▸ hj)
omit h in
theorem checks {n : ℕ} {u : Run} (s : At β ρ i n u) {f : Unit → Except Why Next} {y} (k : f () = y) :
    (need ((reply₀ ρ (n + 1)).length = u.d.ρ.entryAt (toy ρ) u.round (u.d.ρ.N + 1)) .malformed >>= fun _ =>
      need (Run.body (toy ρ) { u with replies := u.replies ++ [reply₀ ρ (n + 1)] } u.round u.i = u.mine) .coordinator >>= f) = y :=
  need_then (by rw [s.row, s.round]; exact List.length_replicate)
    (need_then (by rw [s.round, s.next.body (by omega) le_rfl (s.party ▸ hi), s.party, s.mine]) k)
theorem step₀ (h' : Calm (d₀ ρ β).row) {n : ℕ} (hn : n < 7) {u : Run} (s : At β ρ i n u) : ∃ u', u.reply (toy ρ) (reply₀ ρ (n + 1)) =
    .ok (.send u' (zeros (len ρ (n + 2) i + 4627))) ∧ At β ρ i (n + 1) u' := by
  have t := s.next
  have go {w : Run} {F : Except Why Next} (e : Seen β ρ i (n + 1) w) (b : n + 1 = 7 → w.signer.isSome)
      (k : F = .ok (.send { w with mine := zeros (len ρ (n + 2) i) } (zeros (len ρ (n + 2) i + 4627)))) :
      ∃ u', F = .ok (.send u' (zeros (len ρ (n + 2) i + 4627))) ∧ At β ρ i (n + 1) u' :=
    ⟨_, k, ⟨e.d, e.party, e.replies⟩, rfl, fun k => absurd k (by omega), b⟩
  have r := s.round
  interval_cases n
  · refine go (w := (Run.second (toy ρ) { u with replies := u.replies ++ [reply₀ ρ (0 + 1)] }).1) ⟨t.d, t.party, t.replies⟩ (by omega)
      (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    rw [r]; exact ok_then (with_body (second₀ hi t (s.seeds rfl))) (ok_then (entry₀ ..) rfl)
  · refine go (w := (Run.third (toy ρ) { u with replies := u.replies ++ [reply₀ ρ (1 + 1)] }).1) ⟨t.d, t.party, t.replies⟩ (by omega)
      (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    have b : (Run.third (toy ρ) { u with replies := u.replies ++ [reply₀ ρ (1 + 1)] }).2 = zeros (len ρ 3 i) := by
      simp only [Run.third, H_mute "seed-digest", flatMap_const, Run.held, s.row, s.party]; rfl
    rw [r]; exact ok_then (with_body b) (ok_then (entry₀ ..) rfl)
  · refine go t (by omega) (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    rw [r]
    exact need_then (agrees₀ h hi t) (ok_then (with_body (draw₀ ..)) (ok_then (entry₀ _ 32) rfl))
  · refine go t (by omega) (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    rw [r]; exact ok_then (fifth₀ h t) (ok_then (entry₀ ..) rfl)
  · refine go t (by omega) (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    rw [r]; exact ok_then rfl (ok_then (entry₀ _ 0) rfl)
  · refine go t (by omega) (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    rw [r]; exact ok_then (with_body (H_mute "draw" _ 32)) (ok_then (entry₀ _ 32) rfl)
  · refine go (w := { u with replies := u.replies ++ [reply₀ ρ (6 + 1)], signer := some (signer₀ (d₀ ρ β).row i) })
      ⟨t.d, t.party, t.replies⟩ (fun _ => rfl)
      (checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_))
    rw [r]; exact ok_then (eighth₀ h h' t) (ok_then (entry₀ _ 0) rfl)
omit h in
theorem last₀ {u : Run} (s : At β ρ i 7 u) :
    ∃ a, u.reply (toy ρ) (reply₀ ρ 8) = .ok (.done a (rec₀ (d₀ ρ β).row (64 * ρ.N)) (zeros 64 ++ reply₀ ρ 8)) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (s.signer rfl)
  refine ⟨a, checks hi s (ok_then (blame_ok fun _ _ => rfl) ?_)⟩
  rw [if_pos s.round, s.record le_rfl, view₀]
  exact must_then ha rfl
end Refine.RimeWider.Witness
