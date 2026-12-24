import Rime.Counted.Proof.Bytes.Sized
import Rime.Counted.Proof.Bytes.String
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Strings
open Classical Function Cost.Val
open Rime
open Common (Bytes)
open Cost.Data (code)
variable {x : Caps} {E : Library} {v : Val} {c c' c'' : Code} {a m m' m'' : ℕ}

def isH : Ora x.T → Bool | .h _ => true | _ => false
def plainKey (z : Ora x.T) : Val := if x.C.sort (x.C.code z) = z then code (x.C.code z) else pair (num 0) (code (0, z))
def oraPiece (spare : Bool) (z : Ora x.T) : Piece := if spare ∧ ¬ isH z then .long (code (1, z))
  else if x.C.sort (x.C.code z) = z then .str (x.C.code z) else .long (code (0, z))
def oraKey (spare : Bool) (z : Ora x.T) : Val := if spare ∧ ¬ isH z then pair (num 0) (code (1, z)) else plainKey z
theorem tag_ora (z : Ora x.T) : ∃ k < 4, (code z).fst = num k ∧ (k = 0 ↔ isH z) ∧ (k = 1 ↔ ∃ y, z = .a y) ∧ (k = 3 ↔ ∃ y, z = .f y) := by
  cases z <;> exact ⟨_, by omega, rfl, by simp [isH]⟩
theorem tag_pt (z : Point x.G) : ∃ k < 32, (code z).fst = num k ∧ (k = 2 ↔ ∃ y, z = .other y) := by
  cases z <;> exact ⟨_, by omega, rfl, by simp⟩
theorem tag_ev {k j : ℕ} {p : Prop} (h : run E c v = pure (num k, m)) (l : k < 32) (hj : j < 4) (e : k = j ↔ p) :
    Ev E v p (sized 2) (ap .eq c (.num j)) (m + 14) := by
  have A : Ev E v k (sized 6) c m := ⟨_, _, h, sized_num.2 ⟨rfl, size_lt.2 l⟩, le_rfl⟩
  have B := ev_num (E := E) (v := v) j 3 (size_lt.2 hj)
  exact ((inferInstance : Ev E v (k = j) (sized _) _ _).test e).le (by omega)
def keyWork (z : Ora x.T) : ℕ := if Heavy z then 2 ^ 30 + 2 ^ 23 + 2 ^ 18 else 900000
abbrev Gives (E : Library) (v u : Val) (c : Code) (m : ℕ) : Prop := Ev E v () (fun _ w => w = u) c m
theorem gives_if {p : Prop} {b : ℕ} {u u' : Val} (h : Ev E v p (sized b) c m) (h' : p → Gives E v u c' m') (h'' : ¬ p → Gives E v u' c'' m'') :
    Gives E v (if p then u else u') (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun e => by rw [if_pos e]; exact h' e) fun e => by rw [if_neg e]; exact h'' e
abbrev privateKey (j : ℕ) : Code := .pair (.num 0) (.pair (.num j) .id)
theorem private_ev (j : ℕ) (hj : j < 2) : Gives E v (pair (num 0) (pair (num j) v)) (privateKey j) 6 :=
  ⟨_, _, rfl, rfl, by have := Nat.size_le.2 (show j < 2 ^ 1 from hj); simp only [Nat.size_zero]; omega⟩
variable (h : x.ρ ∈ Rime.rows)
include h
theorem own_key : Made 101000 fun c => ∀ E a (z : Ora x.T), (code z).size ≤ a → Few 10 z →
    Gives E (code z) (if x.C.Own z then code (x.C.code z) else pair (num 0) (code (0, z))) c (keyWork z + 60 * a - 100) := by
  apply Exists.intro; refine ⟨fun E a z hs hk => ?_, ?_⟩
  · have A := gives_if ((sized_at h).spec E a z hs hk) (fun _ => ((str_at h).spec E 10 a z hs hk).keep fun u p => by
      have Y : Ev E (pair (code z) u) (x.C.code z) (sized (a + strMore z)) .snd 1 := ev_snd p
      have L : Ev E (pair (code z) u) (x.C.code z).length (sized (wd (a + strMore z))) _ _ := inferInstance
      have K := ev_num (E := E) (v := pair (code z) u) (2 ^ 64) 66 (by decide +kernel)
      exact gives_if (p := (x.C.code z).length < 2 ^ 64) ((sub_ev K L).branch (fun _ u => by rw [(sized_num.1 u).1]; simp; omega) ev_true ev_false)
        (fun _ => Y.as fun _ e => e.1) fun _ => evAfter (c' := .fst) (private_ev 0 (by decide)) rfl) fun _ => private_ev 0 (by decide)
    refine (A.as fun _ e => e.trans ?_).le ?_
    · rw [own_iff]; split_ifs <;> first | rfl | tauto
    · have := wd_small (a + strMore z)
      generalize wd (a + strMore z) = u at *
      clear A; unfold strWork listWork keyWork; unfold strMore at *; split_ifs at * <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem fips_key : Made 1101020 fun c => ∀ E a (y : Bytes), (code y).size ≤ a →
    Gives E (pair (num 3) (code y)) (plainKey (x := x) (.f y)) c (700010 + 66 * a) := by
  apply Exists.intro; refine ⟨fun E a y hs => ?_, ?_⟩
  · have A := gives_if (evAfter (v := pair (num 3) (code y)) (c' := .snd) ((typed_at h).spec E a y _ ⟨rfl, hs⟩) rfl)
      (fun _ => private_ev 0 (by decide)) fun _ => (⟨_, _, rfl, rfl, le_rfl⟩ : Gives E _ (code y) .snd 1)
    refine (A.as fun _ e => e.trans ?_).le (by omega)
    rw [plainKey, sorted_iff h]
    split_ifs <;> first | rfl | contradiction
  · exact Sized.out.trans (by decide +kernel)
theorem plain_key : Made 1205000 fun c => ∀ E a (z : Ora x.T), (code z).size ≤ a → Few 10 z →
    Gives E (code z) (plainKey z) c (keyWork z + 66 * a - 10) := by
  refine ⟨.ite (ap .eq .fst (.num 3)) (fips_key h).code (.ite (.ite .fst (.num 0) (ap .eq (.comp .fst .snd) (.num 2)))
    (.ite (.comp (rooted_at h).code (.comp .snd .snd)) (.comp .snd .snd) (privateKey 0)) (own_key h).code), fun E a z hs hk => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have w : 750000 ≤ keyWork z := by unfold keyWork; split_ifs <;> omega
  obtain ⟨k, l, e, e₀, -, e₃⟩ := tag_ora z
  have T₁ := tag_ev (E := E) (c := .fst) (v := code z) (congrArg (fun u => pure (u, 1)) e) (by omega) (by decide) e₃
  have T₂ : Ev E (code z) (∃ y, z = .h (.other y)) (sized 2) (.ite .fst (.num 0) (ap .eq (.comp .fst .snd) (.num 2))) 20 := by
    refine ((⟨_, _, rfl, e, le_rfl⟩ : Gives E (code z) (num k) .fst 1).branch (p := ¬ isH z) (fun _ u => by simp [u, e₀])
      (fun n => ev_false (by rintro ⟨y, rfl⟩; exact n rfl)) (m'' := 17) fun n => ?_).le (by omega)
    obtain ⟨y, rfl⟩ : ∃ y, z = .h y := by cases z <;> first | exact ⟨_, rfl⟩ | exact absurd nofun n
    obtain ⟨j, l', e', e₂⟩ := tag_pt y
    exact tag_ev (m := 3) (by rw [← e']; rfl) l' (by decide) (e₂.trans (by simp))
  refine (T₁.branch (fun _ => test_zero) (m' := 700010 + 66 * a) (m'' := keyWork z + 60 * a - 50) ?_ fun n₁ =>
    (T₂.branch (fun _ => test_zero) (m' := 40020 + 3 * a) (m'' := keyWork z + 60 * a - 100) ?_ fun n₂ => ?_).le (by omega)).le (by omega)
  · rintro ⟨y, rfl⟩; exact (fips_key h).spec E a y (le_pair hs).2
  · rintro ⟨y, rfl⟩
    have A := gives_if (evAfter (v := code (Ora.h (.other y) : Ora x.T)) (c' := .comp .snd .snd)
      ((rooted_at h).spec E a y _ ⟨rfl, (le_pair (le_pair hs).2).2⟩) rfl)
      (fun _ => (⟨_, _, rfl, rfl, le_rfl⟩ : Gives E _ (code y) (.comp .snd .snd) 3)) fun _ => private_ev 0 (by decide)
    refine (A.as fun _ e => e.trans ?_).le (by omega)
    rw [plainKey, sorted_iff h]; rfl
  · refine ((own_key h).spec E a z hs hk).as fun _ e => e.trans ?_
    have e' : x.C.sort (x.C.code z) = z ↔ x.C.Own z := by
      have := sorted_iff h z
      split at this
      exacts [absurd ⟨_, rfl⟩ n₁, absurd ⟨_, rfl⟩ n₂, this]
    exact if_congr e'.symm rfl rfl
theorem ora_key (spare : Bool) : Made 1205100 fun c => ∀ E a (z : Ora x.T), (code z).size ≤ a → Few 10 z →
    Gives E (code z) (oraKey spare z) c (keyWork z + 66 * a) := by
  have w (z : Ora x.T) : 750000 ≤ keyWork z := by unfold keyWork; split_ifs <;> omega
  cases spare
  · exact Made.imp (plain_key h) fun _ H E a z hs hk => ((H E a z hs hk).as fun _ u => u.trans (if_neg (by simp)).symm).le (by omega)
  · refine ⟨.ite .fst (privateKey 1) (plain_key h).code, fun E a z hs hk => ?_, Sized.out.trans (by decide +kernel)⟩
    have := w z
    obtain ⟨k, l, e, e₀, -⟩ := tag_ora z
    refine ((⟨_, _, rfl, e, le_rfl⟩ : Gives E (code z) (num k) .fst 1).branch (p := ¬ isH z) (fun _ u => by simp [u, e₀])
      (fun n => ?_) fun n => ?_).le (show 1 + max 6 (keyWork z + 66 * a - 10) + 1 ≤ _ by omega)
    · exact (private_ev 1 (by decide)).as fun _ u => u.trans (if_pos ⟨rfl, n⟩).symm
    · exact ((plain_key h).spec E a z hs hk).as fun _ u => u.trans (if_neg fun c => n c.2).symm
theorem key_size (spare : Bool) {k : ℕ} {z : Ora x.T} (hk : Few k z) : (oraKey spare z).size ≤ (code z).size + strMore z := by
  have := str_len h hk
  have : 2 ^ 11 ≤ strMore z := by unfold strMore; split_ifs <;> omega
  unfold oraKey plainKey; split_ifs
  · change _ + ((num 1).size + (code z).size + 1) + 1 ≤ _; simp only [Val.size, Nat.size_zero, Nat.size_one]; omega
  · rw [Cost.Met.bytes_size]; omega
  · change _ + ((num 0).size + (code z).size + 1) + 1 ≤ _; simp only [Val.size, Nat.size_zero]; omega
omit h in
theorem back_cases (θ : Ghost x) (z : Ora x.T) : back θ z = z ∨ ∃ p, z = .h (.description p) := by
  unfold back; split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem piece_key (θ : Ghost x) (spare : Bool) {z : Ora x.T} (hp : ∀ p, z = .h (.description p) → p.name.length < 256) :
    pieceAt θ (oraPiece spare z) = (3, oraKey spare (back θ z)) := by
  have own (p : Description x.G) (l : p.name.length < 256) : x.C.sort (x.C.code (.h (.description p))) = .h (.description p) := by
    refine sort_code h ⟨l, ?_⟩
    have := (row_small h).1
    change (x.C.code (.h (.description p))).length < _
    rw [params_split]
    simp only [List.length_append, Shake.padded_params, le64_length, Encoding.flat_len _ 2592 bytes_length, List.length_ofFn,
      List.length_cons, le16_length, List.length_nil]
    omega
  rcases back_cases θ z with e | ⟨p, rfl⟩
  · unfold oraPiece oraKey plainKey; rw [e]; split_ifs with a b
    · rfl
    · exact congrArg (fun y => (3, code y)) ((move_sorted h θ hp b).trans (by rw [e]))
    · rfl
  · have a := own p (hp p rfl); have b := own (real θ p) (hp p rfl)
    rw [oraPiece, oraKey, plainKey, if_neg (fun c => c.2 rfl), if_pos a, if_neg (fun c => c.2 rfl), if_pos (show _ = back θ _ from b)]
    exact congrArg (fun y => (3, code y)) (move_sorted h θ hp a)
end Rime.Counted.Strings
