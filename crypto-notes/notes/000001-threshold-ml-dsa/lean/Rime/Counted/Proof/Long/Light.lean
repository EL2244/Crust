import Rime.Counted.Proof.Bytes.Parts
import Rime.Counted.Proof.Long.Join
open Cost Rime.Counted.Witness Rime.Encoding
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Long
open Classical Cost.Val Rime.Counted.Strings
open Rime
open Common (Bytes Vec Fq)
open Rime.Encoding (digs wide)
open Cost.Data (code)
variable (x : Caps)

theorem view_made : Made 1519 fun g => ∀ E (V : Dig) (l : List Dig), l.length ≤ 5 →
    Ev E (code (V, l)) (x.C.code (.h (.view V 1 l []))) (sized 3858) g 107770 := by
  apply Exists.intro; refine ⟨fun E V l h => ?_, ?_⟩
  · have len := digs_len l
    have : Ev E (pair (code V) (code l)) (digs l) (sized 2562) _ _ := ((evAfter (c' := .snd) (join_log (J := 3) l (by omega) (by omega)) rfl).as
      fun _ u => sized_pack.2 ⟨u, by omega⟩).le (n := 46907) (by omega)
    refine Ev.mono (inferInstance : Ev E (pair (code V) (code l)) (Encoding.frame "rime/keygen/view" [V.bytes, le16 1, digs l, []]) (sized _) _ _)
      (fun _ u => sized_pack.2 ⟨u.1, ?_⟩) (by decide +kernel)
    change 8 * (Encoding.frame "rime/keygen/view" [V.bytes, le16 1, digs l, []]).length + 2 ≤ _
    rw [frame_len (by decide +kernel)]
    simp +ground only [List.map, List.sum_cons, bytes_length]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem two_made : Made 735 fun g => ∀ E (e : SecondEntry x.G), Ev E (code e) (x.C.code (.h (.entry (.two e)))) (sized 13378) g 170335 := by
  apply Exists.intro; refine ⟨fun E e => ?_, ?_⟩
  · obtain ⟨a, b⟩ := e
    refine Ev.mono (inferInstance : Ev E (pair (code (α := B 1568) a) (code b)) (Encoding.frame "rime/keygen/entry" [B.bytes (n := 1568) a ++ b.bytes]) (sized _) _ _)
      (fun _ u => sized_pack.2 ⟨u.1, ?_⟩) (by decide +kernel)
    change 8 * (Encoding.frame "rime/keygen/entry" [B.bytes (n := 1568) a ++ b.bytes]).length + 2 ≤ _
    rw [frame_len (by decide +kernel)]
    simp +ground only [List.map, List.sum_cons, List.length_append, bytes_length]
  · exact Sized.out.trans (by decide +kernel)
theorem round_made : Made 1324 fun g => ∀ E (V : Dig) (j : ℕ) (d : Dig), j ≤ 5 →
    Ev E (code (V, j, d)) (x.C.code (.h (.round V 2 j d))) (sized 1826) g 23828 := by
  apply Exists.intro; refine ⟨fun E V j d h => ?_, ?_⟩
  · have := hasAll j (a := 4) (size_lt.2 (by omega))
    refine Ev.mono (inferInstance : Ev E (pair (code V) (pair (code j) (code d))) (Encoding.frame "rime/keygen/round" [V.bytes, le16 2, le16 j, d.bytes]) (sized _) _ _)
      (fun _ u => sized_pack.2 ⟨u.1, ?_⟩) (by decide +kernel)
    change 8 * (Encoding.frame "rime/keygen/round" [V.bytes, le16 2, le16 j, d.bytes]).length + 2 ≤ _
    rw [frame_len (by decide +kernel)]
    simp +ground only [List.map, List.sum_cons, bytes_length, le16_length]
  · exact Sized.out.trans (by decide +kernel)
theorem group_made : Made 1077 fun g => ∀ E (V d d' : Dig), Ev E (code (V, d, d')) (x.C.code (.h (.group V d d'))) (sized 2242) g 27960 := by
  apply Exists.intro; refine ⟨fun E V d d' => ?_, ?_⟩
  · refine Ev.mono (inferInstance : Ev E (pair (code V) (pair (code d) (code d'))) (Encoding.frame "rime/keygen/group" [V.bytes, d.bytes, d'.bytes]) (sized _) _ _)
      (fun _ u => sized_pack.2 ⟨u.1, ?_⟩) (by decide +kernel)
    change 8 * (Encoding.frame "rime/keygen/group" [V.bytes, d.bytes, d'.bytes]).length + 2 ≤ _
    rw [frame_len (by decide +kernel)]
    simp +ground only [List.map, List.sum_cons, bytes_length]
  · exact Sized.out.trans (by decide +kernel)
theorem cert_made : Made 1149 fun g => ∀ E a (V : Dig) (j : ℕ) (y : Box), j ≤ 5 → (code y).size ≤ a →
    Ev E (code (V, j, y)) (x.C.code (.h (.certify V j y))) (sized (a + 1230)) g (17 * a + 12924) := by
  apply Exists.intro; refine ⟨fun E a V j y h hy => ?_, ?_⟩
  · obtain ⟨y, d⟩ := y
    change (code y).size + (code d).size + 1 ≤ a at hy
    rw [b_size] at hy
    have := hasAll j (a := 4) (size_lt.2 (by omega))
    have := hasAll y (a := a - 515) (by omega)
    refine Ev.mono (inferInstance : Ev E (pair (code V) (pair (code j) (pair (code y) (code d))))
      (Encoding.frame "rime/keygen/certify" [V.bytes, le16 j, y ++ d.bytes]) (sized _) _ _) (fun _ u => sized_pack.2 ⟨u.1, ?_⟩) (by simp +ground only [wd_eq]; omega)
    change 8 * (Encoding.frame "rime/keygen/certify" [V.bytes, le16 j, y ++ d.bytes]).length + 2 ≤ _
    rw [Cost.Met.bytes_size] at hy
    rw [frame_len (by decide +kernel)]
    simp +ground only [List.map, List.sum_cons, List.length_append, bytes_length, le16_length]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem params_made : Made 1200 fun g => ∀ E, x.ρ ∈ Rime.rows → ∀ p : Description x.G, p.name.length < 256 →
    Ev E (code p) (x.C.code (.h (.description p))) (sized 106378) g 5823645 := by
  refine Made.imp (Made.when (H := x.ρ ∈ Rime.rows) params_at) fun _ H E h p hp => ?_
  have n := (row_small h).1
  have := Cost.Met.fun_size (α := B 2592) (n := x.ρ.n) p.keys fun i => (b_size _).le
  have s : (code p).size ≤ 105739 := by
    change (code p.name).size + (code (α := Fin x.ρ.n → B 2592) p.keys).size + 1 ≤ _
    rw [Cost.Met.bytes_size]; omega
  refine (H h E _ p s).as fun _ u => sized_pack.2 ⟨u, ?_⟩
  change 8 * (Encoding.frame "rime/keygen/description" [paramsBytes x.C.w p]).length + 2 ≤ _
  have : ((parties x.G).flatMap fun j => x.C.w.vk (p.keys j)).length = 2592 * x.ρ.n :=
    (Encoding.flat_len _ 2592 (fun _ => bytes_length _) _).trans (by simp [parties])
  rw [frame_len (by decide +kernel)]
  simp +ground only [List.map, List.sum_cons, paramsBytes, List.length_append, List.length_cons, le16_length, this,
    show x.C.w.attemptBytes = [] from rfl, List.length_nil]; omega
end Rime.Counted.Long
