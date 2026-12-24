import Rime.Counted.Proof.Bytes.Defs
import Rime.Counted.Proof.Bytes.Write
open Cost Rime.Counted.Witness Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec Fq)
open Cost.Data (code)
variable {α : Type} {x : Caps}

theorem flat_le [Data α] {f : α → Bytes} (h : ∀ y, 8 * (f y).length ≤ (code y).size) : ∀ l : List α, 8 * (l.flatMap f).length ≤ (code l).size
  | [] => Nat.zero_le _
  | y :: l => by
    have := h y; have := flat_le h l
    change _ ≤ (code y).size + (code l).size + 1; rw [List.flatMap_cons, List.length_append]; omega
theorem digs_le (l : List Dig) : 8 * (digs l).length ≤ (code l).size := flat_le (fun y => by rw [b_size, bytes_length]; omega) l
theorem keys_le (l : List Key) : 8 * (flat l).length ≤ (code l).size := flat_le (fun y => by rw [b_size, bytes_length]; omega) l
theorem ids_le (y : Dig × List Dig × Option (B 2592)) :
    8 * (y.1.bytes ++ digs y.2.1 ++ y.2.2.elim [] (B.bytes (n := 2592))).length ≤ (code y).size := by
  obtain ⟨a, l, o⟩ := y
  have := digs_le l
  change _ ≤ (code a).size + ((code l).size + (code o).size + 1) + 1
  rcases o with _ | o
  · simp only [Option.elim, List.length_append, bytes_length, b_size, List.length_nil]; omega
  · change _ ≤ _ + (_ + (_ + (code o).size + 1) + 1) + 1
    simp only [Option.elim, List.length_append, bytes_length, b_size]; omega
theorem parties_flat {G : Setting} (g : Party G → α) (f : α → Bytes) :
    ((parties G).flatMap fun j => f (g j)).length = ((List.ofFn g).flatMap f).length := by rw [List.ofFn_eq_map, List.flatMap_map]; rfl
theorem opt_len (f : α → Bytes) (o : Option α) (n : ℕ) (h : ∀ y ∈ o, (f y).length ≤ n) : (o.elim [] f).length ≤ n := by
  cases o; exacts [Nat.zero_le _, h _ rfl]
theorem frame_max (s : String) (ps : List Bytes) : (Encoding.frame s ps).length = max s.length 64 + (ps.map fun v => 8 + v.length).sum := by
  rw [frame_eq, List.length_append, padded_max, List.length_flatMap]; simp [le64_length]
theorem w_eq : x.C.w = wire x.suite := rfl
theorem s_eq : x.C.input = inputMasked "rime/masked-65/" := rfl
theorem params_len (p : Description x.G) : 8 * (paramsBytes (wire x.suite) p).length ≤ 8 * p.name.length + (code (List.ofFn p.keys)).size + 80 := by
  have a := flat_le (f := B.bytes (n := 2592)) (fun y => by rw [b_size, bytes_length]; omega) (List.ofFn p.keys)
  rw [← parties_flat p.keys (B.bytes (n := 2592))] at a
  have e : (paramsBytes (wire x.suite) p).length = 5 + p.name.length +
      ((parties x.G).flatMap fun j => B.bytes (n := 2592) (p.keys j)).length := by
    simp only [paramsBytes, List.length_append, List.length_cons, le16_length, List.length_nil,
      show (wire x.suite).attemptBytes = [] from rfl]
    change _ + ((parties x.G).flatMap fun j => B.bytes (n := 2592) (p.keys j)).length = _; omega
  omega
variable (h : x.ρ ∈ Rime.rows) {k : ℕ}
include h
theorem pub_len (P : Public x.G) : 8 * (publicBytes (wire x.suite) P).length ≤ (code (List.ofFn P.ids)).size + 354048 := by
  have a := flat_le ids_le (List.ofFn P.ids)
  rw [← parties_flat P.ids fun y => y.1.bytes ++ digs y.2.1 ++ y.2.2.elim [] (B.bytes (n := 2592))] at a
  have b := Encoding.flat_len (fun C => Encoding.wide (Wide.of (P.img C))) 4416 (fun _ => wide_len _) (pieceSets x.G)
  have := parts_le h
  rw [publicBytes, List.length_append, List.length_append, List.length_append, bytes_length, bytes_length, b]
  change 8 * (_ + ((parties x.G).flatMap fun j => (P.ids j).1.bytes ++ digs (P.ids j).2.1 ++
    (P.ids j).2.2.elim [] (B.bytes (n := 2592))).length + _) ≤ _
  omega
set_option maxHeartbeats 800000 in
theorem pt_len {z : Point x.G} (hk : Few (x := x) k (.h z)) :
    8 * (x.C.code (.h z)).length + 2 ≤ (code (Ora.h z : Ora x.T)).size + strMore (x := x) (.h z) := by
  cases z
  case' identity s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 0) (code s))) + _
  case' other s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 2) (code s))) + _
  case' run s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 3) (pair (code s) (pair (code t) (code u))))) + _
  case' round s t u r =>
    change _ ≤ Val.size (pair (num 0) (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (code r)))))) + _
  case' view s t u r =>
    have := digs_le u
    change _ ≤ Val.size (pair (num 0) (pair (num 7) (pair (code s) (pair (code t) (pair (code u) (code r)))))) + _
  case' pair s t u r q =>
    change _ ≤ Val.size (pair (num 0) (pair (num 8) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code q))))))) + _
  case' pad s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 9) (code s))) + _
  case' tag s t =>
    have := keys_le t
    change _ ≤ Val.size (pair (num 0) (pair (num 10) (pair (code s) (code t)))) + _
  case' give s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 11) (code s))) + _
  case' group s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 12) (pair (code s) (pair (code t) (code u))))) + _
  case' mac s t u r =>
    change _ ≤ Val.size (pair (num 0) (pair (num 14) (pair (code s) (pair (code t) (pair (code u) (code r)))))) + _
  case' box s t =>
    change _ ≤ Val.size (pair (num 0) (pair (num 15) (pair (code s) (code t)))) + _
  case' id s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 17) (code s))) + _
  case' piece s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 18) (pair (code s) (pair (code t) (code u))))) + _
  case' pieceKey s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 19) (pair (code s) (pair (code t) (code u))))) + _
  case' rootKey s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 21) (code s))) + _
  case' coin s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 22) (pair (code s) (pair (code t) (code u))))) + _
  case' dealDigest s t u r =>
    have := keys_le r
    change _ ≤ Val.size (pair (num 0) (pair (num 23) (pair (code s) (pair (code t) (pair (code u) (code r)))))) + _
  case' rho s t =>
    have := keys_le (List.ofFn t)
    change _ ≤ Val.size (pair (num 0) (pair (num 24) (pair (code s) (code (List.ofFn t))))) + _
  case' pairKey s =>
    change _ ≤ Val.size (pair (num 0) (pair (num 25) (code s))) + _
  case' image s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 26) (pair (code s) (pair (code t) (code u))))) + _
  case' certify s t u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 16) (pair (code s) (pair (code t) (pair (code u.1) (code u.2)))))) + _
  case' description p =>
    have := params_len p; simp only [wire] at this
    change _ ≤ Val.size (pair (num 0) (pair (num 1) (pair (code p.name) (code (List.ofFn p.keys))))) + _
  case' publicValues P =>
    have := pub_len h P; simp only [wire] at this
    change _ ≤ Val.size (pair (num 0) (pair (num 13) (pair (code P.rho) (pair (code P.sid) (pair (code (List.ofFn P.ids)) (code ((pieceSets x.G).map P.img))))))) + _
  case' draw s t u => cases u
  case' draw.nonce =>
    change _ ≤ Val.size (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 0) (num 0)))))) + _
  case' draw.role =>
    change _ ≤ Val.size (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 1) (num 0)))))) + _
  case' draw.kem =>
    change _ ≤ Val.size (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 2) (num 0)))))) + _
  case' draw.sig =>
    change _ ≤ Val.size (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 3) (num 0)))))) + _
  case' draw.m u r =>
    change _ ≤ Val.size (pair (num 0) (pair (num 4) (pair (code s) (pair (code t) (pair (num 4) (pair (code u) (code r))))))) + _
  case' dealDraw s u => cases u
  case' dealDraw.coin =>
    change _ ≤ Val.size (pair (num 0) (pair (num 20) (pair (code s) (pair (num 0) (num 0))))) + _
  case' dealDraw.root =>
    change _ ≤ Val.size (pair (num 0) (pair (num 20) (pair (code s) (pair (num 1) (num 0))))) + _
  case' dealDraw.seed u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 20) (pair (code s) (pair (num 2) (code u))))) + _
  case' dealDraw.opening u =>
    change _ ≤ Val.size (pair (num 0) (pair (num 20) (pair (code s) (pair (num 3) (code u))))) + _
  case' entry e => cases e
  case' entry.one e =>
    have := digs_le e.deals
    change _ ≤ Val.size (pair (num 0) (pair (num 5) (pair (num 1) (pair (code e.nonce) (pair (code e.coin) (code e.deals)))))) + _
  case' entry.two e =>
    change _ ≤ Val.size (pair (num 0) (pair (num 5) (pair (num 2) (pair (code e.ek) (code e.coin))))) + _
  case' entry.three e =>
    have := digs_le e.tags
    have := digs_le e.pairIds
    have := opt_len (B.bytes (n := 2592)) e.sessionKey 2592 fun y _ => (bytes_length y).le
    have := opt_len (fun y : Dig × List Wide => y.1.bytes ++ y.2.flatMap Encoding.wide) e.images 44224 fun y hy => by
      have := hk.2.2 y hy; rw [List.length_append, bytes_length, Encoding.flat_len _ _ wide_len]; omega
    change _ ≤ Val.size (pair (num 0) (pair (num 5) (pair (num 3) (pair (code e.tags) (pair (code e.rootId) (pair (code e.pairIds) (pair (code e.sessionKey) (code e.images)))))))) + _
  case' entry.four e =>
    have := opt_len (B.bytes (n := 48)) e 48 fun y _ => (bytes_length y).le
    change _ ≤ Val.size (pair (num 0) (pair (num 5) (pair (num 4) (code e)))) + _
  all_goals
    simp +ground only [Whole.Coding.code, w_eq, s_eq, input, inputMasked, String.reduceAppend, nameParts, dealParts, entryBytes,
      idsBytes, boxBytes, wire,
      frame_max, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
      bytes_length, le16_length, ascii_len, Val.size, b_size, Cost.Met.bytes_size, strMore, Heavy, if_true, if_false] <;> omega
theorem ses_len (z : Masked.Point x.ρ x.W) :
    8 * (x.C.code (.s z)).length + 2 ≤ (code (Ora.s z : Ora x.T)).size + strMore (x := x) (.s z) := by
  cases z
  case' handle s =>
    change _ ≤ Val.size (pair (num 2) (pair (num 0) (code s))) + _
  case' token s t u r =>
    change _ ≤ Val.size (pair (num 2) (pair (num 1) (pair (code s) (pair (code t) (pair (code u) (code r)))))) + _
  case' nonce s t =>
    change _ ≤ Val.size (pair (num 2) (pair (num 2) (pair (code s) (code t)))) + _
  case' coin s t u =>
    change _ ≤ Val.size (pair (num 2) (pair (num 3) (pair (code s) (pair (code t) (code u))))) + _
  case' mask s t =>
    change _ ≤ Val.size (pair (num 2) (pair (num 4) (pair (code s) (code t)))) + _
  case' commit s t u =>
    change _ ≤ Val.size (pair (num 2) (pair (num 5) (pair (code s) (pair (code t) (code u))))) + _
  case' session s t u r q =>
    have := wraps_len q
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 192 (show bits 1 ≤ 10 by decide)) (row_small h).2.2.2.2.1
    change _ ≤ Val.size (pair (num 2) (pair (num 6) (pair (code s) (pair (code t) (pair (code u) (pair (code (members u.1 r)) (code q))))))) + _
  case' challenges s t =>
    have : 8 * (List.ofFn t).flatten.length ≤ (code (List.ofFn t)).size :=
      List.flatMap_id' (L := List.ofFn t) ▸ flat_le (f := fun y : Bytes => y) (fun y => by rw [Cost.Met.bytes_size]; omega) (List.ofFn t)
    change _ ≤ Val.size (pair (num 2) (pair (num 7) (pair (code s) (code (List.ofFn t))))) + _
  all_goals
    simp +ground only [Whole.Coding.code, w_eq, s_eq, input, inputMasked, String.reduceAppend, nameParts, dealParts, entryBytes,
      idsBytes, boxBytes, wire,
      frame_max, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
      bytes_length, le16_length, ascii_len, Val.size, b_size, Cost.Met.bytes_size, strMore, Heavy, if_true, if_false] <;> omega
theorem str_len {z : Ora x.T} (hk : Few k z) : 8 * (x.C.code z).length + 2 ≤ (code z).size + strMore z := by
  rcases z with z | z | z | z
  · exact pt_len h hk
  · exact (show 2 ≤ 2 ^ 22 by decide).trans (Nat.le_add_left ..)
  · exact ses_len h z
  · change _ ≤ (num 3).size + (code z).size + 1 + _; rw [Cost.Met.bytes_size]; change 8 * z.length + 2 ≤ _; omega
end Rime.Counted.Strings
