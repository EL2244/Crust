import Refine.Stateless.Statement.Relay
import Refine.Stateless.Proof.Readings
/-! # Requests Start on attempt 0 of nonce 0, and their readings -/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Code Classical

/-- The session on nonce 0, or on its attempt 0, with the parties 0, 1 and 2 as D, E₁ and E₂. -/
def once (attempts : Bool) (msg : Bytes) : Listing := ⟨attempts, 0, 0, 1, 2, msg, [(0, 0)]⟩
/-- Its request Start, after a stamp of zeros and with these given facts. -/
def startBytes (attempts : Bool) (msg : Bytes) (facts : List Bytes) : Bytes :=
  let s := [if attempts then 1 else 0, 0, 0, 1, 2] ++ (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 0))))
  List.replicate 32 0 ++ 0 :: (le 4 s.length ++ (s ++ (le 4 facts.length ++ facts.flatten)))
/-- A reported rounding, given back with its cookie. -/
def cookieIn (r : Bytes) : Bytes := r.take 485 ++ 0 :: (r.drop 485).take 32
/-- Bytes as a slice of the crate. -/
def slice (x : Bytes) : Slice U8 := if h : x.length ≤ 2 ^ 20 then .from (unbytes x) (by simp; scalar_tac) else .from [] (by simp)

theorem slice_val {x : Bytes} (h : x.length ≤ 2 ^ 20) : bytes (slice x).val = x := by rw [slice, dif_pos h]; simp
theorem run_ok {α β : Type} {r : Reader α} {f : α → Reader β} {x y : Bytes} {a : α} (h : r.run x = some (a, y)) :
    (r >>= f).run x = (f a).run y := by
  show (r.run x).bind _ = _
  rw [h]; rfl
theorem take_run {n : ℕ} (x y : Bytes) (h : x.length = n) : (take n).run (x ++ y) = some (x, y) := cut_append x y h
theorem map_run {α β : Type} {r : Reader α} (f : α → β) {x y : Bytes} {a : α} (h : r.run x = some (a, y)) :
    (f <$> r).run x = some (f a, y) := by
  rw [← bind_pure_comp, run_ok h]; rfl
theorem byte_run (a : Fin 256) (y : Bytes) : byte.run (a :: y) = some (a.val, y) :=
  (map_run number (take_run [a] y rfl)).trans (by simp [number])
theorem word_run {n : ℕ} (h : n < 2 ^ 32) (y : Bytes) : word.run (le 4 n ++ y) = some (n, y) :=
  (map_run number (take_run _ y (le_length _ _))).trans (by rw [number_le, Nat.mod_eq_of_lt (by omega)])
theorem string_run {cap : ℕ} (x y : Bytes) (h : x.length ≤ cap) (h' : x.length < 2 ^ 32) :
    (string cap).run (le 4 x.length ++ (x ++ y)) = some (x, y) := by
  rw [string, run_ok (word_run h' _), if_neg (by omega)]; exact take_run x y rfl
theorem times_none {α : Type} {cap : ℕ} (r : Reader α) (y : Bytes) : (times cap r).run (le 4 0 ++ y) = some ([], y) := by
  rw [times, run_ok (word_run (by norm_num) _), if_neg (by omega)]; rfl
theorem times_one {α : Type} {cap : ℕ} (hc : 1 ≤ cap) {r : Reader α} {x y : Bytes} {a : α} (h : r.run x = some (a, y)) :
    (times cap r).run (le 4 1 ++ x) = some ([a], y) := by
  rw [times, run_ok (word_run (by norm_num) _), if_neg (by omega), show List.range 1 = [0] from rfl, List.mapM_cons, run_ok h]
  rfl
theorem session_run (attempts : Bool) {msg : Bytes} (h : msg.length ≤ 2 ^ 16) (y : Bytes) :
    let s := [if attempts then 1 else 0, 0, 0, 1, 2] ++ (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 0))))
    readSession.run (le 4 s.length ++ (s ++ y)) = some (once attempts msg, y) := by
  intro s
  have l : s.length = msg.length + 21 := by simp [s]; omega
  have e : readListing.run s = some (once attempts msg, []) := by
    have item : (do pure (← word, ← word) : Reader (ℕ × ℕ)).run (le 4 0 ++ le 4 0) = some ((0, 0), []) := by
      rw [run_ok (word_run (by norm_num) _), ← List.append_nil (le 4 0), run_ok (word_run (by norm_num) _)]; rfl
    rw [readListing, show s = (if attempts then 1 else 0) :: 0 :: 0 :: 1 :: 2 ::
      (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 0)))) from rfl, run_ok (byte_run _ _), if_neg (by cases attempts <;> decide),
      run_ok (byte_run _ _), run_ok (byte_run _ _), run_ok (byte_run _ _), run_ok (byte_run _ _),
      run_ok (string_run _ _ h (by omega)), run_ok (times_one (by norm_num) item)]
    cases attempts <;> rfl
  rw [readSession, run_ok (string_run _ _ (by omega) (by omega)), whole, e]; rfl
theorem offered_run (g : Vec 5 (ZMod 8)) {c : Bytes} (hc : c.length = 32) :
    readOffered.run ((Told.rounding 0 g).bytes ++ 0 :: c) = some (⟨.rounding 0 g, .inl c⟩, []) := by
  have told : readTold.run ((Told.rounding 0 g).bytes ++ 0 :: c) = some (.rounding 0 g, 0 :: c) := by
    rw [readTold, Told.bytes, List.cons_append, List.append_assoc, run_ok (byte_run _ _), run_ok (word_run (by norm_num) _)]
    refine (map_run _ (take_run _ _ (by rw [bitPack_length]))).trans ?_
    congr 3; funext i
    have := Nunatak.bitsAt_pack (b := 3) [] [] (fun i => (g i).val) 0 rfl (fun i => ZMod.val_lt _) (by norm_num) i
    simp only [List.nil_append, List.append_nil] at this
    rw [this, ZMod.natCast_zmod_val]
  rw [readOffered, run_ok told, run_ok (byte_run _ _)]
  exact map_run _ (by simpa using take_run c [] hc)
variable {msg : Bytes} (h : msg.length ≤ 2 ^ 16)
include h
theorem started_none (attempts : Bool) : started attempts (slice (startBytes attempts msg [])) = some (once attempts msg, []) := by
  have e : readAsked (startBytes attempts msg []) = some (.start (once attempts msg) []) := by
    rw [readAsked, whole, startBytes, run_ok (take_run _ _ List.length_replicate), run_ok (byte_run _ _)]
    show Option.bind ((readSession >>= _).run _) _ = _
    rw [run_ok (session_run attempts h _), List.length_nil, run_ok (times_none _ _)]; rfl
  rw [started, slice_val (by simp [startBytes]; omega), e]; exact if_pos rfl
theorem started_one (g : Vec 5 (ZMod 8)) {c : Bytes} (hc : c.length = 32) :
    started true (slice (startBytes true msg [(Told.rounding 0 g).bytes ++ 0 :: c])) =
      some (once true msg, [⟨.rounding 0 g, .inl c⟩]) := by
  have e : readAsked (startBytes true msg [(Told.rounding 0 g).bytes ++ 0 :: c]) =
      some (.start (once true msg) [⟨.rounding 0 g, .inl c⟩]) := by
    rw [readAsked, whole, startBytes, run_ok (take_run _ _ List.length_replicate), run_ok (byte_run _ _)]
    show Option.bind ((readSession >>= _).run _) _ = _
    rw [run_ok (session_run true h _), List.flatten_singleton, List.length_singleton,
      run_ok (times_one (cap := 5120) (by norm_num) (offered_run g hc))]; rfl
  rw [started, slice_val (by simp [startBytes, Told.bytes, bitPack_length, hc]; omega), e]; exact if_pos rfl
omit h
theorem cookieIn_report (Z : Seals) (mu : Bytes) (e : ℕ) (g : Vec 5 (ZMod 8)) :
    cookieIn (Z.report mu e (.rounding 0 g)) = (Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu e (.rounding 0 g) := by
  have l : (Told.rounding 0 g).bytes.length = 485 := by simp [Told.bytes, bitPack_length]
  rw [cookieIn, Seals.report, List.append_assoc, List.take_left' l, List.drop_left' l, List.take_left' (by simp [Seals.cookieOf])]
theorem once_valid (attempts : Bool) (msg : Bytes) : (once attempts msg).Valid := by
  cases attempts <;> simp [Listing.Valid, once]
  intro ν; exact (List.length_filter_le _ _).trans (by simp)
theorem once_listed (attempts : Bool) (msg : Bytes) : (once attempts msg).listed = [(0, 0)] := rfl
theorem once_needed (Z : Seals) (mu msg : Bytes) (e : ℕ) (g : Vec 5 (ZMod 8)) :
    Z.needed mu (once true msg) e [⟨.rounding 0 g, .inl (Z.cookieOf mu e (.rounding 0 g))⟩] = .ok [g] := by
  simp [Seals.needed, Seals.Holds, Seals.rounding, once, Listing.nonces, Listing.least]

end Refine.Stateless.Witness
