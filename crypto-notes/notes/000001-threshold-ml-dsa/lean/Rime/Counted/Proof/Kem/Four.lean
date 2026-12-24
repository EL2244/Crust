import Rime.Counted.Proof.Kem.Send
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Prog call Pair)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe
open Rime.Counted.KeyBox (boxAt key dig)
open scoped ENNReal
variable {x : Caps} {Q α : Type} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {a t v w : Val} {b j m m' n : ℕ}
  {c c' : Code} {s : Box' x.T}

abbrev arg : ℕ → Code | 0 => .comp .snd .fst | i + 1 => .comp .snd (arg i)
abbrev argAt (i : ℕ) : Code := .comp .fst (arg i)
abbrev spread : Code := .pair (.pair (.pair (.pair .snd (argAt 0)) (argAt 1)) (argAt 2)) (arg 3)
abbrev keyed' [Fair x] (c d : Code) : Code := viaCode (refuseCode (.comp c d)) .id (pairingCode x)
def fourPrice : Price := { a := 1524200, μ := 2, call := 2, big := 1, cell := 80, bit := 16800, op := 1 }
theorem sized_maybe [_root_.Cost.Data α] {o : Option α} (h : maybe (sized b) o w) : w = code o :=
  (exact_of_maybe (P := fun _ => True) (by cases o; exacts [h, ⟨h.1, h.2.1, trivial⟩])).1
variable [F : Fair x] [L : Lends E x φ]
theorem ex_ek {k V} (hk : k < 2 ^ 300) (hs : boxAt a j s t) : _root_.Cost.Ex E δ (kemLow θ φ) (pair (code (Keygen.Op.ek (T := x.T) k V)) t)
    ((kemAnswer (T := x.T) x.U x.dl (.ek k V) s).via toPairing) (both ((opPort θ φ).reply (.ek k V)) (boxAt a j)) (keyed' (x := x) (ek_made x).code (.pair (arg 0) .snd)) (fourPrice.at φ) :=
  (ex_pairing (ex_refuse hs (((ek_made x).spec E φ θ δ a j s k V t hk hs).after rfl))).mono (fun _ _ g => ⟨sized_maybe g.1, g.2⟩)
    (by simp only [fourPrice, Price.at, askFee]; omega)
theorem ex_dec {k} {ct : B 1568} (hk : k < 2 ^ 300) (hs : boxAt a j s t) : _root_.Cost.Ex E δ (kemLow θ φ) (pair (code (Keygen.Op.dec (T := x.T) k ct)) t)
    ((kemAnswer (T := x.T) x.U x.dl (.dec k ct) s).via toPairing) (both ((opPort θ φ).reply (.dec k ct)) (boxAt a j)) (keyed' (x := x) (dec_act x).code (.pair (arg 0) .snd)) (fourPrice.at φ) :=
  (ex_pairing (ex_refuse hs (((dec_act x).spec E φ θ δ a j s k ct t hk hs).after rfl))).mono (fun _ _ g => ⟨sized_maybe g.1, g.2⟩)
    (by simp only [fourPrice, Price.at, askFee]; omega)
theorem ex_take {i' i V} {ct : B 1568} (hs : boxAt a j s t) : _root_.Cost.Ex E δ (kemLow θ φ) (pair (code (Keygen.Op.take (T := x.T) i' i V ct)) t)
    ((kemAnswer (T := x.T) x.U x.dl (.take i' i V ct) s).via toPairing) (both ((opPort θ φ).reply (.take i' i V ct)) (boxAt a j)) (keyed' (x := x) (take_made x).code spread) (fourPrice.at φ) :=
  (ex_pairing (ex_refuse hs (((take_made x).spec E φ θ δ a j s i' i V ct t hs).after rfl))).mono (fun _ _ g => ⟨sized_maybe g.1, g.2⟩)
    (by simp only [fourPrice, Price.at, askFee]; omega)
theorem ex_send {i i' V l} (hl : l.length ≤ 9) (hs : boxAt a j s t) : _root_.Cost.Ex E δ (kemLow θ φ) (pair (code (Keygen.Op.send (T := x.T) i i' V l)) t)
    ((kemAnswer (T := x.T) x.U x.dl (.send i i' V l) s).via toPairing) (both ((opPort θ φ).reply (.send i i' V l)) (boxAt a j))
    (keyed' (x := x) (send_made x).code spread) (fourPrice.at φ) :=
  (ex_pairing (ex_refuse hs (((send_made x).spec E φ θ δ a j s i i' V l t hl hs).after rfl))).mono (fun _ _ g => ⟨exact_of_maybe g.1, g.2⟩)
    (by simp only [fourPrice, Price.at, askFee]; omega)
end Rime.Counted.Kem
