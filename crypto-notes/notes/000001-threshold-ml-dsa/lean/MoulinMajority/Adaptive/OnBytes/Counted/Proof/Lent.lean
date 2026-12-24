import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Count
import MoulinMajority.Adaptive.Counted.Proof.Lower
/-! # What the library lends -/
open Common Cost
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code
open Finset MoulinMajority.Counted
open Cost.Data (code)

theorem lent : Lent := by
  intro G k D S x pre y η ⟨g, ok, r, w, keys⟩ E
  obtain ⟨L, -, T⟩ := Adaptive.Code.lent G D S x pre y g
  have more : Adaptive.Code.price x y ≤ price x y η := Nat.le_add_right ..
  have look (i) (l : ¬ i < 10 ∧ i < 14) {v : Val} (h : v.size ≤ 2 ^ 20) : E.fee i v + 1 ≤ price x y η :=
    le_trans (by simp only [E, Counted.library, l, if_true, if_false, Adaptive.Code.price, bits]; omega) more
  have kem (i) (l : ¬ i < 10 ∧ ¬ i < 14) {v : Val} (h : v.size ≤ 49155) : E.fee i v + 1 ≤ price x y η := by
    have := Nat.mul_le_mul_left η h; simp only [E, Counted.library, l, if_false, price, Adaptive.Code.price]; omega
  have seat (j : Party G) : (code j).size ≤ 257 := size_num (n := j.val) (by have := j.isLt; have := L.caps; omega)
  refine ⟨{
      below := L.below, bits := L.bits, ok := L.ok, large := ⟨L.large.1, L.large.2.1.trans more, L.large.2.2⟩, caps := L.caps, mat := L.mat
      seat := fun j => ⟨((L.seat j).le more).out⟩, roster := fun ρ e => ⟨((L.roster ρ e).le more).out⟩, small := L.small
      fit := ok, few := ⟨r, w⟩, short := keys
      host := fun j => ev_lent (f := k.host) rfl (look _ (by omega) ((seat j).trans (by norm_num))) ⟨rfl, seat _⟩
      places := fun h => ev_lent (f := fun h => (k.places h).sort (· ≤ ·)) rfl (look _ (by omega) ((seat h).trans (by norm_num)))
        ((many_code fun j _ => ⟨rfl, seat j⟩).le ((length_sort _).trans_le (places_le h)))
      paired := fun g h => ev_lent (f := fun p : Party G × Party G => p ∈ k.pairs) (a := (g, h)) rfl
        (look _ (by omega) (by have := seat g; have := seat h; rw [size_two]; omega)) ⟨rfl, Small.out _⟩
      cap := ev_lent (f := fun _ : Unit => k.r) (a := ()) rfl (look _ (by omega) (show 1 ≤ _ by norm_num)) ⟨rfl, size_num r⟩
      gen := fun s => ev_lent (f := k.K.gen) rfl (kem _ (by omega) ((size_fun' s).trans (by norm_num))) ⟨rfl, ?_⟩
      enc := fun z m e => ev_lent (f := fun x : Bytes × Coins => k.K.enc x.1 x.2) (a := (z, m)) rfl
        (kem _ (by omega) (by have := size_fun' m; rw [size_two]; omega)) ⟨rfl, ?_⟩
      dec := fun z ct e e' => ev_lent (f := fun x : Bytes × Bytes => k.K.dec x.1 x.2) (a := (z, ct)) rfl
        (kem _ (by omega) (by rw [size_two]; omega)) ⟨rfl, size_fun' _⟩
      key := fun z e => ev_lent (f := k.K.key) rfl (kem _ (by omega) (by omega)) ⟨rfl, Small.out _⟩
      ct := fun z e => ev_lent (f := k.K.ct) rfl (kem _ (by omega) (by omega)) ⟨rfl, Small.out _⟩ },
    Below.gauss_of g.2.2.1 (fun _ => ⟨rfl, le_trans (show y.γ + 2 ≤ _ by unfold Adaptive.Code.price; omega) more⟩) g.2.1, ⟨T.bits, T.mat, T.hash⟩⟩
  · have := size_bytes' (k.K.gen s).1; have := size_bytes' (k.K.gen s).2; have := keys s
    rw [size_both]; omega
  · have := size_bytes' (k.K.enc z m).1; have := ok.2.2.2 z m; have := size_fun' (k.K.enc z m).2
    rw [size_both]; dsimp only; omega
end MoulinMajority.Adaptive.OnBytes.Code
