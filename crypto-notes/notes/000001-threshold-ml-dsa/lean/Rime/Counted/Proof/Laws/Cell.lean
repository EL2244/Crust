import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Flat
import Rime.Proof.HashBytes.Read
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
open Rime.Encoding Rime.Whole
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime
open Rime.Whole (Packs packs_of packs_one packs_two packs_image packs_wraps stream)
open Common (Bytes Mat Vec Fq Out Prog unif call)
variable {A : Type} {L : ℕ}

theorem packs_law {law : PMF A} {read : Encoding.Stream → A} {pack : A → Bytes} (h : Packs law read pack L) :
    (unif (B L)).map (fun o => read (stream o)) = law := by
  rw [← h.law, PMF.map_bind]
  refine Eq.trans (congrArg _ (funext fun a => ?_)) (PMF.bind_pure _)
  rw [PMF.map_comp, ← PMF.map_const (unif (B L)) a]
  exact congrArg (PMF.map · _) (funext fun r => h.back _ a (Whole.at_fill (h.short a) r))
theorem packs_many {m k : ℕ} (h : m * k ≤ L) :
    Packs (unif (Fin k → B m)) (fun o j => o.cut (m * j) m) (fun a => (List.ofFn a).flatMap B.bytes) L :=
  packs_of (m * k) (fun a => by rw [flat_len _ m bytes_length, List.length_ofFn]) h
    (fun _ _ h => funext fun j => by have := (Whole.At.each bytes_length h j).cut; rwa [zero_add] at this)
    (Whole.card_many (Whole.card_B m))
theorem unif_any {i i' : Fintype A} {n n' : Nonempty A} : @unif A i n = @unif A i' n' := by rw [Subsingleton.elim i i']
theorem law_of {i i' : Fintype A} {n : Nonempty A} [n' : Nonempty A] {j : Fintype (B L)} [m : Nonempty (B L)] {read : Encoding.Stream → A} {pack : A → Bytes}
    (h : Packs (@unif A i n) read pack L) : (@unif (B L) j m).map (fun o => read (stream o)) = @unif A i' n' :=
  (congrArg (PMF.map _) unif_any).trans ((packs_law h).trans unif_any)
theorem packs_pairs {m k : ℕ} (h : (m + m) * k ≤ L) : Packs (unif (Fin k → B m × B m)) (fun o j => (o.cut ((m + m) * j) m, o.cut ((m + m) * j + m) m))
    (fun a => (List.ofFn a).flatMap fun y => y.1.bytes ++ y.2.bytes) L :=
  have len (y : B m × B m) : (y.1.bytes ++ y.2.bytes).length = m + m := by simp [bytes_length]
  packs_of ((m + m) * k) (fun a => by rw [flat_len _ _ len, List.length_ofFn]) h
    (fun _ _ h => funext fun j => by
      have := Whole.At.each len h j
      rw [zero_add] at this
      exact Prod.ext this.left.cut (this.right (by simp [bytes_length])).cut)
    (Whole.card_many (by rw [Fintype.card_prod, Whole.card_B, ← pow_add]))
theorem one_law (L n : ℕ) (h : n ≤ L) {j i} : (@unif (B L) j _).map (fun o => (stream o).cut 0 n) = @unif (B n) i _ := law_of (packs_one h)
theorem two_law (L n m : ℕ) (h : n + m ≤ L) {j i} : (@unif (B L) j _).map (fun o => ((stream o).cut 0 n, (stream o).cut n m)) = @unif (B n × B m) i _ :=
  law_of (packs_two h)
theorem use_law (u : Use) {j} [m : Nonempty _] : (@unif (B (useLen u)) j m).map (fun o => useRead (stream o) u) = u.law := by
  cases u
  case seeds => exact law_of (packs_pairs (m := 48) (k := 160) (L := 15360) (by omega))
  case id => exact law_of (packs_one (n := 64) (L := 64) le_rfl)
  case sd => exact law_of (packs_one (n := 48) (L := 48) le_rfl)
  case rnd => exact law_of (packs_one (n := 32) (L := 32) le_rfl)
  case tag => exact law_of (packs_one (n := 80) (L := 80) le_rfl)
  case coins => exact law_of (packs_many (m := 8) (k := 160) (L := 1280) (by omega))
  case mask => exact law_of (packs_many (m := 136) (k := 99) (L := 136 * 99) le_rfl)
  all_goals exact law_of (packs_many (m := 136) (k := 320) (L := 136 * 320) le_rfl)
theorem snd_law {X Y : Type} [Fintype X] [Nonempty X] {i : Fintype Y} [n : Nonempty Y] (f : A → X × Y) {l : PMF A} (h : l.map f = unif (X × Y)) :
    l.map (fun a => (f a).2) = @unif Y i n := by
  have : (unif (X × Y)).map Prod.snd = unif Y := by
    rw [_root_.Cost.unif_pair, PMF.map_bind]
    simp only [PMF.map_comp]
    exact (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const _ _)
  rw [← this, ← h, PMF.map_comp]; rfl
variable (x : Caps)
theorem fits : (wire (W₀ := x.W₀) (k := x.k) x.suite).Fits :=
  by
  refine ⟨?_, ?_, ?_, fun y => ?_, fun y => ?_⟩ <;> dsimp only [wire]
  exacts [bytes_injective 2592, bytes_injective 1568, bytes_injective 1568, bytes_length (n := 2592) y,
    bytes_length (n := 1568) y]
theorem sound (h : x.ρ ∈ Rime.rows) : x.C.Sound := Whole.sounds.2 x.ρ h x.W (wire x.suite) (fits x) (Or.inl rfl)
theorem reading_of {G : Setting} {T : Signer G} {C : Whole.Coding T} (s : C.Sound) (z : Ora T) (n : ∀ rho, z ≠ .a rho) :
    (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law := by
  rw [← s.law z n, PMF.map_bind]
  refine Eq.trans (congrArg _ (funext fun a => ?_)) (PMF.bind_pure _)
  rw [PMF.map_comp, ← PMF.map_const (unif (B C.L)) a]
  exact congrArg (PMF.map · _) (funext fun r => s.fill z a r n)
theorem reading_law (h : x.ρ ∈ Rime.rows) (z : Ora x.T) (n : ∀ rho, z ≠ .a rho) {j} [m : Nonempty _] :
    (@unif (B x.L) j m).map (fun o => x.C.reading (stream o) z) = z.law :=
  (congrArg (PMF.map _) unif_any).trans (reading_of (sound x h) z n)
theorem long_eq : x.L = 100 + 4416 * (pieceSets x.G).length + 32 * x.G.width + 192 * bits x.ρ.t * (x.ρ.K + 4) := rfl
def streamOf : (p : Piece) → p.Ans x.L → Encoding.Stream | .str _ | .long _ | .xof _ | .bits .. => stream
theorem readStr_eq (p : Piece) : readStr x p = streamOf x p <$> call p := by cases p <;> rfl
theorem cell_law (c : Cell x.G) : (Piece.law x.L (cellAt x c)).map (fun o => cellRead x (streamOf x _ o) c) = c.law := by
  have l := long_eq x
  have i (j) : 64 + 4416 * (dealtBy (G := x.G) j).length ≤ x.L := by
    have : (dealtBy (G := x.G) j).length ≤ (pieceSets x.G).length := List.length_filter_le ..
    omega
  have a {j i} := @one_law 64 64 le_rfl j i
  have b {j i} := @one_law 64 32 (by omega) j i
  have d {j i} := @one_law 64 48 (by omega) j i
  cases c
  case seed i u => cases u; exacts [b, a, a, one_law (32 * x.G.width) _ le_rfl]
  case draw m V z => cases z; exacts [b, a, a, b, b]
  case deal m z => cases z; exacts [b, b, b, d]
  case own a u => exact use_law u
  case both a j u => exact use_law u
  case pad V j d => exact snd_law (fun o => ((stream o).cut 0 64, fun k : Fin (dealtBy j).length => (stream o).wide (64 + 4416 * k))) (law_of (packs_image (i j)))
  case image V j => exact law_of (packs_image (i j))
  case rootKey => exact two_law 64 32 32 le_rfl
  case rho => exact two_law x.L 32 64 (by omega)
  case toss => exact two_law x.L 32 64 (by omega)
  case coinDig => exact one_law x.L 64 (by omega)
  case dealt => exact one_law x.L 64 (by omega)
  case pieceKey => exact one_law x.L 32 (by omega)
  exacts [a, b, b, d, b, a, a, b, a, b]
theorem cellWay_eq (c : Cell x.G) : cellWay x c = (fun o => cellRead x (streamOf x _ o) c) <$> call (cellAt x c) := by
  rw [cellWay, readStr_eq]; rfl
theorem pad_law (h : x.ρ ∈ Rime.rows) {j i} :
    (@unif (B x.L) j _).map (fun o (j : Fin x.ρ.K) => (stream o).wrap 1 (64 + 192 * bits 1 * j)) = @unif (Masked.Wraps x.ρ) i _ := by
  have := long_eq x
  have a : 192 * bits 1 * x.ρ.K ≤ 192 * bits x.ρ.t * x.ρ.K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((show bits 1 ≤ 11 by decide).trans (row_bits h).1))
  exact snd_law (fun o => ((stream o).cut 0 64, fun j : Fin x.ρ.K => (stream o).wrap 1 (64 + 192 * bits 1 * j))) (law_of (packs_wraps (by decide) (by rw [mul_add] at this; omega)))
theorem packing_len (z : Ora x.T) (a a' : z.Ans) : (x.C.packing z a).length = (x.C.packing z a').length := by
  rcases z with z | _ | z | _
  · cases z
    case draw _ _ z => cases z <;> simp [Whole.Coding.packing, Whole.packPt, Whole.packName, bytes_length]
    case dealDraw _ z => cases z <;> simp [Whole.Coding.packing, Whole.packPt, Whole.packDeal, bytes_length]
    case pad => simp only [Whole.Coding.packing, Whole.packPt, flat, flat_len _ 32 bytes_length, List.length_ofFn]
    case image => simp only [Whole.Coding.packing, Whole.packPt, List.length_append, bytes_length, flat_len _ 4416 wide_len, List.length_ofFn]
    all_goals simp [Whole.Coding.packing, Whole.packPt, bytes_length]
  · rfl
  · change (packMasked z a).length = (packMasked z a').length
    cases z
    case commit => simp only [packMasked, List.length_append, bytes_length, wraps, flat_len _ _ Whole.wrap_len, List.length_ofFn]
    all_goals simp [packMasked, bytes_length]
  · simp [Whole.Coding.packing, bytes_length]
theorem fill_fill (z : Ora x.T) (a a' : z.Ans) (u : B x.L) : x.C.fill z a (x.C.fill z a' u) = x.C.fill z a u := funext fun i => by
  have := packing_len x z a a'
  simp only [Whole.Coding.fill, List.getD_eq_getElem?_getD]
  by_cases c : i.val < (x.C.packing z a).length
  · simp [c]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
theorem code_sort (y : Bytes) : x.C.code (x.C.sort y) = y := by
  unfold Whole.Coding.sort; split_ifs with h _
  exacts [h.choose_spec.2, rfl, rfl]
theorem sort_ne (y : Bytes) (rho) : x.C.sort y ≠ .a rho := fun e => by
  unfold Whole.Coding.sort at e; split_ifs at e with h _
  · have := h.choose_spec.1; rw [e] at this; exact this
end Rime.Counted.Laws
