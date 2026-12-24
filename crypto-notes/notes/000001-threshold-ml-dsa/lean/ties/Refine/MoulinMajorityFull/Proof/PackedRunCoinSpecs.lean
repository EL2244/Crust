import Refine.MoulinMajorityFull.Proof.PackedRunCoinPairs
import Refine.MoulinMajorityFull.Proof.PackedRunCoinStep
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical Refine.MoulinMajorityFull.Circ
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

structure Opens (t : MoulinMajority.Task G) (V : Dealt) (n : ℕ) (c : program.Program) (m : Prog) : Prop where
  is : Prog.Is c m
  fine : m.Fine (ptsW t V)
  dealt : m.dealt false = (Packed.count t false).1
  count : m.count = placesTo t n + Packed.ahead t n
  values : m.values.length = placesTo t n
  taken : m.taken false = start t n
  room : m.Fits (2 ^ 20) ∧ m.Spare (2 ^ 20)
structure Boarded (C : Setting G Self S) (V : Dealt) (n : ℕ) (c : program.Program) (m : Prog) (c' : program.Program) (m' : Prog)
    (coins : List circuit.Coin) : Prop where
  went : Went (ptsW C.t V) c m c' m' (2 ^ 20)
  takes : m.Takes m' (zeroed C.t n)
  board : ∀ ys, m'.board ys = m.board ys ++ (tailing C.t n).map (evalP V)
  next : ∀ V' r, Agrees C.t n V V' → CoinsAt C.t V' (n + 1) (nextW C V' r n m') coins

omit X in
theorem showsAt_tailing (t : MoulinMajority.Task G) (r : Broadcast G) {n : ℕ} (h4 : 4 ≤ n) (h : n < 11) :
    showsAt t r n = leading t r n ++ tailing t n := by
  rw [showsAt, if_neg (by omega), if_pos h]; rfl
omit X in
theorem CoinsAt.grows {t : MoulinMajority.Task G} {V : Dealt} {n k : ℕ} {m m' : Prog} {coins} (h : CoinsAt t V n m coins) (g : m.Grows m' k) :
    CoinsAt t V n m' coins :=
  let ⟨l, b, p, L, s, a, f⟩ := h; ⟨l, b, p, L, s, fun i hi => (a i hi).grows g, f⟩
omit X in
theorem boarded_of (ht : Ok C.t) {V : Dealt} {n : ℕ} (h5 : 5 ≤ n) (h10 : n ≤ 10) {c c' : program.Program} {m m' : Prog}
    (h : Opens C.t V n c m) (w : Went (ptsW C.t V) c m c' m' (2 ^ 20)) (tk : m.Takes m' (zeroed C.t n)) {coins : List circuit.Coin}
    (l : coins.length = attemptGroups C.t) {b : ℕ → ℕ → Fp} {p : ℕ → Ys → ℕ → Fp} {L : ℕ → Ys → List (List (Fp × Fp))} {s : ℕ → ℕ → Ys → ℕ → Fp}
    (hx : ∀ i (hi : i < coins.length), CoinDue (n + 1) m' coins[i] (b i) (p i) (L i) (s i))
    {Q : Ys → Program Fp (ℕ → Option (ℕ → Fp))} (hQ : ∀ ys, Follows C.t V n (Q ys) ∧ Blind (Q ys) ∧ Prog.Steps (ptsW C.t V) ys m m' [Q ys]
      [coinsLeft (attemptGroups C.t) (n + 1) b (p · ys) (L · ys) fun i k => s i k ys]) : Boarded C V n c m c' m' coins := by
  have st (ys) := (hQ ys).1.step ht h5 h10 (hQ ys).2.1 (hQ ys).2.2 h.taken
  refine ⟨w, tk, fun ys => (st ys).1, fun V' r hV => ?_⟩
  have pn (ys j hj) := path_next C (V' := V') (r := r) (m' := m') h5 h10 ht (st 0).2.1 (w.grows.same.2.2.2.2 ▸ h.values) ys (j := j) hj
  rw [nextW_eq C (by omega)] at pn ⊢
  refine ⟨l, b, _, _, _, fun i hi => coinAt_land _ (hx i hi).bits (hx i hi).pairs (hx i hi).segs (hx i hi).sets, fun ys => ?_⟩
  exact (st _).2.2 V' hV fun j hj => by rw [h.count]; exact pn ys j hj
omit X in
theorem pairs_spec (ht : Ok C.t) {V : Dealt} {p : packed.program.Packed} {m : Prog} (h : Opens C.t V 5 p.wide m)
    {bits : program.Wires} (hb : BitsAt C.t V m bits) {groups : Usize} (hg : groups.val = attemptGroups C.t)
    {coins : alloc.vec.Vec circuit.Coin} (hc : coins.val = []) :
    block_rounds_loop1 ⟨0#usize, groups⟩ p bits coins ⦃ z => z.1 = { p with wide := z.1.wide } ∧
      ∃ m', Boarded C V 5 p.wide m z.1.wide m' z.2.val ∧ m'.kept = m.kept ⦄ := by
  obtain ⟨⟨B, hB⟩, hb⟩ := hb
  have T := ht.facts.T_le
  have c1 := count_false C.t
  refine WP.spec_mono (pairs_core h.is h.fine hB (hB ▸ hb.has) (hB ▸ hb.ready) hg T hc (by
    unfold Prog.PreTake; rw [h.taken, h.dealt]; simp only [start_5, start_11] at c1 ⊢; omega) h.room.1 h.room.2) ?_
  rintro z ⟨e, m', pr, w, tk, kp, l, hx, st⟩
  refine ⟨e, m', boarded_of ht le_rfl (by omega) h w tk l (L := fun _ _ => []) (s := fun _ _ _ _ => 0) hx fun ys => ⟨fun V' hV => ?_, st ys⟩, kp⟩
  have := maps_coins' (readAt V') rfl (attemptGroups C.t) (fun g j => out C.t 4 (3 * polysPerVector C.t + 764 * g + j)) _ fun _ _ => rfl
  rw [coins_congr (b' := fun i j => MoulinMajority.read V (out C.t 4 (3 * polysPerVector C.t + (764 * i + j)))) fun i hi j hj => ?_] at this
  · exact this
  show V' false _ + V' false _ = V false _ + V false _
  have : 764 * i + j < 764 * attemptGroups C.t := by nlinarith
  rw [add_assoc, hV false _ (by simp only [start_4, start_11, place_false_5] at c1 ⊢; omega),
    hV false _ (by simp only [place_false_4, place_false_5]; simp; omega)]
omit X in
theorem round_spec (ht : Ok C.t) {V : Dealt} {n : ℕ} (h6 : 6 ≤ n) (h10 : n ≤ 10) {c : program.Program} {m : Prog}
    (h : Opens C.t V n c m) {coins : Slice circuit.Coin} (hc : CoinsAt C.t V n m coins.val) {r : Usize} (hr : r.val + 5 = n) :
    level c coins r ⦃ z => ∃ m', Boarded C V n c m z.1 m' z.2.val ⦄ := by
  obtain ⟨l, b, p, L, s, hx, hf⟩ := hc
  have T := ht.facts.T_le
  have c1 := count_false C.t
  have top : start C.t n + zeroed C.t n ≤ start C.t 11 := by
    rw [← start_succ C.t (by omega)]; exact start_mono (by omega)
  refine WP.spec_mono (round_core h.is h.fine h6 h10 coins (l ▸ T) hx hr (a := zeroed C.t n) (by
    rw [l]; interval_cases n <;> rfl) (by unfold Prog.PreTake; rw [h.taken, h.dealt]; omega) h.room.1 h.room.2) ?_
  rintro z ⟨m', L', s', w, tk, l', hd, st⟩
  rw [l] at st
  exact ⟨m', boarded_of ht (by omega) h10 h w tk (l'.trans l) hd fun ys => ⟨hf ys, st ys⟩⟩
end Refine.MoulinMajorityFull.PackedRun
