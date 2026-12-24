import Refine.MoulinMajorityFull.Proof.CoordinatorInquiry
import MoulinMajority.Proof.CallFormParts
import MoulinMajority.Proof.CallWalkEarly
open Moulin MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
export MoulinMajority.ByteBlame.Road (bodies)
variable {G : Setup} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {l : Link G} {m : Party G → ByteBlame.Parts G} {word : Bytes}

structure Packed (t : MoulinMajority.Task G) : Prop where (batch : Batch t) (ok : Ok t)
theorem Packed.form (hb : Packed t) : ∃ S key K k w, t = .batch S key ⟨K, k + 1, w⟩ := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := hb.batch.form
  exacts [(hb.ok.packed rfl).elim, ⟨_, _, _, _, _, rfl⟩]
theorem Packed.k (hb : Packed t) : 0 < t.slots := Nat.pos_of_ne_zero hb.ok.packed
theorem Packed.commit (hb : Packed t) : lockAt t = 17 := if_neg hb.ok.packed
theorem le_per {w : ℕ} (n : ℕ) (hw : 0 < w) : n ≤ w * ceilDiv n w := by
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw
  show n ≤ w * ((n + w - 1) / w); omega
theorem Packed.width (hb : Packed t) : 0 < MoulinMajority.Packed.width t := by
  obtain ⟨S, key, K, k, w, rfl⟩ := hb.form
  obtain ⟨-, -, -, -, -, -, ⟨u, -⟩ | ⟨-, u, -⟩⟩ := hb.batch.1
  · cases u
  · show 0 < #S - _; omega
theorem Packed.c (hb : Packed t) : 0 < polysPerUnit t ∧ 256 ≤ t.slots * polysPerUnit t :=
  have := le_per 256 hb.k
  ⟨Nat.pos_of_ne_zero fun e => by rw [show ceilDiv 256 t.slots = polysPerUnit t from rfl, e] at this; omega, this⟩
theorem live_lt (r : Broadcast G) (n : ℕ) (pos : 0 < t.candidates) : candidateOf t r n < t.candidates := by
  unfold candidateOf
  rw [List.getD_eq_getElem?_getD]
  rcases e : (List.filter _ _)[n]? with _ | x
  exacts [pos, List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getElem? e))]
theorem start_le {a b : ℕ} (h : a ≤ b) : start t a ≤ start t b := sum_le_sum_of_subset (Ico_subset_Ico_right h)
theorem cover_lt (hb : Packed t) (r : Broadcast G) {n j : ℕ} (a : 3 ≤ n) (b : n ≤ 11) (hj : j < openedIn t n) : coverOf t r n j < coverCount t := by
  have w := hb.width; have c := hb.c.1
  have st : start t n + zeroed t n ≤ start t 12 := (sum_Ico_succ_top a _).symm.le.trans (start_le (by omega))
  have tied := le_per (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) w
  rw [show ceilDiv _ _ = Packed.tied t from rfl] at tied
  unfold coverOf coverCount
  rw [Nat.mul_add]
  split_ifs with p q
  · have u : j / polysPerUnit t < 11 * t.attempts := (Nat.div_lt_iff_lt_mul c).2 (by have := p.2; unfold polysPerVector at this; nlinarith)
    have v : j / polysPerUnit t / MoulinMajority.Packed.width t < ceilDiv (11 * t.attempts) (MoulinMajority.Packed.width t) :=
      (Nat.div_lt_iff_lt_mul w).2 (u.trans_le ((le_per _ w).trans_eq (mul_comm _ _)))
    have x : polysPerUnit t * (j / polysPerUnit t / MoulinMajority.Packed.width t) + j % polysPerUnit t + 1 ≤ mixing t := by
      have := Nat.mod_lt j c; have := Nat.mul_le_mul_left (polysPerUnit t) (Nat.succ_le_of_lt v)
      unfold mixing; rw [Nat.mul_succ] at this; omega
    have := Nat.mul_le_mul_left (MoulinMajority.Packed.width t) x
    have := Nat.mod_lt (j / polysPerUnit t) w
    unfold mixAt; dsimp only; rw [Nat.mul_succ] at *; omega
  · unfold tiedOf; dsimp only
    split_ifs with e
    · have := Nat.mul_le_mul_left (11 * polysPerUnit t) (Nat.succ_le_of_lt (live_lt (t := t) r (j / (11 * polysPerUnit t)) (by
        unfold Task.candidates Task.audits; rw [if_neg hb.ok.packed]; omega)))
      have := Nat.mod_lt j (show 0 < 11 * polysPerUnit t by omega)
      rw [Nat.mul_succ] at *; omega
    · unfold openedIn Packed.ahead at hj; unfold Packed.ahead at q
      rcases q with q | ⟨rfl, q⟩
      · split_ifs at q with z <;> omega
      · simp [zeroed] at hj; omega
  · unfold openedIn at hj
    split_ifs at hj with z
    · subst z; simp [zeroed, Packed.ahead] at hj q st ⊢; omega
    · omega
def drawnAt (h : ByteBlame.RoundLog G) : Broadcast G := h[2]?.elim {} (·.2.2.2)
def boardAt (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (l : Link G) (word : Bytes) : Board G :=
  ⟨l.fields, l.n, word, false, decide (l.n < 17), if l.n < 2 ∨ 10 < l.n then [] else h[1]?.elim [] fun e => coverSums t e.2.1,
    if l.n < 2 ∨ 10 < l.n then [] else (List.range (openedIn t (l.n + 1))).map (coverOf t (drawnAt h) (l.n + 1)), false⟩
theorem boardAt_on (word) : (boardAt t h l word).On l := ⟨rfl, fun _ _ _ => rfl⟩
theorem unpack_at {n : ℕ} (v : ℕ → Fp) {x} (lt : x < n) : (MoulinMajority.unpack [(false, n)] (MoulinMajority.pack [(false, n)] (ofP v)) x).1 = v x := by
  rw [Byte.unpack_pack, Road.span_one]; exact if_pos lt
theorem sums_at (hb : Packed t) {x s} (cv : x < coverCount t) (hs : s < t.slots) : (MoulinMajority.unpack [(false, t.slots * coverCount t)] (coverSums t m) (t.slots * x + s)).1 =
    if s = 0 then 0 else (outputs t (fun i g => ((m i).body t i).toCoordinator ((t.slots - 1) * g + s - 1)) x).1 := by
  have lt : t.slots * x + s < t.slots * coverCount t := (Nat.add_lt_add_left hs _).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ cv)
  have e1 : (t.slots * x + s) % t.slots = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have e2 : (t.slots * x + s) / t.slots = x := by rw [Nat.mul_add_div hb.k, Nat.div_eq_of_lt hs, add_zero]
  rw [coverSums, unpack_at _ lt, e1, e2]
theorem read_eq (hb : Packed t) (a : 2 ≤ l.n) (b : l.n ≤ 10) (two : 2 ≤ h.length) {j s} (hj : j < openedIn t (l.n + 1)) (hs : s < t.slots) :
    (boardAt t h l word).read t m j s = (typed t h).read t (l.n + 1) (bodies t m) j s := by
  obtain ⟨e, he⟩ : ∃ e, h[1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cv := cover_lt hb (drawnAt h) (by omega) (by omega) hj
  have dr : (typed t h).rounds[2]?.elim {} (·.2.broadcast) = drawnAt h := by
    rw [typed, List.getElem?_map, drawnAt]; cases h[2]? <;> rfl
  have s1 : (boardAt t h l word).sums = coverSums t e.2.1 := by
    show (if _ then _ else _) = _
    rw [if_neg (by omega), he]; rfl
  have s2 : (boardAt t h l word).covers.getD j 0 = coverOf t (drawnAt h) (l.n + 1) j := by
    show (if _ then _ else _ : List ℕ).getD j 0 = _
    rw [if_neg (by omega), List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  have s3 : (fun i g => (typed t h).rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator ((t.slots - 1) * g + s - 1)) =
      fun i g => ((e.2.1 i).body t i).toCoordinator ((t.slots - 1) * g + s - 1) := by rw [typed, List.getElem?_map, he]; rfl
  rw [Board.read, RoundLog.read, dr, s1, s2, s3, sums_at hb cv hs]
  rfl
theorem give_congr {d : Bool} {n : ℕ} {y y' : ℕ → Fp} (e : ∀ s < n, y s = y' s) (g) (j : Party G) : givenPoint t d n y g j = givenPoint t d n y' g j := by
  unfold givenPoint
  dsimp only
  unfold MoulinMajority.through
  refine congrArg Prod.fst (sum_congr rfl fun a u => ?_)
  rcases a with s | a
  · simp only [Sum.elim_inl, e s (by simpa using u)]
  · rfl
theorem mix_congr {x x' : ℕ → Fp} {p : ℕ} (e : ∀ v < 256, x v = x' v) (e' : x p = x' p) : mix x p = mix x' p := by
  unfold mix; split_ifs
  exacts [sum_congr rfl fun v u => by rw [e v (mem_range.1 u)], e']
theorem gives_eq (hb : Packed t) (a : 1 ≤ l.n) (b : l.n ≤ 10) (len : l.n = h.length) (d : Bool) (j : Party G) {g} (hg : g < gives t d (l.n + 1) ∨ l.n = 1) :
    (boardAt t h l word).gives t m d j g = (typed t h).gives t (l.n + 1) (bodies t m) d j g := by
  unfold Board.gives RoundLog.gives
  show (if l.n = 1 then _ else _ : Vals) g = (if l.n + 1 = 2 then _ else _ : Vals) g
  by_cases one : l.n = 1
  · rw [if_pos one, if_pos (by omega)]; rfl
  rw [if_neg one, if_neg (by omega)]
  replace hg := hg.resolve_right one
  have rd {j s} := @read_eq G t h l m word hb (by omega) b (by omega) j s
  have k := hb.k; obtain ⟨c, kc⟩ := hb.c
  unfold gives at hg
  rw [if_neg (by omega)] at hg
  refine congrArg (fun x => (x, (0 : Fq))) ?_
  cases d
  · simp only [Bool.false_eq_true, if_false] at hg ⊢
    refine give_congr (fun s hs => ?_) g j
    show (match l.n + 1 with | 3 => _ | 5 => _ | 6 => _ | _ => _) = _
    obtain e | e | e | e | e | e | e | e | e : l.n = 2 ∨ l.n = 3 ∨ l.n = 4 ∨ l.n = 5 ∨ l.n = 6 ∨ l.n = 7 ∨ l.n = 8 ∨ l.n = 9 ∨ l.n = 10 := by omega
    all_goals simp only [e, openedIn, Packed.ahead] at hg rd ⊢
    all_goals try norm_num at rd
    all_goals try norm_num at hg
    · split_ifs with p
      · rw [rd (show g < roots t from p) hs]
      · rw [rd (show g - roots t < roots t by omega) hs]
    · exact rd hg hs
    · split_ifs with p
      · have B : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
        have u : g - g % polysPerUnit t + polysPerUnit t ≤ polysPerVector t := by
          have := Nat.div_add_mod g (polysPerUnit t)
          have := Nat.mul_le_mul_left (polysPerUnit t) (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul c).2 (p.trans_eq (B.trans (mul_comm _ _)))))
          rw [Nat.mul_succ] at this; omega
        refine mix_congr (fun v hv => rd (by have := Nat.mod_lt v c; omega) ((Nat.div_lt_iff_lt_mul c).2 (by omega))) (rd ?_ ?_)
        · have := Nat.mod_lt (polysPerUnit t * s + g % polysPerUnit t) c; omega
        · rw [Nat.mul_add_div c, Nat.div_eq_of_lt (Nat.mod_lt _ c)]; exact hs
      · exact rd (by omega) hs
    · exact rd (by omega) hs
    all_goals exact rd hg hs
  · simp only [if_true] at hg ⊢
    split_ifs at hg with e
    · refine give_congr (fun _ _ => rd ?_ (Nat.mod_lt _ k)) g j
      rw [e]; exact ((Nat.div_lt_iff_lt_mul k).2 (by rwa [mul_comm] at hg)).trans_le (by simp [openedIn, Packed.ahead])
    · omega
end Refine.MoulinMajorityFull.Coordinator.Both
