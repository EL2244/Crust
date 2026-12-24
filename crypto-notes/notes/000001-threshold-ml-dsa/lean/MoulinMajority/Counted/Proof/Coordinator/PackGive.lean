import MoulinMajority.Counted.Proof.Coordinator.PackRead
import MoulinMajority.Counted.Proof.Programs.AlgRoot
import MoulinMajority.Counted.Proof.Programs.PkDealDot
import MoulinMajority.Counted.Proof.Programs.SeatPack
import MoulinMajority.Proof.Packed.SizeBounds
open Cost Moulin MoulinMajority.Counted.Programs MoulinMajority.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Pack
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinMajority.Counted.Programs.Pk

def slots (t : Task G) (h : RoundLog G) (n : ℕ) (y : Party G → Message G) : ℕ → Fp :=
  below (t.slots * openedIn t n) fun x => h.read t n y (x / t.slots) (x % t.slots)
theorem slots_at {h : RoundLog G} {y : Party G → Message G} {g : ℕ} (e : g < openedIn t n) (e' : s < t.slots) :
    slots t h n y (t.slots * g + s) = h.read t n y g s := by
  rw [slots, below, if_pos (by nlinarith), Nat.mul_add_div (by omega), Nat.div_eq_of_lt e', Nat.mul_add_mod, Nat.mod_eq_of_lt e', Nat.add_zero]
def unit (t : Task G) (V : ℕ → Fp) (g p : ℕ) : Fp := V (t.slots * (g - g % polysPerUnit t + p % polysPerUnit t) + p / polysPerUnit t)
def plain (t : Task G) (n : ℕ) (V : ℕ → Fp) (x : ℕ) : Fp :=
  if n = 3 then (if x < t.slots * roots t then sqrtLow (V x) else (sqrtLow (V (x - t.slots * roots t)))⁻¹)
  else if n = 5 ∧ x < t.slots * polysPerVector t then mix (unit t V (x / t.slots)) (polysPerUnit t * (x % t.slots) + x / t.slots % polysPerUnit t)
  else V (if n = 6 then t.slots * polysPerVector t + x else x)
theorem gives_all [Fair G] (h : t.Ok) (e : n ≠ 2) : t.slots * gives t false n ≤ 5068816 := by
  have := shown_all h 3; have := shown_all h n
  simp only [gives, openedIn, ahead, zeroed_eq, if_neg e, mem_Icc] at *
  split_ifs at * <;> simp only [Nat.mul_add, Nat.mul_left_comm t.slots 2] at * <;> omega
theorem plain_made : Made (2 ^ 14) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (Cost.both (dims (G := G)) (upto long)) (Cost.both (table fp) (upto 5068816)))),
    z.a.1.1.slots ≠ 0 → Ev E z.w (plain z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) fp c 9450000 := by
  apply Exists.intro; refine ⟨fun G E z e => ?_, ?_⟩
  · have := z.ok.1.1.1; have ok := z.ok.1.1.2.1
    have U : Ev E z.w (unit z.a.1.1 z.a.2.1 (z.a.2.2 / z.a.1.1.slots)) (lower 320 fp) _ _ :=
      ev_lower (ev_upto (N := 320) (by decide)) fun p _ => by unfold unit; exact Ev.want
    have P : Ev E z.w (polysPerUnit z.a.1.1 * (z.a.2.2 % z.a.1.1.slots) + z.a.2.2 / z.a.1.1.slots % polysPerUnit z.a.1.1) (upto 319) _ _ := Ev.upto Ev.wantCode (by
      have F := (Ok.facts ⟨‹Fair G›.ok, ok, e⟩)
      have := Nat.mod_lt z.a.2.2 (Nat.pos_of_ne_zero e); have := Nat.mod_lt (z.a.2.2 / z.a.1.1.slots) (by have := F.c_pos; omega : 0 < polysPerUnit z.a.1.1)
      have := c_le ok; nlinarith)
    have := call2 (f := mix) (PkDeal.mixP_made.spec E) U P
    exact Ev.le (by unfold plain; exact Ev.want) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def plains (t : Task G) (n : ℕ) (V : ℕ → Fp) : ℕ → Fp := below (t.slots * gives t false n) (plain t n V)
theorem plains_made : Made (2 ^ 16) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (Cost.both (dims (G := G)) (upto long)) (table fp))),
    z.a.1.2 ≠ 2 → Ev E z.w (plains z.a.1.1 z.a.1.2 z.a.2) (table fp) c (2 ^ 45 + 2 ^ 44) := by
  apply Exists.intro; refine ⟨fun G E z e => ?_, ?_⟩
  · have := z.ok.1.1.1; have ok := z.ok.1.1.2.1
    apply Ev.le
    · apply ev_table (N := 5068816) (Ev.upto Ev.wantCode (gives_all ok e))
      · intro x l
        rw [plains, below, if_pos l]
        exact (ev_pair (Ev.want (e := z.a.1)) (ev_pair (Ev.want (e := z.a.2)) (ev_snd x.ok))).comp fun u p =>
          plain_made.spec G E ⟨_, u, p⟩ fun g => by simp [show z.a.1.1.slots = 0 from g] at l
      · intro x l; rw [plains, below, if_neg (not_lt.2 l)]; exact Blank.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

def nodes (n : ℕ) (P : List ℕ) : List (ℕ × ℕ) := (List.range n).map (fun s => (s, slotAt s)) ++ P.map (64, ·)
instance {P : List ℕ} {r} [h : Ev E v ((List.range n).map (fun s => (s, slotAt s)) ++ P.map (64, ·)) r c m] : Ev E v (nodes n P) r c m := h
theorem weight_nodes {Z : List (Party G)} (h : Z.Nodup) (e : s < 64) (x : ℕ) :
    weight (Sum.elim slotAt G.point) ((range n).disjSum Z.toFinset) (.inl s) x = weightOn (nodes n (Z.map G.point)) (s, slotAt s) x := by
  have L : Programs.Lists ((List.range n).map Sum.inl ++ Z.map Sum.inr) ((range n).disjSum Z.toFinset) :=
    ⟨List.nodup_append.2 ⟨List.nodup_range.map Sum.inl_injective, h.map Sum.inr_injective, by simp⟩, by rintro (a | a) <;> simp⟩
  have A (x : ℕ) : Programs.apart (((List.range n).map Sum.inl ++ Z.map Sum.inr).map fun a => (a, Sum.elim slotAt G.point a)) (.inl s) x =
      Programs.apart (nodes n (Z.map G.point)) s x := by simp [Programs.apart, nodes, Function.comp_def, e.ne']
  rw [weight_eq L, weightOn, weightOn, A, A]; rfl
def weights (P : List ℕ) (f n e r s : ℕ) : Twin := weightOn (nodes n ((P.rotate r).take f)) (s, slotAt s) e
theorem weights_made : Made (2 ^ 14) fun c => ∀ E (z : Cost.Held (Cost.both (many (upto 128) 128) (Cost.both (upto 63) (Cost.both (upto 63) (upto 128))))),
    Ev E z.w (weights z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (lower 128 (lower 64 twin)) c (2 ^ 38 + 2 ^ 25) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · apply Ev.le
    · apply ev_lower (ev_upto (N := 128) (by decide)); intro r _
      have A := (call2 (f := List.rotate) (turn_made.spec _ (upto 128) E) (inferInstance : Ev E (pair z.w r.w) z.a.1 _ _ _) (ev_snd r.ok)).firsts
        (i := z.a.2.1) Ev.wantCode (by decide) (by have := z.ok.2.1.2; omega)
      have B : Ev E (pair z.w r.w) (nodes z.a.2.2.1 ((z.a.1.rotate r.a).take z.a.2.1)) (many node 256) _ _ := ev_into
      apply B.keep; intro u p
      unfold weights; generalize nodes _ _ = L at p
      have : Has _ L u := ⟨p⟩
      apply ev_lower (ev_upto (N := 64) (by decide)); intro s _
      exact call1 (f := fun y : List (ℕ × ℕ) × (ℕ × ℕ) × ℕ => weightOn y.1 y.2.1 y.2.2) (weight_made.spec ℕ E)
        (ev_into (e := (L, (s.a, slotAt s.a), z.a.2.2.2)) (r := Cost.both (many node 256) (Cost.both node (sized 32))))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def giveBy (W : ℕ → ℕ → Twin) (len n : ℕ) (V : ℕ → Fp) (g : ℕ) : Fp := ((List.range n).map fun s => W (g % len) s * (V (n * g + s), 0)).sum.1
theorem give_eq (d : Bool) (e : n ≤ 64) (y V : ℕ → Fp) (g : ℕ) (h : ∀ s < n, y s = V (n * g + s)) : givenPoint t d n y g j =
    giveBy (weights ((holders t d).map G.point) t.f n (G.point j)) ((holders t d).map G.point).length n V g := by
  unfold givenPoint through
  rw [giveBy, show List.sum _ = ∑ s ∈ range n, _ from rfl]
  simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero, sum_const_zero, add_zero, Prod.fst_sum]
  refine sum_congr rfl fun s l => ?_
  rw [weight_nodes (Z := ((holders t d).rotate g).take t.f) (((List.nodup_rotate.2 (sort_nodup ..)).sublist (List.take_sublist ..))) ((mem_range.1 l).trans_le e), weights,
    List.rotate_mod, List.map_take, List.map_rotate, h s (mem_range.1 l)]; rfl
theorem giveBy_made : Made (2 ^ 10) fun c => ∀ E (z : Cost.Held (Cost.both (Cost.both (lower 128 (lower 64 twin)) (Cost.both (upto 128) (Cost.both (upto 63) (table fp)))) (upto long))),
    0 < z.a.1.2.1 → Ev E z.w (giveBy z.a.1.1 z.a.1.2.1 z.a.1.2.2.1 z.a.1.2.2.2 z.a.2) fp c 219500 := by
  apply Exists.intro; refine ⟨fun E z e => ?_, ?_⟩
  · have A := ev_at (E := E) (v := z.w) (f := z.a.1.1) (x := z.a.2 % z.a.1.2.1) inferInstance Ev.wantCode ((Nat.mod_lt _ e).trans_le z.ok.1.2.1.2)
    apply Ev.le
    · apply A.keep; intro u p
      unfold giveBy; generalize z.a.1.1 _ = y at p
      have : Has _ y u := ⟨p⟩
      have := ev_dotT (E := E) (v := pair z.w u) (f := y) (g := fun s => (z.a.1.2.2.2 (z.a.1.2.2.1 * z.a.2 + s), 0))
        (inferInstance : Ev E _ (List.range z.a.1.2.2.1) (many _ _) _ _) (by decide) fun s _ => ev_into
      exact this.once (f := Prod.fst) fun y => Ev.want (e := y.a.1)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

variable {h : RoundLog G} {y : Party G → Message G} {g : ℕ}
theorem gives_kept [Fair G] (ok : t.Ok) (e : n ≠ 2) (l : g < gives t true n) : h.gives t n y true j g =
    (giveBy (weights ((holders t true).map G.point) t.f 1 (G.point j)) ((holders t true).map G.point).length 1 (slots t h n y) g, 0) := by
  simp only [gives, if_neg e, if_true] at l
  split_ifs at l with q
  · simp only [RoundLog.gives, if_neg e, ofP, if_true]
    rw [give_eq true (by decide) _ (slots t h n y) g fun s _ => ?_]
    rw [show 1 * g + s = g by omega, slots, below, if_pos (l.trans_le (Nat.mul_le_mul_left _ (by simp [openedIn, ahead, q])))]
  · omega
theorem mix_congr {x x' : ℕ → Fp} {p : ℕ} (e : ∀ q < 256, x q = x' q) (e' : x p = x' p) : mix x p = mix x' p := by
  unfold mix; rw [e', sum_congr rfl fun q l => by rw [e q (mem_range.1 l)]]
theorem gives_plain [Fair G] (ok : t.Ok) (e : n ≠ 2) (l : g < gives t false n) : h.gives t n y false j g =
    (giveBy (weights ((holders t false).map G.point) t.f t.slots (G.point j)) ((holders t false).map G.point).length t.slots
      (plains t n (slots t h n y)) g, 0) := by
  simp only [RoundLog.gives, if_neg e, ofP, Bool.false_eq_true, if_false]
  rw [give_eq false (by have := slots_le ok; omega) _ (plains t n (slots t h n y)) g fun s u => ?_]
  have F := (Ok.facts ⟨‹Fair G›.ok, ok, by omega⟩)
  have lt {a : ℕ} : t.slots * g + s < t.slots * a ↔ g < a := ⟨fun q => by by_contra r; nlinarith, fun q => by nlinarith⟩
  have d : (t.slots * g + s) / t.slots = g := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt u, Nat.add_zero]
  have r : (t.slots * g + s) % t.slots = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u]
  rw [plains, below, if_pos (lt.2 l), plain]
  simp only [lt, d, r]
  simp only [gives, if_neg e, Bool.false_eq_true, if_false, mem_Icc] at l
  split
  · rw [if_pos rfl] at l ⊢
    split_ifs with q
    · rw [slots_at (by simpa [openedIn, ahead, zeroed] using q) u]
    · rw [show t.slots * g + s - t.slots * roots t = t.slots * (g - roots t) + s by
        have := Nat.mul_le_mul_left t.slots (not_lt.1 q); rw [Nat.mul_sub]; omega,
        slots_at (by simp [openedIn, ahead, zeroed]; omega) u]
  · have S : openedIn t 5 = polysPerVector t + zeroed t 5 := by simp [openedIn, ahead]
    simp only [OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, if_false, true_and, if_true, Nat.reduceLeDiff, and_self] at l ⊢
    split_ifs with q
    · have C := F.c_pos; have K := F.c_k.1
      have A (p : ℕ) (e : p / polysPerUnit t < t.slots) : h.read t 5 y (g - g % polysPerUnit t + p % polysPerUnit t) (p / polysPerUnit t) = unit t (slots t h 5 y) g p := by
        refine (slots_at ?_ e).symm
        have := Nat.mod_lt p (by omega : 0 < polysPerUnit t)
        have : polysPerUnit t * (g / polysPerUnit t + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (Nat.div_lt_of_lt_mul (by
          rw [polysPerVector] at q; linarith))
        have := Nat.div_add_mod g (polysPerUnit t)
        rw [S, polysPerVector]; linarith [Nat.sub_add_cancel (Nat.mod_le g (polysPerUnit t)), Nat.zero_le (zeroed t 5)]
      exact mix_congr (fun p l => A p (Nat.div_lt_of_lt_mul (by omega))) (A _ (Nat.div_lt_of_lt_mul (by
        have := Nat.mod_lt g (by omega : 0 < polysPerUnit t); nlinarith)))
    · rw [slots_at (by omega) u]
  · simp only [OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, if_false, false_and, if_true, Nat.reduceLeDiff, and_self] at l ⊢
    rw [← Nat.add_assoc, ← Nat.mul_add, slots_at (show _ < polysPerVector t + zeroed t 6 + 0 by omega) u]
  · rename_i e3 e5 e6
    have e3 : n ≠ 3 := e3; have e5 : n ≠ 5 := e5; have e6 : n ≠ 6 := e6
    simp only [e3, e5, e6, if_false, false_and] at l ⊢
    rw [slots_at (by unfold openedIn; split_ifs at l ⊢ <;> omega) u]
end MoulinMajority.Counted.Cheaters.Pack
