import MoulinHelped.Proof.Findings.Run
open MoulinMajority
open Moulin
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof MoulinHelped.Find
variable {G : Setup} {β γ : Type} {v : Dealt}

def signBit (x : Fp) : Bool := decide ((2 : Fp)⁻¹ * (1 + (sqrtLow (x ^ 2))⁻¹ * x) = 1)
def Over44 (y : ℕ → Fp) : Prop := (∀ l < 44, y l ≠ 0) ∧ P ≤ ∑ l ∈ range 44, 2 ^ l * (signBit (y l)).toNat
def gateAt (K k : ℕ) : ℕ := 61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2))
def gates (K : ℕ) : ℕ := if 8 ≤ K then 16 else 8
def VoidOf (K : ℕ) (d : Dealt) : Prop := ∀ k < gates K, Over44 fun l => d false (gateAt K k + l)

theorem gate_less (x : Num Affine) (M : ℕ) (hM : M = ∑ l ∈ range 44, 2 ^ l * (decide (read v (x.bits l) = 1)).toNat) (hg : x.g = 22)
    (hbits : ∀ j < 44, read v (x.bits j) = 0 ∨ read v (x.bits j) = 1)
    (hpairs : ∀ i < 22, read v (x.pairs i) = read v (x.bits (2 * i + 1)) * read v (x.bits (2 * i))) :
    SureW v (fun z => read v z = if M < P then 1 else 0) (x.less P) := by
  refine SureW.mono (fun z hz => ?_) (less_post x P)
  rw [hz, segments_eval, hM]
  let f : ℕ → Bool := fun l => decide (read v (x.bits l) = 1)
  let N := ∑ l ∈ range 44, 2 ^ l * (f l).toNat
  have hf := testBit_of_bitsum 44 f N rfl
  have hbit : ∀ l < 44, read v (x.bits l) = ((N.testBit l).toNat : Fp) := fun l hl => by
    rw [← hf l hl]
    rcases hbits l hl with h | h <;> simp [f, h]
  have hseg : (Num.mk x.g (fun j => read v (x.bits j)) fun i => read v (x.pairs i)).segments P = (Num.ofNat 22 N).segments P :=
    segments_congr _ _ hg
      (fun j hj => by
        have hj' : j < 2 * x.g := hj
        rw [hg] at hj'
        show read v (x.bits j) = ((N.testBit j).toNat : Fp)
        exact hbit j (by omega))
      (fun i hi => by
        have hi' : i < x.g := hi
        rw [hg] at hi'
        show read v (x.pairs i) = ((N.testBit (2 * i + 1)).toNat : Fp) * ((N.testBit (2 * i)).toNat : Fp)
        rw [hpairs i hi', hbit _ (by omega), hbit _ (by omega)]) P
  have hN : N < 4 ^ 22 := (bitsum_lt 44 f).trans_eq (by norm_num)
  rw [hseg, less_value (r := 5) (by norm_num) hN (by norm_num)]
theorem test_less (x y : Num Affine) (k u : ℕ) {Q : Affine → Prop} (h : 13 ≤ u → SureW v Q (y.less P)) :
    SureW v (fun z => u ≥ 13 → Q z) (if u < 13 then x.less k else y.less P) := by
  by_cases hu : u < 13
  · rw [if_pos hu]
    refine SureW.mono ?_ (sure_less x k)
    intro _ _ h
    omega
  · rw [if_neg hu]
    refine SureW.mono ?_ (h (by omega))
    intro _ h _
    exact h
def gateNum (v : Dealt) (b : ℕ → ℕ → Affine) (k : ℕ) : ℕ :=
  ∑ l ∈ range 44, 2 ^ l * (decide (read v (b (k / 2) (676 + 44 * (k % 2) + l)) = 1)).toNat
theorem coins_void {K : ℕ} {b : ℕ → ℕ → Affine} (hb : ∀ i < K, ∀ j < 764, read v (b i j) = 0 ∨ read v (b i j) = 1) :
    SureW v (fun c => ∀ k < 2 * K, c (k / 2) = none → P ≤ gateNum v b k) (noiseAndMasks K b) := by
  unfold noiseAndMasks
  refine SureW.bind (Q := fun p => ∀ i < K, ∀ j < 320, read v (p i j) =
      read v (b i (if 2 * j + 1 < 552 then 2 * j + 1 else 2 * j + 1 + 124)) * read v (b i (if 2 * j < 552 then 2 * j else 2 * j + 124)))
    (fun p hp => ?_) (SureW.all fun i _ => sureW_times)
  refine SureW.bind (Q := fun x => ∀ k < 2 * K, read v (x.1 (15 * (k / 2) + 13 + k % 2)) = if gateNum v b k < P then 1 else 0)
    (fun x hx => ?_) ?_
  · rcases x with ⟨lt, hot⟩
    have tell : SureW v (fun y : ℕ → Fp => ∀ k < 2 * K, y k = if gateNum v b k < P then 1 else 0)
        (revealBits (2 * K) fun k => lt (15 * (k / 2) + 13 + k % 2)) := by
      unfold revealBits
      refine SureW.bind (fun y hy => ?_) sureW_tell
      have e : ∀ k < 2 * K, y k = if gateNum v b k < P then 1 else 0 := fun k hk => by
        rw [hy k hk, ← hx k hk]; simp [claimOf, Relation.truth, onPoints]
      unfold need
      rw [if_pos fun k hk => by rw [e k hk]; split_ifs <;> simp]
      exact e
    refine SureW.bind (fun y hy => SureW.pure' fun k hk e => ?_)
      (SureW.par tell (SureW.all fun k _ => SureW.mono (fun _ _ => trivial) sureW_masked))
    dsimp only at e
    rw [if_pos (by omega), Option.map_eq_none_iff, List.find?_eq_none] at e
    have := e k (by rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp <;> omega)
    rw [hy.1 k hk] at this
    by_contra n
    simp [not_le.1 n] at this
  · refine SureW.mono (fun x hx k hk => ?_)
      (SureW.par (SureW.all (Q := fun n z => n % 15 ≥ 13 → read v z = if gateNum v b (2 * (n / 15) + n % 15 - 13) < P then 1 else 0)
        fun n hn => ?_) (SureW.all fun k _ => hot_sure _))
    · have h1 := hx.1 (15 * (k / 2) + 13 + k % 2) (by omega) (by omega)
      rwa [show 2 * ((15 * (k / 2) + 13 + k % 2) / 15) + (15 * (k / 2) + 13 + k % 2) % 15 - 13 = k by omega] at h1
    refine test_less _ _ _ (n % 15) fun hu => ?_
    have hk2 : (2 * (n / 15) + n % 15 - 13) / 2 = n / 15 := by omega
    have hkm : (2 * (n / 15) + n % 15 - 13) % 2 = n % 15 - 13 := by omega
    have hi15 : n / 15 < K := by omega
    refine gate_less _ _ ?_ ?_ ?_ ?_
    · unfold gateNum; rfl
    · rfl
    · intro j hj
      show read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + j)) = 0 ∨
        read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + j)) = 1
      rw [hk2, hkm]
      exact hb _ hi15 _ (by omega)
    · intro i hi
      show read v (p ((2 * (n / 15) + n % 15 - 13) / 2) (276 + 22 * ((2 * (n / 15) + n % 15 - 13) % 2) + i)) =
        read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + (2 * i + 1))) *
          read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + 2 * i))
      rw [hk2, hkm, hp _ hi15 _ (by omega), if_neg (by omega), if_neg (by omega)]
      have e1 : 2 * (276 + 22 * (n % 15 - 13) + i) + 1 + 124 = 676 + 44 * (n % 15 - 13) + (2 * i + 1) := by omega
      have e2 : 2 * (276 + 22 * (n % 15 - 13) + i) + 124 = 676 + 44 * (n % 15 - 13) + 2 * i := by omega
      rw [e1, e2]
theorem batching_void {r : Row} {K : ℕ} (hK : 4 ≤ K) {live : ℕ → ℕ} {y : Vals}
    (hy : ∀ n < 62716 * K, (y n).1 = v false n ^ 2 ∧ v false n ≠ 0) :
    SureW v (fun out => (∀ τ < 32, out.revealed τ = none) → VoidOf K v) (batchProgram r (cell true) (signsOf y) K live) := by
  unfold batchProgram
  refine SureW.bind (fun x hx => SureW.pure' fun h k hk => ?_) (SureW.par (Q := fun _ => True) ?_ (coins_void fun i hi j hj =>
    bit_sign (hy _ (by nlinarith))))
  · have two : k < 2 * K ∧ k < 16 := by unfold gates at hk; split_ifs at hk <;> omega
    have lt (l) (hl : l < 44) : gateAt K k + l < 62716 * K := by unfold gateAt; omega
    refine ⟨fun l hl => (hy _ (lt l hl)).2, (hx.2 k (by omega) (Option.map_eq_none_iff.1 (h (k / 2) (by omega)))).trans_eq ?_⟩
    refine Finset.sum_congr rfl fun l hl => ?_
    have e : 61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l) = gateAt K k + l := by unfold gateAt; omega
    have key (n) (hn : n < 62716 * K) : decide (read v (bit (signsOf y n)) = 1) = signBit (v false n) :=
      decide_eq_decide.2 (by rw [← (hy n hn).1]; rfl)
    exact congrArg (fun b : Bool => 2 ^ l * b.toNat) ((key _ (e ▸ lt l (mem_range.1 hl))).trans (by rw [e]))
  · exact SureW.bind (fun _ _ => SureW.bind (fun _ _ => SureW.pure' trivial)
      (SureW.all fun _ _ => SureW.mono (fun _ _ => trivial) sureW_masked)) (SureW.all fun _ _ => block_sure _ _)

abbrev gotsOf (l : List (Broadcast G)) : List (Got G) := l.map fun r => (r, r.list)
theorem after_bind_done {p : PreCommit G β} {f : β → PreCommit G γ} {l : List (Broadcast G)} {c : γ} (h : (p >>= f).after (gotsOf l) = .done c) :
    ∃ b l', (f b).after (gotsOf l') = .done c := by
  induction p generalizing l with
  | done b => exact ⟨b, l, h⟩
  | fail => cases l <;> cases h
  | ask x => exact x.elim
  | send s k ih =>
    rcases l with _ | ⟨r, l⟩
    · cases h
    · exact ih r r.list (l := l) h
variable {t : Task G} {o : Party G → PartyState G}
theorem shows_done (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) (Q : β → Prop) (i : Party G) {c : γ} :
    ∀ (p : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : Party G → PartyState G → Message G) (L : List (Broadcast G))
      (g : Party G → β × List OpenedRelation × ℕ → PreCommit G γ), SureW (totals t o) Q p →
      TrueFor t o (fun j => t.plan.openings t j p at' seen n (x j) >>= g j) L →
      (t.plan.openings t i p at' seen n (x i) >>= g i).after (gotsOf L) = .done c → ∃ y l', Q y.1 ∧ (g i y).after (gotsOf l') = .done c := by
  intro p
  induction p with
  | done b => exact fun at' seen n x L g hs _ h => ⟨(b, seen, n), L, hs, h⟩
  | fail => exact fun _ _ _ _ _ _ hs => hs.elim
  | step cl k ih =>
    intro at' seen n x L g hs hT h
    cases L with
    | nil => cases h
    | cons r L =>
      let m := assign cl at'
      let l := List.zipWith (fun c r => (c.pairs, c.v - r)) cl m.1
      let y := (List.range l.length).map fun idx => (r.sum idx).1
      have hlen : l.length = cl.length := by simp [l, m, assign_length]
      have hsum := trueFor_head' (r := r) (L := L)
        (s := fun j => ({ body := fun o' => { x j o' with
          sum := o'.padded t j n l.length fun idx => l[idx]?.elim 0 (onPoints (t.plan.eval t j o')) } } : Outgoing G (PartyState G)))
        (k := fun j r' _ => t.plan.openings t j (k (List.zipWith (fun r y => (y, r + y • (1 : Affine))) m.1
          ((List.range l.length).map fun idx => (r'.sum idx).1))) m.2
          (seen ++ l.zip ((List.range l.length).map fun idx => (r'.sum idx).1)) (n + 1) (fun _ => {}) >>= g j)
        (fun j => rfl) hT
      have hy : ∀ idx (h : idx < cl.length), y[idx]'(by simp [y, hlen]; exact h) =
          onPoints (read (totals t o)) (l[idx]'(by omega)) := by
        intro idx h
        simp only [y, List.getElem_map, List.getElem_range]
        rw [hsum]
        exact sum_padded t o hG ht hn hA n l idx (by omega)
      obtain ⟨hmt, hun, -⟩ := claims_met (totals t o) cl m.1 y (assign_length cl at') (by simp [y, hlen])
        (fun idx h hm => assign_none cl at' idx h hm) (fun idx h => by rw [hy idx h]; simp [l, List.getElem_zipWith])
      exact ih _ m.2 (seen ++ l.zip y) (n + 1) (fun _ _ => {}) L g (hs _ hmt hun) (trueFor_tail' (fun j => rfl) hT) h
theorem true_void {S key K w T} (e : t = .batch S key ⟨K, 0, w, T⟩) (hG : G.Ok) (ht : t.Ok) (hA : Agree t o) {l : List (Broadcast G)}
    (hR : ∀ n r, 1 ≤ n → l[n]? = some r → r.sum = ∑ j ∈ t.dealers.toFinset, (sentAt t o l j n).sum ∧
      ∀ j ∈ t.parties, r.list j = (sentAt t o l j n).entry j) {i : Party G} {κ : PrepResult G}
    (h : (t.plan.party t i).after (gotsOf l) = .done κ) (void : ∀ τ < 32, κ.revealed τ = none) : VoidOf K (totals t o) := by
  have hn : t.receivers = ∅ := by rw [e]; rfl
  have hk : t.slots = 0 := by rw [e]; rfl
  have eng (j : Party G) (r0 r1 : Broadcast G) : (t.plan.party t j).after (gotsOf [r0, r1]) = t.plan.engine t j := by
    simp only [Plan.party, gotsOf, List.map, exchange, bind, PartySteps.bind, PartySteps.after, hk, ne_eq, not_true, if_false, if_pos hn,
      PartySteps.after_nil]
  match l with
  | [] => cases h
  | [_] => simp only [Plan.party, gotsOf, List.map, exchange, bind, PartySteps.bind, PartySteps.after, hk, ne_eq, not_true, if_false] at h; cases h
  | r0 :: r1 :: l2 =>
    have h2 : (t.plan.engine t i).after (gotsOf l2) = .done κ := by
      rw [← eng i r0 r1, ← PartySteps.after_append]; simpa [gotsOf] using h
    have hT2 : TrueFor t o (fun j => t.plan.engine t j) l2 := by
      subst e
      have hT0 : TrueFor (Task.batch S key ⟨K, 0, w, T⟩) o
          (fun j => ((Task.batch S key ⟨K, 0, w, T⟩).plan.party (Task.batch S key ⟨K, 0, w, T⟩) j).after [(r0, r0.list)]) (r1 :: l2) :=
        fun m r hm => hR (m + 1) r (by omega) (by simpa using hm)
      exact trueFor_congr (fun j => by simp only [PartySteps.bind]; exact if_pos hn) (trueFor_tail' (fun j => rfl) hT0)
    rcases l2 with _ | ⟨r2, l3⟩
    · cases h2
    have hsq := trueFor_head' (fun j => rfl) hT2
    have e2 (n : ℕ) (hn' : n < t.plan.signs) : (r2.sum n).1 = totals t o false n ^ 2 := by
      rw [hsq]; exact sum_squares hG ht hn hA n hn'
    have hT3 := trueFor_tail' (fun j => rfl) hT2
    by_cases hC : (∀ n < t.plan.signs, (r2.sum n).1 ≠ 0 ∧ IsSquare (r2.sum n).1) ∧ #r2.audited = t.attempts ∧ r2.audited ⊆ range (2 * t.attempts)
    swap
    · change (require _ >>= _ : PreCommit G _).after (gotsOf l3) = _ at h2
      rw [require, if_neg hC] at h2
      cases l3 <;> cases h2
    change (require _ >>= _ : PreCommit G _).after (gotsOf l3) = _ at h2
    rw [require_bind hC] at h2
    have sure : SureW (totals t o) (fun out : Outputs Affine => (∀ τ < 32, out.revealed τ = none) → VoidOf K (totals t o))
        (t.plan.program (signsOf r2.sum) (candidateOf t r2)) := by
      have nz (n) (hn' : n < t.plan.signs) : (r2.sum n).1 = totals t o false n ^ 2 ∧ totals t o false n ≠ 0 :=
        ⟨e2 n hn', fun h0 => (hC.1 n hn').1 (by rw [e2 n hn', h0]; simp)⟩
      clear h2 hT3 hT2 hsq e2 hC eng hR h
      subst e
      have e : (Task.batch S key ⟨K, 0, w, T⟩).plan.program (signsOf r2.sum) (candidateOf (Task.batch S key ⟨K, 0, w, T⟩) r2) =
          batchProgram (Task.batch S key ⟨K, 0, w, T⟩).row (cell true) (signsOf r2.sum) K (candidateOf (Task.batch S key ⟨K, 0, w, T⟩) r2) := by
        simp only [Task.plan]
      rw [e]
      exact batching_void ht.2.2.2.1 nz
    obtain ⟨⟨out, seen, n⟩, l', q, h3⟩ := shows_done hG ht hn hA _ i _ _ _ _ _ _ _ sure
      (trueFor_congr (fun j => by dsimp only; exact require_bind hC _) hT3) h2
    obtain ⟨-, l₁, h4⟩ := after_bind_done h3
    obtain ⟨-, l₂, h5⟩ := after_bind_done h4
    refine q fun τ hτ => ?_
    have : κ.revealed = out.revealed := by cases l₂ <;> cases h5 <;> rfl
    exact this ▸ void τ hτ
end MoulinHelped.Live
