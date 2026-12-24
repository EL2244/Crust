import Model.AK.CountA
namespace E2E.AK.Ct
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.SB
variable {K : Kem1} {s : NSt K} {k : Nat} {c : SQ (Slot K) ⊕ OQ K → Nat} {on : Prop} {M a sh t u : Nat}

def calls (q : BQA K) : Nat := BQA.cost BQ.isCall 1 q
def price (a sh t u : Nat) (q : BQA K) : Nat := calls q * (16 * a + t) + BQA.cost isKem 0 q * sh + isCorruption q * u
theorem w_box (C : Cost c on M a sh t u) (cd : Codec) (h : Sz s k) (q : BQA K) (hM : on → k + 2 * calls q ≤ M) :
    W c (fun r => Sz r.2 (k + 2 * calls q)) (boxN cd s q) (price a sh t u q) := by
  have hh : ∀ d, W c (fun r : BAA K × NSt K => Sz r.2 (k + d)) (.ret (.halt, s) : NP K _) 0 := fun d => h.up (Nat.le_add_right ..)
  have m0 : on → k ≤ M := fun o => by have := hM o; omega
  have nw : ∀ n, W c (fun r : BAA K × NSt K => Sz r.2 (k + 2 * 1)) (if n ∈ s.names then s.give n else born s n fun s => s.give n) (16 * a + 0) :=
    fun n => by
      split
      · exact h.push n (by omega)
      · exact w_born C h m0 (h.push n (by omega))
  rcases q with q | d | p
  · cases q <;> simp only [boxN, price, calls, BQA.cost, BQ.isCall, isKem, isCorruption, isUse] at hM ⊢
    case hash => exact fun _ => { h with }
    case ro => exact W.mono (w_call (m := 0) C h m0 (hh _) fun _ _ z => z.up (by omega)) (by omega)
    case ek =>
      refine W.mono (w_kask (m := 0) (C.kem _) fun y => ?_) (by simp only [OQ.isTest, OQ.isUse]; omega)
      split
      · exact h.up (by omega)
      · exact W.fail
    case mention => exact h.up (by omega)
    case tell => exact h.up (by omega)
    case sum => exact h.up (by omega)
    case hedge => exact W.mono (w_draw C fun _ => nw _) (by omega)
    case derive =>
      split
      · exact W.mono (w_draw C fun _ => nw _) (by omega)
      · split
        · exact w_show C fun _ => w_draw C fun _ => h.push _ (by omega)
        · exact W.mono (w_at (m := 0) C h m0 (hh _) fun _ _ z => z.push _ (by omega)) (by omega)
    case enc =>
      split
      · exact h.push _ (by omega)
      · refine W.mono (w_kask (m := 0) (C.kem _) fun y => ?_) (by simp only [OQ.isTest, OQ.isUse]; omega)
        split
        · split
          · exact hh _
          · exact w_draw C fun _ => w_draw C fun _ => (by refine Sz.push (k := k) ?_ _ (by omega); exact ⟨h.names, h.ks, h.apart, h.nd, h.sub⟩)
        · exact hh _
    case encTo => exact w_show C fun _ => (by refine Sz.push (k := k) ?_ _ (by omega); exact ⟨h.names, h.ks, h.apart, h.nd, h.sub⟩)
    case dec =>
      refine W.mono (w_kask (m := 0) (C.kem _) fun y => ?_) (by simp only [OQ.isTest, OQ.isUse]; omega)
      split
      · exact (by refine Sz.push (k := k) ?_ _ (by omega); exact ⟨h.names, h.ks, h.apart, h.nd, h.sub⟩)
      · exact (by refine Sz.push (k := k) ?_ _ (by omega); exact ⟨h.names, h.ks, h.apart, h.nd, h.sub⟩)
      · exact W.fail
    case pair x y i j cx lo hi =>
      split
      · exact h.push _ (by omega)
      · refine W.mono (w_half (m := 5 * a + t + (sh + (16 * a + 0))) C h m0 (hh _) fun s1 _ h1 =>
          w_half C h1 (fun o => by have := hM o; omega) (hh _) fun s2 _ h2 => ?_) (by omega)
        have m2 : on → k + 1 + 1 ≤ M := fun o => by have := hM o; omega
        split
        · refine w_sask (C.short _ (fun e z => ?_) ?_) fun _ => w_draw C fun _ => w_draw C fun _ =>
            w_born C h2 m2 ((by refine Sz.push (k := k + 1 + 1) ?_ _ (by omega); exact ⟨h2.names, h2.ks, h2.apart, h2.nd, h2.sub⟩))
          · obtain ⟨_, _, z⟩ := List.mem_flatMap.1 z
            obtain ⟨_, _, z⟩ := List.mem_flatMap.1 z
            simp only [List.mem_cons, List.not_mem_nil, or_false] at z
            rcases z with rfl | rfl <;> rfl
          · refine flat_len [lo, hi] _ 2 fun ct => ?_
            cases s2.made.find? (·.2.1 = ct) <;> simp
        · split
          · exact (by refine Sz.push (k := k + 1 + 1) ?_ _ (by omega); exact ⟨h2.names, h2.ks, h2.apart, h2.nd, h2.sub⟩)
          · refine W.mono (w_mark (m := 0) C h2 m2 ?_) (by omega)
            refine Sz.push (k := k + 1 + 1 + 1) ?_ _ (by omega)
            exact ⟨Nat.le_succ_of_le h2.names, Nat.succ_le_succ h2.ks, Nat.le_succ_of_le h2.apart, h2.nd, h2.sub⟩
    case eval => exact W.mono (w_at (m := 0) C h m0 (hh _) fun _ _ z => z.up (by omega)) (by omega)
    case check => exact W.mono (w_at (m := 0) C h m0 (hh _) fun _ _ z => z.up (by omega)) (by omega)
    case vkey =>
      exact W.mono (w_tags (m := 0) C (hh _) _ h (fun o => by have := hM o; omega) fun _ _ z => z.push _ (by omega)) (by rw [Nat.add_mul (List.length _)]; omega)
    case «seal» =>
      exact W.mono (w_at (m := 0) C h m0 (hh _) fun _ _ z => z.up (by omega)) (by rw [Nat.add_mul (List.length _)]; omega)
  · simp only [boxN, price, calls, BQA.cost, isCorruption]
    exact W.mono (w_call (m := 0) C h m0 (hh _) fun _ _ z => z.push _ (by omega)) (by omega)
  · simp only [boxN, price, calls, BQA.cost, isCorruption]
    refine W.mono (w_kask (m := 16 * a + 0) (C.kem _) fun y => ?_) (by simp only [OQ.isTest, OQ.isUse]; omega)
    split
    · refine w_draw C fun _ => w_born C h m0 ?_
      refine w_label (k := k + 2 * 1) C (fun _ z => by exact z) _ ⟨by have := h.names; simp only [List.length_cons]; omega,
        Nat.le_trans h.ks (by omega), Nat.le_trans h.apart (by omega), h.nd, fun x z => (List.mem_append.1 (h.sub x z)).elim
          (List.mem_append_left _) fun w => List.mem_append_right _ (List.mem_cons_of_mem _ w)⟩ fun n z => ?_
      exact (List.mem_cons.1 z).elim (fun w => w ▸ List.mem_append_right _ List.mem_cons_self) (List.mem_append_left _)
    · exact W.fail
theorem run_bud (C : Cost c on M a sh t u) (cd : Codec) (b : Bool) (T : AP K Bool) : ∀ (n m k : Nat) (s : NSt K), Sz s k →
    (on → Budget calls T n ∧ k + 2 * n ≤ M) → Budget (price a sh t u) T m → Budget c (runN cd b T s) m := by
  induction T with
  | ret x => exact fun _ _ _ _ _ _ _ => trivial
  | coin d f ih => exact fun n m k s h g p y z => ih y n m k s h (fun o => ⟨(g o).1 y z, (g o).2⟩) (p y z)
  | ask q f ih =>
    intro n m k s h g p
    unfold runN
    refine Budget.mono ((w_box C cd h q fun o => by have := (g o).1.1; have := (g o).2; omega).bind (m := m - price a sh t u q) fun r z => ?_)
      (by have := p.1; omega)
    split
    · trivial
    · exact ih _ (n - calls q) _ _ _ z (fun o => ⟨(g o).1.2 _, by have := (g o).1.1; have := (g o).2; omega⟩) (p.2 _)
theorem sz0 : Sz ({} : NSt K) 0 := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, List.nodup_nil, fun _ h => nomatch h⟩
theorem fair_bud (cd : Codec) {c : BQA K → Nat} {T : AP K Bool} {n : Nat} (h : Budget c T n) : Budget c (fairT cd T) n :=
  bud_map (Budget.via (fun t q => by
    unfold fairA; split
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · exact budget_fail _ _) h _) _
theorem none_of {l : List (Try (Slot K))} {x y : Bool} (h : ∀ e ∈ l, e.long = x) (n : x ≠ y) : l.countP (·.long == y) = 0 :=
  List.countP_eq_zero.2 fun e z => by rw [h e z]; simpa using n
end E2E.AK.Ct

namespace E2E.AK
open Skel Skel.Prog Ct E2E.RO
theorem hopCount (K : Kem1) : StmtCount K := fun cd T n e b hn he => by
  constructor
  · refine run_bud (on := True) (M := 2 * n) (a := 2 * n) (sh := 0) (t := 0) (u := 0)
      ⟨fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun b' l j _ z => ?_, fun l z _ => ?_, fun _ => Nat.zero_le _⟩ cd b _ n _ 0 _ sz0
      (fun _ => ⟨fair_bud cd hn, by omega⟩) (fair_bud cd (cheaper (fun q => ?_) (hn.scale (32 * n))))
    · simp only [cnt]; split
      · exact Nat.le_trans List.countP_le_length (z trivial)
      · exact Nat.zero_le _
    · simp only [cnt, none_of z (by decide : false ≠ true)]; split <;> exact Nat.le_refl _
    · simp only [price, calls, Nat.mul_zero, Nat.add_zero]; rw [Nat.mul_comm, show 16 * (2 * n) = 32 * n by omega]; exact Nat.le_refl _
  · refine (run_bud (on := False) (M := 0) (a := 0) (sh := if b then 0 else 4) (t := 0) (u := 0)
      ⟨fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun b' l j z _ => ?_, fun l _ z => ?_, fun _ => Nat.zero_le _⟩ cd b _ 0 _ 0 _ sz0
      False.elim (fair_bud cd (cheaper (fun q => ?_) (he.scale (if b then 0 else 4))))).mono (by cases b <;> simp)
    · simp only [cnt, none_of z (by decide : true ≠ false)]; split <;> exact Nat.zero_le _
    · cases b
      · exact Nat.le_trans List.countP_le_length z
      · exact Nat.le_refl _
    · simp only [price, Nat.mul_zero, Nat.add_zero, Nat.zero_add]; rw [Nat.mul_comm]; exact Nat.le_refl _
end E2E.AK
