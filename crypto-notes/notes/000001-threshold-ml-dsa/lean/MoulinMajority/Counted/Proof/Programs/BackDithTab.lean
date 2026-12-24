import MoulinMajority.Counted.Proof.Programs.BackDithTop
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 3000
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin Common Cost.Val MoulinMajority
open Cost.Data (code)
variable {β : Type} {E : Library} {v : Val} {r : _root_.Cost.Rep β} {r' : _root_.Cost.Rep ℕ} {c c' : Code} {a b m m' n t x : ℕ}

theorem edge_top : ∀ k ≤ 157, edge k ≤ 2 ^ 127 := by decide +kernel
theorem chain_bits : (∀ n ≤ 126, shift n < 2 ^ 63) ∧ ∀ k ≤ 21, rung k < 2 ^ 59 := by decide +kernel
abbrev edges : _root_.Cost.Rep (ℕ → ℕ) := cells 157 (sized 129)
abbrev weighs : _root_.Cost.Rep (ℕ → ℕ) := cells 21 (sized 60)
abbrev level : _root_.Cost.Rep (ℕ → ℕ → ℕ) := cells top (cells 312 (sized 2858))
abbrev counts : _root_.Cost.Rep (ℕ → ℕ → ℕ → ℕ) := cells 21 level
def consts (s : Val) : Prop := edges edge s.fst ∧ (lens len s.snd.fst.fst ∧ tips tip s.snd.fst.snd) ∧
  cells 126 (sized 64) shift s.snd.snd.fst ∧ weighs rung s.snd.snd.snd
theorem exists_consts : ∃ s, consts s ∧ s.size ≤ 58000 := by
  have bits {x b : ℕ} (h : x < 2 ^ b) : ∃ w, sized (b + 1) x w ∧ w.size ≤ b + 1 := ⟨_, ⟨rfl, size_lt.2 h⟩, size_lt.2 h⟩
  obtain ⟨s₁, g₁, h₁⟩ := exists_cells (n := 157) fun k e => bits ((edge_top k e).trans_lt (show 2 ^ 127 < 2 ^ 128 by norm_num))
  obtain ⟨s₂, g₂, h₂⟩ := exists_ends
  obtain ⟨s₃, g₃, h₃⟩ := exists_cells (n := 126) fun n e => bits (chain_bits.1 n e)
  obtain ⟨s₄, g₄, h₄⟩ := exists_cells (n := 21) fun n e => bits (chain_bits.2 n e)
  refine ⟨pair s₁ (pair s₂ (pair s₃ s₄)), ⟨g₁, g₂, g₃, g₄⟩, ?_⟩
  have := h₁.trans (show _ ≤ 27000 by decide +kernel); have := h₃.trans (show _ ≤ 12500 by decide +kernel)
  have := h₄.trans (show _ ≤ 2000 by decide +kernel)
  simp only [Val.size]; omega

theorem lev_made : Made 80 fun c => ∀ (E : Library) t w, sized 10 t w → Ev E w (lev t) (sized 11) c 200 :=
  ⟨_, fun E t w h => have : Has _ t w := ⟨h⟩
    Ev.mono (r := sized _) (by unfold lev; infer_instance) (fun _ g => ⟨g.1, g.2.trans (by decide +kernel)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v t r' c m] [s : _root_.Cost.Sub r' (sized 10)] : Ev E v (lev t) (sized 11) (.comp lev_made.code c) (m + 200 + 1) :=
  h.comp fun w g => lev_made.spec E t w (s.out _ _ g)
instance : _root_.Cost.Sub (upto 312) (sized 10) := ⟨fun _ _ g => ⟨g.1, (upto_sized g).2.trans (by decide +kernel)⟩⟩
theorem half (h : Ev E v t (upto 312) c m) : Ev E v (t / 2) (upto 156) (ap .div c (.num 2)) (m + 40) :=
  ((inferInstance : Ev E v (t / 2) (sized _) _ _).upto (by have := h.most; omega)).le (by
    simp only [show wd 2 = 3 by decide +kernel, show wd 312 = 10 by decide +kernel]; omega)
instance : AtMost 156 157 := ⟨by decide⟩
instance : AtMost (156 + 1) 157 := ⟨by decide⟩
instance : AtMost (155 + 1) 157 := ⟨by decide⟩
theorem cnt_made : Made 60 fun c => ∀ (E : Library) t u w, edges edge u → upto 312 t w → Ev E (pair u w) (cnt t) (sized 129) c 500 := by
  apply Exists.intro; refine ⟨fun E t u w h h' => ?_, ?_⟩
  · have : Has _ edge u := ⟨h⟩; have : Has _ t w := ⟨h'⟩
    have := half (inferInstance : Ev E (pair u w) t (upto 312) _ _)
    unfold cnt
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [h : Ev E v edge edges c m] [h' : Ev E v t (upto 312) c' m'] :
    Ev E v (cnt t) (sized 129) (.comp cnt_made.code (.pair c c')) (m + m' + 1 + 500 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ cnt_made.spec E t u w g g'
theorem cls_made : Made 120 fun c => ∀ (E : Library) x u w, edges edge u → sized 130 x w → Ev E (pair u w) (cls x) (upto 312) c (2 ^ 17) := by
  apply Exists.intro; refine ⟨fun E x u w h h' => ?_, ?_⟩
  · have : Has _ edge u := ⟨h⟩; have : Has _ x w := ⟨h'⟩
    exact Ev.le (Ev.upto (b := _) (by unfold cls sz; infer_instance) (cls_lt x).le) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [h : Ev E v edge edges c m] [h' : Ev E v x (sized 130) c' m'] :
    Ev E v (cls x) (upto 312) (.comp cls_made.code (.pair c c')) (m + m' + 1 + 2 ^ 17 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ cls_made.spec E x u w g g'

theorem ways_bits (u : ℕ → ℕ) {k : ℕ} (hk : k ≤ 21) (Y : ℕ) (ht : t ≤ 312) : (code (ways u k Y t)).size ≤ 2858 :=
  size_lt.2 ((ways_le k Y t ht).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
theorem level_made : Made 1200 fun c => ∀ (E : Library) u k s w p, k < 21 → edges edge s → sized 60 (u k) w → level (ways u k) p →
    Ev E (pair (pair s w) p) (ways u (k + 1)) level c (312 * 390000 * top) := by
  apply Exists.intro; refine ⟨fun E u k s w p hk h h' g => ?_, ?_⟩
  · obtain ⟨H, eH⟩ : ∃ H, ways u k = H := ⟨_, rfl⟩
    obtain ⟨x, ex⟩ : ∃ x, u k = x := ⟨_, rfl⟩
    have : Has _ edge s := ⟨h⟩; have : Has level H p := ⟨eH ▸ g⟩; have : Has (sized 60) x w := ⟨ex ▸ h'⟩
    apply Ev.le
    · apply Ev.cells; intro Y hY
      apply Ev.trace (c' := .num 0) (m' := 1)
      · rw [ways_add, sum_range_zero]; exact ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
      · intro t ht q g'
        have : Has (upto top) Y (num Y) := ⟨rfl, hY⟩
        have : Has (upto 312) t (num t) := ⟨rfl, ht.le⟩
        have e := ways_bits u (show k + 1 ≤ 21 from hk) Y (show t + 1 ≤ 312 from ht)
        rw [ways_succ, eH, ex] at e ⊢
        generalize ways u (k + 1) Y t = y at *
        have : Has _ y q := ⟨g'⟩
        exact Ev.tight inferInstance e
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ways_made : Made 2000 fun c => ∀ (E : Library) u s w, edges edge s → weighs u w →
    Ev E (pair s w) (ways u) counts c (6560 * 390000 * top) := by
  apply Exists.intro; refine ⟨fun E u s w h h' => ?_, ?_⟩
  · have : Has _ edge s := ⟨h⟩; have : Has _ u w := ⟨h'⟩
    apply Ev.le
    · apply Ev.trace
      · apply Ev.cells; intro Y hY
        apply Ev.cells; intro t ht
        have : Has (upto top) Y (num Y) := ⟨rfl, hY⟩
        rw [ways_zero]
        exact Ev.mono (r := sized _) inferInstance (fun _ g => ⟨g.1, g.2.trans (by decide +kernel)⟩) le_rfl
      · intro k hk p g
        have : Has (upto 21) k (num k) := ⟨rfl, hk.le⟩
        exact (((inferInstance : Ev E _ edge edges _ _).two (inferInstance : Ev E _ (u k) _ _ _)).two (ev_snd g)).comp
          fun _ ⟨_, _, e, ⟨_, _, e', p₁, p₂⟩, p₃⟩ => e ▸ e' ▸ level_made.spec E u k _ _ _ hk p₁ p₂ p₃
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def tally (n k : ℕ) : ℕ → ℕ → ℕ := if k = len n then ways (wt n) k else ways rung k
theorem tally_eq (n : ℕ) : ∀ k ≤ len n, ways (wt n) k = tally n k := fun k e => by
  unfold tally; split_ifs with g; · rfl
  exact ways_congr fun i l => if_neg (by omega)
theorem tally_made : Made 1400 fun c => ∀ (E : Library) n s p w, consts s → counts (ways rung) p → upto 126 n w →
    Ev E (pair (pair s p) w) (tally n) counts c (312 * 390000 * top + 1000) := by
  apply Exists.intro; refine ⟨fun E n s p w g h h' => ?_, ?_⟩
  · obtain ⟨l₁, l₂, l₃⟩ := len_le n h'.2
    have A : Ev E (pair (pair s p) w) edge edges (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, g.1, le_rfl⟩
    have B : Ev E (pair (pair s p) w) len lens (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, g.2.1.1, le_rfl⟩
    have C : Ev E (pair (pair s p) w) tip tips (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, g.2.1.2, le_rfl⟩
    have P : Ev E (pair (pair s p) w) (ways rung) counts (.comp .snd .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have L := ev_cell B (ev_snd h')
    have T : Ev E (pair (pair s p) w) (wt n (len n - 1)) (sized 60) _ _ := (ev_cell C (ev_snd h')).as fun _ q =>
      by rw [wt, if_pos (by omega)]; exact ⟨q.1, q.1 ▸ size_lt.2 (by omega)⟩
    have K : Ev E (pair (pair s p) w) (ways (wt n) (len n - 1)) level _ _ :=
      (ev_cell P ((Ev.wantCode (e := len n - 1)).upto (by omega))).as fun _ q => by
        rwa [ways_congr (u := wt n) (u' := rung) fun i l => if_neg (by omega)]
    have U := ((A.two T).two K).comp fun _ ⟨_, _, e, ⟨_, _, e', p₁, p₂⟩, p₃⟩ => e ▸ e' ▸ level_made.spec E _ _ _ _ _ (by omega) p₁ p₂ p₃
    rw [Nat.sub_add_cancel l₃] at U
    refine (P.op .put (k := 12) (L.two U) fun t _ q ⟨_, x, e, q₁, q₂⟩ => ⟨fun k hk => ?_, ?_⟩).le (by decide +kernel)
    · rw [e, q₁.1]
      change level _ ((t.put (num (len n)).path x).get _)
      rw [get_put, tally]; by_cases a : k = len n
      · rw [if_pos a, if_pos (congrArg num a), a]; exact q₂
      · rw [if_neg a, if_neg fun b => a (num.inj b)]; exact q k hk
    · rw [e, q₁.1]; exact Nat.mul_le_mul_left 2 (show (len n).size + 1 ≤ 6 from size_lt.2 (by omega))
  · exact Sized.out.trans (by decide +kernel)
theorem wt_bits : ∀ n ≤ 126, ∀ k ≤ 21, (code (wt n k)).size ≤ 60 := fun n e k e' => size_lt.2 (by
  have := chain_bits.2 k e'; have := (len_le n e).2.1; unfold wt; split_ifs <;> omega)
theorem wts_made : Made 600 fun c => ∀ (E : Library) s, consts s → Ev E s wt (cells 126 weighs) c (2 ^ 21) := by
  apply Exists.intro; refine ⟨fun E s g => ?_, ?_⟩
  · apply Ev.le
    · apply Ev.cells; intro n hn
      apply Ev.cells; intro k hk
      have : Has (upto 126) n (num n) := ⟨rfl, hn⟩; have : Has (upto 21) k (num k) := ⟨rfl, hk⟩
      have B : Ev E (pair (pair s (num n)) (num k)) len lens (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, g.2.1.1, le_rfl⟩
      have C : Ev E (pair (pair s (num n)) (num k)) tip tips (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, g.2.1.2, le_rfl⟩
      have D : Ev E (pair (pair s (num n)) (num k)) rung weighs (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 := ⟨_, _, rfl, g.2.2.2, le_rfl⟩
      have := ev_cell (x := n) B Ev.want; have := ev_cell (x := n) C Ev.want; have := ev_cell (x := k) D Ev.want
      exact Ev.tight (Ev.wantCode (e := if k + 1 = len n then tip n else rung k)) (wt_bits n hn k hk)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def dithTabs (s : Val) : Prop := consts s.fst ∧ cells 126 weighs wt s.snd.fst ∧ cells 126 counts tally s.snd.snd
theorem dithTabs_made : Made 64000 fun c => ∀ (E : Library) v, Ev E v () (fun _ => dithTabs) c (2 ^ 96 + 2 ^ 93) := by
  obtain ⟨s, g, g'⟩ := exists_consts
  apply Exists.intro; refine ⟨fun E v => ?_, ?_⟩
  · have B := evAfter (v := s) (c' := .pair .fst (.comp .snd (.comp .snd .snd))) (k := 7) (ways_made.spec E rung _ _ g.1 g.2.2.2) rfl
    have A : Ev E s tally (cells 126 counts) _ _ := B.keep fun p h => Ev.cells fun n hn => tally_made.spec E n s p _ g h ⟨rfl, hn⟩
    have I : Ev E s () (fun _ w => w = s) .id 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine (evAfter ((I.two ((wts_made.spec E s g).two A)).as fun _ ⟨a, _, e, p, _, _, e', p', p''⟩ => by
      rw [e, p, e']; exact ⟨g, p', p''⟩) (run_quote E v s)).le ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_left g' _) _).trans ?_
    decide +kernel
  · have : Sized (quote s) 58000 := ⟨(size_quote s).le.trans g'⟩
    exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Back
