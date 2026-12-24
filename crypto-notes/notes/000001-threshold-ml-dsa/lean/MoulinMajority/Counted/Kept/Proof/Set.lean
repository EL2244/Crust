import MoulinMajority.Counted.Kept.Proof.Plain
open Cost
noncomputable section
set_option exponentiation.threshold 6700
set_option linter.unusedVariables false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy MoulinMajority.Counted.Forgery.Ans
open Cost.Kept (Table value)
open MoulinMajority.Counted.Programs.Ans (dispatch rest)

abbrev cellAt (i : ℕ) : Code := .ite (ap .eq sizeZ (.num 6657)) (.comp (.keep 17) (.pair (.num i) topZ)) (.num 0)
abbrev endKey : Code := .comp (topped (.ite flag (ap .shr .snd (.num 1)) (laneAt (onLane 0 (.pair (.num 0) .id) 2048))) 2048) (.pair topZ (cellAt 0))
abbrev endSis : Code := .comp (.ite flag (topped (ap .shr .snd (.num 1)) 2048) (.comp (.keep 16) (.comp (.pair (.num 0) .id) .fst)))
  (.pair topZ (cellAt 1))
abbrev fourth : Code := .comp .snd (.comp .snd .snd)
def chainKeyH : Chain := ⟨⟨pass 1, endKey, 0, 1⟩, fourth⟩
def chainSisH : Chain := ⟨⟨pass 2, endSis, 1, 2⟩, fourth⟩
theorem size_keyH : chainKeyH.size ≤ 2160 := by decide +kernel
theorem size_sisH : chainSisH.size ≤ 2160 := by decide +kernel

section
variable {L : Lent} {a g m w s i j b b' z : ℕ} {A X Y S : Ab'} {k f f' : Code} {p q e : ℕ → ℕ} {low : Bool} {T v : Val} {E : Library} {Λ : ℕ → ℕ} {u : Kept.Table}
theorem tot_yes (B : Gt' L a g k A (kn (num 1)) m) (H : Tot L a g f A w s p q e) : Tot L a g (.ite k f f') A w s (fun n => m + p n + 1) q e := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨fun D => m + F D + 1, N, ⟨fun t ht => ?_⟩, fun d n l => by have := h2 d n l; dsimp only; omega⟩
  obtain ⟨x, e1, e2, e3⟩ := B.out t ht; obtain ⟨y, k1, k2, k3⟩ := h1.out t ht
  have e2 : x.out = .known (num 1) := e2
  have := e3 .none
  rw [lay_then' e1 (by rw [e2]; nofun) (by rw [e2]; nofun) k1]
  refine good_laid' k2 (fun D => ?_) fun d D l _ _ => ⟨?_, (k3 _ _ l).2⟩
  · have := (k3 _ _ (none_le' D)).1; omega
  · have := (k3 _ _ l).1; omega
theorem sh_yes (B : Gt' L a g k A (kn (num 1)) m) (H : Sh' L a g f A X) : Sh' L a g (.ite k f f') A X := ⟨fun t ht => by
  obtain ⟨x, e1, e2, -⟩ := B.out t ht; obtain ⟨y, k1, k2⟩ := H.out t ht
  have e2 : x.out = .known (num 1) := e2
  exact ⟨_, lay_then' e1 (by rw [e2]; nofun) (by rw [e2]; nofun) k1, k2⟩⟩
theorem sh_wired (B : Sh' L a g k A (reg 1)) (H : Sh' L a g f A (reg w)) (H' : Sh' L a g f' A (reg w)) : Sh' L a g (.ite k f f') A (reg w) := ⟨fun t ht => by
  obtain ⟨x, e1, _, -, -, e2⟩ := B.out t ht; obtain ⟨y, k1, k2⟩ := H.out t ht; obtain ⟨y', d1, d2⟩ := H'.out t ht
  exact ⟨_, lay_both' e1 e2 k1 d1, Closed.out _ _ k2 d2⟩⟩
theorem tot_live {p' q' h : ℕ → ℕ} (H : Nz L a g f (node X (Ab'.span j j)) w s p q h) (B : Gt' L a g k A X m) (H' : Tot L a g f' A j 0 p' q' e)
    (S : Sh' L a g f' A (Ab'.span j j)) :
    Tot L a g (.comp f (.pair k f')) A w s (fun n => p n + m + p' (h n) + 2) (fun n => q n + q' (h n)) fun n => e (h n) := by
  obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, lz_comp (h' := lz_pair (h := .of B) (h' := lz_narrow k1 S)) (h := h1), fun d n l => ?_⟩
  have u := h2 d n l
  have v := k2 (N d).snd (h n) ((lev_le (snd_le' u.2) j).trans ((lev_low ..).trans (by unfold Forgery.Ans.skip; split_ifs <;> omega)))
  have := u.1
  beta_reduce; rw [Nat.mul_add]; omega
theorem cell_short (h : z ≠ 6657) : Gt' L a g (.pair topZ (cellAt i)) (endAb j j z zero zero X Y S) (node X zero) (z.size + 36) := by
  have : Apart (Nat.beq z 6657) := ⟨Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)⟩
  exact Gt'.le inferInstance (by simp +ground only []; omega)
theorem cell_long (h : b ≤ i) (h' : i < b') (hi : i.size ≤ 1 := by decide) : Tot (lanes low a b b' (.table T (.bits 2049))) a g (cellAt i)
    (endAb j j 6657 zero zero (Ab'.span 1 129) Y S) 2049 0 (fun _ => 3388 + i.size) (fun _ => 1) fun n => 641 + min n 2050 + 2 * a := by
  refine Tot.le (tot_yes inferInstance (tot_digest (K := Ab'.span 1 129) (owns_num h h') (by decide) inferInstance)) fun n => ⟨?_, ?_, paid_le ..⟩
  all_goals simp +ground only [paid]; split_ifs <;> omega
theorem cell_live (h : b ≤ i) (h' : i < b') : Sh' (lanes low a b b' (.table T (.bits 2049))) a g (cellAt i)
    (endAb j j 6657 zero zero (Ab'.span 1 129) Y S) (Ab'.span 2049 2049) :=
  sh_yes inferInstance (lz_comp (h' := .of inferInstance) (h := lz_digest (K := Ab'.span 1 129) (owns_num h h') (by decide))).sh
theorem live_cell : (node X (Ab'.span j j)).Sub (node X (Ab'.nat j 0)) := nodes (.refl _) (span_in le_rfl)
theorem size_iff : z / 2 ^ 6656 = 1 ↔ z.size = 6657 := by
  have h1 := @Nat.size_le z 6657; have h2 := @Nat.lt_size 6656 z
  rw [pow_succ] at h1
  rw [Nat.div_eq_iff (by positivity)]
  have : 0 < 2 ^ 6656 := by positivity
  generalize 2 ^ 6656 = P at *
  constructor <;> intro h <;> [(have := h1.2 (by omega); have := h2.2 (by omega)); (have := h1.1 h.le; have := h2.1 (by omega))] <;> omega
theorem val_cell (hz : z ≠ 0) (l : Λ b = z % 2 ^ (1088 * blocks z))
    (h : ∀ x, value E (through v.snd.snd.snd 0 0 b (blocks z) Λ u) f (pair (num (top z)) x) = value E u f' (pair (num z) x)) :
    value E (through v.snd.snd.snd 0 0 b (blocks z) Λ u) (.comp f (.pair topZ (cellAt b))) (endIn 0 0 z (num 0) v) =
      value E u (.comp f' (.pair rest setX)) (pair (pair (num 9) (num z)) v) := by
  obtain ⟨x, h1, h2⟩ : ∃ x, value E (through v.snd.snd.snd 0 0 b (blocks z) Λ u) (cellAt b) (endIn 0 0 z (num 0) v) = some x ∧
      value E u setX (pair (pair (num 9) (num z)) v) = some x := by
    simp only [val_ite, val_comp, val_pair, val_fst, val_snd, val_num, val_op, val_keep, fst_pair, snd_pair, Option.bind_some, Option.map_some,
      Op.run, nat_num, num.injEq, size_iff]
    by_cases c : z.size = 6657
    · have q := through_read (T := v.snd.snd.snd) (w := u) (show grown 0 0 (Λ b) (blocks z) (num (top z)) = _ by rw [l, grown_num, stacked_top hz])
        (by rw [Val.size, c]; decide)
      simp only [c, if_true, one_ne_zero, if_false, q, Nat.mod_eq_of_lt (Nat.size_le.1 c.le)]
      exact ⟨_, rfl, rfl⟩
    · simp only [c, if_false, if_true]; exact ⟨_, rfl, rfl⟩
  rw [val_comp, val_comp (w := u), val_pair, val_pair (w := u)]
  beta_reduce
  rw [h1, h2]; exact h x
theorem top_long (c : z.size = 6657) : (top z).size = 129 := by have := size_top z; unfold blocks at this; omega
end

variable {G : Setup} {E : Library} {c : ℕ → ℕ} {b : ℕ} {t₁ t₂ t₃ : Shape} {v : Val} {a₁ a₂ a₃ a₄ : Code}
theorem flows_fourth {L : Lent} {a g : ℕ} {u : Shape} : Flows L a g fourth (.node t₁ (.node t₂ (.node t₃ u))) u fun _ => 5 :=
  (flows_snd.comp flows_snd).comp flows_snd
theorem serves_keyH (r : Row c 0 [7, 1] [11162, 0, 1, 0, 0, 1, 1, 18, 129, 1731, 2, 1, 3839, 960, 1]) :
    Serves G E c b false 0 chainKeyH (dispatch keyH a₁ a₂ a₃ a₄) (.node t₁ (.node t₂ (.node t₃ (marked' (.bits 2049))))) v := fun a _ g => by
  rw [if_neg (by decide)]
  refine chained_pass rfl (by decide) flows_fourth (r.takes g).ge (fun _ x y z h _ => ?_) fun _ x y z h _ w Λ _ l => ?_
  all_goals obtain ⟨rfl, rfl, rfl, u, e⟩ := calls_h h; have hz : z ≠ 0 := e ▸ pack_ne u
  · have has := end_has top_none top_none (span_top hz) (K := zero) rfl
      (around_has ((Shape.node t₁ (.node t₂ (.node t₃ (marked' (.bits 2049))))).fill v))
    have call (k Y) := nz_lane (X := Ab'.span 1 k) (Y := Y) (g := g) (low := false) (τ := .table v.snd.snd.snd (.bits 2049)) (a := a)
      (c := onLane 0 (.pair (.num 0) .id) 2048) (K := node zero (Ab'.span 1 k)) (owns_num le_rfl one_pos) inferInstance (w := 2048) (by decide) (by decide)
    by_cases s : z.size = 6657
    · rw [top_long s, s] at has
      refine tot_ends (tot_live (X := Ab'.span 1 129) (nz_topLive (k := 2049) ((nz_ite (nz_flag (by decide))
        ((nz_rest (k := 1) (by decide) (by decide)).le (w' := 2048) (s' := 0) le_rfl le_rfl fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
        (call 129 _).1 (by decide)).from live_cell) (sh_wired ((Gt'.sh inferInstance).into (span_reg (by decide)))
          ((Gt'.sh inferInstance).into (span_reg (by decide))) (call 129 _).2) Nat.size_pow (by decide) (by decide))
        inferInstance (cell_long le_rfl one_pos) (cell_live le_rfl one_pos))
        (by simpa only [endShape, top_long s, s] using has) r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
      clear call has
      simp +ground only [sponge, paid, top_zero, top_long s, s, if_true]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · have no := flag_zero (L := lanes false a 0 1 (.table v.snd.snd.snd (.bits 2049))) (a := a) (g := g) (X := Ab'.span 1 (top z).size)
      have sh : Sh' (lanes false a 0 1 (.table v.snd.snd.snd (.bits 2049))) a g
          (.ite flag (ap .shr .snd (.num 1)) (laneAt (onLane 0 (.pair (.num 0) .id) 2048))) (node (Ab'.span 1 (top z).size) zero) (reg 2048) := ⟨fun t p => by
        obtain ⟨x, e1, e2, -⟩ := no.out t p; obtain ⟨y, k1, k2⟩ := (call _ zero).2.out t p
        exact ⟨_, lay_else' e1 e2 k1, k2⟩⟩
      refine tot_ends (tot_after (cell_short s) (nz_topLive (k := 2049) (nz_no no (call _ _).1) sh Nat.size_pow (by decide) (by decide)).tot)
        has r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
      have := top_le z
      clear call has no sh; generalize (top z).size = k at *
      simp +ground only [sponge, paid, top_zero, Nat.zero_add]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · have q (n) := through_call (T := v.snd.snd.snd) (w := w) (b := 0) (Λ := Λ) (q := n)
      (show grown 0 0 (Λ 0) (blocks z) (pair (num 0) (num (top z))) = some (pair (num 0) (num z)) by rw [l 0 one_pos, grown_two, stacked_top hz]; rfl)
    refine Eq.trans (val_cell (b := 0) hz (l 0 one_pos) fun x => ?_) dispatch_h.symm
    simp only [val_ite, val_comp, val_pair, val_fst, val_snd, val_num, val_id, val_op, val_keep, fst_pair, snd_pair, Option.bind_some,
      Option.map_some, q]
theorem serves_sisH (r : Row c 0 [11, 2] [11141, 0, 1, 0, 0, 1, 1, 2, 129, 1731, 2, 1, 3842, 960, 1]) :
    Serves G E c b true 0 chainSisH (dispatch sisH a₁ a₂ a₃ a₄) (.node t₁ (.node t₂ (.node t₃ (marked' (.bits 2049))))) v := fun a _ g => by
  rw [if_neg (by decide)]
  refine chained_pass rfl (by decide) flows_fourth (r.takes g).ge (fun _ x y z h _ => ?_) fun _ x y z h _ w Λ _ l => ?_
  all_goals obtain ⟨rfl, rfl, rfl, u, e⟩ := calls_h h; have hz : z ≠ 0 := e ▸ pack_ne u
  · have has := end_has top_none top_none (span_top hz) (K := zero) rfl
      (around_has ((Shape.node t₁ (.node t₂ (.node t₃ (marked' (.bits 2049))))).fill v))
    have call (k Y) := nz_below (X := Ab'.span 1 k) (Y := Y) (g := g) (τ := .table v.snd.snd.snd (.bits 2049)) (a := a) (b := 1) (b' := 2) (i := 0)
      (c := .pair (.num 0) .id) (K := Ab'.span 1 k) (by decide) inferInstance
    by_cases s : z.size = 6657
    · rw [top_long s, s] at has
      refine tot_ends (tot_live (X := Ab'.span 1 129) (nz_ite (w := 2050) (s := 0) ((nz_flag (by decide)).from live_cell)
        (nz_topLive (k := 2049) (w := 2048) ((nz_rest (w := 2049) (k := 1) (by decide) (by decide)).from live_cell)
          ((Gt'.sh inferInstance).into (span_reg (by decide))) Nat.size_pow (by decide) (by decide))
        ((call 129 _).1.le (by decide) (by decide) fun _ => ⟨le_rfl, le_rfl, le_rfl⟩) (by decide))
        inferInstance (cell_long le_rfl one_lt_two) (cell_live le_rfl one_lt_two))
        (by simpa only [endShape, top_long s, s] using has) r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
      clear call has
      simp +ground only [sponge, paid, top_zero, top_long s, s, if_true]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · refine tot_ends (tot_after (cell_short s) (nz_no flag_zero (call _ _).1).tot) has r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
      have := top_le z
      clear call has; generalize (top z).size = k at *
      simp +ground only [sponge, paid, top_zero, Nat.zero_add]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · have q := through_below (T := v.snd.snd.snd) (w := w) (x := 0) (y := 0) (b := 1) hz (l 0 two_pos)
    refine Eq.trans (val_cell (b := 1) hz (l 1 one_lt_two) fun x => ?_) dispatch_h.symm
    simp only [val_ite, val_comp, val_pair, val_fst, val_snd, val_num, val_id, val_op, val_keep, val_ask, fst_pair, snd_pair, Option.bind_some,
      Option.map_some, q]
end MoulinMajority.Counted.Kept
