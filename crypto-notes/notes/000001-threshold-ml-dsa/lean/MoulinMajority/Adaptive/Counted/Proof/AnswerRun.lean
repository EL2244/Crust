import MoulinMajority.Counted.Proof.Forgery.AnsRunKinds
/-! # The code that answers queries of H, ExpandA and a row of tie, and its steps

Nothing here reads a setup. A query is a pair of its tag (9, 10 or 11) and its argument. -/
noncomputable section
set_option exponentiation.threshold 10300
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Answer
open Classical Common Cost Cost.Val Cost.Flat Moulin.Proof MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Ans
open Cost.Data (code)
open Shared.Gauss (Key)
open MoulinMajority.Counted.Programs (tieBytes)
open MoulinMajority.Counted.Programs.Ans (rest ex_yes ex_no run_above size_fn sumOf pack_tie)

/-- The number c, below the number c' that is shifted by k bits. -/
abbrev stack (c : Code) (k : ℕ) (c' : Code) : Code := ap .add c (ap .shl c' (.num k))
/-- Packs a list of n numbers at 44 bits each, below the second part of the input. -/
def lanes : ℕ → Code | 0 => .snd | n + 1 => stack (.comp .fst .fst) 44 (.comp (lanes n) (.pair (.comp .snd .fst) .snd))
abbrev rowEnd : Code := .pair (.comp .fst .snd) (stack (.num 4097) 16 (ap .add (.comp .snd .snd) (.num 65536)))
/-- The string that names a row of tie. -/
abbrev rowName : Code := stack (.num 514) 24 (stack (ap .low .fst (.num 512)) 512 (stack (.num 1049090) 24 (.comp (lanes 12) rowEnd)))
abbrev rowKey : Code :=
  .pair (.pair (.num 2) (.pair (.num 0) (.pair (.num 7249175142880567716409634230464365) (.comp rowName rest)))) (.num 10240)
/-- The answer to a query, where hash calls H at the first part of its input. -/
abbrev answerBy (hash : Code) : Code := .ite (Programs.Ans.above 10) (staged (topped (callAt .id) 10240) rowKey)
  (.ite (Programs.Ans.above 9) plantA (.comp (.ite flag (topped (ap .shr .snd (.num 1)) 2048) hash) (.pair rest setX)))
/-- The steps and units of the three kinds, from place 48 on. -/
def nums : ℕ → ℕ := rowsAt [[10415, 7, 2, 1204, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657], plantRow,
  [60000, 1, 11, 13200, 0, 0, 0, 0, 0, 2, 0, 0, 3264, 0, 1, 0]]
theorem row0 : Ans.Row nums 0 [10415, 7, 2, 1204, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657] := by unfold Ans.Row; decide
theorem row1 : Ans.Row nums 1 plantRow := by unfold Ans.Row; decide
theorem row2 : Ans.Row nums 2 [60000, 1, 11, 13200, 0, 0, 0, 0, 0, 2, 0, 0, 3264, 0, 1, 0] := by unfold Ans.Row; decide
instance lanes_plain {m} : ∀ n, Cost.Plain m (lanes n) 0
  | 0 => inferInstanceAs (Cost.Plain m .snd 0) | n + 1 => have := lanes_plain (m := m) n; Cost.Plain.mono (by unfold lanes; infer_instance) le_rfl

variable {α Q : Type} {R : Q → Type} {E : Library} {J : Port Q R} {π : Prices} {v t : Val} {c c' hash : Code} {x y j k m m' n : ℕ}
theorem size_stack (hx : x.size ≤ k) (hy : y.size ≤ j) : (x + y * 2 ^ k).size ≤ j + k := Nat.size_le.2 (by
  have := Nat.size_le.1 hx; have := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt (Nat.size_le.1 hy))
  rw [Nat.succ_mul, ← pow_add] at this; omega)
theorem to_stack (h : To' E v c (num x) m) (h' : To' E v c' (num y) m') (hx : x.size ≤ k) (hy : y.size ≤ j) (hk : k.size ≤ 10 := by decide) :
    To' E v (stack c k c') (num (x + y * 2 ^ k)) (m + m' + 2 * j + 3 * k + 27) ∧ (x + y * 2 ^ k).size ≤ j + k :=
  ⟨(h.add (h'.shl (.lit k))).le (by have := (size_join hx hy).1; omega), size_stack hx hy⟩
theorem to_lanes (hx : x.size ≤ 33) : ∀ (n : ℕ) (f : Fin n → ZMod Moulin.P), let s := ∑ i, (f i).val * 2 ^ (44 * i.val) + x * 2 ^ (44 * n)
    To' E (pair (code (List.ofFn f)) (num x)) (lanes n) (num s) (190 * n + 44 * (n * n) + 1) ∧ s.size ≤ 44 * n + 33
  | 0, _ => by simpa using ⟨.now rfl, hx⟩
  | n + 1, f => by
    obtain ⟨h, s⟩ := to_lanes hx n fun i => f i.succ
    have := to_stack (E := E) (v := pair (pair (code (f 0)) _) (num x)) (c := .comp .fst .fst) (k := 44) (.now rfl)
      ((To'.now (c := .pair (.comp .snd .fst) .snd) rfl).comp h) (Nat.size_le.2 ((f 0).val_lt.trans (by decide))) s
    intro s'
    rw [show s' = (f 0).val + (∑ i : Fin n, (f i.succ).val * 2 ^ (44 * i.val) + x * 2 ^ (44 * n)) * 2 ^ 44 by
      simp only [s', Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, mul_add, add_mul, pow_add, Finset.sum_mul, mul_assoc]; ring, List.ofFn_succ]
    exact ⟨this.1.le (by rw [show (n + 1) * (n + 1) = n * n + 2 * n + 1 by ring]; omega), this.2.trans (by omega)⟩
theorem to_name (sid : Dig) (ω : Omega) (l : Fin 21) : To' E (code (sid, ω, l)) rowName (code (tieBytes sid ω l)) 16000 ∧
    (code (tieBytes sid ω l)).size ≤ 1122 := by
  have := l.isLt
  have b : digits sid < 2 ^ 512 := digits_lt sid
  have row : To' E (code (sid, ω, l)) (ap .add (.comp .snd .snd) (.num 65536)) (num (l + 1 * 2 ^ 16)) 46 :=
    ((To'.now (w := num l) rfl).add (.lit 65536)).le (by
      have : l.val.size ≤ 5 := Nat.size_le.2 (by omega)
      simp +ground only []; omega)
  have low : To' E (code (sid, ω, l)) (ap .low .fst (.num 512)) (num ((digits sid + 2 ^ 512) % 2 ^ 512)) 538 :=
    ((To'.now (congrArg (fun w => pure (w, 1)) (code_digits sid))).low (.lit 512)).le (by
      have : (digits sid + 2 ^ 512).size ≤ 513 := Nat.size_le.2 (by omega)
      rw [show Nat.size 512 = 10 from rfl]; omega)
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt b] at low
  obtain ⟨h1, s1⟩ := to_stack (k := 16) (j := 17) (.lit 4097) row (by decide) (Nat.size_le.2 (by omega))
  obtain ⟨h2, s2⟩ := to_lanes (E := E) s1 12 ω
  obtain ⟨h3, s3⟩ := to_stack (k := 24) (.lit 1049090) (((To'.now (c := .comp .fst .snd) rfl).pair h1).comp h2) (by decide) s2
  obtain ⟨h4, s4⟩ := to_stack low h3 (Nat.size_le.2 b) s3
  obtain ⟨h5, s5⟩ := to_stack (k := 24) (.lit 514) h4 (by decide) s4
  have e : sumOf ω = ∑ i : Fin 12, (ω i).val * 2 ^ (44 * i.val) := by
    rw [sumOf, Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [Moulin.Engine.nth, dif_pos i.isLt]
  rw [show code (tieBytes sid ω l) = num _ from congrArg num (pack_tie sid ω l), e, ← digits_eq]
  exact ⟨h5.le (by decide +kernel), Nat.succ_le_succ s5⟩
theorem ex_top {p : Prog Q R (Fin n → Fin 256)} (h : Cost.Ex E 0 J v p dig c k) (hm : m = 8 * n := by decide) (hn : n ≤ 1280 := by decide) :
    Cost.Ex E 0 J v p (sized (2 ^ 18)) (topped c m) (k + 3 * m + 6) := by
  subst hm
  have s : (2 ^ (8 * n)).size = 8 * n + 1 := Nat.size_pow
  refine ⟨(h.out.right' _).right _ ?_⟩
  rintro a _ g ⟨⟨w, j⟩, ⟨rfl, h2⟩, rfl⟩
  have := digits_size a
  refine ⟨⟨(code_digits a).symm, ((congrArg Val.size (code_digits a)).symm.trans (size_fn a)).trans_le (by omega)⟩, ?_⟩
  change j + ((2 ^ (8 * n)).size + 1) + 1 + ((digits a).size + (2 ^ (8 * n)).size + 1) + 1 + g ≤ _
  dsimp only at h2; omega

variable (E J) in
/-- Each piece is read at its point of the private oracles. -/
def Kept (ora : (z : Piece) → Prog Q R z.Ans) : Prop := ∀ p, let u := pieceAt p
  Cost.Ex E 0 J u.2 (ora p) (fun r w => r = pieceOf p w ∧ w ∈ (E.law u.1 u.2).support) (.keep u.1) (E.fee u.1 u.2 + 2 * u.2.size + E.toll (.inr u))
theorem kept_low {Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {ρ e n} {ora : (z : Piece) → Prog (Q' ⊕ Z) (Two R' V) z.Ans}
    (h : ∀ p : Piece, ∃ z, ∃ f : V z → p.Ans, e z = pieceAt p ∧ (∀ w, f (n z w) = pieceOf p w) ∧ ora p = f <$> call (R := Two R' V) (.inr z)) :
    Kept E (Port.low E R' ρ e n) ora := fun p => by
  obtain ⟨z, f, he, hf, ho⟩ := h p
  rw [ho, ← he]
  exact ⟨.ask rfl fun a w hw => .ret ⟨⟨hw.1 ▸ hf w, hw.2⟩, by rw [Nat.zero_add]; exact le_rfl⟩⟩
variable (E J π) in
/-- The code a plays p on the query z of kind j, in the stated steps. -/
def Plays [Data α] (a : Code) (t z : Val) (j : ℕ) (p : Prog Q R α) : Prop := Sim 0 J
  (fun r (w : Val × ℕ) g => sized (2 ^ 18) r w.1 ∧ w.2 + z.size + g ≤ steps π nums j z.size) p (run E a (pair z t))
theorem plays [Data α] {z : Val} {p : Prog Q R α} (h : Cost.Ex E 0 J (pair z t) p (sized (2 ^ 18)) c n) (e : n + z.size ≤ steps π nums j z.size) :
    Plays E J π c t z j p := h.out.mono fun _ _ _ q => ⟨q.1, by have := q.2; omega⟩
theorem plays_h {Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {J : Port (Q' ⊕ Z) (Two R' V)} {set : Chain.Cover}
    (w : ∀ y, t.snd.snd.snd.get (code y).path = flagged (set y) ∧ (set y ≠ none → y.length = 832)) (y : Bytes)
    {p : Prog _ _ Out} (h : Cost.Ex E 0 J (pair (code y) (num 0)) p (sized (2 ^ 18)) hash ((code y).size + 6 + π.g * ((code y).size / 1088 + 2))) :
    Plays E J π (answerBy hash) t (pair (num 9) (code y)) 0 ((set y).elim p pure) := by
  obtain ⟨m, hm, e⟩ := to_set (E := E) w y
  refine plays (ex_no run_above (ex_no run_above ((ex_flag (fun a => ex_top (n := 256) (m := 2048) (ex_cell a)) h).after e))) ?_
  have s : (pair (num 9) (code y)).size = (code y).size + 6 := show 5 + _ + 1 = _ by omega
  have := Nat.mul_le_mul_left π.g (show (code y).size / 1088 ≤ ((code y).size + 6) / 1088 by omega)
  rw [row0.steps', byLength, s, mul_add _ (_ / 1088)]; omega
variable [T : Tolls E π.g] {ora : (z : Piece) → Prog Q R z.Ans} (H : Kept E J ora)
include H
theorem plays_a {rho : Key} {A : Mat} (w : t.snd.snd.fst = code (rho, A)) (mat : ∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25)
    (y : Key) : Plays E J π (answerBy hash) t (pair (num 10) (code y)) 1 (if y = rho then pure A else ora (.a y) : Prog Q R Mat) := by
  have fit (B : Mat) : sized (2 ^ 18) B (code B) := ⟨rfl, (Core.size_mat B).trans (by norm_num)⟩
  have e : run E (ap .eq rest (.comp .fst planted)) (pair (pair (num 10) (code y)) t) =
      pure (num (if code y = t.snd.snd.fst.fst then 1 else 0), 3 + 9 + 1 + ((code y).size + t.snd.snd.fst.fst.size) + 1) := rfl
  rw [w, show (code (rho, A)).fst = code rho from rfl, size_fn y, size_fn rho] at e
  refine plays (ex_no run_above (ex_yes (n := 193051 + 300 * π.g) (w := num 1) run_above (by simp) ?_))
    (by rw [row1.steps']; simp +ground only [size_fn y, Val.size]; omega)
  split_ifs with c
  · rw [if_pos (congrArg code c)] at e
    exact (ex_yes (n := 9) e (by simp) ⟨.ret ⟨(w ▸ fit A : sized _ A t.snd.snd.fst.snd), le_rfl⟩⟩).mono (fun _ _ => id) (by omega)
  · rw [if_neg fun q => c (Inj.out q)] at e
    refine (ex_no e ((H (.a y)).after (k := 3) rfl)).mono (fun B _ q => ?_) ?_
    · obtain ⟨B', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((mat _).1 ▸ q.2)
      exact (q.1.trans (decode_code B')) ▸ fit B'
    · have := (mat (code y)).2; have := T.mat (code y)
      change _ + (E.fee 2 (code y) + 2 * (code y).size + E.toll (.inr (2, code y)) + 3 + 1) + 1 ≤ _
      rw [size_fn y] at *; omega
theorem plays_tie [F : Flips E] (sid : Dig) (ω : Omega) (l : Fin 21) :
    Plays (α := Forgery.Low) E J π (answerBy hash) t (pair (num 11) (code (sid, ω, l))) 2 (ora (.tie sid ω l)) := by
  obtain ⟨name, s⟩ := to_name (E := E) sid ω l
  have lab : code (label "tie") = num 7249175142880567716409634230464365 := congrArg num (by decide +kernel)
  obtain ⟨m, hm, e⟩ := (((To'.lit 2).pair ((To'.lit 0).pair ((To'.lit 7249175142880567716409634230464365).pair
    ((To'.now (v := pair (pair (num 11) (code (sid, ω, l))) t) (c := rest) rfl).comp name)))).pair (.lit 10240)).pair (.lit 0)
  have h := H (.tie sid ω l)
  obtain ⟨u, hu⟩ : ∃ u, pair (num 2) (pair (num 0) (pair (num 7249175142880567716409634230464365) (code (tieBytes sid ω l)))) = u := ⟨_, rfl⟩
  rw [hu] at e
  have z : u.size ≤ 1243 := by rw [← hu]; simp +ground only [Val.size]; omega
  rw [show pieceAt (.tie sid ω l) = (1, pair u (num 10240)) by rw [← hu, ← lab]; rfl] at h
  have s' : (pair u (num 10240)).size = u.size + 16 := by rw [Val.size, Val.size, sizes.1, Nat.add_assoc]
  have T := (T.bits (pair u (num 10240))).trans (Nat.mul_le_mul_left _ (show _ ≤ 11 by simp only [Val.snd, Val.nat]; omega))
  refine plays (ex_yes (w := num 1) run_above (by simp) ((ex_top (n := 1280) (m := 10240) ((h.mono (fun r _ q => ?_) le_rfl).after (k := 3) rfl)).after e)) ?_
  · obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((F.bits _).1 ▸ q.2)
    exact q.1 ▸ dig_of 1280 _ i.isLt
  · rw [row2.steps', (F.bits _).2]
    simp +ground only [] at hm
    simp only [Val.snd, Val.nat, s']
    omega
end MoulinMajority.Counted.Answer
