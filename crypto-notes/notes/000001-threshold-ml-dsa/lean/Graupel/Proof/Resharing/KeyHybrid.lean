import Graupel.Proof.Resharing.KeyKem
import Graupel.Statement.Resharing.Kem
open Common.Hop
/-! # Graupel across resharing: the hybrids from many capsules to one -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Finset Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure)
open Common (Game Layer Closed Nothing odds)
open Common.Hop (play)
open Graupel.Proof.Text (leaves_then fixed_sample map_then then_assoc)
open scoped ENNReal
variable {L : Line} {kem : Kem} {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Runs with no table -/
/-- The chance that a program with no call returns true. -/
def sure (p : Closed Bool) : ℝ≥0∞ := wins (fun e => e.elim) p fun _ => none
theorem sure_sample (q : PMF α) (k : α → Closed Bool) : sure (sample q >>= k) = avg q fun a => sure (k a) := wins_sample ..
theorem sure_le_one (p : Closed Bool) : sure p ≤ 1 := PMF.coe_le_one ..
theorem odds_eq (p : Closed Bool) : odds p = (sure p).toReal := by
  refine congrArg ENNReal.toReal ?_
  induction p with
  | ret a => rfl
  | draw q k ih => exact (bind_true ..).trans ((congrArg _ (funext ih)).trans (bind_true ..).symm)
  | ask e => exact e.elim
theorem sure_first (q : Closed α) (k : α → Closed Bool) : sure (q >>= k) = avg (fixed (fun _ => ()) q) fun a => sure (k a) := by
  rw [← closed_self q, sure, wins_first, closed_self]; rfl
theorem avg_le_one (q : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : avg q f ≤ 1 := (avg_le_avg fun a _ => h a).trans_eq (avg_const ..)
theorem avg_coord (g : (z : Z) → V z) {n : ℕ} (f : Fin n → Prog Z V α) (i : Fin n) (φ : α → ℝ≥0∞) :
    avg (fixed g (each n f)) (fun v => φ (v i)) = avg (fixed g (f i)) φ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each, fixed_bind, fixed_pure, Hyb.avg_bind', avg_pure]
    cases i using Fin.cases with
    | zero => exact congrArg _ (funext fun a => avg_const _ (φ a))
    | succ i => exact (congrArg _ (funext fun a => ih (fun k => f k.succ) i)).trans (avg_const ..)
theorem support_each (g : (z : Z) → V z) {n : ℕ} (f : Fin n → Prog Z V α) :
    ∀ v ∈ (fixed g (each n f)).support, ∀ i, v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro v m
    simp only [each, fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨a, x, w, y, rfl⟩ := m
    exact Fin.cases x (ih _ w y)
theorem pairs_support {k : Pairs L kem} (m : k ∈ (pairsLaw L kem).support) (d : Seat L) : k d.1 d.2 ∈ kem.keygen.support :=
  fixed_sample (V := Nothing) (fun _ => ()) kem.keygen ▸ support_each _ _ _ (support_each _ _ _ m d.1) d.2
/-- One key pair may be drawn apart. -/
theorem avg_apart (s : Seat L) (φ : Pairs L kem → ℝ≥0∞) : avg kem.keygen (fun y => avg (pairsLaw L kem) fun k =>
    φ fun p i => if (p, i) = s then y else k p i) = avg (pairsLaw L kem) φ := by
  refine Eq.trans ?_ (avg_each (m := fun p a b i => if (p, i) = s then a i else b i) (fun _ => ()) (fun p =>
    avg_each (m := fun i a b => if (p, i) = s then a else b) _ fun i φ => by
      split_ifs; exacts [congrArg _ (funext fun _ => avg_const ..), avg_const ..]) φ)
  have one (ψ : kem.EK × kem.DK → ℝ≥0∞) : avg kem.keygen ψ = avg (pairsLaw L kem) fun k => ψ (k s.1 s.2) :=
    ((avg_coord (V := Nothing) (fun _ => ()) (fun _ : L.Place => each 128 fun _ => sample kem.keygen) s.1 fun v => ψ (v s.2)).trans
      ((avg_coord _ (fun _ : Fin 128 => sample kem.keygen) s.2 ψ).trans (by rw [fixed_sample]))).symm
  rw [one]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg φ (funext fun p => funext fun i => ?_)))
  split_ifs with h; exacts [by subst h; rfl, rfl]

/-! ## The hybrids -/
abbrev Ask (L : Line) (kem : Kem) := Prog (KemCall L kem.CT) KemCall.Ans Bool
abbrev Counted (L : Line) (CT : Type) := Made L CT × ℕ
theorem rank_lt (s : Seat L) : rank s < 128 * (L.last + 1) := by
  unfold rank; have := s.1.2; have := s.2.2; nlinarith
theorem rank_inj {s d : Seat L} (h : rank d = rank s) : d = s := by
  unfold rank at h
  have a := d.2.2; have b := s.2.2
  have e1 : d.1.val = s.1.val := by omega
  have e2 : d.2.val = s.2.val := by omega
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)
/-- The machine of rank R, for R below 128 (last + 1). -/
def seatOf (R : ℕ) (h : R < 128 * (L.last + 1)) : Seat L := (⟨R / 128, by omega⟩, ⟨R % 128, by omega⟩)
theorem rank_seatOf (R : ℕ) (h : R < 128 * (L.last + 1)) : rank (seatOf (L := L) R h) = R := by
  unfold rank seatOf; dsimp only; omega
variable (k : Pairs L kem)
/-- Capsules for machines of rank below R, and the first t for the machine of rank R, have uniform keys. The state counts
the capsules for the machine of rank R. -/
def hybrid (R t : ℕ) : (x : KemCall L kem.CT) → Counted L kem.CT → Closed (x.Ans × Counted L kem.CT)
  | .enc d, (l, c) => sample (unif Key) >>= fun u => sample (unif Key) >>= fun w => let e := kem.encaps (k d.1 d.2).1 u
      let key := if rank d < R ∨ rank d = R ∧ c < t then w else e.2
      pure ((e.1, key), l ++ [((d, e.1), key)], if rank d = R then c + 1 else c)
  | .dec d c, s => pure ((s.1.lookup (d, c)).getD (kem.decaps (k d.1 d.2).2 c), s)
def hyb (R t : ℕ) (P : ℕ → Prop) (p : Ask L kem) (s : Counted L kem.CT) : ℝ≥0∞ :=
  sure (ran (hybrid k R t) (fun b s => b && decide (P s.2)) p s)
variable {R t j : ℕ} {P : ℕ → Prop}
theorem hyb_draw (q : PMF β) (f : β → Ask L kem) (s) : hyb k R t P (.draw q f) s = avg q fun b => hyb k R t P (f b) s := sure_sample ..
theorem hyb_enc (d) (f : kem.CT × Key → Ask L kem) (l c) : hyb k R t P (.ask (.enc d) f) (l, c) =
    avg (unif Key) fun u => avg (unif Key) fun w => let e := kem.encaps (k d.1 d.2).1 u
      let key := if rank d < R ∨ rank d = R ∧ c < t then w else e.2
      hyb k R t P (f (e.1, key)) (l ++ [((d, e.1), key)], if rank d = R then c + 1 else c) := by
  rw [hyb, ran_ask, hybrid, then_assoc, sure_sample]
  exact congrArg _ (funext fun u => sure_sample ..)
theorem hyb_dec (d c) (f : Key → Ask L kem) (s) : hyb k R t P (.ask (.dec d c) f) s =
    hyb k R t P (f ((s.1.lookup (d, c)).getD (kem.decaps (k d.1 d.2).2 c))) s := by rw [hyb, ran_ask]; rfl
theorem hyb_ret (b : Bool) (s) : hyb k R t P (.ret b) s = indB (b && decide (P s.2)) := wins_pure ..
theorem hyb_split (p : Ask L kem) : ∀ s, hyb k R t (fun _ => True) p s = hyb k R t P p s + hyb k R t (¬ P ·) p s := by
  induction p with
  | ret b => intro s; simp only [hyb_ret]; by_cases h : P s.2 <;> cases b <;> simp [indB, h]
  | draw q f ih => intro s; simp only [hyb_draw, ih, Hyb.avg_add]
  | ask x f ih =>
    rintro ⟨l, c⟩
    cases x
    · simp only [hyb_enc, ← Hyb.avg_add]
      exact congrArg _ (funext fun u => congrArg _ (funext fun w => ih _ _))
    · simp only [hyb_dec]; exact ih _ _
/-- Once the count passes j, no path is left on which it is at most j. -/
theorem hyb_past (p : Ask L kem) : ∀ l c, j < c → hyb k R t (· ≤ j) p (l, c) = 0 := by
  induction p with
  | ret b => intro l c h; simp [hyb_ret, indB, Nat.not_le.2 h]
  | draw q f ih => intro l c h; rw [hyb_draw]; exact (congrArg _ (funext fun b => ih b l c h)).trans (avg_const ..)
  | ask x f ih =>
    intro l c h
    cases x
    · rw [hyb_enc]
      exact (congrArg _ (funext fun u => (congrArg _ (funext fun w => ih _ _ _ (by split_ifs <;> omega))).trans
        (avg_const _ 0))).trans (avg_const ..)
    · rw [hyb_dec]; exact ih _ _ _ h
/-- On the paths with no capsule number j for the machine of rank R, the hybrids j and j + 1 agree. -/
theorem hyb_short (p : Ask L kem) : ∀ l c, c ≤ j → hyb k R j (· ≤ j) p (l, c) ≤ hyb k R (j + 1) (· ≤ j) p (l, c) := by
  induction p with
  | ret b => exact fun _ _ _ => le_rfl
  | draw q f ih => intro l c a; rw [hyb_draw, hyb_draw]; exact avg_le_avg fun b _ => ih b l c a
  | ask x f ih =>
    intro l c a
    cases x with
    | dec d e => rw [hyb_dec, hyb_dec]; exact ih _ _ _ a
    | enc d =>
      rw [hyb_enc, hyb_enc]
      refine avg_le_avg fun u _ => avg_le_avg fun w _ => ?_
      dsimp only
      by_cases e : rank d = R ∧ c = j
      · rw [if_pos e.1, hyb_past k _ _ _ (by omega)]; exact zero_le
      · rw [if_congr (show (rank d < R ∨ rank d = R ∧ c < j) ↔ (rank d < R ∨ rank d = R ∧ c < j + 1) by omega) rfl rfl]
        exact ih _ _ _ (by split_ifs <;> omega)
theorem avg_eq_of {q : PMF β} {f g : β → ℝ≥0∞} (h : ∀ b ∈ q.support, f b = g b) : avg q f = avg q g :=
  le_antisymm (avg_le_avg fun b m => (h b m).le) (avg_le_avg fun b m => (h b m).ge)
/-- Past the last capsule for the machine of rank R, the hybrids of R and of R + 1 agree. -/
theorem hyb_next (s : Seat L) (hs : rank s = R) (p : Ask L kem) : ∀ (m : ℕ) l c c', Law.Calls (KemCall.toward s) p m →
    c + m ≤ t → hyb k R t (fun _ => True) p (l, c) = hyb k (R + 1) 0 (fun _ => True) p (l, c') := by
  induction p with
  | ret b => intro m l c c' _ _; simp [hyb_ret]
  | draw q f ih =>
    intro m l c c' n h; rw [hyb_draw, hyb_draw]; exact avg_eq_of fun b mb => ih b m l c c' (n b mb) h
  | ask x f ih =>
    intro m l c c' n h
    cases x with
    | dec d e => rw [hyb_dec, hyb_dec]; exact ih _ m l c c' (n.2 _) h
    | enc d =>
      rw [hyb_enc, hyb_enc]
      refine congrArg _ (funext fun u => congrArg _ (funext fun w => ?_))
      dsimp only
      have one : rank d = R → (KemCall.toward s (.enc d : KemCall L kem.CT)).toNat = 1 := fun e => by
        rw [rank_inj (e.trans hs.symm)]; simp [KemCall.toward]
      have := n.1
      rw [if_congr (show (rank d < R ∨ rank d = R ∧ c < t) ↔ (rank d < R + 1 ∨ rank d = R + 1 ∧ c' < 0) by omega) rfl rfl]
      exact ih _ _ _ _ _ (n.2 _) (by split_ifs <;> omega)

/-! ## The two ends -/
def kemWin (b : Bool) (p : Ask L kem) (l : Made L kem.CT) : ℝ≥0∞ :=
  sure (ran (kemBox b) (fun a t => a && (b || decide (t.2.map (·.1.2)).Nodup)) p (k, l))
theorem kems_chance (b : Bool) (B : (Seat L → kem.EK) → Ask L kem) : (kems L kem b).chance B =
    (avg (pairsLaw L kem) fun k => kemWin k b (B fun s => (k s.1 s.2).1) []).toReal := by
  rw [kems_def, chance_on, play, map_then]; exact congrArg _ (sure_first ..)
theorem kemWin_enc (b d) (f : kem.CT × Key → Ask L kem) (l) : kemWin k b (.ask (.enc d) f) l = avg (unif Key) fun u =>
    avg (unif Key) fun w => let e := kem.encaps (k d.1 d.2).1 u
      kemWin k b (f (e.1, if b then e.2 else w)) (((d, e.1), if b then e.2 else w) :: l) := by
  rw [kemWin, ran_ask, kemBox, then_assoc, sure_sample]
  refine congrArg _ (funext fun u => ?_)
  cases b
  exacts [sure_sample .., (avg_const ..).symm]
/-- The chance that a capsule under the key x fails. -/
def failAt (x : kem.EK × kem.DK) : ℝ≥0∞ :=
  avg (unif Key) fun u => indB (decide (kem.decaps x.2 (kem.encaps x.1 u).1 ≠ (kem.encaps x.1 u).2))
/-- While no capsule fails, the list gives what decapsulation gives. Each capsule is paid under one of the marks. -/
theorem real_hyb {ι : Type} [Fintype ι] (mark : ι → KemCall L kem.CT → Bool) (ψ : ι → ℝ≥0∞)
    (pay : ∀ d, ∃ i, mark i (.enc d) ∧ failAt (k d.1 d.2) ≤ ψ i) (p : Ask L kem) : ∀ (m : ι → ℕ) l l' c,
    (∀ i, Law.Calls (mark i) p (m i)) → (∀ e ∈ l', e.2 = kem.decaps (k e.1.1.1 e.1.1.2).2 e.1.2) →
    kemWin k true p l ≤ hyb k 0 0 (fun _ => True) p (l', c) + ∑ i, m i * ψ i := by
  induction p with
  | ret b => intro m l l' c _ _; rw [hyb_ret]; exact ((wins_pure (b && (true || _)) _).trans (by simp)).trans_le le_self_add
  | draw q f ih =>
    intro m l l' c n h
    rw [hyb_draw, ← avg_const q (∑ i, m i * ψ i), ← Hyb.avg_add]
    exact (sure_sample ..).trans_le (avg_le_avg fun b mb => ih b m l l' c (fun i => n i b mb) h)
  | ask x f ih =>
    intro m l l' c n h
    have less : ∑ i, ((m i - (mark i x).toNat : ℕ) : ℝ≥0∞) * ψ i ≤ ∑ i, m i * ψ i :=
      sum_le_sum fun i _ => mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _
    cases x with
    | dec d e =>
      rw [hyb_dec, kemWin, ran_ask, kemBox]; rw [Option.filter_eq_none_iff.2 fun _ _ => by simp]
      have same : (l'.lookup (d, e)).getD (kem.decaps (k d.1 d.2).2 e) = kem.decaps (k d.1 d.2).2 e := by
        cases z : l'.lookup (d, e) with
        | none => rfl
        | some v => obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 z; exact h ((d, e), v) (by simp)
      rw [same]
      exact (ih _ _ l l' c (fun i => (n i).2 _) h).trans (add_le_add_right less _)
    | enc d =>
      obtain ⟨i, hi, le⟩ := pay d
      have paid : ∑ i, ((m i - (mark i (.enc d)).toNat : ℕ) : ℝ≥0∞) * ψ i + ψ i ≤ ∑ i, m i * ψ i := by
        rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i), add_assoc, ← add_one_mul, ← Nat.cast_succ]
        have := (n i).1
        exact add_le_add (sum_le_sum fun i _ => mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _)
          (mul_le_mul_left (Nat.cast_le.2 (by rw [hi] at this ⊢; simp at this ⊢; omega)) _)
      rw [hyb_enc, kemWin_enc]
      refine le_trans ?_ (add_le_add_right ((add_le_add_right le _).trans paid) _)
      rw [← add_assoc, failAt, ← avg_const (unif Key) (∑ i, _), ← Hyb.avg_add, ← Hyb.avg_add]
      refine avg_le_avg fun u _ => ?_
      by_cases ok : kem.decaps (k d.1 d.2).2 (kem.encaps (k d.1 d.2).1 u).1 = (kem.encaps (k d.1 d.2).1 u).2
      swap; · rw [decide_eq_true ok]; exact (avg_le_one _ fun _ => sure_le_one _).trans le_add_self
      refine le_trans ?_ le_self_add
      rw [← avg_const (unif Key) (∑ i, _), ← Hyb.avg_add]
      refine avg_le_avg fun w _ => ?_
      simp only [Nat.not_lt_zero, and_false, or_false, if_false, if_true]
      exact ih _ _ _ _ _ (fun i => (n i).2 _) fun e m => (List.mem_append.1 m).elim (h e) fun z => by
        rw [List.mem_singleton.1 z]; exact ok.symm
variable {γ : ℝ≥0∞} (spread : ∀ d : Seat L, ∀ c, avg (unif Key) (fun u => indB (decide ((kem.encaps (k d.1 d.2).1 u).1 = c))) ≤ γ)
include spread in
theorem avg_among (d : Seat L) (l : List kem.CT) :
    avg (unif Key) (fun u => indB (decide ((kem.encaps (k d.1 d.2).1 u).1 ∈ l))) ≤ l.length * γ := by
  induction l with
  | nil => simp [indB, avg_const]
  | cons c l ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (avg_le_avg fun u _ => ?_).trans ((Hyb.avg_add ..).trans_le (add_le_add ih (spread d c)))
    by_cases a : (kem.encaps (k d.1 d.2).1 u).1 ∈ l <;> by_cases b : (kem.encaps (k d.1 d.2).1 u).1 = c <;> simp [indB, a, b]
theorem lookup_last {A B : Type} [BEq A] [LawfulBEq A] {l l' : List (A × B)} (same : ∀ x, l.lookup x = l'.lookup x) {a : A} (b : B) (new : a ∉ l.map (·.1))
    (x : A) : (l ++ [(a, b)]).lookup x = ((a, b) :: l').lookup x := by
  rw [List.lookup_append, List.lookup_cons, List.lookup_cons]
  by_cases e : x = a
  · subst e
    rw [List.lookup_eq_none_iff.2 fun y m => by simpa using fun i : x = y.1 => new (List.mem_map.2 ⟨y, m, i.symm⟩)]; simp
  · simp [beq_false_of_ne e, same]
include spread in
/-- When all capsules have uniform keys, the hybrid is the game with uniform keys, but for a repeated capsule. -/
theorem hyb_ideal {n : ℕ} (all : ∀ d : Seat L, rank d < R) (p : Ask L kem) : ∀ (m : ℕ) (l l' : Made L kem.CT) c,
    Law.Calls (· matches .enc _) p m → l.length + m ≤ n → (l.map (·.1.2)).Perm (l'.map (·.1.2)) → (l'.map (·.1.2)).Nodup →
    (∀ x, l.lookup x = l'.lookup x) → hyb k R t (fun _ => True) p (l, c) ≤ kemWin k false p l' + m * (n * γ) := by
  induction p with
  | ret b =>
    intro m l l' c _ _ _ nd _
    rw [hyb_ret]; exact (ind_le (by simp [nd])).trans ((wins_pure ..).ge.trans le_self_add)
  | draw q f ih =>
    intro m l l' c a b d e g
    rw [hyb_draw]
    exact (avg_le_avg fun y u => ih y m l l' c (a y u) b d e g).trans_eq ((Hyb.avg_add ..).trans
      (congrArg₂ _ (sure_sample ..).symm (avg_const ..)))
  | ask x f ih =>
    intro m l l' c a b d e g
    cases x with
    | dec s y =>
      rw [hyb_dec, kemWin, ran_ask, kemBox]
      rw [← g, show ∀ o : Option Key, o.filter (fun _ => !false) = o from fun o => by cases o <;> rfl]
      exact ih _ m l l' c (a.2 _) b d e g
    | enc s =>
      obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := a.1; simp at this; omega⟩
      rw [hyb_enc, kemWin_enc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      refine le_trans ?_ (add_le_add_right ((avg_among k spread s (l.map (·.1.2))).trans
        (mul_le_mul_left (Nat.cast_le.2 (by simp; omega)) γ)) _)
      rw [← avg_const (unif Key) (m * (n * γ)), ← Hyb.avg_add, ← Hyb.avg_add]
      refine avg_le_avg fun u _ => ?_
      by_cases old : (kem.encaps (k s.1 s.2).1 u).1 ∈ l.map (·.1.2)
      · exact (avg_le_one _ fun w => sure_le_one _).trans (by rw [decide_eq_true old]; exact le_add_self)
      refine le_trans ?_ le_self_add
      rw [← avg_const (unif Key) (m * (n * γ)), ← Hyb.avg_add]
      refine avg_le_avg fun w _ => ?_
      dsimp only
      rw [if_pos (.inl (all s))]
      refine ih _ m _ _ _ (a.2 _) (by simp; omega) ?_ (List.nodup_cons.2 ⟨fun i => old (d.mem_iff.2 i), e⟩)
        (lookup_last g _ fun i => old ?_)
      · rw [List.map_append]; exact List.perm_append_comm.trans (d.cons _)
      · obtain ⟨y, a, b⟩ := List.mem_map.1 i; exact List.mem_map.2 ⟨y, a, by rw [b]⟩
end Graupel.Reshare.Keys
