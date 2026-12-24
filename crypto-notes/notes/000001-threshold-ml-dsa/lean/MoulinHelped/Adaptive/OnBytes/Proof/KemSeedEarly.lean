import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedBox
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedCount
import Common.Hops.Proof.Table
/-! # The source as in the protocol, against names that are drawn early -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed.Early
open Classical Function Shared.Games Common Common.Hop
open Common.Hop.Key (avg_bind' avg_mono)
open scoped ENNReal

section
variable {Z β : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z))
/-- The mean of F at the end of q, from the table T. -/
def mean (q : Prog Z V β) (T : Tab V) (F : β → Tab V → ℝ≥0∞) : ℝ≥0∞ := avg (lazyT μ q T) fun r => F r.1 r.2
variable {μ} {T : Tab V} {F : β → Tab V → ℝ≥0∞}
theorem mean_ret (a : β) : mean μ (.ret a) T F = F a T := avg_pure _ _
theorem mean_draw {γ : Type} (p : PMF γ) (k : γ → Prog Z V β) : mean μ (.draw p k) T F = avg p fun b => mean μ (k b) T F := avg_bind' _ _ _
theorem mean_ask (z : Z) (k : V z → Prog Z V β) : mean μ (.ask z k) T F = Key.cell μ z T fun v T => mean μ (k v) T F := by
  unfold mean Key.cell; rw [lazyT]
  cases T z with
  | some v => rfl
  | none => exact avg_bind' _ _ _
theorem cell_none {z : Z} (e : T z = none) (F : V z → Tab V → ℝ≥0∞) : Key.cell μ z T F = avg (μ z) fun v => F v (update T z (some v)) := by
  unfold Key.cell; rw [e]; rfl
theorem cell_some {z : Z} {v : V z} (e : T z = some v) (F : V z → Tab V → ℝ≥0∞) : Key.cell μ z T F = F v T := by
  unfold Key.cell; rw [e]; rfl
theorem ret_le {Z' β' : Type} {V' : Z' → Type} {μ' : (z : Z') → PMF (V' z)} {T' : Tab V'} {F' : β' → Tab V' → ℝ≥0∞} {a : β} {a' : β'}
    (h : F a T ≤ F' a' T') : mean μ (.ret a) T F ≤ mean μ' (.ret a') T' F' := (mean_ret _).trans_le (h.trans_eq (mean_ret _).symm)
theorem law_on {I Q α σ : Type} {R : Q → Type} (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (x : Q) (s : σ) (T : Tab V) (F : R x × σ × Tab V → ℝ≥0∞) :
    avg ((Game.on μ f h l).law x (s, T)) F = mean μ (h x s) T fun r T => F (r.1, r.2, T) := by
  exact (Key.avg_map _ _ _).trans (congrArg (fun q : Prog Z V (R x × σ) => avg (lazyT μ q T) fun r => F (r.1.1, r.1.2, r.2)) (raise_lower _))
end

variable (b : ℕ)
abbrev KCell := Keyed.Cell Dig (Fin b) Bytes
abbrev KAns : KCell b → Type := Keyed.Cell.Ans fun _ : Bytes => Stream
abbrev RV : SrcCell ⊕ KCell b → Type := Two (fun _ => Stream) (KAns b)
abbrev lawL : (z : SrcCell) → PMF Stream := fun _ => unif Stream
abbrev lawR : (z : SrcCell ⊕ KCell b) → PMF (RV b z) := laws (fun _ => unif Stream) (Keyed.Cell.law fun _ : Bytes => unif Stream)
def boxHost : (x : KCall b) → Unit → Prog (KCell b) (KAns b) (KReply b x × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
theorem early_box : Keyed.early (may b) (fun _ : Bytes => unif Stream) =
    box (V := KAns b) (Keyed.Cell.law fun _ : Bytes => unif Stream) () (boxHost b) fun _ => True := by
  unfold Keyed.early
  congr 1
  funext x s
  cases x <;> rfl
abbrev hostR := Law.nest (toKeys b).host (Hop.under (toKeys b).V (boxHost b))

theorem enc1_inj {n n' : Dig} {t t' : Bytes} (h : encode [List.ofFn n] ++ t = encode [List.ofFn n'] ++ t') : n = n' ∧ t = t' := by
  have hl : (encode [List.ofFn n]).length = (encode [List.ofFn n']).length := by simp [encode_form]
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨List.ofFn_injective ?_, h2⟩
  simpa [encode_form] using h1

variable {b}
/-- The two tables agree on G at the label of the source. -/
def Tie (T : Tab fun _ : SrcCell => Stream) (T' : Tab (RV b)) : Prop :=
  (∀ n t, T (.inl (encode [List.ofFn n] ++ t)) = T' (.inr (.base n t))) ∧ ∀ y, ¬ Named y → T (.inl y) = T' (.inl (.inl y))
/-- The names of the calls so far are drawn, and no other. -/
def Names (l : List Bytes) (T' : Tab (RV b)) : Prop := ∀ i : Fin b,
  if i.val < l.length then ∃ n : Dig, T' (.inr (.name i)) = some n ∧ l[i.val]? = some (List.ofFn n) else T' (.inr (.name i)) = none
variable {T : Tab fun _ : SrcCell => Stream} {T' : Tab (RV b)} {l : List Bytes}
theorem Names.keep (hn : Names l T') {U' : Tab (RV b)} (e : ∀ i, U' (.inr (.name i)) = T' (.inr (.name i))) : Names l U' := fun i => by
  rw [e]; exact hn i
theorem read_base (n : Dig) (t : Bytes) (h : Tie T T') (hn : Names l T') {F : Stream → Tab (fun _ : SrcCell => Stream) → ℝ≥0∞}
    {F' : Stream → Tab (RV b) → ℝ≥0∞} (hF : ∀ u U U', Tie U U' → Names l U' → F u U ≤ F' u U') :
    Key.cell lawL (.inl (encode [List.ofFn n] ++ t)) T F ≤ Key.cell (lawR b) (.inr (.base n t)) T' F' := by
  unfold Key.cell
  rw [← h.1 n t]
  cases T (.inl (encode [List.ofFn n] ++ t)) with
  | some v => exact hF v T T' h hn
  | none =>
    refine avg_mono _ fun v => hF v _ _ ⟨fun n' t' => ?_, fun y hy => ?_⟩ (hn.keep fun i => Moment.upd_ne (by intro c; cases c))
    · by_cases e : n' = n ∧ t' = t
      · obtain ⟨rfl, rfl⟩ := e
        rw [Moment.upd_self, Moment.upd_self]
      · exact (Moment.upd_ne fun c => e (enc1_inj (Sum.inl.inj c))).trans ((h.1 n' t').trans
          (Moment.upd_ne (by intro c; cases c; exact e ⟨rfl, rfl⟩)).symm)
    · exact (Moment.upd_ne fun c => hy ⟨n, t, Sum.inl.inj c⟩).trans ((h.2 y hy).trans (Moment.upd_ne (by intro c; cases c)).symm)
theorem read_side (y : Bytes) (hy : ¬ Named y) (h : Tie T T') (hn : Names l T') {F : Stream → Tab (fun _ : SrcCell => Stream) → ℝ≥0∞}
    {F' : Stream → Tab (RV b) → ℝ≥0∞} (hF : ∀ u U U', Tie U U' → Names l U' → F u U ≤ F' u U') :
    Key.cell lawL (.inl y) T F ≤ Key.cell (lawR b) (.inl (.inl y)) T' F' := by
  unfold Key.cell
  rw [← h.2 y hy]
  cases T (.inl y) with
  | some v => exact hF v T T' h hn
  | none =>
    refine avg_mono _ fun v => hF v _ _ ⟨fun n' t' => ?_, fun y' hy' => ?_⟩ (hn.keep fun i => Moment.upd_ne (by intro c; cases c))
    · exact (Moment.upd_ne fun c => hy ⟨n', t', (Sum.inl.inj c).symm⟩).trans ((h.1 n' t').trans (Moment.upd_ne (by intro c; cases c)).symm)
    · by_cases e : y' = y
      · subst e; rw [Moment.upd_self, Moment.upd_self]
      · exact (Moment.upd_ne fun c => e (Sum.inl.inj c)).trans ((h.2 y' hy').trans (Moment.upd_ne (by intro c; cases c; exact e rfl)).symm)
def Rel (b m : ℕ) (s : (List Bytes × Tape) × Tab fun _ : SrcCell => Stream) (t : ((ℕ × Tape) × Unit) × Tab (RV b)) : Prop :=
  t.1.1 = (s.1.1.length, s.1.2) ∧ s.1.1.length + m ≤ b ∧ Tie s.2 t.2 ∧ Names s.1.1 t.2

theorem step (m : ℕ) (x : Src) (l : List Bytes) (u : Tape) (T T') (F : x.Reply × (List Bytes × Tape) × _ → ℝ≥0∞)
    (F' : x.Reply × ((ℕ × Tape) × Unit) × Tab (RV b) → ℝ≥0∞) (hb : l.length + m ≤ b) (h : Tie T T') (hn : Names l T') (hm : x.isStart.toNat ≤ m)
    (hF : ∀ r s' t', Rel b (m - x.isStart.toNat) s' t' → F (r, s') ≤ F' (r, t')) :
    mean lawL (earlyHost x (l, u)) T (fun r T => F (r.1, r.2, T)) ≤ mean (lawR b) (hostR b x ((l.length, u), ())) T' fun r T => F' (r.1, r.2, T) := by
  cases x with
  | ask y =>
    by_cases c : Named y
    · have e : hostR b (.ask y) ((l.length, u), ()) = .ask (.inr (.base c.choose c.choose_spec.choose)) fun v => .ret (v, (l.length, u), ()) := by
        simp only [hostR, Law.nest, toKeys, dif_pos c]; rfl
      have e' : earlyHost (.ask y) (l, u) = .ask (.inl (encode [List.ofFn c.choose] ++ c.choose_spec.choose)) fun v => .ret (v, l, u) := by
        rw [← c.choose_spec.choose_spec]; rfl
      rw [e, e']
      refine (mean_ask ..).trans_le (le_of_le_of_eq ?_ (mean_ask ..).symm)
      exact read_base _ _ h hn fun v U U' a a' => ret_le (hF _ _ _ ⟨rfl, hb, a, a'⟩)
    · have e : hostR b (.ask y) ((l.length, u), ()) = .ask (.inl (.inl y)) fun v => .ret (v, (l.length, u), ()) := by
        simp only [hostR, Law.nest, toKeys, dif_neg c]; rfl
      rw [e]
      refine (mean_ask ..).trans_le (le_of_le_of_eq ?_ (mean_ask ..).symm)
      exact read_side _ c h hn fun v U U' a a' => ret_le (hF _ _ _ ⟨rfl, hb, a, a'⟩)
  | start t =>
    have w : l.length < b := by simp only [Src.isStart, Bool.toNat_true] at hm; omega
    have e : hostR b (.start t) ((l.length, u), ()) = .ask (.inr (.name ⟨l.length, w⟩)) fun n : Dig =>
        .ask (.inr (.base n t)) fun v => .ret ((), (l.length + 1, ⟨v, 0, true⟩), ()) := by
      simp only [hostR, Law.nest, toKeys, dif_pos w]; rfl
    have e' : earlyHost (.start t) (l, u) = .draw (unif Dig) fun n =>
        .ask (.inl (encode [List.ofFn n] ++ t)) fun v => .ret ((), l ++ [List.ofFn n], ⟨v, 0, true⟩) := rfl
    have none' : T' (.inr (.name ⟨l.length, w⟩)) = none := by simpa using hn ⟨l.length, w⟩
    rw [e, e']
    refine (mean_draw ..).trans_le (le_of_le_of_eq ?_ ((mean_ask ..).trans (cell_none none' _)).symm)
    refine avg_mono _ fun n => ?_
    refine (mean_ask ..).trans_le (le_of_le_of_eq ?_ (mean_ask ..).symm)
    refine read_base (l := l ++ [List.ofFn n]) n t ⟨fun n' t' => ?_, fun y hy => ?_⟩ (fun i => ?_) fun v U U' a a' => ?_
    · exact (h.1 n' t').trans (Moment.upd_ne (by intro c; cases c)).symm
    · exact (h.2 y hy).trans (Moment.upd_ne (by intro c; cases c)).symm
    · have := hn i
      by_cases c : i = ⟨l.length, w⟩
      · subst c
        rw [if_pos (by simp)]
        exact ⟨n, Moment.upd_self, by simp⟩
      · have ne : i.val ≠ l.length := fun q => c (Fin.ext q)
        rw [Moment.upd_ne fun q => c (by cases q; rfl)]
        split_ifs with d
        · have d' : i.val < l.length := by simp only [List.length_append, List.length_singleton] at d; omega
          rw [if_pos d'] at this
          obtain ⟨n', a, a'⟩ := this
          exact ⟨n', a, by rw [List.getElem?_append_left d', a']⟩
        · rw [if_neg (by simp only [List.length_append, List.length_singleton] at d; omega)] at this
          exact this
    · refine (mean_ret _).trans_le (le_of_le_of_eq ?_ (mean_ret _).symm)
      exact hF _ _ _ ⟨by simp, by simp only [Src.isStart, Bool.toNat_true, List.length_append, List.length_singleton] at hm ⊢; omega, a, a'⟩
  | read n =>
    have e : hostR b (.read n) ((l.length, u), ()) = .ret ((u.read n).1, (l.length, (u.read n).2), ()) := rfl
    rw [e]
    exact ret_le (hF _ _ _ ⟨rfl, hb, h, hn⟩)
  | tell i =>
    refine (mean_ret _).trans_le ?_
    by_cases c : i < l.length ∧ i < b
    · have e : hostR b (.tell i) ((l.length, u), ()) = .ask (.inr (.name ⟨i, c.2⟩)) fun n : Dig =>
          .ret (List.ofFn n, (l.length, { u with live := false }), ()) := by
        simp only [hostR, Law.nest, toKeys, dif_pos c]; rfl
      have := hn ⟨i, c.2⟩
      rw [if_pos c.1] at this
      obtain ⟨n, a, a'⟩ := this
      rw [e]
      refine le_of_le_of_eq ?_ (mean_ask ..).symm
      refine le_of_le_of_eq ?_ (cell_some a _).symm
      refine le_of_le_of_eq ?_ (mean_ret _).symm
      have g : l.getD i [] = List.ofFn n := by rw [List.getD_eq_getElem?_getD, a']; rfl
      simp only [g]
      exact hF _ _ _ ⟨rfl, hb, h, hn⟩
    · have e : hostR b (.tell i) ((l.length, u), ()) = .ret ([], (l.length, { u with live := false }), ()) := by
        simp only [hostR, Law.nest, toKeys, dif_neg c]; rfl
      have g : l.getD i [] = [] := List.getD_eq_default _ _ (by omega)
      rw [e]
      refine le_of_le_of_eq ?_ (mean_ret _).symm
      simp only [g]
      exact hF _ _ _ ⟨rfl, hb, h, hn⟩
end MoulinHelped.Adaptive.OnBytes.KemSeed.Early

namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Classical Common Common.Hop Early
theorem earlyKeys : EarlyKeys := fun b B hB => by
  rw [early_box, Hop.box, comp_on, early, Hop.box]
  refine chance_le_count _ _ Src.isStart (Rel b) b (fun F F' hF => ?_) (fun m x s t F F' r hm hF => ?_) (fun m a s t r => ?_) B fun _ => hB
  · refine ((avg_pure _ _).trans_le ?_).trans_eq (avg_pure _ _).symm
    exact hF _ _ _ ⟨rfl, by simp, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun i => (if_neg (Nat.not_lt_zero _)).mpr rfl⟩
  · obtain ⟨⟨l, u⟩, T⟩ := s
    obtain ⟨⟨s', ⟨⟩⟩, T'⟩ := t
    obtain ⟨rfl, hb, h, hn⟩ := r
    exact (law_on _ _ _ x (l, u) T F).trans_le ((Early.step m x l u T T' F F' hb h hn hm hF).trans_eq (law_on _ _ _ x ((l.length, u), ()) T' F').symm)
  · exact le_rfl
end MoulinHelped.Adaptive.OnBytes.KemSeed
