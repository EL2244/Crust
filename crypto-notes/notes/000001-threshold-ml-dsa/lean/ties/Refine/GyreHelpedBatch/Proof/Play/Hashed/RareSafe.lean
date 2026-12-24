import Refine.GyreHelpedBatch.Proof.Play.Hashed.Plan
import Refine.GyreHelped.Proof.OraclePads
/-! # A potential for bad events -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α β : Type}

theorem rare_bind (p : Traced c α) (f : α → Traced c β) (t) : (p >>= f) t = p t >>= fun r => f r.1 r.2 := rfl
theorem rare_map (p : Traced c α) (f : α → β) (t) : (f <$> p) t = p t >>= fun r => pure (f r.1, r.2) := rfl
abbrev Sheet (c : Scene) := Common.Tab (Spot.V (c := c))
/-- The host of `lazyTwo`, and the law of a program under it. -/
def twoHost (x : Use c) (T : Sheet c) : PMF (x.V × Sheet c) := if x.2 then x.1.law.map (·, T) else ro Spot.law x.1 T
abbrev lawTwo (p : Reads c α) (T : Sheet c) : PMF (α × Sheet c) := lawWith twoHost p T

def isDig : Spot c → Prop | .dig _ | .hid _ (.dig _) => True | _ => False
def isLock (s : Spot c) : Prop := ∃ z, s = .front z ∧ z.1 = label "lock"
/-- The input of the seed that an input of `G` names. -/
def seedInp (z : Inp) : Inp := (label "draw", [zeroKey, z.2.getD 0 [], z.2.getD 1 []])
def Open (t : Trace c) (s : Spot c) : Prop := ∃ z, s = .front z ∧ z.1 = label "lock" ∧ ∀ r, Spot.hid r (.val (seedInp z)) ∉ t.fresh
/-- The digests read, the named strings of 64 bytes, the inputs of `G` read, and those among them whose seed is not drawn. -/
def digs (t : Trace c) : ℕ := #(t.read.toFinset.filter isDig)
def wide (l : List Bytes) : ℕ := #(l.toFinset.filter (·.length = 64))
def locks (t : Trace c) : ℕ := #(t.read.toFinset.filter isLock)
def pend (t : Trace c) : ℕ := #(t.read.toFinset.filter (Open t))
def εq : ℝ≥0∞ := ((q : ℝ≥0∞) ^ 11)⁻¹
/-- Bounds on the three counts. -/
structure Caps where (D N L : ℕ)
def Caps.Hold (K : Caps) (t : Trace c) : Prop := digs t ≤ K.D ∧ wide t.named ≤ K.N ∧ locks t ≤ K.L
def Caps.rest (K : Caps) (t : Trace c) : ℝ≥0∞ := (K.D - digs t : ℕ) * (K.N * (2 ^ 512)⁻¹) + (K.L - locks t + pend t : ℕ) * εq
def Caps.pot (K : Caps) (t : Trace c) : ℝ≥0∞ := if K.Hold t then ind t.bad + K.rest t else 0
def Known (t : Trace c) (T : Sheet c) : Prop := ∀ s, T s ≠ none → s ∈ t.read
/-- The program raises the mean of the potential by at most `ε`. -/
def Safe (K : Caps) (p : Traced c α) (ε : ℝ≥0∞) : Prop := ∀ t T, Known t T →
  (∀ r ∈ (lawTwo (p t) T).support, Known r.1.2 r.2) ∧ mean (lawTwo (p t) T) (fun r => K.pot r.1.2) ≤ K.pot t + ε

variable {K : Caps} {ε ε' : ℝ≥0∞} {p : Traced c α}
theorem Safe.pure (a : α) : Safe K (pure a : Traced c α) 0 := fun t T k =>
  ⟨fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact k, by rw [add_zero]; exact (mean_pure _ _).le⟩
theorem Safe.mono (h : Safe K p ε) (le : ε ≤ ε') : Safe K p ε' := fun t T k => ⟨(h t T k).1, (h t T k).2.trans (by gcongr)⟩
theorem Safe.bind {f : α → Traced c β} (h : Safe K p ε) (hf : ∀ a, Safe K (f a) ε') : Safe K (p >>= f) (ε + ε') := fun t T k => by
  rw [rare_bind, lawTwo, lawWith_seq]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (hf _ _ _ ((h t T k).1 y hy)).1 r hr
  · rw [mean_bind]
    refine (mean_mono _ fun y hy => (hf _ _ _ ((h t T k).1 y hy)).2).trans ?_
    rw [mean_add_const, ← add_assoc]
    gcongr
    exact (h t T k).2
theorem Safe.seq {f : α → Traced c β} (h : Safe K p 0) (hf : ∀ a, Safe K (f a) ε) : Safe K (p >>= f) ε := by
  simpa using h.bind hf
theorem Safe.map (f : α → β) (h : Safe K p ε) : Safe K (f <$> p) ε := by
  have := h.bind (f := fun a => Pure.pure (f a)) fun a => Safe.pure _
  rw [add_zero] at this; exact this
theorem Safe.ite {P : Prop} [Decidable P] {p' : Traced c α} (h : Safe K p ε) (h' : Safe K p' ε) : Safe K (if P then p else p') ε := by
  split_ifs <;> assumption
theorem Safe.at {f : Trace c → Traced c α} (h : ∀ t, Safe K (f t) ε) : Safe K (fun t => f t t) ε := fun t => h t t
/-- A step that reads nothing and leaves a trace of no higher potential. -/
theorem Safe.step {g : Trace c → α × Trace c} (h : ∀ t, (g t).2.read = t.read ∧ K.pot (g t).2 ≤ K.pot t) :
    Safe K (fun t => Pure.pure (g t)) 0 := fun t T k =>
  ⟨fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact fun s hs => (h t).1 ▸ k s hs,
    by rw [add_zero]; exact (mean_pure _ _).le.trans (h t).2⟩
theorem safe_draw (l : PMF α) : Safe K (draw l : Traced c α) 0 := fun t T k => by
  have e : lawTwo (draw l t) T = l.bind fun a => .pure ((a, t), T) := rfl
  rw [e]
  refine ⟨fun r hr => ?_, by simp⟩
  obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact k
theorem wide_mono {l l' : List Bytes} (h : l ⊆ l') : wide l ≤ wide l' :=
  card_le_card fun x hx => by simp only [mem_filter, List.mem_toFinset] at hx ⊢; exact ⟨h hx.1, hx.2⟩
theorem pot_le {t t' : Trace c} (r : t'.read = t.read) (n : t.named ⊆ t'.named) (f : t.fresh ⊆ t'.fresh) (b : t'.bad → t.bad) :
    K.pot t' ≤ K.pot t := by
  have d : digs t' = digs t := by rw [digs, r]; rfl
  have l : locks t' = locks t := by rw [locks, r]; rfl
  have pe : pend t' ≤ pend t := card_le_card fun s hs => by
    simp only [mem_filter, r] at hs ⊢
    obtain ⟨m, z, e1, e2, e3⟩ := hs
    exact ⟨m, z, e1, e2, fun r' h => e3 r' (f h)⟩
  unfold Caps.pot
  split_ifs with h1 h2
  · unfold Caps.rest; rw [d, l]; gcongr; exact ind_mono b
  · exact absurd ⟨d ▸ h1.1, (wide_mono n).trans h1.2.1, l ▸ h1.2.2⟩ h2
  all_goals exact zero_le
theorem safe_note (l) : Safe K (note l : Traced c Unit) 0 :=
  Safe.step fun _ => ⟨rfl, pot_le rfl (List.subset_append_left _ _) (fun _ h => h) id⟩
theorem safe_flag {P : Trace c → Prop} (h : ∀ t, ¬ P t) : Safe K (flag P) 0 :=
  Safe.step fun t => ⟨rfl, pot_le rfl (fun _ h => h) (fun _ h => h) fun b => b.resolve_right (h t)⟩
theorem two_fresh (s : Spot c) (t T) : lawTwo (fresh s t) T = s.law.bind fun v =>
    .pure ((v, { t with fresh := s :: t.fresh, twice := t.twice ∨ s ∈ t.fresh ∨ s ∈ t.read ∨ t.astray s }), T) := by
  show (twoHost (s, true) T).bind _ = _
  rw [twoHost, if_pos rfl, PMF.bind_map]; rfl
theorem safe_fresh (s : Spot c) : Safe K (fresh s) 0 := fun t T k => by
  rw [two_fresh]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    cases (PMF.mem_support_pure_iff _ _).1 hr; exact k
  · simp only [mean_bind, mean_pure, mean_const, add_zero]
    exact pot_le rfl (fun _ h => h) (List.subset_cons_self _ _) id
/-- The trace after a read. -/
def Trace.after (t : Trace c) (s : Spot c) (v : s.V) : Trace c :=
  { t with read := s :: t.read, named := t.named ++ s.parts ++ (s.value v).toList, twice := t.twice ∨ s ∈ t.fresh ∨ t.astray s,
           bad := t.bad ∨ (s ∉ t.read ∧ ∃ d ∈ s.value v, d ∈ t.named ++ s.parts) }
theorem two_use (s : Spot c) (t T) : lawTwo (use s t) T = (ro Spot.law s T).bind fun r => .pure ((r.1, t.after s r.1), r.2) := by
  show (twoHost (s, false) T).bind _ = _
  rw [twoHost, if_neg (by simp)]; rfl
theorem count_cons {l : List (Spot c)} {s} (P : Spot c → Prop) :
    #((s :: l).toFinset.filter P) = #(l.toFinset.filter P) + if s ∉ l ∧ P s then 1 else 0 := by
  rw [List.toFinset_cons, filter_insert]
  by_cases h : P s
  · by_cases m : s ∈ l
    · rw [if_pos h, insert_eq_of_mem (by simp [m, h]), if_neg (by simp [m]), add_zero]
    · rw [if_pos h, card_insert_of_notMem (by simp [m]), if_pos ⟨m, h⟩]
  · rw [if_neg h, if_neg (by simp [h]), add_zero]
theorem value_dig {s : Spot c} {v d} (h : d ∈ s.value v) : isDig s := by
  rcases s with _ | _ | _ | _ | ⟨_, _ | _ | _⟩ <;> first | trivial | cases h
/-- A new digest meets one of `N` strings with chance at most `N/2^512`. -/
theorem hit_le {s : Spot c} (l : List Bytes) {N : ℕ} (h : wide l ≤ N) :
    mean s.law (fun v => ind (∃ d ∈ s.value v, d ∈ l)) ≤ N * (2 ^ 512)⁻¹ := by
  have dig : mean (unif Dig) (fun v => ind (ofFn v ∈ l)) ≤ N * (2 ^ 512)⁻¹ := by
    have := mean_unif_set {v : Dig | ofFn v ∈ l} N (by
      rw [← List.ofFn_injective.encard_image]
      refine (Set.encard_le_encard (t := ↑(l.toFinset.filter (·.length = 64))) ?_).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h)
      rintro _ ⟨v, hv, rfl⟩
      simpa using hv)
    rwa [card_Dig, div_eq_mul_inv] at this
  rcases s with _ | _ | _ | _ | ⟨_, _ | _ | _⟩ <;>
    first | simpa [Spot.value, Spot.law, Point.law] using dig | simp [Spot.value]
theorem pot_after (t : Trace c) (s : Spot c) (v : s.V) : K.pot (t.after s v) + (if K.Hold (t.after s v) ∧ s ∉ t.read ∧ isDig s then
    (K.N : ℝ≥0∞) * (2 ^ 512)⁻¹ else 0) ≤ K.pot t + if K.Hold (t.after s v) then ind (s ∉ t.read ∧ ∃ d ∈ s.value v, d ∈ t.named ++ s.parts) else 0 := by
  have d : digs (t.after s v) = digs t + _ := count_cons isDig
  have l : locks (t.after s v) = locks t + _ := count_cons isLock
  have pe : pend (t.after s v) = pend t + _ := count_cons (Open t)
  by_cases h : K.Hold (t.after s v)
  swap
  · simp [Caps.pot, h]
  have h0 : K.Hold t := ⟨le_trans (by omega) h.1, (wide_mono fun _ m => by simp [Trace.after, m]).trans h.2.1, le_trans (by omega) h.2.2⟩
  obtain ⟨h1, -, h3⟩ := id h
  rw [Caps.pot, Caps.pot, if_pos h, if_pos h0, if_pos h, Caps.rest, Caps.rest]
  have a : (K.L - locks (t.after s v) + pend (t.after s v) : ℕ) ≤ K.L - locks t + pend t := by
    have : (s ∉ t.read ∧ Open t s) → s ∉ t.read ∧ isLock s := fun ⟨m, z, e1, e2, _⟩ => ⟨m, z, e1, e2⟩
    rw [l] at h3; rw [l, pe]; split_ifs at h3 ⊢ <;> first | omega | tauto
  have b : ((K.D - digs (t.after s v) : ℕ) : ℝ≥0∞) * (K.N * (2 ^ 512)⁻¹) + (if K.Hold (t.after s v) ∧ s ∉ t.read ∧ isDig s then
      (K.N : ℝ≥0∞) * (2 ^ 512)⁻¹ else 0) ≤ (K.D - digs t : ℕ) * (K.N * (2 ^ 512)⁻¹) := by
    rw [d] at h1; rw [d]
    by_cases n : s ∉ t.read ∧ isDig s
    · rw [if_pos n] at h1; rw [if_pos n, if_pos ⟨h, n⟩, ← add_one_mul]
      gcongr; exact_mod_cast (by omega)
    · rw [if_neg n, if_neg fun x => n x.2, add_zero, add_zero]
  have e : ind (t.after s v).bad ≤ ind t.bad + ind (s ∉ t.read ∧ ∃ d ∈ s.value v, d ∈ t.named ++ s.parts) := ind_or_le _ _
  have f : ((K.L - locks (t.after s v) + pend (t.after s v) : ℕ) : ℝ≥0∞) * εq ≤ (K.L - locks t + pend t : ℕ) * εq := by gcongr
  have arith {x x' y y' z z' u w : ℝ≥0∞} (h1 : x ≤ x' + u) (h2 : y + w ≤ y') (h3 : z ≤ z') : x + (y + z) + w ≤ x' + (y' + z') + u :=
    calc _ = x + (y + w) + z := by ring
      _ ≤ x' + u + y' + z' := by gcongr
      _ = _ := by ring
  exact arith e b f
theorem safe_use (s : Spot c) : Safe K (use s) 0 := fun t T k => by
  rw [two_use]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    intro y hy
    rw [(mem_ro _ ha).1] at hy
    by_cases e : y = s
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (k y (by rwa [update_of_ne e] at hy))
  simp only [mean_bind, mean_pure, add_zero]
  by_cases n : s ∉ t.read ∧ isDig s
  swap
  · refine mean_le _ fun r _ => le_trans le_self_add ((pot_after t s r.1).trans ?_)
    rw [ind_neg fun ⟨m, _, hd, _⟩ => n ⟨m, value_dig hd⟩]; simp
  rw [ro_none _ (by_contra fun h => n.1 (k s h)), mean_map]
  by_cases w : wide (t.named ++ s.parts) ≤ K.N ∧ digs t + 1 ≤ K.D
  swap
  · refine mean_le _ fun v _ => ?_
    rw [Caps.pot, if_neg]
    · exact zero_le
    rintro ⟨h1, h2, -⟩
    rw [show digs (t.after s v) = _ from count_cons isDig, if_pos n] at h1
    exact w ⟨(wide_mono (List.subset_append_left _ _)).trans h2, h1⟩
  by_cases h0 : K.Hold t
  swap
  · refine mean_le _ fun v _ => ?_
    rw [Caps.pot, if_neg]
    · exact zero_le
    rintro ⟨h1, h2, h3⟩
    rw [show digs (t.after s v) = _ from count_cons isDig] at h1
    rw [show locks (t.after s v) = _ from count_cons isLock] at h3
    exact h0 ⟨le_self_add.trans h1, (wide_mono fun _ m => by simp [Trace.after, m]).trans h2, le_self_add.trans h3⟩
  have big : (K.N : ℝ≥0∞) * (2 ^ 512)⁻¹ ≤ K.pot t := by
    rw [Caps.pot, if_pos h0, Caps.rest]
    refine le_add_left (le_add_right (le_mul_of_one_le_left' ?_))
    exact_mod_cast (by omega)
  have fin : (K.N : ℝ≥0∞) * (2 ^ 512)⁻¹ ≠ ⊤ := by finiteness
  refine (mean_mono (g' := fun v => ind (∃ d ∈ s.value v, d ∈ t.named ++ s.parts) + (K.pot t - K.N * (2 ^ 512)⁻¹)) _ fun v _ => ?_).trans ?_
  · by_cases h : K.Hold (t.after s v)
    · have := pot_after (K := K) t s v
      rw [if_pos ⟨h, n⟩, if_pos h] at this
      rw [← AddLECancellable.add_tsub_assoc_of_le (ENNReal.cancel_of_ne fin) big]
      refine ENNReal.le_sub_of_add_le_right fin (this.trans ?_)
      rw [add_comm]; gcongr; exact ind_mono (·.2)
    · rw [Caps.pot, if_neg h]; exact zero_le
  · rw [mean_add_const]
    grw [hit_le _ w.1, add_tsub_cancel_of_le big]
end Refine.GyreHelpedBatch.Play.Hashed
