import Refine.Nilas.Proof.Seeded.Top
/-! # The book grows by at most one set input and two shown values for each move -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Common Common.Hop Rust nilas Classical Function
open Refine.Nilas.Code
variable {Y : Setting} {weak : Bool} {B B' : Book} {k ℓ : ℕ} {f : Line → ℕ}

def Old (B : Book) (ℓ : ℕ) : Prop := ∃ e ∈ B.shown true, e.1 = ℓ
/-- What the runs that were not shown may still add. -/
def pending (f : Line → ℕ) (B : Book) : ℕ :=
  ∑ ℓ ∈ Finset.range B.lines.length, if Old B ℓ then 0 else ((B.lines[ℓ]?).map f).getD 0
variable (weak) in
structure Tidy (B : Book) (k : ℕ) : Prop where
  cells : B.set.length + pending (1 + ·.seeds.length) B ≤ k
  names : (B.shown false).length + (B.shown true).length + pending (fun _ => 2) B ≤ 2 * k
  below : ∀ ℓ, Old B ℓ → ℓ < B.lines.length
  paired : ∀ ℓ, Old B ℓ → ∀ L ∈ B.lines[ℓ]?, ∃ e ∈ B.shown false, e.1 = handle weak L.p ℓ
theorem Tidy.succ (h : Tidy weak B k) : Tidy weak B (k + 1) := ⟨by have := h.cells; omega, by have := h.names; omega, h.below, h.paired⟩
theorem Tidy.short (h : Tidy weak B k) {N} (l : k ≤ N) : Slim N (B.shown, B.set) :=
  ⟨by have := h.cells; show B.set.length ≤ N; omega, by have := h.names; show (B.shown false).length + (B.shown true).length ≤ _; omega⟩

theorem sum_bump {n ℓ c : ℕ} {a b : ℕ → ℕ} (h : ∀ j, a j ≤ b j + if j = ℓ then c else 0) :
    ∑ j ∈ Finset.range n, a j ≤ ∑ j ∈ Finset.range n, b j + c := by
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  split <;> omega
theorem pending_show {L} (hL : B.lines[ℓ]? = some L) (new : ¬ Old B ℓ) (hl : B'.lines = B.lines)
    (old : ∀ j, Old B j ∨ j = ℓ → Old B' j) : pending f B' + f L ≤ pending f B := by
  have lt := (List.getElem?_eq_some_iff.1 hL).1
  have e : f L = ∑ j ∈ Finset.range B.lines.length, if j = ℓ then f L else 0 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 lt)]
  rw [pending, pending, hl, e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases c : j = ℓ
  · subst c; rw [if_pos (old j (.inr rfl)), if_pos rfl, if_neg new, hL]; simp
  · rw [if_neg c]
    by_cases d : Old B j
    · rw [if_pos (old j (.inl d)), if_pos d]
    · rw [if_neg d]; split <;> omega
theorem pending_add (L : Line) : pending f { B with lines := B.lines ++ [L] } ≤ pending f B + f L := by
  simp only [pending, List.length_append, List.length_singleton, Finset.sum_range_succ]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) ?_
  · rw [List.getElem?_append_left (Finset.mem_range.1 hj)]; rfl
  · split <;> simp
theorem pending_note {g : Line → Line} {c : ℕ} (h : ∀ L, f (g L) ≤ f L + c) : pending f (B.note ℓ g) ≤ pending f B + c := by
  simp only [pending, Book.note, List.length_modify]
  refine sum_bump (ℓ := ℓ) fun j => ?_
  show (if Old B j then _ else _) ≤ _
  split
  · omega
  · rw [List.getElem?_modify]
    rcases B.lines[j]? with _ | L
    · simp
    · by_cases e : ℓ = j
      · subst e; simpa using h L
      · simp [e]
theorem Tidy.note (h : Tidy weak B k) {g : Line → Line} (hp : ∀ L, (g L).p = L.p) (hs : ∀ L, (g L).seeds.length ≤ L.seeds.length + 1) :
    Tidy weak (B.note ℓ g) (k + 1) := by
  have a := pending_note (B := B) (ℓ := ℓ) (f := (1 + ·.seeds.length)) (g := g) (c := 1) fun L => by have := hs L; omega
  have b := pending_note (B := B) (ℓ := ℓ) (f := fun _ => 2) (g := g) (c := 0) fun _ => le_rfl
  refine ⟨by have := h.cells; show B.set.length + _ ≤ _; omega,
    by have := h.names; show (B.shown false).length + (B.shown true).length + _ ≤ _; omega,
    fun j o => by simpa [Book.note] using h.below j o, fun j o L hL => ?_⟩
  simp only [Book.note, List.getElem?_modify, Option.mem_def] at hL
  obtain ⟨L', e, rfl⟩ := Option.map_eq_some_iff.1 hL
  have : (if ℓ = j then g L' else L').p = L'.p := by split; exacts [hp _, rfl]
  exact this ▸ h.paired j o L' e

theorem leaves_show (B : Book) (b : Bool) (j : ℕ) : Leaves (fun r => ∃ l, r.2 = { B with shown := update B.shown b l } ∧
    ((∃ e ∈ B.shown b, e.1 = j) ∧ l = B.shown b ∨ (¬ ∃ e ∈ B.shown b, e.1 = j) ∧ ∃ n, l = B.shown b ++ [(j, n)])) (B.show (Y := Y) b j) := by
  unfold Book.show named; split
  · next e he => exact ⟨_, rfl, .inl ⟨⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩, rfl⟩⟩
  · next he => exact fun n => ⟨_, rfl, .inr ⟨fun ⟨e, m, q⟩ => by simpa [q] using List.find?_eq_none.1 he e m, n, rfl⟩⟩
theorem tidy_showRuns (xs : List ((Line × ℕ) × Drawn × (ℕ → Option Drawn))) (h : Tidy weak B k)
    (hx : ∀ x ∈ xs, B.lines[x.1.2]? = some x.1.1) : Leaves (fun r => Tidy weak r.2 k) (showRuns (Y := Y) weak xs B) := by
  induction xs generalizing B with
  | nil => exact h
  | cons x xs ih =>
    have hL := hx x (.head _)
    refine Hop.leaves_bind (leaves_show B false _) fun n ⟨l₁, e₁, c₁⟩ => ?_
    refine Hop.leaves_bind (leaves_show n.2 true _) fun m ⟨l₂, e₂, c₂⟩ => ?_
    refine Hop.leaves_bind (ih ?_ fun y hy => ?_) fun r hr => hr
    swap
    · rw [e₂, e₁]; exact hx y (.tail _ hy)
    rw [e₂]
    rw [e₁] at c₂ ⊢
    simp only [update_of_ne (show true ≠ false by decide)] at c₂
    rcases c₂ with ⟨o, rfl⟩ | ⟨new, v, rfl⟩
    · obtain rfl : l₁ = B.shown false := c₁.elim (·.2) fun c => absurd (h.paired _ o _ hL) c.1
      simpa only [if_pos o, update_eq_self, List.nil_append] using h
    have grow : (∀ e ∈ B.shown false, e ∈ l₁) ∧ (∃ e ∈ l₁, e.1 = handle weak x.1.1.p x.1.2) ∧ l₁.length ≤ (B.shown false).length + 1 := by
      rcases c₁ with ⟨o, rfl⟩ | ⟨-, u, rfl⟩
      · exact ⟨fun _ => id, o, Nat.le_succ _⟩
      · exact ⟨fun _ => List.mem_append_left _, ⟨_, List.mem_append_right _ (.head _), rfl⟩, by simp⟩
    rw [if_neg new]
    generalize hB : (⟨B.lines, update (update B.shown false l₁) true (B.shown true ++ [(x.1.2, v)]),
      x.1.1.cells weak x.1.2 (x.1.1.drawn weak n.1 m.1 x.2) ++ B.set⟩ : Book) = B'
    have t : B'.shown true = B.shown true ++ [(x.1.2, v)] := by rw [← hB]; simp
    have u : B'.shown false = l₁ := by rw [← hB]; simp
    have hl : B'.lines = B.lines := by rw [← hB]
    have old (j) : Old B' j ↔ Old B j ∨ j = x.1.2 := by
      simp only [Old, t, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨e, m, q⟩ => m.imp (fun m => ⟨e, m, q⟩) fun m => by rw [← q, m],
        fun c => c.elim (fun ⟨e, m, q⟩ => ⟨e, .inl m, q⟩) fun q => ⟨_, .inr rfl, q.symm⟩⟩
    have a := pending_show (f := (1 + ·.seeds.length)) hL new hl fun j => (old j).2
    have b := pending_show (f := fun _ => 2) hL new hl fun j => (old j).2
    have s : B'.set.length ≤ 1 + x.1.1.seeds.length + B.set.length := by
      rw [← hB]
      have := List.length_filterMap_le (fun j => ((x.1.1.drawn weak n.1 m.1 x.2).2 j).map fun d =>
        ((true, x.1.2, Seeded.rest d.1 x.1.1.kid (Nilas.le 4 j)), d.2)) (List.range x.1.1.seeds.length)
      simp only [Line.cells, List.length_append, List.length_cons, List.length_range] at this ⊢
      omega
    refine ⟨by have := h.cells; omega, by have := h.names; rw [t, u, List.length_append, List.length_singleton]; omega,
      fun j o => hl ▸ ((old j).1 o).elim (h.below j) fun q => q ▸ (List.getElem?_eq_some_iff.1 hL).1, fun j o L e => ?_⟩
    rw [hl] at e
    rw [u]
    rcases (old j).1 o with o | rfl
    · obtain ⟨y, m, q⟩ := h.paired j o L e
      exact ⟨y, grow.1 y m, q⟩
    · cases hL.symm.trans e
      exact grow.2.1
theorem tidy_relay (x : Move Y) (hx : ¬ x.isOracle) (h : Tidy weak B k) : Leaves (fun y => Tidy weak y.2 (k + 1)) (relay weak x B) := by
  cases x with
  | stream => exact absurd rfl hx
  | offer p l i named =>
    refine Hop.leaves_bind (leaves_true _) fun L _ => ?_
    dsimp only
    split
    · exact h.succ
    · refine leaves_map _ fun y => ?_
      split
      · dsimp only
        refine ⟨?_, ?_, fun j o => ?_, fun j o L e => ?_⟩
        · have := h.cells; have := pending_add (B := B) (f := (1 + ·.seeds.length)) ⟨p, rest named L (Nilas.le 1 i.val), 0, []⟩
          simp only [List.length_nil] at this; show B.set.length + _ ≤ _; omega
        · have := h.names; have := pending_add (B := B) (f := fun _ => 2) ⟨p, rest named L (Nilas.le 1 i.val), 0, []⟩
          show (B.shown false).length + (B.shown true).length + _ ≤ _; omega
        · have := h.below j o; simp only [List.length_append]; omega
        · exact h.paired j o L ((List.getElem?_append_left (h.below j o)).symm.trans e)
      · exact h.succ
  | commit ℓ seed =>
    refine leaves_map _ fun y => ?_
    split
    · exact h.note (fun _ => rfl) fun _ => by simp
    · exact h.succ
  | code x =>
    cases x with
    | point => exact absurd rfl hx
    | offer => exact h.succ
    | commit => exact h.succ
    | «open» ℓ request τ =>
      refine Hop.leaves_bind (leaves_true _) fun _ _ => ?_
      dsimp only
      split
      · split
        · exact Hop.leaves_bind (leaves_true _) fun _ _ => h.note (fun _ => rfl) fun _ => Nat.le_succ _
        · exact h.succ
      · exact h.succ
    | corrupt p =>
      refine Hop.leaves_bind (leaves_true _) fun y _ => ?_
      rcases y with _ | v
      · exact h.succ
      dsimp only
      have rest (n : Dig × Book) (hn : Tidy weak n.2 (k + 1) ∧ n.2.lines = B.lines) := tidy_showRuns (Y := Y)
        ((B.lines.zipIdx.filter (·.1.p = p)).zip v.2.2) hn.1 fun x m => hn.2 ▸ List.mem_zipIdx_iff_getElem?.1
          (List.mem_filter.1 (List.of_mem_zip m).1).1
      split
      · refine Hop.leaves_bind (leaves_show B false p) fun r ⟨l, e, c⟩ => Hop.leaves_bind (rest r ?_) fun _ hr => hr
        have len : (∀ e ∈ B.shown false, e ∈ l) ∧ l.length ≤ (B.shown false).length + 1 := by
          rcases c with ⟨-, rfl⟩ | ⟨-, u, rfl⟩
          exacts [⟨fun _ => id, Nat.le_succ _⟩, ⟨fun _ => List.mem_append_left _, by simp⟩]
        rw [e]
        have t : update B.shown false l true = B.shown true := update_of_ne (by decide) ..
        have o (j) : Old { B with shown := update B.shown false l } j ↔ Old B j := by simp only [Old, t]
        have pd (f) : pending f { B with shown := update B.shown false l } = pending f B := by simp only [pending, o]
        refine ⟨⟨by rw [pd]; have := h.cells; show B.set.length + _ ≤ _; omega, ?_, fun j c => h.below j ((o j).1 c), fun j c L e => ?_⟩, rfl⟩
        · rw [pd]; have := h.names; simp only [t, update_self]; omega
        · obtain ⟨y, m, q⟩ := h.paired j ((o j).1 c) L e
          exact ⟨y, by simpa only [update_self] using len.1 y m, q⟩
      · exact Hop.leaves_bind (p := showRuns weak _ B) (rest (0, B) ⟨h.succ, rfl⟩) fun _ hr => hr
    | _ => exact leaves_map _ fun _ => h.succ
theorem tidy_start : Tidy weak ⟨[], fun _ => [], []⟩ 0 := ⟨by simp [pending], by simp [pending], nofun, nofun⟩

/-! ## Counts with data that grow -/
section
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
theorem spends_and {G β : Type} {RG : G → Type} {c : G → Bool} {p : Prog G RG β} {w : ℕ} {P P' : β → Prop}
    (u : Law.Spends c p w fun y _ => P y) (l : Leaves P' p) : Law.Spends c p w fun y _ => P y ∧ P' y := by
  induction p generalizing w with
  | ret y => exact ⟨u, l⟩
  | draw q f ih => exact fun b hb => ih b (u b hb) (l b)
  | ask y f ih => exact ⟨u.1, fun r => ih r (u.2 r) (l r)⟩
theorem counted_grow {data : L.σ → T} {ans} {fits : ℕ → T → Prop} {Inv : L.σ → Prop} {w : ℕ} (J : L.σ → ℕ → Prop)
    (st : L.Steps o (Sum.elim o' fun _ => true) Inv w) (j0 : ∀ i, Leaves (fun y => J y.2 0) (L.first i))
    (js : ∀ x s k, ¬ o x → J s k → Leaves (fun y => J y.2 (k + 1)) (L.host x s))
    (jf : ∀ s k N, k ≤ N → Inv s → J s k → fits N (data s)) (A : I → Prog Q R α) (N : ℕ) (i : I') (hA : Sends o A N) :
    (L.wrap (fits N) ans data i).Counted o o' A (w * (N + 2)) := by
  have own (p : Prog Q R α) : ∀ s r k n, Law.Calls (!o ·) p r → k + r ≤ N → Inv s → J s k → w * (r + 1) ≤ n →
      (L.wrap (fits N) ans data i).Own o (Sum.elim o' fun _ => true) p s n := by
    induction p with
    | ret a => exact fun s r k n _ l hs hj hn => ⟨jf s k N (by omega) hs hj, Law.calls_mono (st.last a s hs) (by nlinarith)⟩
    | draw q f ih => exact fun s r k n h l hs hj hn b hb => ih b s r k n (h b hb) l hs hj hn
    | ask x f ih =>
      intro s r k n h l hs hj hn
      by_cases hx : o x
      · refine (if_pos hx).mpr ⟨jf s k N (by omega) hs hj, fun v => ih v s r k n ?_ l hs hj hn⟩
        simpa [hx] using h.2 v
      · have h1 : 1 ≤ r := by simpa [hx] using h.1
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        refine (if_neg hx).mpr (Made.spends_up (spends_and (st.host x s hx hs) (js x s k hx hj)) (by nlinarith)
          fun y m hy lm => ih y.1 y.2 r (k + 1) m (by simpa [hx] using h.2 y.1) (by omega) hy.1 hy.2 ?_)
        rw [Nat.mul_add w (r + 1) 1] at hn; omega
  exact Made.spends_up (spends_and (st.first i) (j0 i)) (by nlinarith) fun y m hy l =>
    own _ y.2 N 0 m (hA y.1) (by omega) hy.1 hy.2 (by rw [Nat.mul_add w N 2] at l; rw [Nat.mul_add]; omega)
end
end Refine.Nilas.Seeded
