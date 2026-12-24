import Rime.Counted.Proof.Chain.Lat
import Rime.Counted.Proof.Chain.Ready
import Rime.Counted.Proof.Library.Tables.Grow
open Cost Cost.Circuit Rime.Counted.Library.Tables
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Cost.Circuit (keyBits viewCode viewSteps)
open Rime.Counted.Library.Tables (Tab Since)
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type} [_root_.Cost.Data α'] {E : Library} {δ : ℝ≥0∞} {c : ℕ → ℕ} {β b f o n n' k k' wk cm : ℕ} {M : Reduction}

theorem writes_node {φ ψ : Shape} {s s' : Val} (h : φ.Writes keyBits s.fst s'.fst k) (h' : ψ.Writes keyBits s.snd s'.snd n) :
    (Shape.node φ ψ).Writes keyBits s s' (k + n + 1) := ⟨k, by omega, h, (show n = k + n + 1 - k - 1 by omega) ▸ h'⟩
theorem writes_views : ∀ {φ : Shape} {s s' : Val} {n : ℕ}, φ.Writes keyBits s s' n → φ.Writes keyBits (Circuit.view φ s) (Circuit.view φ s') n
  | .node .., _, _, _, ⟨m, h, h1, h2⟩ => ⟨m, h, writes_views h1, writes_views h2⟩
  | .table .., _, _, _, h => h
  | .known _, _, _, _, _ | .cell .., _, _, _, _ => trivial
theorem holds_views {φ : Shape} {s : Val} (h : Circuit.Cells φ s) : (φ.fill (Circuit.view φ s)).Holds (Circuit.view φ s) :=
  (fill_view φ s).symm ▸ holds_view h
theorem run_views {φ : Shape} {g : Code} {t u : Val} (h : run E g t = pure (u, k)) :
    run E (.comp (viewCode φ) g) t = pure (Circuit.view φ u, k + viewSteps φ + 1) := by
  rw [run, h]; exact (congrArg (Prog.bind · _) (run_view E φ u)).trans rfl
def copied (r : ℕ) (t : Val) : ℕ := t.fst.nat * r
theorem table_writes {κ b r : ℕ} {t t' : Val} (h : Library.Tables.Tab κ b n t) (h' : Library.Tables.Tab κ b n' t') (s : Since κ t t') (l : b ≤ 2 ^ 64) (e : r = 4 * κ + b + 8) :
    ∃ m, (Shape.node nought (marked (.bits b))).Writes keyBits t t' (0 + m + 1) ∧ m + copied r t = copied r t' :=
  ⟨_, writes_node trivial (s.writes h h' l _), by rw [copied, copied, e, ← add_mul, Nat.sub_add_cancel s.1]⟩
theorem table_cells {κ b : ℕ} {t : Val} (h : Library.Tables.Tab κ b n t) : Circuit.Cells (.node nought (marked (.bits b))) t := ⟨trivial, (h.holds le_rfl (num 0)).2⟩
theorem copied_le {κ b r : ℕ} {t : Val} (h : Library.Tables.Tab κ b n t) : copied r t ≤ n * r := Nat.mul_le_mul_right r h.count
theorem none_tab {κ b : ℕ} : Library.Tables.Tab κ b 0 (num 0) := .empty rfl rfl

variable {d d' : Keygen.Data x.G} {u u' : Val}
theorem dataAt.tab (h : dataAt n d u) : Library.Tables.Tab 258 257 n (shownOf u) := by obtain ⟨t, rfl, h, -⟩ := h; exact h.1
theorem dataAt.view (h : dataAt n d u) : dataAt n d (Circuit.view dataForm u) := by
  obtain ⟨t, rfl, h, f⟩ := h; exact ⟨pair t.fst t.snd, rfl, h, f⟩
theorem data_cells (h : Library.Tables.Tab 258 257 n (shownOf u)) : Circuit.Cells dataForm u := ⟨trivial, trivial, trivial, table_cells h, trivial⟩
theorem data_writes (h : Library.Tables.Tab 258 257 n (shownOf u)) (h' : Library.Tables.Tab 258 257 n' (shownOf u')) (s : Since 258 (shownOf u) (shownOf u')) :
    ∃ m, dataForm.Writes keyBits u u' (m + 5) ∧ m + copied 1297 (shownOf u) = copied 1297 (shownOf u') := by
  obtain ⟨m, w, e⟩ := table_writes h h' s (by norm_num) (show 1297 = _ from rfl)
  exact ⟨m, (show 0 + (0 + (0 + (0 + m + 1 + 0 + 1) + 1) + 1) + 1 = m + 5 by omega) ▸
    writes_node (k := 0) trivial (writes_node (k := 0) trivial (writes_node (k := 0) trivial (writes_node (n := 0) w trivial))), e⟩
abbrev dataC : Code := .comp .fst (.comp .snd (.comp .snd .fst))
def prfSeen (t : Val) : Val := Circuit.view dataForm (dataOf t.fst)
def prfC : Code := .comp (viewCode dataForm) (.comp dataC .fst)
theorem run_prfC (t : Val) : ∃ k ≤ 41, run E prfC t = pure (prfSeen t, k) := ⟨_, by decide, run_views (k := 9) rfl⟩
theorem ops_le (h : work x.G (Share.work x.ρ) ≤ wk) : ops x ≤ 2 * wk * (x.N + 1) :=
  (Nat.mul_le_mul_right _ h).trans_eq (by ring)
theorem prf_sees {X : Chain x I' R' α'} {J S} {data : X.σ → Keygen.Data x.G} (hw : work x.G (Share.work x.ρ) ≤ wk)
    (c4 : 7 ≤ c 4) (c5 : 2 * wk * 1297 ≤ c 5) (c6 : 7 ≤ c 6) (h₁ : ∀ θ k s u, S θ k s u → ∃ i ≤ ops x, dataAt i (data s) (dataOf u))
    (h₂ : ∀ θ a, ∃ S', Rest E δ β M X θ (J θ) S' (sized b) f o 0 ∧ ∀ k s u, S' k s u ↔ S θ k s u ∧ Since 258 a (shownOf (dataOf u))) :
    Sees c E δ β M X J S b f o (fun t v => ∃ n, dataAt n (data t.1) v) any prfSeen dataForm fun t => copied 1297 (shownOf (dataOf t)) + 5 := by
  intro θ k s t P p hS _
  obtain ⟨i, hi, h⟩ := h₁ θ k s t hS
  obtain ⟨S', R, e⟩ := h₂ θ (shownOf (dataOf t))
  obtain ⟨m, w, em⟩ := data_writes (u := num 0) none_tab h.tab h.tab.2.2.2
  have a := (copied_le (r := 1297) h.tab).trans (Nat.mul_le_mul_right _ (hi.trans (ops_le hw)))
  have a' := Nat.mul_le_mul_right (x.N + 1) c5
  obtain rfl : m = copied 1297 (shownOf (dataOf t)) := by simpa [copied, shownOf, Val.fst, Val.snd, Val.nat] using em
  refine ⟨⟨i, h.view⟩, holds_views (data_cells h.tab), writes_view w, ?_, S', R, (e ..).2 ⟨hS, .refl ..⟩, fun k' s' t' g => ?_⟩
  · rw [Nat.mul_right_comm] at a; unfold room; dsimp only; omega
  obtain ⟨g, s⟩ := (e ..).1 g
  obtain ⟨_, -, h'⟩ := h₁ θ _ _ _ g
  obtain ⟨m, w, em⟩ := data_writes h.tab h'.tab s
  exact ⟨g, fun _ => ⟨_, writes_views w, by dsimp only; omega⟩⟩
theorem kem_sees {X : Chain x I' R' α'} {J S rI st} (U : Upper E δ β M X J S rI (sized b) f st o 0) (c4 : 2 ≤ c 4) (c6 : 2 ≤ c 6) :
    Sees c E δ β M X J S b f o (fun _ _ => True) any (fun _ => num 0) nought fun _ => 0 := fun θ k s t _ _ h _ =>
  ⟨trivial, rfl, trivial, c4.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)), _, U.rest θ, h,
    fun _ _ _ g => ⟨g, fun _ => ⟨0, trivial, c6⟩⟩⟩

def latParts (t : Val) : Val := tuple [dataOf t.fst.fst.fst, dataOf t.fst.fst, dataOf t, t.snd]
def latSeen (x : Caps) (t : Val) : Val := Circuit.view (latForm x) (latParts t)
def latC (x : Caps) : Code := .comp (viewCode (latForm x)) (.pair (.comp dataC (.comp .fst (.comp .fst .fst)))
  (.pair (.comp dataC (.comp .fst .fst)) (.pair dataC (.pair .snd (.num 0)))))
theorem run_latC (t : Val) : ∃ k ≤ 105, run E (latC x) t = pure (latSeen x t, k) := ⟨_, le_of_eq rfl, run_views (k := 37) rfl⟩
theorem size_latC : (latC x).size ≤ 105 := by simp only [latC, Code.size, size_view, Nat.size_zero]; exact le_of_eq rfl
theorem size_prfC : prfC.size ≤ 41 := by simp only [prfC, Code.size, size_view]; decide
def latHeld (x : Caps) (u : Val) : ℕ :=
  copied 1297 (shownOf (dataOf u.fst.fst)) + copied (1608 + cmBits x) (dataOf u.fst).snd + copied 34826 u.snd.snd.fst + 11
theorem lat_writes {n₁ n₂ n₃ m₁ m₂ m₃ : ℕ} {p p' : Val} (l : cmBits x ≤ 2 ^ 64) (h₁ : Library.Tables.Tab 258 257 n₁ (shownOf (dataOf u.fst.fst)))
    (h₂ : Library.Tables.Tab 400 (cmBits x) n₂ (dataOf u.fst).snd) (h₃ : Library.Tables.Tab (2 ^ 13) 2050 n₃ u.snd.snd.fst) (g₁ : Library.Tables.Tab 258 257 m₁ (shownOf (dataOf u'.fst.fst)))
    (g₂ : Library.Tables.Tab 400 (cmBits x) m₂ (dataOf u'.fst).snd) (g₃ : Library.Tables.Tab (2 ^ 13) 2050 m₃ u'.snd.snd.fst) (s : Grown u u') :
    ∃ m, (latForm x).Writes keyBits (latParts (pair u p)) (latParts (pair u' p')) m ∧ m + latHeld x u = latHeld x u' + 11 := by
  obtain ⟨a, w₁, e₁⟩ := data_writes h₁ g₁ s.1
  obtain ⟨b, w₂, e₂⟩ := table_writes (r := 1608 + cmBits x) h₂ g₂ s.2.1 l (by omega)
  obtain ⟨d, w₃, e₃⟩ := table_writes h₃ g₃ s.2.2 (by norm_num) (show 34826 = _ from rfl)
  exact ⟨_, writes_node w₁ (writes_node (writes_node (k := 0) trivial w₂) (writes_node (n := 0) w₃ trivial)), by unfold latHeld; omega⟩
theorem cm_le (row : x.ρ ∈ Rime.rows) : cmBits x ≤ 2 ^ 22 := (by decide : ∀ ρ ∈ Rime.rows, 8 * (64 + 192 * bits 1 * ρ.K) + 2 ≤ 2 ^ 22) _ row
theorem lat_text (row : x.ρ ∈ Rime.rows) : (latForm x).text ≤ 40 := by
  have one (w : ℕ) (l : w < 2 ^ 64) : (Shape.bits w).text ≤ 3 := by
    cases w <;> simp only [Shape.bits, Shape.text, Val.size, Nat.size_zero] <;> omega
  have := one 257 (by norm_num); have := one 2050 (by norm_num); have := one (cmBits x) (by have := cm_le row; omega)
  simp only [latForm, dataForm, cellsForm, setForm, Shape.text, Val.size, Nat.size_zero]; omega
theorem lat_sees {r j : ℕ} {L : Layer (Key × Mat) (Core.Call.Reply (t := .cells x.ρ.t)) (Bytes × Bytes) I' R' α'} {m : Merges x L.V} {core : L.σ → Core.State}
    {J S} (row : x.ρ ∈ Rime.rows) (hw : work x.G (Share.work x.ρ) ≤ wk) (hc : cmBits x ≤ cm) (c4 : 13 ≤ c 4)
    (c5 : 2 * wk * 1297 + 2 * (1608 + cm) ≤ c 5) (c6 : 13 ≤ c 6) (c7 : j * 34826 ≤ c 7)
    (h₁ : ∀ θ k s u, S θ k s u → Tables core (j * (x.W.qS * x.ρ.K)) s u)
    (h₂ : ∀ θ a, ∃ S', Rest E δ β M (merged x ((latChain x r).comp L) (m := two latM m)) θ (J θ) S' (sized b) f o 0 ∧
      ∀ k s u, S' k s u ↔ S θ k s u ∧ Grown a u) :
    Sees c E δ β M (merged x ((latChain x r).comp L) (m := two latM m)) J S b f o
      (fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 (core t.1.2) t.2) exact (latSeen x) (latForm x) (latHeld x) := by
  rintro θ k s t P _ hS rfl
  have l : cmBits x ≤ 2 ^ 64 := (cm_le row).trans (by norm_num)
  obtain ⟨⟨i₁, l₁, a₁⟩, ⟨i₂, l₂, a₂⟩, a₀, a₃⟩ := h₁ θ k s t hS
  obtain ⟨S', R, e⟩ := h₂ θ t
  obtain ⟨n, w, en⟩ := lat_writes (u := num 0) (p := num 0) (p' := code P) l none_tab none_tab none_tab a₁.tab a₂.2.1 a₃.1
    ⟨a₁.tab.2.2.2, a₂.2.1.2.2.2, a₃.1.2.2.2⟩
  obtain rfl : n = latHeld x t := by simpa [latHeld, copied, shownOf, dataOf, Val.fst, Val.snd, Val.nat] using en
  refine ⟨⟨i₁, i₂, _, _, Circuit.view (cellsForm x) (dataOf t.fst), Circuit.view setForm t.snd.snd.fst, a₁.view, a₂, a₀, a₃, rfl⟩,
    holds_views ⟨data_cells a₁.tab, ⟨trivial, table_cells a₂.2.1⟩, table_cells a₃.1, trivial⟩, writes_view w, ?_, S', R,
    (e ..).2 ⟨hS, .refl .., .refl .., .refl ..⟩, fun k' s' t' g => ?_⟩
  · have b₁ := (copied_le (r := 1297) a₁.tab).trans (Nat.mul_le_mul_right _ (l₁.trans (ops_le hw)))
    have b₂ := (copied_le (r := 1608 + cmBits x) a₂.2.1).trans (Nat.mul_le_mul l₂ (Nat.add_le_add_left hc _))
    have b₃ := copied_le (r := 34826) a₃.1
    have d₅ := Nat.mul_le_mul_right (x.N + 1) c5
    have d₇ := Nat.mul_le_mul_right (x.W.qS * x.ρ.K) c7
    rw [Nat.mul_right_comm] at b₁ b₃
    rw [show (2 * x.N + 2) * (1608 + cm) = 2 * (1608 + cm) * (x.N + 1) by ring] at b₂
    rw [add_mul] at d₅
    unfold room latHeld; omega
  obtain ⟨g, s⟩ := (e ..).1 g
  obtain ⟨⟨_, -, b₁⟩, ⟨_, -, b₂⟩, -, b₃⟩ := h₁ θ _ _ _ g
  refine ⟨g, fun p' => ?_⟩
  obtain ⟨n, w, en⟩ := lat_writes (p := code P) (p' := p') l a₁.tab a₂.2.1 a₃.1 b₁.tab b₂.2.1 b₃.1 s
  exact ⟨n, writes_views w, by omega⟩
end Rime.Counted
