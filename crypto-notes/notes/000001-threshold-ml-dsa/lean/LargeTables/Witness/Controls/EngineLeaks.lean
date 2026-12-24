import LargeTables.Witness.Controls.EngineOne

/-! # Controls for the engine: a message shows a hidden value

In each control the environment stores the value 1 or gives the private value 1, and reads it from the first two messages. The simulator has 0 there. -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting LargeTables.Proof

/-- The stored points. -/
def one₁ : (ρ : G₁.Rg) → G₁.Wire ρ → G₁.P ρ := fun _ x => if x = false then 1 else 0
theorem put_new {G : Setting} {ρ : G.Rg} {l : G.Stored ρ} {y} (h : (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ l) - 1) y) :
    Store.put (G := G) (fun _ _ => none) ρ l y ρ l = some y := by rw [Store.put, if_pos ⟨rfl, h⟩, update_self, update_self]
theorem stored_one : Store.put (G := G₁) (fun _ _ => none) () () 1 () () = some 1 := put_new ⟨1, by simp, by simp⟩
theorem refute {Ok : (G : Setting) → G.Program → Finset G.H → ℝ → Prop} {role shape reads draft list entry} (plain : role = .kept 2 ∨ ∃ g, role = .chosen g)
    (ok : Ok G₁ (prog role shape reads draft list entry) ∅ (1 / Common.q ^ 11)) (priv : Fq) (E : Set (G₁.Sent × G₁.Sent))
    (yes : ∀ t rid, both (prog role shape reads draft list entry) 0 t rid priv one₁ ∈ E) (no : ∀ t rid, both (prog role shape reads draft list entry) 0 t rid 0 0 ∉ E) :
    ¬ RealizesUnder Ok := fun h => by
  set P := prog role shape reads draft list entry
  have g (ρ x) : P.given 0 (Store.put (G := G₁) (fun _ _ => none) () () 1) (fun _ _ _ => none) ρ x = some (one₁ ρ x) := by
    cases x
    · exact (if_pos rfl).trans (congrArg (Option.map (· 0)) stored_one)
    · rcases plain with rfl | ⟨_, rfl⟩ <;> rfl
  have := h G₁ ∅ ∅ (fun a => some ⟨P, fun _ => a⟩) _ ok₁ subset_rfl rfl (fun _ _ e => by cases e; exact ok) (by norm_num [Common.q]) _
    (peek (Classical.arbitrary _) () () 1 0 id priv) _ (peek_bound ..)
  refine absurd ((one_le_statDist (E := E) (fun m hm => ?_) (Set.disjoint_left.2 fun m hm => ?_)).trans (this.trans (bound_small (by norm_num)))) (by norm_num)
  · obtain ⟨t, rid, rfl⟩ := peek_real (P := P) le_rfl (fun _ => rfl) (by simp [g]) hm
    simpa only [g, Option.getD_some] using yes t rid
  · obtain ⟨t, rid, rfl⟩ := peek_ideal (P := P) le_rfl (fun _ => rfl) (by simp [g]) hm
    exact no t rid
theorem zero_ne : (0 : Fq) ≠ 1 := have := q_prime; zero_ne_one
/-- The values in a message of places. -/
def valuesOf : G₁.Sent → Bool → Fq | .places _ _ a _ => a () | _ => 0
theorem weight_one : Setting.weight (G := G₁) () 0 0 = 1 := by simp [Setting.weight, Points.weight]
/-- The value v in the message of round 2: its terms on the points, less the draft of the mask. -/
theorem valuesOf_both {shape reads draft list entry} (t rid priv given) {v l} (e : reads v = some l) :
    let P := prog (.kept 2) shape reads draft list entry; let d := draft (t.deal rid, priv)
    valuesOf (both P 0 t rid priv given).2 v = (l.map fun u => u.1 * K.out (Setting.weight (G := G₁) () 0 u.2.1.1 * Form.at [u.2.2] (P.points 0 d given 0)) u.2.1.2).sum -
      d.1 () (.prog true) := by
  have z : (univ : Finset G₁.H).erase 0 = ∅ := by decide
  simp [valuesOf, both, Live.message, prog, Program.valued, e, Program.round, padded, z, Live.drafts, Live.points, weight_one, residueRing]
theorem at_term (x : Bool) (y : G₁.Pts) : Form.at [(term x).2.2] y = y () (.prog x) := by simp [term, Form.at, Term.factors, Line.at]
theorem linear_terms {reads : Bool → Option (List _)} (h : ∀ v l, reads v = some l → ∀ t ∈ l, t = unit ∨ ∃ x, t = term x) : Linear reads := fun v l e t m => by
  rcases h v l e t m with rfl | ⟨x, rfl⟩ <;> exact ⟨_, rfl⟩
/-- One value, which copies the stored wire. -/
def copy : Bool → Option (List (G₁.V () × G₁.Pos () × G₁.Term ())) | false => some [term false] | true => none
theorem laid_copy {role shape draft list} : (prog role shape copy draft list).Laid () :=
  laid_prog (linear_terms fun v l e t m => by cases v <;> cases e; exact .inr ⟨_, List.mem_singleton.1 m⟩) rfl
theorem reads_stored {shape reads draft list entry} : (prog (.kept 2) shape reads draft list entry).Reads 2 {0} (term false).2.2 := by
  simp [Program.Reads, term, prog, Program.round]
theorem good_copy {draft list} : (prog (.kept 2) ⟨univ, 0⟩ copy draft list).Good := (goodBut_iff _).1 <| goodBut_prog rfl (fun v l e => by
  cases v <;> cases e
  refine ⟨rfl, mem_univ _, (Ring.mem_whole _).2 (by simp), fun v' u' h _ => ?_, fun t m => by cases List.mem_singleton.1 m; exact reads_stored, nofun⟩
  cases v' <;> cases h; exact (if_pos rfl).symm) laid_copy
theorem shows_copy {shape draft list entry} (t rid priv given) : valuesOf (both (prog (.kept 2) shape copy draft list entry) 0 t rid priv given).2 false =
    given () false - (draft (t.deal rid, priv)).1 () (.prog true) := by
  rw [valuesOf_both t rid priv given (v := false) rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, at_term]
  simp [term, weight_one, residueRing, Program.points, prog]

/-- **Control.** Without the property Shifts the claim is false. On the supply of zeros, a program that meets all rules shows a stored value. -/
theorem needs_shifts : ¬ RealizesUnder fun _ P _ η => P.Good ∧ P.load ≤ η :=
  refute (draft := 0) (list := 0) (.inl rfl) ⟨good_copy, load_prog ..⟩ 0 {m | valuesOf m.2 false = 1} (fun t rid => by simp [shows_copy, one₁])
    fun t rid => by simp [shows_copy, zero_ne]
/-- **Control.** The clause on lists in Shifts is needed. If drafts move as they should and a list holds the chosen value, the first message shows it. -/
theorem needs_quiet_lists : ¬ RealizesUnder fun _ P C' η => P.Good ∧ ({ P with list := 0 } : Program _).Shifts C' ∧ P.load ≤ η :=
  refute (role := .chosen fun _ => .mk' (fun a _ => a) fun _ _ => rfl) (shape := ⟨univ, 0⟩) (reads := fun _ => none) (draft := reading fun _ => False)
    (list := .snd _ _) (entry := fun _ _ => 2) (.inr ⟨_, rfl⟩) ⟨
      { depth := le_rfl
        wires ρ x := by cases x <;> exact ⟨by simp [prog], fun _ => mem_univ _, by simp [prog, Ring.mem_whole]⟩
        values _ _ _ h := by cases h
        covers _ t := t.elim
        lifts _ l := l.elim
        checks ρ _ := ⟨by simp [prog], le_rfl, by simp [prog], ⟨by simp [prog], by simp [prog], by simp [prog], rfl, rfl, fun y z i t h => by
          cases z with
          | value v => simp [Program.row, prog] at h
          | guard x g =>
            rw [Program.row, if_pos (.inr (by cases x <;> first | rfl | (rename_i x; first | exact x.elim | (cases x <;> rfl))))] at h; simp at h
          | square l _ => exact l.elim
          | inverse l _ => exact l.elim
          | bits _ l _ _ => exact l.elim
          | further e => exact e.elim⟩, separates_prog ..⟩
        further _ e := e.elim }, shifts_prog (role := .chosen fun _ => .mk' (fun a _ => a) fun _ _ => rfl) (shape := ⟨univ, 0⟩) (reads := fun _ => none) (entry := fun _ _ => 2) (Z := fun _ => False) fun _ => False.elim, load_prog ..⟩
    1 {m | ∃ a, m.1 = .deal a 1} (fun t rid => ⟨_, rfl⟩) fun t rid ⟨a, e⟩ => zero_ne (Sent.deal.inj e).2

/-! ## A rule on values is dropped -/
section Rules
variable {G : Setting} (P : G.Program) (ρ : G.Rg) (v : G.Value ρ) (u : G.Kept ρ)
/-- ValueOk, where the unit need not lie in the domain. -/
def NoRoom : Prop := let r := P.round u.wire
  P.role ρ u.wire = .kept r ∧ u.pos.1 ∈ (P.shape ρ u.wire).used ∧
  (∀ v' u', P.value ρ v' = some u' → u'.wire = u.wire → (G.kind ρ).out (u.unit u'.pos.1) u'.pos.2 = if v' = v then 1 else 0) ∧
  (∀ t ∈ P.reads u.how, P.Reads r {t.2.1.1} t.2.2) ∧ ∀ l, u.how = .elements l → ∀ t ∈ l, ∃ φ, P.cover ρ t.2.2 = some (r, φ)
/-- ValueOk, where a unit may move other values too. -/
def OneMask : Prop := let r := P.round u.wire
  P.role ρ u.wire = .kept r ∧ u.pos.1 ∈ (P.shape ρ u.wire).used ∧ u.unit ∈ (P.shape ρ u.wire).domain ∧ (G.kind ρ).out (u.unit u.pos.1) u.pos.2 = 1 ∧
  (∀ t ∈ P.reads u.how, P.Reads r {t.2.1.1} t.2.2) ∧ ∀ l, u.how = .elements l → ∀ t ∈ l, ∃ φ, P.cover ρ t.2.2 = some (r, φ)
/-- ValueOk, where a form may read wires of its own round. -/
def OwnRound : Prop := let r := P.round u.wire
  P.role ρ u.wire = .kept r ∧ u.pos.1 ∈ (P.shape ρ u.wire).used ∧ u.unit ∈ (P.shape ρ u.wire).domain ∧
  (∀ v' u', P.value ρ v' = some u' → u'.wire = u.wire → (G.kind ρ).out (u.unit u'.pos.1) u'.pos.2 = if v' = v then 1 else 0) ∧
  (∀ t ∈ P.reads u.how, P.Reads (r + 1) {t.2.1.1} t.2.2) ∧ ∀ l, u.how = .elements l → ∀ t ∈ l, ∃ φ, P.cover ρ t.2.2 = some (r, φ)
end Rules

/-- **Control.** A value needs room for its mask. If the domain of its wire is zero, so is the mask, and the message shows the value. -/
theorem needs_mask : ¬ RealizesUnder fun _ P C' η => GoodBut P (NoRoom P) P.Laid ∧ P.Shifts C' ∧ P.load ≤ η :=
  refute (shape := ⟨univ, 1⟩) (reads := copy) (draft := reading (· = .prog true)) (list := 0) (.inl rfl) ⟨goodBut_prog rfl (fun v l e => by
      cases v <;> cases e
      refine ⟨rfl, mem_univ _, fun v' u' h _ => ?_, fun t m => by cases List.mem_singleton.1 m; exact reads_stored, nofun⟩
      cases v' <;> cases h; exact (if_pos rfl).symm) laid_copy,
    shifts_prog (by
      rintro _ rfl
      refine ⟨rfl, fun m h => funext fun s => ?_⟩
      simpa [Ring.guarded, Program.held, prog, residueRing, Subsingleton.elim s 0] using h.2 (0, ⟨0, one_pos⟩)), load_prog ..⟩
    0 {m | valuesOf m.2 false = 1} (fun t rid => by simp [shows_copy, one₁, reading]) fun t rid => by simp [shows_copy, reading, zero_ne]
/-- Two values at one place of the mask: the copy, and zero. -/
def twoValues : Bool → Option (List (G₁.V () × G₁.Pos () × G₁.Term ())) | false => some [term false] | true => some []
/-- **Control.** A mask serves one value. If it serves two, the difference of the two terms shows the difference of the values. -/
theorem needs_own_mask : ¬ RealizesUnder fun _ P C' η => GoodBut P (fun ρ _ => OneMask P ρ) P.Laid ∧ P.Shifts C' ∧ P.load ≤ η := by
  have e (t rid priv given) : let m := (both (prog (.kept 2) ⟨univ, 0⟩ twoValues (reading fun _ => False) 0) 0 t rid priv given).2
      valuesOf m false - valuesOf m true = given () false := by
    simp only [valuesOf_both t rid priv given (reads := twoValues) (v := false) rfl, valuesOf_both t rid priv given (reads := twoValues) (v := true) rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, at_term]
    simp [term, weight_one, residueRing, Program.points, prog]
  exact refute (shape := ⟨univ, 0⟩) (reads := twoValues) (draft := reading fun _ => False) (list := 0) (.inl rfl) ⟨goodBut_prog rfl (fun v l e => by
      cases v <;> cases e
      exacts [⟨rfl, mem_univ _, (Ring.mem_whole _).2 (by simp), rfl, fun t m => by cases List.mem_singleton.1 m; exact reads_stored, nofun⟩,
        ⟨rfl, mem_univ _, (Ring.mem_whole _).2 (by simp), rfl, nofun, nofun⟩])
      (laid_prog (linear_terms fun v l e t m => by cases v <;> cases e; exacts [.inr ⟨_, List.mem_singleton.1 m⟩, nomatch m]) rfl),
    shifts_prog fun _ => False.elim, load_prog ..⟩ 0 {m | valuesOf m.2 false - valuesOf m.2 true = 1} (fun t rid => e ..) fun t rid h => zero_ne ((e ..).symm.trans h)
/-- A value that reads its own wire. -/
def own : Bool → Option (List (G₁.V () × G₁.Pos () × G₁.Term ())) | false => some [term false, term true] | true => none
/-- **Control.** A form reads wires of earlier rounds only. If it reads its own wire, the mask cancels, and the message shows the value. -/
theorem needs_earlier_rounds : ¬ RealizesUnder fun _ P C' η => GoodBut P (OwnRound P) P.Laid ∧ P.Shifts C' ∧ P.load ≤ η := by
  have e (t rid priv given) : valuesOf (both (prog (.kept 2) ⟨univ, 0⟩ own (reading fun _ => False) 0) 0 t rid priv given).2 false = given () false := by
    simp only [valuesOf_both t rid priv given (reads := own) (v := false) rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, at_term]
    simp [term, weight_one, residueRing, Program.points, prog]
  exact refute (shape := ⟨univ, 0⟩) (reads := own) (draft := reading fun _ => False) (list := 0) (.inl rfl) ⟨goodBut_prog rfl (fun v l e => by
      cases v <;> cases e
      refine ⟨rfl, mem_univ _, (Ring.mem_whole _).2 (by simp), fun v' u' h _ => ?_, fun t m => ?_, nofun⟩
      · cases v' <;> cases h; exact (if_pos rfl).symm
      · rcases List.mem_pair.1 m with rfl | rfl <;> simp [Program.Reads, term, prog, Program.round])
      (laid_prog (linear_terms fun v l e t m => by cases v <;> cases e; rcases List.mem_pair.1 m with rfl | rfl <;> exact .inr ⟨_, rfl⟩) rfl),
    shifts_prog fun _ => False.elim, load_prog ..⟩ 0 {m | valuesOf m.2 false = 1} (fun t rid => e ..) fun t rid h => zero_ne ((e ..).symm.trans h)

end LargeTables.Witness.Controls
