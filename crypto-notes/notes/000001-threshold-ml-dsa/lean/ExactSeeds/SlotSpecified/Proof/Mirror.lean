import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.WholeMirror
/-! The worlds apart mirror the one in which all parties hold true points. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Joined.Proof.Guess (leaves_via law_leaves)
open Joined.Proof.Label (leaves_serve_result)
open Joined.Proof.Keys (truePoints coupled_support)
open Joined.Proof.Whole (Forged kidOf)
open Joined.Proof.Whole.Glass

namespace Mirror
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}
  {key key' : G.H → G.Wires}

/-- The party whose state a call may move. -/
def mover {A : Mat} : Under Z A → Option G.H
  | .draw i _ => some i
  | .ask x => x.party
  | _ => none
/-- The call names the known streams. -/
def Opens {A : Mat} : Under Z A → Prop
  | .ask (.fix ..) => True
  | _ => False
theorem opens_fix {A : Mat} {x : Under Z A} (n : Opens x) : ∃ a b c, x = .ask (.fix a b c) := by
  cases x with
  | ask y => cases y <;> first | exact ⟨_, _, _, rfl⟩ | exact n.elim
  | _ => exact n.elim
theorem opens_ask {A : Mat} (y : (S.J A).Ask) : Opens (Z := Z) (.ask y) ↔ Names (J := S.J A) (.inr y) := by
  cases y <;> rfl
/-- A call moves its party alone, or it names the known streams. -/
def Moves {A : Mat} (x : Under Z A) (st st' : (S.J A).State) : Prop :=
  (∀ j, mover x ≠ some j → st'.party j = st.party j) ∧ (st'.known = st.known ∨ (Opens x ∧ st.known = none)) ∧
    (Opens x → st'.known ≠ none)
/-- Before the streams are named nothing has happened. -/
def Closed (w : Lodger kid) : Prop := w.1.known = none → Unopened w.2.1 ∧ ∀ j, Blank (w.1.party j)

section Code
variable {Q : Type} {R : Q → Type} (hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z))
  (under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l))

theorem supplies_shut (salt) (c : Needs kid) (w : kid.J.E.Real × ((z : G.Hash) → Option z.Ans)) (e : earlyNeed c) (u : Unopened w.1) :
    Leaves (fun r => refusingNeed c r.1 ∧ Unopened r.2.1) (supplies Z kid hash under salt c w) := by
  obtain ⟨s, T⟩ := w
  have any {α : Type} (p : Prog Q R α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
  rcases c with (c | z) | ⟨i, l⟩
  · cases c with
    | hash z => exact leaves_map (leaves_via (asks_shut (.hash z) e u) _) fun r h => ⟨h.1, h.2 ▸ u⟩
    | start i x p => exact leaves_map (leaves_via (asks_shut (.start i x p) e u) _) fun r h => ⟨h.1, h.2 ▸ u⟩
    | draw j =>
      cases salt with
      | none => exact ⟨rfl, u⟩
      | some z =>
        have : SeedEngine.Specified.salted hash j z s = pure (none, s) := if_neg fun h => by simp [show s.known = none from u.1] at h
        simp only [supplies, Option.elim_some, this]
        exact ⟨rfl, u⟩
    | _ => exact e.elim
  · exact leaves_map (any _) fun _ _ => ⟨trivial, u⟩
  · exact leaves_map (any _) fun _ _ => ⟨trivial, u⟩

theorem tenant_moves (x : Under Z (mat kid)) {w : Lodger kid} (s : Closed w) :
    Leaves (fun r => Moves x w.1 r.2.1 ∧ Closed r.2) (tenant Z H C kid hash under key x w) := by
  have any {α : Type} (p : Prog Q R α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
  have run (y : kid.J.Ask) (salt) : Leaves (fun r : kid.J.Answer × Lodger kid => Frame (.inr y) w.1 r.2.1 ∧ Closed r.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (asking H C kid key (.inr y) w.1).serve (supplies Z kid hash under salt) w.2) := by
    have f := leaves_serve_result (asking_frame (H := H) (C := C) (key := key) (.inr y) w.1) (supplies Z kid hash under salt) w.2
    by_cases k : Names (J := kid.J) (.inr y) ∨ w.1.known ≠ none
    · refine leaves_map f fun r h => ⟨h, fun e => ?_⟩
      rcases k with n | k
      · exact absurd e (h.2.2 n)
      · exact absurd ((h.2.1.resolve_right fun c => k c.2).symm.trans e) k
    · obtain ⟨n, k⟩ := not_or.1 k
      have b := (asking_blank (H := H) (C := C) (key := key) n (s (not_not.1 k)).2).serve
        (I := fun v : kid.J.E.Real × ((z : G.Hash) → Option z.Ans) => Unopened v.1) (supplies_shut hash under salt) (s (not_not.1 k)).1
      exact leaves_map (Joined.Proof.Label.leaves_and f b) fun r h => ⟨h.1, fun _ => ⟨h.2.2, h.2.1⟩⟩
  have same {x : Under Z (mat kid)} (n : ¬ Opens x) : Moves x w.1 w.1 := ⟨fun _ _ => rfl, .inl rfl, (absurd · n)⟩
  cases x with
  | hash z => exact leaves_map (any _) fun _ _ => ⟨same id, s⟩
  | oracle z => exact leaves_map (any _) fun _ _ => ⟨same id, s⟩
  | clock i b u => exact leaves_map (any _) fun _ _ => ⟨same id, s⟩
  | draw i z => exact leaves_mono (run (.draw i) (some z)) fun _ h => h
  | ask y =>
    refine leaves_mono (run y none) fun _ h => ⟨⟨h.1.1, ?_, ?_⟩, h.2⟩ <;> rw [opens_ask]
    exacts [h.1.2.1, h.1.2.2]

theorem tenant_key {x : Under Z (mat kid)} {w : Lodger kid} (h : ∀ i ∈ mover x, key i = key' i ∨ Blank (w.1.party i)) :
    tenant Z H C kid hash under key x w = tenant Z H C kid hash under key' x w := by
  cases x with
  | draw i z => simp only [tenant, asking_key (H := H) (C := C) (kid := kid) (x := .inr (.draw i)) h]
  | ask y => simp only [tenant, asking_key (H := H) (C := C) (kid := kid) (x := .inr y) h]
  | _ => rfl
end Code

section Cell
variable {Q : Type} {R : Q → Type} {told : Told Z (mat kid)}
theorem answer_moves (x : Under Z (mat kid)) {w : Cell Z kid} (s : Closed w.1.1) :
    Leaves (fun r => Moves x w.1.1.1 r.2.1.1.1 ∧ Closed r.2.1.1) (Cell.answer (Q := Q) (R := R) H C kid told key x w) :=
  leaves_map (leaves_map (leaves_serve_result (tenant_moves _ _ x s) _ _) (P' := fun r => Moves x w.1.1.1 r.2.1.1 ∧ Closed r.2.1)
    fun _ h => h) fun _ h => h
theorem answer_key {x : Under Z (mat kid)} {w : Cell Z kid} (h : ∀ i ∈ mover x, key i = key' i ∨ Blank (w.1.1.1.party i)) :
    Cell.answer (Q := Q) (R := R) H C kid told key x w = Cell.answer H C kid told key' x w := by
  simp only [Cell.answer, onStore, tenant_key _ _ h]

variable {rid rid' : S.E.Dg} {rho : Rho} {t : Vec 6 Fq}
theorem supplies_eq (hash under salt) : supplies (Q := Q) (R := R) Z (rid, rho, t) hash under salt =
    supplies Z (rid', rho, t) hash under salt := by
  funext c ⟨s, T⟩
  rcases c with (c | z) | ⟨i, l⟩
  · cases c <;> rfl
  · rfl
  · rfl
theorem tenant_eq (hash under key x w) : tenant (Q := Q) (R := R) Z H C (rid, rho, t) hash under key x w =
    tenant Z H C (rid', rho, t) hash under key x w := by
  have a (y) : asking H C (rid, rho, t) key (.inr y) = asking H C (rid', rho, t) key (.inr y) := by cases y <;> rfl
  cases x with
  | draw i z => simp only [tenant, a, supplies_eq (rid := rid) (rid' := rid')]
  | ask y => simp only [tenant, a, supplies_eq (rid := rid) (rid' := rid')]
  | _ => rfl
theorem answer_eq (told key x w) : Cell.answer (Z := Z) (Q := Q) (R := R) H C (rid, rho, t) told key x w =
    Cell.answer H C (rid', rho, t) told key x w := by
  have e (under) (v) : onStore (Q := Q) (R := R) Z H C (rid, rho, t) under key x v = onStore Z H C (rid', rho, t) under key x v :=
    congrArg (fun p => _ <$> Prog.serve _ p _) (tenant_eq (rid := rid) (rid' := rid') _ _ key x v.1)
  unfold Cell.answer
  rw [e]
  cases x with
  | ask y => cases y <;> rfl
  | _ => rfl
end Cell

theorem pointed_other {A : Mat} {x : Under Z A} (n : ¬ Opens x) (st y y') : pointed st y y' x = y := by
  cases x with
  | ask a => cases a <;> first | rfl | exact absurd trivial n
  | _ => rfl
theorem allowed_mover {A : Mat} {Y D} {x : Under Z A} (a : Allowed Y D x) {i} (h : mover x = some i) : D i := by
  cases x with
  | draw j z => cases h; exact a.2
  | ask y => exact a.2 i h
  | _ => cases h
theorem start_closed {c : Cell Z kid} (h : c ∈ (Cell.start Z kid).support) : c.1 = Store.start Z kid := by
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rfl

/-- The facts on a world with the state st, the named points Y and y, and the parties D that have stored the key. -/
def Fine {A : Mat} (Y : Option (G.H → G.Wires)) (D : G.H → Prop) (st : (S.J A).State) (y : G.H → G.Wires) : Prop :=
  (st.known ≠ none → Y = some y) ∧ ∀ i, ¬ D i → (st.party i).mind.runs = []
theorem one_step {pts : (G.H → G.Wires) → G.H → G.Wires} {Y : Option (G.H → G.Wires)} {D : G.H → Prop} {y₀} {told : Told Z (mat kid)}
    {x : Under Z (mat kid)} (keys : ∀ y ∈ Y, ∀ i, D i → key i = pts y i) (al : Allowed Y D x) (c : Cell Z kid)
    (fine : Fine Y D c.1.1.1 y₀) (shut : Closed c.1.1) :
    Coupled (fun (r : x.Ans × Cell Z kid) (r' : x.Ans × Option (Cell Z kid) × (G.H → G.Wires)) =>
        r.1 = r'.1 ∧ some r.2 = r'.2.1 ∧ ∀ c ∈ r'.2.1, Fine Y D c.1.1.1 r'.2.2 ∧ Closed c.1.1) 1 0
      (LowerBounds.Exact.law (Cell.answer H C kid told key x c))
      ((LowerBounds.Exact.law (Cell.answer H C kid told (pts (pointed c.1.1.1 y₀ (Y.getD 0) x)) x c)).map
        fun r => (r.1, some r.2, pointed c.1.1.1 y₀ (Y.getD 0) x)) := by
  generalize hy' : pointed c.1.1.1 y₀ (Y.getD 0) x = y'
  have same : Cell.answer (Q := Empty) (R := fun _ => Unit) H C kid told key x c = Cell.answer H C kid told (pts y') x c :=
    answer_key fun i hi => by
      by_cases k : c.1.1.1.known = none
      · exact .inr ((shut k).2 i)
      · have n : ¬ Opens x := fun n => by obtain ⟨_, _, _, rfl⟩ := opens_fix n; exact nomatch hi
        rw [← hy', pointed_other n]
        exact .inl (keys y₀ (fine.1 k) i (allowed_mover al hi))
  rw [same]
  have := coupled_support (Coupled.refl _) (law_leaves (answer_moves (H := H) (C := C) (told := told) (key := pts y') x shut))
  intro F F' h1 hF
  rw [mean_map]
  refine this F _ h1 ?_
  rintro r _ ⟨⟨f, shut'⟩, rfl⟩
  refine hF _ _ ⟨rfl, rfl, fun c' hc => ?_⟩
  obtain rfl : r.2 = c' := Option.some.inj hc
  refine ⟨⟨fun k => ?_, fun i d => ?_⟩, shut'⟩
  · show Y = some y'
    by_cases k₀ : c.1.1.1.known = none
    · obtain ⟨_, _, _, rfl⟩ := opens_fix ((f.2.1.resolve_left fun e => k (e.trans k₀)).1)
      obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 al.1
      rw [← hy']; simp [pointed, k₀]
    · rw [← hy']
      by_cases n : Opens x
      · obtain ⟨_, _, _, rfl⟩ := opens_fix n
        simpa [pointed, k₀] using fine.1 k₀
      · rw [pointed_other n]; exact fine.1 k₀
  · rw [f.1 i fun h => d (allowed_mover al h)]
    exact fine.2 i d
theorem any_step {pts : (G.H → G.Wires) → G.H → G.Wires} {Y : Option (G.H → G.Wires)} {D : G.H → Prop} {y₀} {told : Told Z (mat kid)}
    {x : Under Z (mat kid)} (keys : ∀ y ∈ Y, ∀ i, D i → key i = pts y i) (al : Allowed Y D x) (w : Option (Cell Z kid))
    (ok : ∀ c ∈ w, Fine Y D c.1.1.1 y₀ ∧ Closed c.1.1) :
    Coupled (fun (r : x.Ans × Cell Z kid) (r' : x.Ans × Option (Cell Z kid) × (G.H → G.Wires)) =>
        r.1 = r'.1 ∧ some r.2 = r'.2.1 ∧ ∀ c ∈ r'.2.1, Fine Y D c.1.1.1 r'.2.2 ∧ Closed c.1.1) 1 0
      ((w.elim (Cell.start Z kid) pure).bind fun c => LowerBounds.Exact.law (Cell.answer H C kid told key x c))
      ((w.elim (Cell.start Z kid) pure).bind fun c =>
        (LowerBounds.Exact.law (Cell.answer H C kid told (pts (pointed c.1.1.1 y₀ (Y.getD 0) x)) x c)).map
          fun r => (r.1, some r.2, pointed c.1.1.1 y₀ (Y.getD 0) x)) := by
  have first : ∀ c ∈ (w.elim (Cell.start Z kid) pure).support, Fine Y D c.1.1.1 y₀ ∧ Closed c.1.1 := fun c hc => by
    cases w with
    | some c' => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hc; exact ok _ rfl
    | none =>
      rw [start_closed hc]
      exact ⟨⟨fun k => absurd rfl k, fun _ _ => rfl⟩, fun _ => ⟨⟨rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  have := (coupled_support (Coupled.refl _) first).bind fun c c' h => by
    obtain ⟨h, rfl⟩ := h
    exact one_step (H := H) (C := C) (told := told) keys al c h.1 h.2
  simpa only [one_mul, add_zero] using this

variable (Z H C) (cap : ℕ) (strong : Bool) (rho : Rho) (s : Pair)
/-- The two worlds stand side by side. -/
def mirror : Mirrors (cells Z C H cap strong) (cell Z C rho H cap strong s) s where
  Match _ Y D w u := w = u.1 ∧ ∀ c ∈ u.1, Fine Y D c.1.1.1 u.2 ∧ Closed c.1.1
  first _ := ⟨rfl, nofun⟩
  more _ Y Y' D D' w u m z d := ⟨m.1, fun c hc => ⟨⟨fun k => (z.resolve_left fun e => nomatch e.symm.trans ((m.2 c hc).1.1 k)).trans
    ((m.2 c hc).1.1 k), fun i h => (m.2 c hc).1.2 i fun e => h (d i e)⟩, (m.2 c hc).2⟩⟩
  step rid Y D w u told key x m keys al := by
    obtain ⟨o, y₀⟩ := u
    obtain ⟨e, ok⟩ := m
    dsimp only at e ok
    subst e
    have e : (cells Z C H cap strong).answer (rid, rho, image (S.K.expandA rho) s) told key x =
        fun c => LowerBounds.Exact.law (Cell.answer H C (kidOf S rho s) told key x c) :=
      funext fun c => congrArg LowerBounds.Exact.law (answer_eq told key x c)
    rw [e]
    exact any_step (H := H) (C := C) (kid := kidOf S rho s) (pts := truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s) keys al w ok
  wins rid y D w u key m σ ma keys won := by
    obtain ⟨o, y₀⟩ := u
    obtain ⟨rfl, ok⟩ := ma
    have won' : Forged H C cap strong (kidOf S rho s) key (w.elim (.start _) (·.1.1.1)) m σ := won
    refine forged_key (fun j h => ?_) won'
    cases w with
    | none => exact absurd rfl h
    | some c =>
      obtain ⟨fine, shut⟩ := ok c rfl
      have k : c.1.1.1.known ≠ none := fun k => h ((shut k).2 j).2.2
      have e : y = y₀ := Option.some.inj (fine.1 k)
      exact (e ▸ keys j (not_not.1 fun d => h (fine.2 j d))).symm
end Mirror

theorem cellsMirror : CellsMirror := fun _ _ _ Z H C cap strong rho s => ⟨Mirror.mirror Z H C cap strong rho s⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
