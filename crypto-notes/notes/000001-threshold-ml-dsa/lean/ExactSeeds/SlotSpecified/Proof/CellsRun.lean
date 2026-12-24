import ExactSeeds.SlotSpecified.Proof.CellsFront
import ExactSeeds.SlotBatch.Proof.Joined.WholeCells
import ExactSeeds.SlotBatch.Proof.Joined.WholeBackShared
/-! # The run on one table of answers is the run on answers for each key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Cells
open Classical Finset Function Common Suite
open Joined.Proof.Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call)
open SeedEngine.Specified (Lots Sizes)
open SeedEngine.Setup.Setting (Serves)
open Joined.Proof.Whole.Cells (Sim engine)
open Joined.Proof.Whole.Back (only_inv only_abs Active engine_salt start_salt)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) {V : P.Simulator B RB}
  (H : Bytes → Out) (C : Finset G.H) (ω : Lots Z.Y₀) (g : Z.top.long.Streams) (r : Hid Z)

/-- A call under a key on fixed answers makes no call. -/
theorem onStore_closed {Q σ : Type} {R : Q → Type} (h : (c : Q) → σ → PMF (R c × σ)) {kid : S.Kid}
    (v : (l : Z.Label (mat kid)) → Z.Short _ l) (key x w) (e : σ) : lawWith h (onStore Z H C kid (fun _ l => pure (v l)) key x w) e =
      (LowerBounds.Exact.law (onStore Z H C kid (fun _ l => pure (v l)) key x w)).map (·, e) := by
  let K : (c : Ask Z kid) → Tab (Z.Y (mat kid)).Ans → PMF (c.Ans × Tab (Z.Y (mat kid)).Ans)
    | .inl y, t => ro (Z.Y _).law y t
    | .inr y, t => .pure (v y.2, t)
  have one {Q σ : Type} {R : Q → Type} (h : (c : Q) → σ → PMF (R c × σ)) (e : σ) :
      lawWith h (onStore Z H C kid (fun _ l => pure (v l)) key x w) e =
        (lawWith K (tenant Z H C kid askHash askUnder key x w.1) w.2).map fun y => ((y.1.1, y.1.2, y.2), e) := by
    rw [onStore_free, lawWith_map, serve_via, lawWith_serve, ← lawWith_abs (h := K) (fun t => (t, e))]
    · simp only [PMF.map_comp]; rfl
    · rintro (y | y) t
      · have a : lawWith h (keeps (V := R) (Z.Y (mat kid)).law (.inr y) t) e = (ro (Z.Y _).law y t).map (·, e) :=
          SeedEngine.Setup.Proof.lawWith_fetch h (Z.Y _).law y t e
        simp only [K, serve_call, a, PMF.map_comp]
        rfl
      · simp only [K, via_pure, serve_pure, lawWith_pure, PMF.pure_map]
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, one, PMF.map_comp]
  rfl

variable (Z) in
abbrev Stores := (kid : S.Kid) → Store Z kid
variable (Z) in
/-- What runs under each key, with the named answers. -/
abbrev Rooms := (kid : S.Kid) → Store Z kid × Option (Z.low (mat kid)).short.Named
/-- All keys ask through set-up and layer. -/
def shared : (c : Below Z P B) → (Stores Z × Front Z V) × Sim S → PMF (c.Ans RB × (Stores Z × Front Z V) × Sim S)
  | .inl c, ((w, f), e) => (lawWith engine (through T F opens V ω g c f) e).map fun y => (y.1.1, (w, y.1.2), y.2)
  | .inr ⟨kid, key, x⟩, ((w, f), e) =>
    (lawWith engine ((onStore Z H C kid (streamed kid) key x (w kid)).serve (through T F opens V ω g) f) e).map
      fun y => (y.1.1.1, (update w kid y.1.1.2, y.1.2), y.2)
/-- Each key has answers of its own, which are drawn at the start. -/
def eager : (c : Below Z P B) → (Rooms Z × Front Z V) × Sim S → PMF (c.Ans RB × (Rooms Z × Front Z V) × Sim S)
  | .inl c, ((w, f), e) => (lawWith engine (through T F opens V ω g c f) e).map fun y => (y.1.1, (w, y.1.2), y.2)
  | .inr ⟨kid, key, x⟩, ((w, f), e) =>
    (LowerBounds.Exact.law (Cell.answer H C kid (f.told kid) key x ((w kid).1, r kid, (w kid).2))).map
      fun y => (y.1, (update w kid (y.2.1, y.2.2.2), f), e)
def bare (u : (Rooms Z × Front Z V) × Sim S) : (Stores Z × Front Z V) × Sim S := ((fun kid => (u.1.1 kid).1, u.1.2), u.2)

/-- The facts on the state between two calls. -/
structure Settled (m : S.Memory) (u : (Rooms Z × Front Z V) × Sim S) : Prop where
  firm : Firm u.1.2
  salted : ∀ j, u.2.1.2.1.1.1.salt j ≠ none → (u.1.2.gate.runs j).isSome
  active : ∀ i, Active m i → (u.1.2.gate.runs (S.holder i)).isSome
  sound : ∀ kid, Sound (u.1.1 kid).1.1
  blank : ∀ kid, (u.1.1 kid).1.1.1.known = none → (u.1.1 kid).2 = none
  named : ∀ kid, (u.1.1 kid).1.1.1.known ≠ none → u.1.2.notes.2.2.isSome ∧ (u.1.1 kid).2 = some fun _ => .inr (u.1.2.told kid)
/-- The call goes to set-up or engine and reads no stream. -/
def Plainly : Below Z P B → Prop
  | .inl c => ¬ Streams c
  | .inr _ => False

theorem settled_above {m : S.Memory} (c : Below Z P B) (u) (hc : Plainly c) (i : Settled m u) :
    ∀ y ∈ (eager (V := V) T F opens H C ω g r c u).support, Settled m y.2 := by
  rcases c with c | _
  swap
  · exact hc.elim
  obtain ⟨⟨w, f⟩, e⟩ := u
  intro y' hy'
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy'
  obtain ⟨firm, up, keep⟩ := lawWith_leaves (through_firm T F opens V ω g c f i.firm) e y hy
  have salt := only_inv (Inv := fun e' : Sim S => ∀ j, e'.1.2.1.1.1.salt j ≠ none → (f.gate.runs j).isSome) (h := engine) (fun x s hx a y hy j h => by
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact (engine_salt none 0 x s.1 j v hv h).elim (a j) (hx j)) (through_draws T F opens V ω g c f) i.salted y hy
  refine ⟨firm, fun j h => up j (salt j h), fun j h => up _ (i.active j h), i.sound, i.blank, fun kid h => ?_⟩
  obtain ⟨a, b⟩ := i.named kid h
  have k := keep a
  refine ⟨k ▸ a, b.trans ?_⟩
  show (some fun _ => Sum.inr (f.told kid)) = some fun _ => Sum.inr (y.1.2.told kid)
  unfold Front.told
  rw [k]
theorem only_atop (c : Act Z P B) (hc : ∀ kid x, c ≠ .under kid x) (m) : Only Plainly (atop RB C c m) := by
  obtain ⟨m, ⟨⟩⟩ := m
  cases c
  case under kid x => exact absurd rfl (hc kid x)
  case setup | admit | hash | draw | start => exact only_map (only_call id)
  case join | round =>
    simp only [atop, parties, host]
    split
    · exact only_map (only_call id)
    · trivial
  case verdict =>
    simp only [atop, parties, host]
    split
    · exact only_seq (only_call id) fun _ => only_seq (only_call id) fun a => by cases a <;> trivial
    · trivial
  case clock i n u =>
    simp only [atop, parties]
    cases (m.runs i)[n]?
    exacts [trivial, only_map (only_call id)]
theorem active_atop (c : Act Z P B) (hc : ∀ i x, c ≠ .start i x) (m : S.Memory) :
    Leaves (fun r => ∀ i, Active r.2.1 i → Active m i) (atop RB C c (m, ())) := by
  have shut (i) (n : ℕ) (y) (e : (m.runs i)[n]? = some y) {m' : S.Memory} (g) (r : m'.runs = update m.runs i g)
      (k : ∀ j, j ≠ i → m'.keys j = m.keys j) (j) (h : Active m' j) : Active m j := by
    by_cases c : j = i
    · exact c ▸ .inl fun z => by simp [z] at e
    · simpa only [Active, r, update_of_ne c, k j c] using h
  cases c
  case start i x => exact absurd rfl (hc i x)
  case setup | admit | hash => exact fun _ _ h => h
  case draw => exact fun a => by cases a <;> exact fun _ h => h
  case join | round =>
    simp only [atop, parties, host]
    split
    · rename_i e
      exact fun a => by cases a <;> first | exact fun _ h => h | exact shut _ _ _ e _ rfl fun _ _ => rfl
    · exact fun _ h => h
  case verdict =>
    simp only [atop, parties, host]
    split
    · rename_i e
      exact fun _ a => by
        cases a
        · exact shut _ _ _ e _ rfl fun _ _ => rfl
        · exact shut _ _ _ e _ rfl fun _ c => update_of_ne c _ _
    · exact fun _ h => h
  case clock => exact leaves_map.2 (leaves_all (fun _ _ h => h) _)
  case under =>
    simp only [atop, parties]
    split
    · exact fun _ _ h => h
    · exact fun _ h => h
theorem atop_under (kid : S.Kid) (x : Under Z (mat kid)) (m : S.Memory) : atop (P := P) RB C (.under kid x) (m, ()) = if x.Taken m C kid then
    (fun a => (some a, m, ())) <$> call (R := Below.Ans RB) (.inr ⟨kid, fun i => (m.keys i kid).getD 0, x⟩) else pure (none, m, ()) := by
  simp only [atop, parties]
  split <;> rfl
variable {C} in
theorem admitted {m : S.Memory} {u : (Rooms Z × Front Z V) × Sim S} (i : Settled m u) {kid : S.Kid} {x : Under Z (mat kid)}
    (t : x.Taken m C kid) : (∀ j ∈ whose x, (u.1.2.gate.runs (S.holder j)).isSome) ∧ (Fixes x → u.1.2.notes.2.2.isSome) := by
  have a (j) (h : m.keys j kid ≠ none) := i.active j (.inr ⟨kid, h⟩)
  cases x with
  | hash | oracle => exact ⟨nofun, nofun⟩
  | draw j | clock j => exact ⟨fun _ h => Option.some.inj h ▸ a j t, nofun⟩
  | ask y =>
    simp only [Under.Taken, Memory.Takes] at t
    cases e : y.party with
    | none => rw [e] at t; obtain ⟨j, -, h⟩ := t; exact ⟨fun _ h => by simp [whose, e] at h, fun _ => i.firm _ (a j h)⟩
    | some j =>
      rw [e] at t
      exact ⟨fun _ h => Option.some.inj (e.symm.trans h) ▸ a j t, fun _ => i.firm _ (a j t)⟩

/-- The named answers after a call. -/
def noted {kid : S.Kid} (told : Told Z (mat kid)) (w : Store Z kid × Option (Z.low (mat kid)).short.Named) :
    Under Z (mat kid) → Option (Z.low (mat kid)).short.Named
  | .ask (.fix ..) => if w.1.1.1.known = none then some (w.2.getD fun _ => .inr told) else w.2
  | _ => w.2
theorem answer_eq {Q : Type} {R : Q → Type} (kid : S.Kid) (told key x) (w : Store Z kid × Option (Z.low (mat kid)).short.Named) (v) :
    Cell.answer (R := R) H C kid told key x (w.1, v, w.2) = (fun y => (y.1, y.2, v, noted told w x)) <$>
      onStore Z H C kid (fun _ l => pure (answers v w.2 l)) key x w.1 := by
  rcases x with _ | _ | _ | y | _
  case ask => cases y <;> rfl
  all_goals rfl
theorem noted_other {kid : S.Kid} (told : Told Z (mat kid)) (w) {x} (n : ¬ Fixes x) : noted told w x = w.2 := by
  rcases x with _ | _ | _ | y | _
  case ask => cases y <;> first | rfl | exact absurd trivial n
  all_goals rfl
theorem noted_fix {kid : S.Kid} (told : Told Z (mat kid)) (w) {x} (n : Fixes x) :
    noted told w x = if w.1.1.1.known = none then some (w.2.getD fun _ => .inr told) else w.2 := by
  rcases x with _ | _ | _ | y | _
  case ask => cases y <;> first | rfl | exact n.elim
  all_goals exact n.elim

theorem settled_step (c : Act Z P B) (u : (S.Memory × Unit) × (Rooms Z × Front Z V) × Sim S) (i : Settled u.1.1 u.2) :
    ∀ y ∈ (under (eager T F opens H C ω g r) (atop RB C) c u).support, Settled y.2.1.1 y.2.2 := by
  obtain ⟨⟨m, ⟨⟩⟩, ⟨w, f⟩, e⟩ := u
  intro y' hy'
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy'
  by_cases h₁ : ∃ kid x, c = .under kid x
  · obtain ⟨kid, x, rfl⟩ := h₁
    rw [atop_under] at hy
    split at hy
    swap
    · obtain rfl := mem_lawWith_pure.1 hy; exact i
    rename_i t
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    rw [answer_eq] at hb
    have l : Leaves (fun y => Sound y.2.1 ∧ (y.2.1.1.known = (w kid).1.1.1.known ∨ Fixes x ∧ (w kid).1.1.1.known = none) ∧
        (Fixes x → y.2.1.1.known ≠ none)) (onStore (Q := Empty) (R := fun _ => Unit) Z H C kid
          (fun _ l => pure (answers (r kid) (w kid).2 l)) (fun i => (m.keys i kid).getD 0) x (w kid).1) := by
      rw [onStore_free]
      exact leaves_map.2 (leaves_serve_result (Joined.Proof.Guess.leaves_via (tenant_fine (ad := fun _ => True) (i.sound kid)
        fun _ _ => trivial).2 _) _ _)
    obtain ⟨s, k, n⟩ := Joined.Proof.Guess.law_leaves (P := fun y : x.Ans × Cell Z kid =>
      (Sound y.2.1.1 ∧ y.2.2.2 = noted (f.told kid) (w kid) x) ∧ (y.2.1.1.1.known = (w kid).1.1.1.known ∨
        Fixes x ∧ (w kid).1.1.1.known = none) ∧ (Fixes x → y.2.1.1.1.known ≠ none))
      (leaves_map.2 (leaves_mono l fun y h => ⟨⟨h.1, rfl⟩, h.2⟩)) b hb
    refine ⟨i.firm, i.salted, i.active, fun kid' => ?_, fun kid' => ?_, fun kid' => ?_⟩ <;> by_cases q : kid' = kid
    · subst q; simpa only [update_self] using s.1
    · simpa only [update_of_ne q] using i.sound kid'
    · subst q
      simp only [update_self]
      intro h
      have nf : ¬ Fixes x := fun a => n a h
      rw [s.2, noted_other _ _ nf]
      exact i.blank _ ((k.resolve_right fun a => nf a.1).symm.trans h)
    · simpa only [update_of_ne q] using i.blank kid'
    · subst q
      simp only [update_self]
      intro h
      rw [s.2]
      by_cases k₀ : (w kid').1.1.1.known = none
      · have fx : Fixes x := (k.resolve_left fun a => h (a.trans k₀)).1
        rw [noted_fix _ _ fx, if_pos k₀, show (w kid').2 = none from i.blank _ k₀]
        exact ⟨(admitted i t).2 fx, rfl⟩
      · by_cases fx : Fixes x
        · rw [noted_fix _ _ fx, if_neg k₀]; exact i.named _ k₀
        · rw [noted_other _ _ fx]; exact i.named _ k₀
    · simpa only [update_of_ne q] using i.named kid'
  have low := only_inv (settled_above T F opens H C ω g r (m := m)) (only_atop C c (fun kid x e => h₁ ⟨kid, x, e⟩) (m, ())) i y hy
  refine ⟨low.firm, low.salted, fun j h => ?_, low.sound, low.blank, low.named⟩
  by_cases h₂ : ∃ i x, c = .start i x
  swap
  · exact low.active j (lawWith_leaves (active_atop C c (fun i x e => h₂ ⟨i, x, e⟩) m) _ y hy j h)
  obtain ⟨j', x, rfl⟩ := h₂
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨k, ek, hk⟩ := through_start T F opens V ω g (S.holder j') x f
  rw [lawWith_call, eager, ek, lawWith_map, lawWith_call, PMF.map_comp] at ha
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  show ((k _).gate.runs _).isSome
  rw [(hk _).1]
  rcases v with ⟨_ | ⟨rid, macs⟩, e'⟩
  · exact i.active j h
  · by_cases c : j = j'
    · subst c
      exact i.salted _ ((start_salt none 0 _ x () e.1 _ hv).1 (Option.some_ne_none _))
    · exact i.active j (by simpa only [Active, Function.comp, update_of_ne c] using h)

theorem same_step {z : Sizes} (fits : Z.Fits S.K.expandA C z) (c : Act Z P B)
    (u : (S.Memory × Unit) × (Rooms Z × Front Z V) × Sim S) (i : Settled u.1.1 u.2) :
    (under (eager T F opens H C ω g r) (atop RB C) c u).map (fun y => (y.1, y.2.1, bare y.2.2)) =
      under (shared T F opens H C ω (patch g r)) (atop RB C) c (u.1, bare u.2) := by
  obtain ⟨⟨m, ⟨⟩⟩, ⟨w, f⟩, e⟩ := u
  suffices h : (lawWith (eager T F opens H C ω g r) (atop RB C c (m, ())) ((w, f), e)).map (fun y => (y.1, bare y.2)) =
      lawWith (shared T F opens H C ω (patch g r)) (atop RB C c (m, ())) (bare ((w, f), e)) by
    simp only [under, ← h, PMF.map_comp]; rfl
  by_cases h₁ : ∃ kid x, c = .under kid x
  swap
  · refine only_abs bare (Inv := fun _ => True) (fun x s hx _ => ?_) (fun _ _ _ _ _ _ => trivial)
      (only_atop C c (fun kid x e => h₁ ⟨kid, x, e⟩) (m, ())) trivial
    rcases x with x | _
    swap
    · exact hx.elim
    obtain ⟨⟨w, f⟩, e⟩ := s
    simp only [eager, shared, bare, through_patch T F opens V ω g r hx, PMF.map_comp]
    rfl
  obtain ⟨kid, x, rfl⟩ := h₁
  rw [atop_under]
  split
  swap
  · exact PMF.pure_map _ _
  rename_i t
  have step := store_step (H := H) T F opens ω g fits r (f := f) (known := (w kid).2) (key := fun i => (m.keys i kid).getD 0) (x := x)
    (i.sound kid) (fun k => (i.named kid k).2) (admitted i t).1
  simp only [lawWith_map, lawWith_call, eager, shared, bare, step, answer_eq, onStore_closed, Joined.Proof.Whole.Store.law_map,
    PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  have : (fun kid' => (update w kid (y.2, noted (f.told kid) (w kid) x) kid').1) = update (fun kid' => (w kid').1) kid y.2 := by
    funext kid'
    by_cases q : kid' = kid
    · subst q; simp only [update_self]
    · simp only [update_of_ne q]
  simp only [Function.comp, this]
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Cells
