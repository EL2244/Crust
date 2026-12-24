import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Early
/-! # One path through a stack of layers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Dummy
open Classical Function Common
open Common (Layer)
variable {I I' Q Q' Z α α' β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The answers that a host may give. -/
abbrev Gives (R : Q → Type) (σ : Type) := (x : Q) → σ → R x × σ → Prop
/-- Some run of the program on the host ends in P. -/
def Can (h : Gives R σ) : Prog Q R α → σ → (α × σ → Prop) → Prop
  | .ret a, s, P => P (a, s)
  | .draw p k, s, P => ∃ b ∈ p.support, Can h (k b) s P
  | .ask x k, s, P => ∃ r, h x s r ∧ Can h (k r.1) r.2 P
def atop (h : Gives R' τ) (c : (x : Q) → σ → Prog Q' R' (R x × σ)) : Gives R (σ × τ) :=
  fun x u r => Can h (c x u.1) u.2 (· = ((r.1, r.2.1), r.2.2))
def beside (h : Gives R' τ) (g : (z : Z) → V z) : Gives (Two R' V) τ
  | .inl x => h x
  | .inr z => fun s r => r = (g z, s)
def fixed (g : (z : Z) → V z) : Gives V Unit := fun z _ r => r = (g z, ())
variable {h : Gives R σ} {p : Prog Q R α} {s : σ} {P P' : α × σ → Prop}
theorem Can.mono (a : Can h p s P) (l : ∀ r, P r → P' r) : Can h p s P' := by
  induction p generalizing s with
  | ret _ => exact l _ a
  | draw q k ih => exact let ⟨b, m, e⟩ := a; ⟨b, m, ih b e⟩
  | ask x k ih => exact let ⟨r, m, e⟩ := a; ⟨r, m, ih _ e⟩
theorem Can.bind {f : α → Prog Q R β} {P : β × σ → Prop} (a : Can h p s fun r => Can h (f r.1) r.2 P) : Can h (p >>= f) s P := by
  induction p generalizing s with
  | ret _ => exact a
  | draw q k ih => exact let ⟨b, m, e⟩ := a; ⟨b, m, ih b e⟩
  | ask x k ih => exact let ⟨r, m, e⟩ := a; ⟨r, m, ih _ e⟩
theorem Can.map {f : α → β} {P : β × σ → Prop} (a : Can h p s fun r => P (f r.1, r.2)) : Can h (f <$> p) s P := Can.bind a
theorem can_sample {q : PMF α} {k : α → Prog Q R β} {P} {b} (m : b ∈ q.support) (a : Can h (k b) s P) : Can h (sample q >>= k) s P := ⟨b, m, a⟩
theorem can_call {x : Q} {r} {P : R x × σ → Prop} (m : h x s r) (a : P r) : Can h (call x) s P := ⟨r, m, a⟩
variable {h' : Gives R' τ} {t : τ}
theorem Can.serve {c : (x : Q) → σ → Prog Q' R' (R x × σ)} {P : (α × σ) × τ → Prop}
    (a : Can (atop h' c) p (s, t) fun r => P ((r.1, r.2.1), r.2.2)) : Can h' (p.serve c s) t P := by
  induction p generalizing s t with
  | ret _ => exact a
  | draw q k ih => exact let ⟨b, m, e⟩ := a; ⟨b, m, ih b e⟩
  | ask x k ih => exact let ⟨r, m, e⟩ := a; Can.bind (Can.mono m fun _ q => q ▸ ih _ e)
theorem Can.via {c : (x : Q) → Prog Q' R' (R x)} {P : α × τ → Prop} (a : Can (fun x t r => Can h' (c x) t (· = r)) p t P) :
    Can h' (p.via c) t P := by
  induction p generalizing t with
  | ret _ => exact a
  | draw q k ih => exact let ⟨b, m, e⟩ := a; ⟨b, m, ih b e⟩
  | ask x k ih => exact let ⟨r, m, e⟩ := a; Can.bind (Can.mono m fun _ q => q ▸ ih _ e)
variable {g : (z : Z) → V z} {ν : (z : Z) → PMF (V z)}
theorem agree_update {T : Tab V} (agree : ∀ z v, T z = some v → v = g z) (z z' v) (e : update T z (some (g z)) z' = some v) : v = g z' := by
  by_cases same : z' = z
  · subst same; rw [update_self] at e; exact (Option.some.inj e).symm
  · rw [update_of_ne same] at e; exact agree _ _ e
theorem Can.kept (full : ∀ z, g z ∈ (ν z).support) {p : Prog (Q' ⊕ Z) (Two R' V) α} {P : α × τ → Prop} (a : Can (beside h' g) p t P)
    (T : Tab V) (agree : ∀ z v, T z = some v → v = g z) : Can h' (p.serve (keeps ν) T) t fun r => P (r.1.1, r.2) := by
  induction p generalizing t T with
  | ret _ => exact a
  | draw q k ih => exact let ⟨b, m, e⟩ := a; ⟨b, m, ih b e T agree⟩
  | ask x k ih =>
    obtain ⟨r, m, e⟩ := a
    rcases x with x | z
    · exact ⟨r, m, ih _ e T agree⟩
    obtain rfl : r = (g z, t) := m
    refine Can.bind ?_
    simp only [keeps]
    rcases q : T z with _ | v
    · exact ⟨g z, full z, ih _ e _ (agree_update agree z)⟩
    · obtain rfl := agree z v q
      exact ih _ e T agree
theorem Can.aside (full : ∀ z, g z ∈ (ν z).support) {p : Prog (Q' ⊕ Z) (Two R' V) α} {P : α × τ → Prop} (a : Can (beside h' g) p t P) :
    Can h' (aside ν p) t P := Can.map (a.kept full _ nofun)
/-- The layer L over the host, with g for its private oracles. -/
abbrev laid (h' : Gives R' τ) (L : Layer I R α I' R' α') (g : (z : L.Z) → L.V z) : Gives R (L.σ × τ) := atop (beside h' g) L.host
theorem can_run {L : Layer I R α I' R' α'} {g : (z : L.Z) → L.V z} (full : ∀ z, g z ∈ (L.ν z).support) {X : I → Prog Q R α} {i} {P}
    (a : Can (beside h' g) (L.first i) t fun y => Can (laid h' L g) (X y.1.1) (y.1.2, y.2) fun r => Can (beside h' g) (L.last r.1 r.2.1) r.2.2 P) :
    Can h' (L.run X i) t P := Can.aside full (Can.bind (a.mono fun _ b => Can.bind (Can.serve b)))
theorem can_start {L : Layer I R α I' R' α'} {g : (z : L.Z) → L.V z} (full : ∀ z, g z ∈ (L.ν z).support) {X : I → Prog Q R α} {i} {P} (j s)
    (e : Can (beside h' g) (L.first i) t (· = ((j, s), t)))
    (a : Can (laid h' L g) (X j) (s, t) fun r => Can (beside h' g) (L.last r.1 r.2.1) r.2.2 P) : Can h' (L.run X i) t P :=
  can_run full (e.mono fun _ q => q ▸ a)
/-- An answer that is one call below, and an answer with no call. -/
theorem on_ask {L : Layer I R α I' R' α'} {g} {x s b s' t'} (y) (f : R' y → R x × L.σ) (a) (e : L.host x s = .ask (.inl y) fun r => .ret (f r))
    (q : f a = (b, s')) (m : h' y t (a, t')) : laid h' L g x (s, t) (b, s', t') := by
  unfold laid atop; rw [e]; exact ⟨_, m, congrArg (·, t') q⟩
theorem on_pure {L : Layer I R α I' R' α'} {g} {x s b s'} (e : L.host x s = pure (b, s')) : laid h' L g x (s, t) (b, s', t) := by
  unfold laid atop; rw [e]; rfl
/-- Some value of each private oracle. -/
def some' (ν : (z : Z) → PMF (V z)) (z : Z) : V z := (ν z).support_nonempty.some
theorem some_mem (z) : some' ν z ∈ (ν z).support := (ν z).support_nonempty.some_mem
/-- The layer with such values. -/
abbrev flatly (h' : Gives R' τ) (L : Layer I R α I' R' α') := laid h' L (some' L.ν)
/-- A path on fixed answers has a positive chance under random oracles. -/
theorem pos_of_can (full : ∀ z, g z ∈ (ν z).support) {p : Prog Z V Prop} (a : Can (fixed g) p () (·.1)) : 0 < (Env.random ν).Pr p := by
  have path {α : Type} (p : Prog Z V α) (P : α × Unit → Prop) (a : Can (fixed g) p () P) (T : Tab V) (agree : ∀ z v, T z = some v → v = g z) :
      ∃ r ∈ (lawWith (Env.random ν).answer p T).support, P (r.1, ()) := by
    induction p generalizing T with
    | ret b => exact ⟨(b, T), by simp [lawWith], a⟩
    | draw q k ih =>
      obtain ⟨b, m, e⟩ := a
      obtain ⟨r, m', e'⟩ := ih b e T agree
      exact ⟨r, (PMF.mem_support_bind_iff ..).2 ⟨b, m, m'⟩, e'⟩
    | ask z k ih =>
      obtain ⟨_, rfl, e⟩ := a
      obtain ⟨T', m, agree'⟩ : ∃ T', (g z, T') ∈ ((Env.random ν).answer z T).support ∧ ∀ z v, T' z = some v → v = g z := by
        simp only [Env.random]
        rcases q : T z with _ | v
        · exact ⟨update T z (some (g z)), (PMF.mem_support_map_iff ..).2 ⟨g z, full z, rfl⟩, agree_update agree z⟩
        · obtain rfl := agree z v q
          exact ⟨T, (PMF.mem_support_pure_iff ..).2 rfl, agree⟩
      obtain ⟨r, m', e'⟩ := ih _ e T' agree'
      exact ⟨r, (PMF.mem_support_bind_iff ..).2 ⟨_, m, m'⟩, e'⟩
  obtain ⟨r, m, e⟩ := path p _ a (fun _ => none) nofun
  refine ENNReal.toReal_pos (fun zero => ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_iff ..).1 ?_ zero
  exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => none, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_map_iff ..).2 ⟨r, m, eq_true e⟩⟩
end Graupel.Adaptive.Keygen.Control.Dummy
