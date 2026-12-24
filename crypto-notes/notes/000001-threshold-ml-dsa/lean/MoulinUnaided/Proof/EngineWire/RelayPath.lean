import MoulinUnaided.Witness.EngineWireRelay
import MoulinUnaided.Proof.EngineWitness.EnterMove
import Common.Tools.Law
import Common.Tools.Prog
/-! # Paths through programs, and through the real primitives -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf)

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- The program can end in `a` when `g` answers its calls. -/
inductive Path (g : (x : Q) → R x) : Prog Q R α → α → Prop
  | ret (a) : Path g (.ret a) a
  | draw {γ : Type} {μ : PMF γ} {k a} (b) : b ∈ μ.support → Path g (k b) a → Path g (.draw μ k) a
  | ask {x k a} : Path g (k (g x)) a → Path g (.ask x k) a
variable {g : (x : Q) → R x}
theorem Path.bind {p : Prog Q R α} {f : α → Prog Q R β} {a b} (h : Path g p a) (h' : Path g (f a) b) : Path g (p >>= f) b := by
  induction h with
  | ret a => exact h'
  | draw b hb _ ih => exact .draw b hb (ih h')
  | ask _ ih => exact .ask (ih h')
theorem Path.map {p : Prog Q R α} (f : α → β) {a} (h : Path g p a) : Path g (f <$> p) (f a) := h.bind (.ret _)
theorem Path.sample {μ : PMF α} {a} (h : a ∈ μ.support) : Path g (Common.sample μ) a := .draw a h (.ret a)
theorem Path.via {g' : (x : Q') → R' x} {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Path g' (h x) (g x)) {p : Prog Q R α} {a}
    (hp : Path g p a) : Path g' (p.via h) a := by
  induction hp with
  | ret a => exact .ret a
  | draw b hb _ ih => exact .draw b hb ih
  | ask _ ih => exact (hh _).bind ih
theorem Path.mem {p : Prog Empty Empty.elim α} {a} (hp : Path (fun x => x.elim) p a) (h) (s : σ) : (a, s) ∈ (lawWith h p s).support := by
  induction hp with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw b hb _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih⟩
  | @ask x => exact x.elim
theorem Path.mapM {ι : Type} {f : ι → Prog Q R β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, Path g (f x) (v x)) → Path g (l.mapM f) (l.map v)
  | [], _ => .ret _
  | x :: l, h => by
    rw [List.mapM_cons]
    exact (h x (by simp)).bind ((Path.mapM l fun y m => h y (by simp [m])).bind (.ret _))
end

variable {G : Setup} {α β : Type} (Γ : Suite G)
/-- The streams under the default key. -/
def flatStream (y : Input G (Digest G) (Name G)) : Γ.Tag × Dealt := Γ.F default (Γ.hashed y)
abbrev later (lay : Task G → Layout G) := (takes G).after lay
def oracle (lay : Task G → Layout G) : (x : (later lay).Z ⊕ Handle G × Input G (Digest G) (Name G)) → Two (later lay).V (fun _ => Γ.Tag × Dealt) x
  | .inl x => x.elim | .inr y => flatStream Γ y.2
variable {Γ}
theorem keyed {lay} {D : Open (later lay) Γ Prop} {a} (h : Path (oracle Γ lay) D a) : ∀ T : Handle G → Option Γ.K,
    (∀ x k, T x = some k → k = default) → ∃ T', Path (Q := Empty) (R := Empty.elim) (fun x => x.elim)
      ((toPrf (later lay) D).serve (underKeys Γ.F) T) (a, T') := by
  induction h with
  | ret a => exact fun T _ => ⟨T, .ret _⟩
  | draw b hb _ ih => exact fun T h => (ih T h).imp fun _ => .draw b hb
  | @ask x k a _ ih =>
    intro T h
    rcases x with x | y
    · exact x.elim
    rcases e : T y.1 with _ | key
    · obtain ⟨T', p⟩ := ih (@update _ _ (fun _ _ => propDecidable _) T y.1 (some default)) fun x k e' => by
        by_cases c : x = y.1
        · subst c; simpa using e'.symm
        · exact h x k (by simpa [c] using e')
      refine ⟨T', Path.bind (a := (flatStream Γ y.2, _)) ?_ p⟩
      simp only [underKeys, Channels.Suite.lookup, e]
      exact .draw default (PMF.mem_support_uniformOfFintype _) (.ret _)
    · obtain ⟨T', p⟩ := ih T h
      refine ⟨T', Path.bind (a := (flatStream Γ y.2, T)) ?_ p⟩
      simp only [underKeys, Channels.Suite.lookup, e, h _ _ e]
      exact .ret _
theorem chance_pos {ρ : Rules G} {L} {A : Attacker (takes G).face Γ Bool} (h : Path (oracle Γ ρ.lay) (openGame ρ L (later ρ.lay) A) True) :
    0 < chance ρ L (later ρ.lay) A := by
  obtain ⟨T', p⟩ := keyed h (fun _ => none) nofun
  unfold chance
  rw [Env.pr_eq_mean]
  refine ENNReal.toReal_pos (fun e => ?_) (mean_ne_top _ fun _ => mean_ind_le_one _ _)
  change mean (PMF.pure _) _ = 0 at e
  erw [mean_pure, mean_ind_eq_zero] at e
  exact e _ ((p.map Prod.fst).mem _ _) trivial

/-! ## The tables of `G` on the path -/
/-- Each commitment is 0 on the piece 0, and `P` holds of each value of a toss. -/
structure Flat (z : Tosses.State Γ.plan) (P : Echo → Coins G × Coin → Prop) : Prop where
  com : ∀ p y, z.com p = some y → y = (0, 0)
  vowed : ∀ p v, z.vowed p = some v → v = ((0, Γ.enc 0), some 0)
  done : ∀ s, z.done s = none
  toss : ∀ s m v, z.toss (s, m) = some v → P s.2 v
theorem value_can {X Y : Type} {μ : PMF Y} {T : X → Option Y} {x y} (h : ∀ y', T x = some y' → y' = y) (hy : y ∈ μ.support) :
    ∃ T', (y, T') ∈ (value μ T x).support ∧ ∀ p v, T' p = some v → T p = some v ∨ p = x ∧ v = y := by
  refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, ?_, rfl⟩, fun p v e => ?_⟩
  · rcases e : T x with _ | y'
    exacts [hy, by rw [h y' e]; exact (PMF.mem_support_pure_iff ..).2 rfl]
  · by_cases c : p = x
    · subst c; exact .inr ⟨rfl, by simpa using e.symm⟩
    · exact .inl (by simpa [c] using e)
variable {z : Tosses.State Γ.plan} {P : Echo → Coins G × Coin → Prop}
theorem mem_then {α β : Type} {p : PMF α} {f : α → PMF β} {a b} (ha : a ∈ p.support) (hb : b ∈ (f a).support) : b ∈ (p.bind f).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩
theorem Flat.hash (h : Flat z P) (s j r) : ∃ z', ((0, 0), z') ∈ (Tosses.hash (P := Γ.plan) (.commit s j r) z).support ∧ Flat z' P ∧ z'.vowed = z.vowed := by
  obtain ⟨T, h1, h2⟩ := value_can (μ := unif (Piece × Γ.W)) (h.com (s, j, r)) (PMF.mem_support_uniformOfFintype _)
  exact ⟨{ z with com := T }, (PMF.mem_support_map_iff ..).2 ⟨_, h1, rfl⟩,
    ⟨fun p y e => (h2 p y e).elim (h.com p y) (·.2), h.vowed, h.done, h.toss⟩, rfl⟩
theorem vow_can {P : Tosses.Plan} {z z' : Tosses.State P} {s j r y} (x : P.M) (h : (y, z') ∈ (Tosses.hash (.commit s j r) z).support) :
    ∃ V, ((y.1, y.2 + P.enc x), { z' with vowed := V }) ∈ (Tosses.vow s j z).support ∧
      ∀ p v, V p = some v → z.vowed p = some v ∨ v = ((y.1, y.2 + P.enc x), some r) := by
  refine ⟨_, mem_then (PMF.mem_support_uniformOfFintype x) (mem_then (PMF.mem_support_uniformOfFintype r)
    ((PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩)), fun p v e => ?_⟩
  by_cases c : p = (s, j)
  · subst c; exact .inr (by simpa using e.symm)
  · exact .inl (by simpa [c] using e)
theorem Flat.commit (h : Flat z P) (s j) : ∃ z', ((0, Γ.enc 0), z') ∈ (Tosses.host true (.commit s j) z).support ∧ Flat z' P := by
  rcases e : z.vowed (s, j) with _ | v <;> simp only [Tosses.host, e]
  · obtain ⟨z', h1, h2, h3⟩ := h.hash s j 0
    obtain ⟨V, h4, h5⟩ := vow_can (P := Γ.plan) 0 h1
    simp only [zero_add] at h4 h5
    exact ⟨{ z' with vowed := V }, by rw [if_pos (.inl trivial)]; exact h4, h2.com, fun p v e => (h5 p v e).elim (h.vowed p v) id, h2.done, h2.toss⟩
  · exact ⟨z, (PMF.mem_support_pure_iff ..).2 (by rw [h.vowed _ _ e]), h⟩
theorem Flat.total {s k o} : ∀ (l : List (Party G)) m {z : Tosses.State Γ.plan}, Flat z P → (∀ j ∈ l, (Γ.plan.list s k j).1 = 0) →
    ∃ m' z', (some m', z') ∈ (Tosses.total (P := Γ.plan) s k o l m z).support ∧ Flat z' P
  | [], m, z, h, _ => ⟨m, z, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | j :: l, m, z, h, hl => by
    obtain ⟨z', h1, h2, -⟩ := h.hash s j (o j)
    obtain ⟨m', z'', h3, h4⟩ := Flat.total (s := s) (k := k) (o := o) l _ h2 fun i m => hl i (by simp [m])
    exact ⟨m', z'', mem_then h1 (by dsimp only; rw [if_pos (hl j (by simp)).symm]; exact h3), h4⟩
theorem Flat.read (h : Flat z P) (s k o) (hl : ∀ j ∈ Γ.plan.who s, (Γ.plan.list s k j).1 = 0) (v) (hv : ∀ v', P s.2 v' → v' = v) (pv : P s.2 v) :
    ∃ u z', (some (v, u), z') ∈ (Tosses.host true (.read s k o) z).support ∧ Flat z' P := by
  obtain ⟨m, z₁, h1, h2⟩ := Flat.total (s := s) (k := k) (o := o) ((Γ.plan.who s).sort (· ≤ ·)) 0 h fun j m => hl j ((mem_sort _).1 m)
  obtain ⟨T, h3, h4⟩ := value_can (μ := Γ.plan.μ) (fun v' e => hv v' (h2.toss s m v' e)) (PMF.mem_support_uniformOfFintype v)
  have h5 : Flat { z₁ with toss := T } P := ⟨h2.com, h2.vowed, h2.done, fun s' m' v' e => (h4 _ v' e).elim (h2.toss s' m' v')
    fun c => by cases c.1; exact c.2 ▸ pv⟩
  have h6 : (v, ({ z₁ with toss := T } : Tosses.State Γ.plan)) ∈ (Tosses.hash (P := Γ.plan) (.toss s m) z₁).support :=
    (PMF.mem_support_map_iff ..).2 ⟨_, h3, rfl⟩
  obtain ⟨u, z₂, h7, h8⟩ : ∃ u z₂, (some (v, u), z₂) ∈ (Tosses.expand s m z₁).support ∧ Flat z₂ P := by
    by_cases q : Γ.plan.seeded s
    · obtain ⟨y, hy⟩ := (value Γ.plan.ν z₁.crs m).support_nonempty
      exact ⟨y.1, { z₁ with toss := T, crs := y.2 }, mem_then h6 (by
        rw [if_pos q]; exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, rfl⟩),
        h5.com, h5.vowed, h5.done, h5.toss⟩
    · exact ⟨_, _, mem_then h6 (by rw [if_neg q]; exact (PMF.mem_support_pure_iff ..).2 rfl), h5⟩
  exact ⟨u, z₂, mem_then h1 (by simp only [h2.done]; exact h7), h8⟩
theorem Flat.reveal (h : Flat z P) (s j k) : ∃ r, (r, z) ∈ (Tosses.host true (.reveal s j k) z).support := by
  rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [Tosses.host, e]
  exacts [⟨_, (PMF.mem_support_pure_iff ..).2 rfl⟩, (by cases h.vowed _ _ e), ⟨_, (PMF.mem_support_pure_iff ..).2 rfl⟩]
end MoulinUnaided.EngineWire.Witness
