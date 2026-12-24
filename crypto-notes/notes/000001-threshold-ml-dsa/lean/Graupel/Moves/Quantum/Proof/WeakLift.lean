import Adaptive.Tables.Proof.NamedTop
import Graupel.Moves.Quantum.Proof.WalkJoin
import Graupel.Moves.Quantum.Proof.WeakRun
/-! # One walk between the game on symbols and a run whose tests end at an event above the box -/
noncomputable section
namespace Adaptive.Tables.Above
open Classical Common Quantum.Puncture Box
open Quantum hiding mean mean_map mean_bind
open Graupel.Reshare (closed)
open Graupel.Reshare.Moves (lazy_ro lawWith_closed)
open Graupel.Reshare.Moves.Steady.Walk (ofReal_mean lazy_aside)
open scoped ENNReal
variable {K G Q α τ κ : Type} {RG : G → Type} {R : Q → Type} {M : Box K}

/-- Hosts for the calls of the box. -/
abbrev Lower (M : Box K) (RG : G → Type) := (c : M.Call G) → M.State → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)
/-- Code between a quantum program T and the box. Tests count while live holds. -/
structure Middle (M : Box K) (RG : G → Type) (R : Q → Type) (α τ κ : Type) where
  (T : Attacker M.Public Q R α) (o : Q → Bool) (low : (x : Q) → τ → Prog (M.Call G) (Call.Reply M RG) (R x × τ))
  (pre : Closed κ) (init : M.Public → κ → τ) (out : α → τ → Prop) (live : τ → Prop)
  pointwise : Law.Pointwise o (queried fun _ => true) 1 low
  off : ∀ x t, ¬ live t → Leaves (fun r => ¬ live r.2) (low x t)
namespace Middle
variable (m : Middle M RG R α τ κ) (u : (y : G) → PMF (RG y))
/-- The player of the box. -/
def player : M.Player RG Prop :=
  ⟨m.T.S, m.T.start, fun i => after (closed m.pre) fun k => (m.T.tree i).serve m.low (fun a t => .ret (m.out a t)) (m.init i k)⟩
abbrev host (look : τ × M.State × Prop → Lower M RG) := raised m.low (plain State.entry RG) hiddenCall m.o look
/-- The game of T over the box. Oracle calls read symbols, or what look chooses, and the box notes a call that holds a hidden secret. -/
abbrev layer (look : τ × M.State × Prop → Lower M RG) : Layer M.Public R α Unit RG (Prop × Prop) :=
  ⟨τ × M.State × Prop, (Fin M.ν → M.E ⊕ K) × M.X, fun _ => M.Y, fun _ => unif M.Y,
    fun _ => .draw (unif M.Coins) fun z => (fun k => ((start z).pub, m.init (start z).pub k, start z, False)) <$> closed m.pre,
    m.host look, fun a s => .ret (m.out a s.1, s.2.2)⟩
def hit (s : τ × M.State × Prop) (x : Q) : Prop := m.live s.1 ∧ aims m.low hiddenCall m.o s x
/-- Until tests end, oracle calls read entries. -/
def blind (s : τ × M.State × Prop) : Lower M RG := if m.live s.1 ∧ ¬ s.2.2 then plain State.entry RG else plain (M := M) symbols RG
/-- All tables. -/
abbrev tables (M : Box K) := ro (laws u fun _ : (Fin M.ν → M.E ⊕ K) × M.X => unif M.Y)
/-- The value of the tested run on the coins z and k. -/
def value (look : τ × M.State × Prop → Lower M RG) (hit : τ × M.State × Prop → Q → Prop) (w : ℝ) (fin : Prop → Prop → ℝ≥0∞) (c₀ c₁ : ℝ≥0∞) (z : M.Coins) (k : κ) : ℝ≥0∞ :=
  worth (Common.under (tables u M) (m.host look)) (fun s => hit s.1) w (fun a s => fin (m.out a s.1.1) s.1.2.2) c₀ c₁ (m.T.tree (start z).pub) m.T.start
    ((m.init (start z).pub k, start z, False), fun _ => none)
/-- Its mean. -/
def total (f : M.Coins → κ → ℝ≥0∞) : ℝ≥0∞ := mean (unif M.Coins) fun z => mean (fixed (fun _ => ()) m.pre) (f z)
theorem total_mono {f g} (h : ∀ z k, f z k ≤ g z k) : m.total f ≤ m.total g := mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
theorem points (pt : M.State → _ → _ → (Fin M.ν → M.E ⊕ K) × M.X) : Law.Pointwise (queried fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 1 (plain pt RG) :=
  host_pointwise _ _ _ fun _ _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem blind_points (s) : Law.Pointwise (queried fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 1 (m.blind s) := by
  unfold blind; split <;> exact points _
theorem blind_agrees (s x) (h : ¬ m.hit s x) : m.host m.blind x s = m.host (fun _ => plain symbols RG) x s := by
  unfold host raised blind
  split
  swap; · rfl
  split
  swap; · rfl
  obtain ⟨g, p, e⟩ := m.pointwise x s.1 ‹_›
  rename_i o i
  rw [show Prod.fst <$> m.low x s.1 = g by rw [e, Functor.map_map]; exact id_map _]
  rcases g with _ | _ | ⟨y, g⟩
  · rfl
  · exact p.elim
  have : ∀ r, ∃ y, g r = .ret y := fun r => by
    have := p.2.2 r
    cases e : g r <;> rw [e] at this
    exacts [⟨_, rfl⟩, this.elim, absurd this.2.1 (by simp)]
  choose v hv using this
  simp only [funext hv, Prog.serve]
  rw [show plain symbols RG y s.2.1 = plain State.entry RG y s.2.1 from symbols_agrees _ y (fun a => h ⟨i.1, o, i.2, y, _, e, a⟩) _ _]
theorem chance_mean {I Q α β : Type} {R : Q → Type} (L : Layer I R α Unit RG β) {γ} (B : Over L γ) (P : γ → Prop) :
    ENNReal.ofReal (Puncture.chance L (.random u) () B P) = mean (lawWith (ro (laws u L.ν)) (B.shadow ()) fun _ => none) fun r => ind (P r.1) := by
  rw [Puncture.chance, ofReal_mean, Env.law_random, lazy_aside, lazy_ro, mean_map]
theorem keeps {look} {I : τ → Prop} (h : ∀ x t, I t → Leaves (fun r => I r.2) (m.low x t)) {ε} (W) (x) (s : _ × ε) (i : I s.1.1) :
    ∀ r ∈ (Common.under W (m.host look) x s).support, I r.2.1.1 := by
  intro r j
  obtain ⟨y, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 j
  unfold host raised at a
  split at a <;> obtain ⟨z, b, rfl⟩ := mem_lawWith_map.1 a
  exacts [i, lawWith_leaves (Live.serve (h x _ i) ..) _ z b]
variable {q d : ℕ} (c : m.T.Meets (fun _ => false) (Law.Plain m.o · 1) q d 0)
include c
theorem outcome_eq {look : τ × M.State × Prop → Lower M RG} (a : ∀ s, Law.Pointwise (queried fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 1 (look s)) (w V) :
    ENNReal.ofReal (Quantum.Weak.outcome (m.layer look) (.random u) () m.T m.hit (fun _ _ => False) w V) = m.total
      (m.value u look m.hit w (fun b f => ind (V (.done (b, f)))) (ind (V (.found false))) (ind (V (.found true)))) := by
  refine (chance_mean u ..).trans ((mean_bind ..).trans (congrArg _ (funext fun z => ?_)))
  dsimp only [Quantum.Weak.tested]
  rw [after_map, shadow_after, ← bind_eq, mean_lawWith_seq, lawWith_closed, mean_map]
  exact congrArg _ (funext fun k => worth_weak _ _ _ _ (fun v => ind (V v)) (c.2 _) (fun _ => stays_plain (pointwise_raised m.pointwise a)) ..)
theorem wout_eq (w V) : ENNReal.ofReal (wout symbols (.random u) m.player w V) = m.total (m.value u (fun _ => plain symbols RG)
    (aims m.low hiddenCall m.o) w (fun b f => if f then ind (V (.found false)) else ind (V (.done b))) (ind (V (.found false))) (ind (V (.found true)))) := by
  refine (chance_mean u ..).trans ((mean_bind ..).trans (congrArg _ (funext fun z => ?_)))
  refine (worth_weak _ (fun b _ => b) _ _ (fun v => ind (V v)) (m := fun _ => false) (ok := (Law.Plain (queried fun _ => true) · 1)) (q := q) (d := d)
    (n := 0) (caps_after_none fun k => caps_serve _ (c.2 _) (fun f s u => plain_served m.pointwise u s) _) (fun _ => stays_plain (points _)) ..).trans ?_
  have one {β} (p : Closed β) (k : β → Quantum.Tree m.T.S _ (Call.Reply M RG) Prop) {ω} (W hit fin c₀ c₁ ψ) (s : ω) :
      worth W hit w fin c₀ c₁ (after (closed p) k) ψ s = mean (fixed (fun _ => ()) p) fun b => worth W hit w fin c₀ c₁ (k b) ψ s := by
    induction p with
    | ret => exact Eq.symm (mean_pure ..)
    | draw q f ih => exact (congrArg _ (funext ih)).trans (mean_bind ..).symm
    | ask x => exact x.elim
  exact (one ..).trans (congrArg _ (funext fun k => worth_raised _ (fun s y h => (symbols_agrees s y h ..).symm) m.pointwise (points _) m.out (c.2 _) _
    (_, _, False) id _))
theorem fits {look : τ × M.State × Prop → Lower M RG} (a : ∀ s, Law.Pointwise (queried fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 1 (look s))
    (t : Tabled (.random u) fun _ => true) : Fits (m.layer look) (.random u) m.T m.o (fun _ => false) (fun _ => true) 1 q d 0 :=
  ⟨c, pointwise_raised m.pointwise a, t⟩
/-- Two tests in one world, where the left one ends earlier or later. -/
theorem value_le {look} {hit hit' : τ × M.State × Prop → Q → Prop} {w c₀ c₀' c₁ c₁'} {fin fin' : Prop → Prop → ℝ≥0∞} (a : ∀ b f, fin b f ≤ 1) (a₀ : c₀ ≤ 1) (a₁ : c₁ ≤ 1)
    (last : ∀ b f, fin b f ≤ fin' b f) (found : c₁ ≤ c₁') (one : w = 1)
    (asks : ∀ s x, (hit s x ∧ c₀ = 0) ∨ (hit' s x ∧ c₀' = 1) ∨ ¬ hit s x ∧ ¬ hit' s x) (z k) :
    m.value u look hit w fin c₀ c₁ z k ≤ m.value u look hit' w fin' c₀' c₁' z k :=
  worth_le (Rel := Eq) (Low := fun _ => False) (High := fun _ => False) (fun _ _ => a ..) a₀ a₁ nofun nofun (fun _ _ _ e => e ▸ last ..) found
    (fun x s _ e => e ▸ (asks s.1 x).imp (.imp_right .inl) (.imp_right (.imp_right fun n => ⟨n,
      (Coupled.refl _).mono (fun _ _ e => .inl (e ▸ ⟨rfl, rfl⟩)) le_rfl le_rfl⟩)))
    (fun _ _ _ => .inl one) (fun _ _ _ _ e => e ▸ (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl⟩) le_rfl le_rfl) (c.2 _) _ rfl
/-- Tests that end early find no more. -/
theorem found_le (w) : Quantum.Weak.found (m.layer fun _ => plain symbols RG) (.random u) () m.T m.hit (fun _ _ => False) w ≤
    wfound symbols (.random u) m.player w := by
  refine (ENNReal.ofReal_le_ofReal_iff (Textbook.pr_nonneg ..)).1 ((m.outcome_eq u c (fun _ => points _) w _).trans_le
    (le_of_le_of_eq (m.total_mono fun z k => ?_) (m.wout_eq u c w _).symm))
  simp only [reduceCtorEq, ind_false, ind_true, Verdict.found.injEq, Bool.false_eq_true, ite_self]
  have low (t : Quantum.Tree m.T.S Q R α) (ψ) (s : (τ × M.State × Prop) × Tab _) (i : ¬ m.live s.1.1) :
      worth (Common.under (tables u M) (m.host fun _ => plain symbols RG)) (fun s => m.hit s.1) w (fun _ _ => 0) 0 1 t ψ s = 0 :=
    settled (I := fun s => ¬ m.live s.1.1) (m.keeps (I := (¬ m.live ·)) m.off _) (fun _ _ i h => i h.1) (fun _ _ _ => rfl) t ψ s i
  by_cases i : m.live (m.init (start z).pub k)
  swap; · exact (low _ _ _ i).trans_le zero_le
  refine worth_le (Rel := fun s s' => s = s' ∧ m.live s.1.1) (High := fun _ => False) (fun _ _ => zero_le) zero_le le_rfl low nofun (fun _ _ _ _ => le_rfl)
    le_rfl ?_ ?_ ?_ (c.2 _) _ ⟨rfl, i⟩
  · rintro x s _ ⟨rfl, i⟩
    by_cases h : m.hit s.1 x
    · exact .inl ⟨h, .inl rfl⟩
    refine .inr (.inr ⟨h, fun a => h ⟨i, a⟩, (Coupled.refl _).mono ?_ le_rfl le_rfl⟩)
    rintro r _ rfl
    exact (Classical.em _).imp (⟨rfl, rfl, ·⟩) .inl
  · rintro s _ ⟨rfl, i⟩; exact .inr fun _ _ => and_iff_right i
  · rintro x s _ o ⟨rfl, i⟩
    simp only [Common.under, raised, if_pos o, lawWith_map, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, i⟩) le_rfl le_rfl)
/-- Under full tests the hidden points are not read. -/
theorem zero_blind (t : Tabled (.random u) fun _ => true) (V) :
    Quantum.Weak.outcome (m.layer m.blind) (.random u) () m.T m.hit (fun _ _ => False) 0 V =
      Quantum.Weak.outcome (m.layer fun _ => plain symbols RG) (.random u) () m.T m.hit (fun _ _ => False) 0 V := by
  have f := m.fits u c (look := fun _ => plain symbols RG) (fun _ => points _) t
  have f' := m.fits u c m.blind_points t
  have zero {look} (f : Fits (m.layer look) (.random u) m.T m.o (fun _ => false) (fun _ => true) 1 q d 0) :=
    (Quantum.Weak.ends _ _ _ _ _ _ _ _ (m.layer look) _ () _ _ _ _ _ _ _ _ f m.hit (fun _ _ => False) (fun _ => True) fun _ _ h => h.elim).2.1 V
  exact (zero f').trans ((Puncture.blinded _ _ _ _ _ _ _ _ (m.layer fun _ => plain symbols RG) _ () _ _ _ _ _ _ _ _ f (m.host m.blind) m.hit
    (fun _ _ => False) V f'.pointwise fun s x h _ => m.blind_agrees s x h).trans (zero f).symm)
/-- The events at the two ends: a win with no noted call, and a win or a noted call. -/
def Clean (v : Verdict (Prop × Prop)) : Prop := ∃ b, v = .done b ∧ b.1 ∧ ¬ b.2
def Loose (v : Verdict (Prop × Prop)) : Prop := ∃ b, v = .done b ∧ (b.1 ∨ b.2)
variable (t : Tabled (.random u) fun _ => true) {s X W : ℝ} {J : ℕ} (s0 : 0 < s) (W0 : 0 ≤ W)
  (F : Passes s J fun y => wfound symbols (.random u) m.player (Real.tanh y) ≤ X + 4 * Real.exp (2 * y) * W)
include t s0 W0 F
/-- The walk from no test to full tests, after which the hidden points are not read. -/
theorem walk {V} (n : ¬ V (.found true)) :
    |√(Quantum.Weak.outcome (m.layer fun _ => plain symbols RG) (.random u) () m.T m.hit (fun _ _ => False) 1 V) -
      √(Quantum.Weak.outcome (m.layer m.blind) (.random u) () m.T m.hit (fun _ _ => False) 0 V)| ≤ reach s J d X W := by
  have f := m.fits u c (look := fun _ => plain symbols RG) (fun _ => points _) t
  rw [m.zero_blind u c t V]
  have a := (Quantum.Weak.sharp _ _ _ _ _ _ _ _ (m.layer fun _ => plain symbols RG) _ () _ _ _ _ _ _ _ _ f m.hit (fun _ _ => False) s J V n s0).1
  have b := cost_reach (F := fun y => Quantum.Weak.found (m.layer fun _ => plain symbols RG) (.random u) () m.T m.hit (fun _ _ => False) (Real.tanh y))
    s0 d W0 (F.imp s0 fun y _ h => (m.found_le u c _).trans h)
  exact ((Complex.abs_re_le_norm _).trans a).trans b
theorem there : √(wout symbols (.random u) m.player 1 fun v => ∃ b, v = .done b ∧ id b) ≤
    √(Quantum.Weak.outcome (m.layer m.blind) (.random u) () m.T m.hit (fun _ _ => False) 0 Clean) + reach s J d X W := by
  refine le_trans (Real.sqrt_le_sqrt ?_) (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (m.walk u c t s0 W0 F (V := Clean) (by simp [Clean]))).1)
  refine (ENNReal.ofReal_le_ofReal_iff (Textbook.pr_nonneg ..)).1 ((m.wout_eq u c 1 _).trans_le
    (le_of_le_of_eq (m.total_mono (m.value_le u c (fun _ _ => ?_) (ind_le_one _) (ind_le_one _) (fun b f => ?_) (by simp) rfl fun s x => ?_))
      (m.outcome_eq u c (fun _ => points _) 1 _).symm))
  · split <;> exact ind_le_one _
  · split
    exacts [by simp, ind_mono fun ⟨_, e, h⟩ => ⟨_, rfl, by cases e; exact h, ‹_›⟩]
  · exact (Classical.em _).imp (⟨·, by simp⟩) fun h => .inr ⟨h, fun a => h a.2⟩
theorem back : √(Quantum.Weak.outcome (m.layer m.blind) (.random u) () m.T m.hit (fun _ _ => False) 0 Loose) ≤
    √(wout symbols (.random u) m.player 1 fun v => (∃ b, v = .done b ∧ id b) ∨ v = .found false) + reach s J d X W := by
  refine (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (m.walk u c t s0 W0 F (V := Loose) (by simp [Loose]))).2).trans
    (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)
  refine (ENNReal.ofReal_le_ofReal_iff (Textbook.pr_nonneg ..)).1 ((m.outcome_eq u c (fun _ => points _) 1 _).trans_le
    (le_of_le_of_eq (m.total_mono (m.value_le u c (fun _ _ => ind_le_one _) (ind_le_one _) (ind_le_one _) (fun b f => ?_) (by simp [Loose]) rfl
      fun s x => ?_)) (m.wout_eq u c 1 _).symm))
  · split
    exacts [(ind_le_one _).trans (by simp), ind_mono fun ⟨_, e, h⟩ => .inl ⟨_, rfl, by cases e; exact h.resolve_right ‹_›⟩]
  · exact .inr ((Classical.em _).imp (⟨·, by simp⟩) fun h => ⟨fun a => h a.2, h⟩)
end Middle
end Adaptive.Tables.Above
