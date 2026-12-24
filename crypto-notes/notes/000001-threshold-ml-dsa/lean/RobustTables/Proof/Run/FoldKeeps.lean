import RobustTables.Proof.Run.FoldRun

/-! # The run for `u`: what the caller of the inner game keeps -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Fold
variable {β α : Type} {U : Sets p.Party p.f} {val : Under → Under} {F : X.Front} {v : Under} {P P' : Pub Y C}

/-- A host may be read through a map of states that commutes with its answers on an invariant. -/
theorem mean_abs {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {Inv : σ → Prop}
    (keeps : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (e : ∀ x s, Inv s → ∀ ψ, mean (h' x (abs s)) ψ = mean (h x s) fun r => ψ (r.1, abs r.2)) (A : Prog Q R α) {s : σ} (hs : Inv s) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith h' A (abs s)) φ = mean (lawWith h A s) fun r => φ (r.1, abs r.2) := by
  induction A generalizing s with
  | ret a => exact both_pure rfl
  | draw l k ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b hs).trans (mean_bind _ _ _).symm)
  | ask x k ih =>
    exact (mean_bind _ _ _).trans ((e x s hs _).trans ((mean_congr _ fun r hr => ih r.1 (keeps x s hs r hr)).trans (mean_bind _ _ _).symm))

/-- A move other than a pass is played as a move other than a pass, with its reply changed. -/
theorem moved_cases (Y : X.Course) (x : X.Move) : (∃ j b K, x = .pass j b K) ∨ ∃ (y : X.Move) (f : y.Reply → x.Reply), (∀ j b K, y ≠ .pass j b K) ∧
    ∀ (σ Q : Type) (R : Q → Type) (play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)) (s : σ),
      moved Y play x s = (fun r => (f r.1, r.2)) <$> play y s := by
  have same (y : X.Move) {σ Q : Type} {R : Q → Type} (m : Prog Q R (y.Reply × σ)) : m = (fun r => (id r.1, r.2)) <$> m := (id_map m).symm
  cases x with
  | pass j b K => exact .inl ⟨j, b, K, rfl⟩
  | name y m n =>
    rcases y with _ | _ | _ | _
    case some.attempt a => exact .inr ⟨.name (some (.attempt a)) { m with slot := Y.slotOf a } n, id, nofun, fun _ _ _ _ _ => same _ _⟩
    all_goals exact .inr ⟨_, id, nofun, fun _ _ _ _ _ => same _ _⟩
  | late x =>
    cases x with
    | call x n =>
      cases x with
      | nonce a k => exact .inr ⟨.late (.call (.nonce a k) n), fun r => (r.1.map fun _ => 0, r.2), nofun, fun _ _ _ _ _ => rfl⟩
      | _ => exact .inr ⟨_, id, nofun, fun _ _ _ _ _ => same _ _⟩
    | _ => exact .inr ⟨_, id, nofun, fun _ _ _ _ _ => same _ _⟩
  | _ => exact .inr ⟨_, id, nofun, fun _ _ _ _ _ => same _ _⟩

/-- What a step of the inner game does to offers and passes. -/
structure Moved (F : X.Front) (v : Under) (P P' : Pub Y C) (y : Passed Y) : Prop where
  offers : ∀ b o, P'.offers b = some o → P.offers b = some o ∨ (o.2.1 = v ∧ ∀ a ∈ X.attempts b, F.names (some (.attempt a)) = some (o.2.2 a))
  ground : ∀ b G, P.ground b = some G → P'.ground b = some G
  passes : P.passes ⊆ P'.passes
  passed : ∀ z ∈ y, (z.2.1, z.2.2) ∈ P'.passes ∧ ∃ G, P.ground z.2.1 = some G
theorem Moved.same (hk : P'.known = P.known) (ho : P'.offers = P.offers) (hp : P'.passes = P.passes) : Moved F v P P' none :=
  ⟨fun _ _ e => .inl (ho ▸ e), fun b G e => by simpa only [Pub.ground, hk, ho] using e, hp.ge, nofun⟩

theorem onward_moved {P₀ : Pub Y C} (hk : P.known = P₀.known) (ho : P.offers = P₀.offers) (hp : P.passes = P₀.passes) (G j b u) :
    Leaves (fun r => Moved F v P₀ r.2 r.1.2) (onward G j b u P) := by
  unfold onward
  split
  · exact fun _ => .same hk ho hp
  · split
    · exact fun _ _ _ => .same hk ho hp
    · exact .same hk ho hp

theorem steps_moved (x : Y.Turn C) : Leaves (fun r => Moved F v P r.2 r.1.2) (steps F v x P) := by
  have still : Moved F v P P none := .same rfl rfl rfl
  cases x with
  | ask z =>
    cases z with
    | inl z => simp only [steps]; split; exacts [still, fun _ => .same rfl rfl rfl]
    | inr z => exact fun _ => .same rfl rfl rfl
  | fix k =>
    refine ⟨fun _ _ e => .inl e, fun b G e => ?_, subset_rfl, nofun⟩
    rcases hk : P.known with _ | k'
    · simp [Pub.ground, hk] at e
    · simpa only [Pub.ground, hk, Option.getD_some] using e
  | offer b o =>
    simp only [steps]
    split
    · rename_i c
      refine fun _ => ⟨fun b' o' e => ?_, fun b' G e => ?_, subset_rfl, nofun⟩
      · by_cases k : b' = b
        · subst k
          obtain rfl : _ = o' := Option.some.inj ((update_self b' _ P.offers).symm.trans e)
          refine .inr ⟨rfl, fun a ha => ?_⟩
          obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (c.2.2 a ha)
          simp only [Front.at', hm, Option.getD_some]
        · exact .inl ((update_of_ne k ..).symm.trans e)
      · by_cases k : b' = b
        · subst k; simp [Pub.ground, c.2.1] at e
        · simpa only [Pub.ground, update_of_ne k] using e
    · exact still
  | start j b x =>
    simp only [steps]
    split
    · split
      · exact fun _ _ => .same rfl rfl rfl
      · exact still
    · exact still
  | reply j b y =>
    simp only [steps]
    split
    · split
      · intro a
        show Leaves _ (ite _ _ _)
        split
        · exact .same rfl rfl rfl
        · exact onward_moved (P := { P with ch := a.2 }) (P₀ := P) rfl rfl rfl ..
      · exact still
    · exact still
  | root j b ρ =>
    simp only [steps]
    split
    · split
      · exact .same rfl rfl rfl
      · exact still
    · exact still
  | list j b E =>
    simp only [steps]
    split
    · rename_i G u e _
      split
      · intro r
        have ho : (if r.1.1 = none then P else P.put j b u .over).offers = P.offers := by split <;> rfl
        have hk : (if r.1.1 = none then P else P.put j b u .over).known = P.known := by split <;> rfl
        refine ⟨fun _ _ e => .inl (ho ▸ e), fun b G e => by simpa only [Pub.ground, hk, ho] using e, ?_, fun z hz => ?_⟩
        · dsimp only; split; exacts [Set.subset_insert _ _, subset_rfl]
        · by_cases k : r.1.1 = some True
          · simp only [if_pos k, Option.mem_def, Option.some.injEq] at hz ⊢
            subst hz
            exact ⟨Set.mem_insert _ _, G, e⟩
          · simp [if_neg k] at hz
      · exact still
    · exact still

theorem world_moved {c : Ask Y C} {w : Pub Y C × Priv Y C} : ∀ r ∈ (world U val c w).support, Moved c.F c.v w.1 r.2.1 r.1.2 := fun r hr => by
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (steps_moved c.x) _ q hq

/-- The offers hold the values and names of the holders, each chosen set comes from a pass, and a broken run is marked. -/
structure Inv (key : Key) (s : X.State) (br : Prop) (P : Pub Y C) : Prop where
  kept : Kept C key s
  held : ∀ b o, P.offers b = some o → o.2.1.s = key.2 ∧ ∀ a ∈ X.attempts b, s.1.names (some (.attempt a)) = some (o.2.2 a) ∧
    (trueUnder key s.2.2).x a = o.2.1.x a ∧ (trueUnder key s.2.2).r a = o.2.1.r a
  chosen : ∀ b K, s.1.chosen b = some K → ∃ u, (b, u) ∈ P.passes ∧ u.first.2 = K
  broken : br → P.Broken
variable {key : Key} {s s' : X.State} {br : Prop}

theorem Inv.move {x : X.Move} (h : Inv key s br P) (k : Kept C key s') (st : Stays x s s')
    (pass : ∀ j b K, x = .pass j b K → ∃ u, (b, u) ∈ P.passes ∧ u.first.2 = K) : Inv key s' br P := by
  refine ⟨k, fun b o e => ⟨(h.held b o e).1, fun a ha => ?_⟩, fun b K e => ?_, h.broken⟩
  · obtain ⟨h1, h2, h3⟩ := (h.held b o e).2 a ha
    have := st.nonces a (h.kept.named _ (by simp [h1]))
    exact ⟨st.names _ _ h1, by simpa only [trueUnder, this] using h2, by simpa only [trueUnder, this] using h3⟩
  · rcases st.chosen with c | ⟨j, b', K', rfl, c⟩
    · exact h.chosen b K (c ▸ e)
    · rw [c] at e
      by_cases q : b = b'
      · subst q
        rw [update_self] at e
        exact pass j b K (by rw [Option.some.inj e])
      · exact h.chosen b K ((update_of_ne q ..).symm.trans e)

theorem Inv.step {y} (h : Inv key s br P) (m : Moved s.1 (trueUnder key s.2.2) P P' y) : Inv key s br P' := by
  refine ⟨h.kept, fun b o e => ?_, fun b K e => (h.chosen b K e).imp fun u k => ⟨m.passes k.1, k.2⟩, fun k => ?_⟩
  · rcases m.offers b o e with e | ⟨e, n⟩
    · exact h.held b o e
    · exact ⟨by rw [e]; rfl, fun a ha => ⟨n a ha, by rw [e], by rw [e]⟩⟩
  · obtain ⟨b, u, hu, k⟩ := h.broken k
    exact ⟨b, u, m.passes hu, k.imp (fun ⟨G, e, k⟩ => ⟨G, m.ground b G e, k⟩) fun ⟨u', e, k⟩ => ⟨u', m.passes e, k⟩⟩

theorem Inv.reply (h : Inv key s br P) {b o} (e : P.offers b = some o) {a} (ha : a ∈ X.attempts b) : (s.2.2.nonces a).reply = Run.reply o.2.1 a := by
  obtain ⟨h0, h1⟩ := h.held b o e
  rw [h.kept.reply, Run.reply, Run.reply, (h1 a ha).2.1, (h1 a ha).2.2, h0]; rfl

theorem Inv.breaks (h : Inv key s br P) {b u G} (hu : (b, u) ∈ P.passes) (e : P.ground b = some G) : Inv key s (br ∨ Breaks s b u) P := by
  refine ⟨h.kept, h.held, h.chosen, fun k => k.elim h.broken fun k => ⟨b, u, hu, k.imp (fun ⟨a, ha, k⟩ => ⟨G, e, a, ha, ?_⟩) fun ⟨K, hK, k⟩ => ?_⟩⟩
  · unfold Pub.ground at e
    split at e
    · rename_i o _ ho
      rw [← Option.some.inj e, ← h.reply ho ha]; exact k
    · cases e
  · obtain ⟨u', h1, rfl⟩ := h.chosen b K hK
    exact ⟨u', h1, k⟩

/-! ## The caller over the inner game -/
variable (U val) (N : ℕ) (key) (g : Base X β)
/-- The holders and the inner game as one host. -/
def whole : (x : Y.Calls C) → ((X.State × β) × Prop) × Pub Y C × Priv Y C → PMF (x.Reply × ((X.State × β) × Prop) × Pub Y C × Priv Y C) :=
  under (world U val) (outer U N key g)
variable (s br) (t : β) (w : Pub Y C × Priv Y C)
theorem whole_hash (z : Bytes) (ψ) : mean (whole U val key N g (.inl z) (((s, t), br), w)) ψ =
    mean (g (.inl (.inl (.inl z))) t) fun r => ψ (r.1, ((s, r.2), br), w) := by
  simp only [whole, under, outer, mean_map, mean_lawWith_map, mean_lawWith_sample]
theorem whole_pass (j b K) (ψ) : mean (whole U val key N g (.inr (.inl (.pass j b K))) (((s, t), br), w)) ψ = ψ ((), ((s, t), br), w) := by
  simp only [whole, under, outer, moved, mean_map, mean_lawWith_map, mean_lawWith_pure]
theorem whole_move {x y : X.Move} {f : y.Reply → x.Reply} (e : ∀ (σ Q : Type) (R : Q → Type) (play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)) (s : σ),
    moved Y play x s = (fun r => (f r.1, r.2)) <$> play y s) (ψ) : mean (whole U val key N g (.inr (.inl x)) (((s, t), br), w)) ψ =
    mean (lawWith g (move C U.1 N key y s) t) fun r => ψ (f r.1.1, ((r.1.2, r.2), br), w) := by
  simp only [whole, under, outer, e, mean_map, mean_lawWith_map, mean_lawWith_sample]
theorem whole_turn (x : Y.Turn C) (ψ) : mean (whole U val key N g (.inr (.inr x)) (((s, t), br), w)) ψ =
    mean (world U val ⟨s.1, trueUnder key s.2.2, x⟩ w) fun r => r.1.2.elim (ψ (r.1.1, ((s, t), br), r.2)) fun y =>
      mean (lawWith g (move C U.1 N key (.pass y.1 y.2.1 y.2.2.first.2) s) t) fun q => ψ (r.1.1, ((q.1.2, q.2), br ∨ Breaks s y.2.1 y.2.2), r.2) := by
  simp only [whole, under, outer, mean_map]
  refine (mean_lawWith_call_seq ..).trans (mean_congr _ fun r _ => ?_)
  rcases r with ⟨⟨r, _ | y⟩, w'⟩
  · exact mean_pure _ _
  · simp only [Option.elim, mean_lawWith_map, mean_lawWith_sample]

variable {U val N key g}
theorem whole_keeps (hN : Noted X C) (x : Y.Calls C) (a : ((X.State × β) × Prop) × Pub Y C × Priv Y C) (h : Inv key a.1.1.1 a.1.2 a.2.1) :
    ∀ r ∈ (whole U val key N g x a).support, Inv key r.2.1.1.1 r.2.1.2 r.2.2.1 := by
  obtain ⟨⟨⟨s, t⟩, br⟩, w⟩ := a
  have zero {γ : Type} (l : PMF γ) (f : γ → ℝ≥0∞) (k : ∀ a ∈ l.support, f a = 0) : mean l f = 0 :=
    le_antisymm (mean_le _ fun a ha => (k a ha).le) zero_le
  have play (y : X.Move) := (hN β g U.1 N key).2 y s t h.kept
  refine fun r hr => not_not.1 ((mean_ind_eq_zero _ fun r => ¬ Inv key r.2.1.1.1 r.2.1.2 r.2.2.1).1 ?_ r hr)
  rcases x with z | x | x
  · rw [whole_hash]; exact zero _ _ fun _ _ => ind_neg (not_not.2 h)
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, no, e⟩
    · rw [whole_pass]; exact ind_neg (not_not.2 h)
    · rw [whole_move (e := e)]
      exact zero _ _ fun q hq => ind_neg (not_not.2 (h.move (play y q hq).1 (play y q hq).2.1 fun j b K k => (no j b K k).elim))
  · rw [whole_turn]
    refine zero _ _ fun q hq => ?_
    have m := world_moved q hq
    rcases q with ⟨⟨q, _ | y⟩, w'⟩
    · exact ind_neg (not_not.2 (h.step m))
    · obtain ⟨hy, G, e⟩ := m.passed y rfl
      refine zero _ _ fun q hq => ind_neg (not_not.2 (((h.step m).breaks hy (m.ground _ G e)).move (play _ q hq).1 (play _ q hq).2.1 ?_))
      rintro j b K ⟨⟩
      exact ⟨_, hy, rfl⟩

theorem inv_start (hN : Noted X C) (g : Base X β) (C' : Finset p.Party) : Inv key (({}, {}, {}) : X.State) False ({} : Pub Y C) :=
  ⟨(hN β g C' 0 key).1, nofun, nofun, nofun⟩
end Fold
end RobustTables.Run
