import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
/-! # An honest opening writes under its name alone, at the positions of its work -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Placed Walks walks_bind walks_map walks_pure)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {V : Trail Γ} {g g' : Bench Γ}

/-- The program that reads and writes can go from `g` to `g'` with the result `a`. -/
def Pens (V : Trail Γ) (g : Bench Γ) (p : Pen Γ α) (a : α) (g' : Bench Γ) : Prop := Walks V.deep (g.pen true p) (a, g')
theorem pen_bind (g : Bench Γ) (p : Pen Γ α) (f : α → Pen Γ β) : g.pen true (p >>= f) = g.pen true p >>= fun r => r.2.pen true (f r.1) :=
  serve_seq ..
theorem pens_bind {p : Pen Γ α} {f : α → Pen Γ β} {b} (h : Pens V g (p >>= f) b g') : ∃ a g₁, Pens V g p a g₁ ∧ Pens V g₁ (f a) b g' := by
  rw [Pens, pen_bind, walks_bind] at h
  obtain ⟨⟨a, g₁⟩, h⟩ := h
  exact ⟨a, g₁, h⟩
theorem pens_pure {a b : α} (h : Pens V g (pure a) b g') : b = a ∧ g' = g := Prod.ext_iff.1 h
theorem pens_draw {l : PMF α} {f : α → Pen Γ β} {b} (h : Pens V g (sample l >>= f) b g') : ∃ a, Pens V g (f a) b g' :=
  let ⟨a, h⟩ := h; ⟨a, h.2⟩
theorem pens_each {n : ℕ} {f : Fin n → Pen Γ α} {Inv : Bench Γ → Prop} (step : ∀ i g a g', Inv g → Pens V g (f i) a g' → Inv g') {v}
    (k : Inv g) (h : Pens V g (each n f) v g') : Inv g' := by
  induction n generalizing g g' with
  | zero => exact (pens_pure h).2 ▸ k
  | succ n ih =>
    rw [each_succ] at h
    replace h := pens_bind h; obtain ⟨a, g₁, u, h⟩ := h
    replace h := pens_bind h; obtain ⟨w, g₂, u', h⟩ := h
    exact (pens_pure h).2 ▸ ih (fun i => step i.succ) (step _ _ _ _ k u) u'
theorem pens_leaf {b p x salt d u} (h : Pens V g (writing (.leaf b p x salt) d) u g') :
    g' = { g with leaf := update g.leaf (b, p) (some (salt, x, d)) } := congrArg Prod.snd h
theorem pens_entries {b k x salt d u} (h : Pens V g (writing (.entries b k x salt) d) u g') :
    g' = { g with entries := update g.entries (b, k) (some (salt, x, d)) } := congrArg Prod.snd h
theorem pens_kept {p : Deep Γ α} {g₁ : Bench Γ} {a} (h : Walks V.deep (((·, g₁) <$> p) >>= fun r => pure (r.1, r.2)) (a, g')) :
    g' = g₁ ∧ Walks V.deep p a := by
  simp only [walks_bind, walks_map, walks_pure] at h
  obtain ⟨_, ⟨x, h, rfl⟩, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  exact ⟨rfl, h⟩
theorem pens_mix {t w} (h : Pens V g (reading (ora₃ (.mix t))) w g') : g' = g := (pens_kept h).1
theorem pens_points {t q w} (h : Pens V g (reading (ora₃ (.points t q))) w g') : g' = g := (pens_kept h).1
theorem pens_degree {b root w} (h : Pens V g (reading (ora₃ (.degree b root))) w g') : g' = g := (pens_kept h).1
variable {t : Start Γ} {q : Quotients} {v : Values}
theorem pen_finish (g : Bench Γ) (n) : g.pen true (reading (ora₃ (.finish t q v n))) =
    ((fun g₁ : Bench Γ => ((·, g₁) <$> g₁.read (.finish t q v n)) >>= fun r => pure (r.1, r.2))
      (if true = true ∧ g.toil t.1 = none then { g with toil := update g.toil t.1 (some (t, q, v, n)) } else g)) := rfl
theorem pens_finish {n w} (h : Pens V g (reading (ora₃ (.finish t q v n))) w g') :
    g' = (if g.toil t.1 = none then { g with toil := update g.toil t.1 (some (t, q, v, n)) } else g) ∧ Says V g' (.finish t q v n) w := by
  replace h := pens_kept h; obtain ⟨rfl, h⟩ := h
  exact ⟨by simp only [true_and], h⟩
theorem pens_step {tries n r} (h : Pens V g (reading (work t q v (tries + 1) n)) r g') : ∃ w g₁, Pens V g (reading (ora₃ (.finish t q v n))) w g₁ ∧
    if w.1 = 0 then r = (n, w.2) ∧ g' = g₁ else Pens V g₁ (reading (work t q v tries (n + 1))) r g' := by
  rw [work, reading, via_bind] at h
  replace h := pens_bind h; obtain ⟨w, g₁, u, h⟩ := h
  refine ⟨w, g₁, u, ?_⟩
  split_ifs at h ⊢
  exacts [pens_pure h, h]
/-- Once the start is noted, the work reads its own tries. -/
theorem pens_tries {n₀ tries j r} (start : g.toil t.1 = some (t, q, v, n₀)) (room : j + tries ≤ 2 ^ 20)
    (low : ∀ j' < j, ∃ w, V.told (.inr (t.1, j')) w ∧ w.1 ≠ 0) (h : Pens V g (reading (work t q v tries (n₀ + j))) r g') :
    g' = g ∧ (r.2 = ∅ ∨ Placed (fun j w => V.told (.inr (t.1, j)) w) r.2) := by
  induction tries generalizing j with
  | zero => obtain ⟨rfl, rfl⟩ := pens_pure h; exact ⟨rfl, .inl rfl⟩
  | succ k ih =>
    replace h := pens_step h; obtain ⟨w, g₁, u, h⟩ := h
    replace u := pens_finish u; obtain ⟨e, u⟩ := u
    rw [if_neg (by simp [start])] at e
    subst e
    rw [Says, Bench.read, start, Option.filter_some, if_pos (decide_eq_true ⟨rfl, Nat.le_add_right .., show _ < n₀ + _ by omega⟩), Option.elim_some, walks_apart,
      Nat.add_sub_cancel_left] at u
    split_ifs at h with c
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, .inr ⟨j, low, (show w = (0, w.2) from Prod.ext c rfl) ▸ u⟩⟩
    · refine ih (j := j + 1) (by omega) (fun j' lt => ?_) h
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
      exacts [low j' lt, ⟨w, u, c⟩]
theorem pens_work {n₀ tries r} (free : g.toil t.1 = none) (all : tries = 2 ^ 20) (h : Pens V g (reading (work t q v tries n₀)) r g') :
    g' = { g with toil := update g.toil t.1 (some (t, q, v, n₀)) } ∧ (r.2 = ∅ ∨ Placed (fun j w => V.told (.inr (t.1, j)) w) r.2) := by
  obtain ⟨k, rfl⟩ : ∃ k, tries = k + 1 := ⟨tries - 1, by omega⟩
  refine pens_tries (j := 0) (tries := k + 1) (update_self ..) (by omega) (fun _ c => absurd c (Nat.not_lt_zero _)) ?_
  have e : g.pen true (reading (ora₃ (.finish t q v n₀))) =
      Bench.pen { g with toil := update g.toil t.1 (some (t, q, v, n₀)) } true (reading (ora₃ (.finish t q v n₀))) := by
    rw [pen_finish, pen_finish, if_pos ⟨rfl, free⟩, if_neg (by simp)]
  rw [Pens, work, reading, via_bind, pen_bind] at h ⊢
  exact (congrArg (fun p => Walks V.deep (p >>= _) _) e).mp h

theorem opens : Opens := by
  intro Γ V g g' m id i c o b free h
  replace h : Pens V g (m.prove id i c) o g' := h
  unfold Faked.prove at h
  dsimp only at h
  rcases k : m.block (c.1 / Γ.ρ.K) with _ | ⟨ds, f⟩ <;> rw [k] at h
  · replace h := pens_pure h; obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun w e => by simp [free] at e, fun _ _ => .inl, fun _ _ => .inl⟩
  replace h := pens_draw h; obtain ⟨⟨x, salt⟩, h⟩ := h
  replace h := pens_bind h; obtain ⟨_, g₁, u, h⟩ := h
  have e₁ := pens_entries u; clear u
  replace h := pens_draw h; obtain ⟨later, h⟩ := h
  replace h := pens_bind h; obtain ⟨γ, g₂, u, h⟩ := h
  replace u := pens_mix u; subst u
  replace h := pens_draw h; obtain ⟨q, h⟩ := h
  replace h := pens_bind h; obtain ⟨e, g₃, u, h⟩ := h
  replace u := pens_points u; subst u
  replace h := pens_draw h; obtain ⟨v, h⟩ := h
  replace h := pens_draw h; obtain ⟨more, h⟩ := h
  replace h := pens_draw h; obtain ⟨n₀, h⟩ := h
  replace h := pens_bind h; obtain ⟨⟨nonce, places⟩, g₄, u, h⟩ := h
  replace u := pens_work (by rw [e₁]; exact free) rfl u; obtain ⟨e₄, placed⟩ := u
  replace h := pens_bind h; obtain ⟨γ', g₅, u, h⟩ := h
  replace u := pens_degree u; subst u
  replace h := pens_bind h; obtain ⟨shown, g₆, u, h⟩ := h
  replace h := pens_pure h; obtain ⟨-, rfl⟩ := h
  obtain ⟨L, rfl, new⟩ := pens_each (Inv := fun s => ∃ L, s = { g₅ with leaf := L } ∧ ∀ y, L y ≠ none → g₅.leaf y ≠ none ∨ y.1 = b ∧ y.2 ∈ places)
    (fun p s a s' ⟨L, es, old⟩ u => by
      split_ifs at u with hp
      · replace u := pens_draw u; obtain ⟨⟨top, salt⟩, u⟩ := u
        replace u := pens_bind u; obtain ⟨_, s₁, w, u⟩ := u
        replace u := pens_pure u; obtain ⟨-, rfl⟩ := u
        refine ⟨_, es ▸ pens_leaf w, fun y hy => ?_⟩
        by_cases same : y = (b, p)
        · exact .inr (same ▸ ⟨rfl, hp⟩)
        · exact old y (update_of_ne same _ L ▸ hy)
      · exact (pens_pure u).2 ▸ ⟨L, es, old⟩) ⟨_, rfl, fun _ => .inl⟩ u
  subst e₄ e₁
  refine ⟨rfl, rfl, rfl, fun b' ne => update_of_ne ne .., fun w hw => ?_, fun b' p hp => (new _ hp).imp_right fun y => ⟨y.1, ?_, places, ?_, y.2⟩,
    fun b' k hk => ?_⟩
  · exact Option.some.inj ((update_self b _ g.toil).symm.trans (Option.mem_def.1 hw)) ▸ rfl
  · exact fun z => nomatch (update_self b _ g.toil).symm.trans z
  · exact placed.resolve_left fun z => notMem_empty p (z ▸ y.2)
  · by_cases same : (b', k) = (b, c.1 % Γ.ρ.K)
    · exact .inr (congrArg Prod.fst same)
    · exact .inl (update_of_ne same _ g.entries ▸ hk)

end Glaze.Game.At228.Quantum.Argument.Agree
