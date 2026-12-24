import Gyre.Keyed.Proof.RareReads
import Gyre.Keyed.Proof.Hosted
import Gyre.Keyed.Proof.FollowBlind
/-! # A dealing in game 4: the dealer's own digest is fresh -/
noncomputable section
namespace Gyre.Keyed.Rare
open Common Gyre.Circuit Gyre.Engine Classical Finset Function Shape
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {X : Ctx p π}

def Dealt (t : State p π) : Set (Batch p π × Party p) := {a | (t.dealer a.1 a.2).isSome}
theorem Dealt.grows {t t' : State p π} (g : Grows t t') : Dealt t ⊆ Dealt t' := fun a h => by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨y, hy, -⟩ := g.dealer hw
  exact Option.isSome_iff_exists.2 ⟨_, hy⟩
theorem fresh {δ : ℝ≥0∞} {S : Set Digest} (hS : mean (unif Digest) (fun y => ind (y ∈ S)) ≤ δ) (sid : Batch p π) (j : Party p)
    {m : ℕ} (k : Fin m → Key) (l : Fin m → Party p) (inj : Injective l) (a : Fin m) (u : World p π)
    (h : u.2 (.inl (.inr (.kappa (k a) sid j (l a)))) = none) :
    mean (den (each m fun b => hidden (.kappa (k b) sid j (l b))) u) (fun r => ind (r.1 a ∈ S)) ≤ δ := by
  induction m generalizing u with
  | zero => exact a.elim0
  | succ m ih =>
    simp only [each_succ, den_bind, den_pure, mean_bind, mean_pure]
    refine le_of_eq_of_le (congrArg (mean · _) (den_hidden (.kappa (k 0) sid j (l 0)) u)) ?_
    rw [mean_map]
    refine Fin.cases (fun h => ?_) (fun a h => ?_) a h
    · simp only [Fin.cons_zero, mean_const]
      rw [ro_none _ h, mean_map]; exact hS
    · simp only [Fin.cons_succ]
      refine mean_le _ fun r hr => ih _ _ (inj.comp (Fin.succ_injective _)) a _ ?_
      have ne : l a.succ ≠ l 0 := fun e => Fin.succ_ne_zero a (inj e)
      simp [(mem_ro _ hr).1, update_of_ne, ne, h]
/-- The end of a dealing, and the chance that a hashed key meets a value or that the new digest lies in `S`. -/
structure Deals (keys : ℕ → Party p → Key) (X : Ctx p π) (S : Set Digest) (c : Sim p π (Option (α × Digest))) : Prop where
  out : ∀ u, X.Inv u → len u ≤ X.L →
    (∀ r ∈ (den c u).support, (∃ t, Fine keys t ∧ Inv t (Dealt t) X.U r.2) ∧ len r.2 ≤ len u ∧ r.2.1.clash = u.1.clash) ∧
    mean (den c u) (fun r => ind (Met r.2.1.shadow ∨ ∃ y ∈ r.1, y.2 ∈ S)) ≤ ind (Met u.1.shadow) + X.δ
variable {keys : ℕ → Party p → Key} {S : Set Digest}
theorem Deals.none (hD : X.D = Dealt X.t) (f : Fine keys X.t) : Deals (α := α) keys X S (pure none) := ⟨fun u i _ => by
  rw [den_pure, mean_pure]
  refine ⟨fun r hr => ?_, (ind_mono fun h => by simpa using h).trans le_self_add⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨⟨_, f, hD ▸ i⟩, le_rfl, rfl⟩⟩
theorem Deals.bind {c : Sim p π β} {P : β → Prop} {f : β → Sim p π (Option (α × Digest))} (h : Good X c 0 P)
    (hf : ∀ b, P b → Deals keys X S (f b)) : Deals keys X S (c >>= f) := ⟨fun u i e => by
  obtain ⟨h1, h2⟩ := h.out u i e
  have h3 (r) (hr : r ∈ (den c u).support) := (hf r.1 (h1 r hr).2.2.2).out r.2 (h1 r hr).1 (by have := (h1 r hr).2.1; omega)
  rw [den_bind, mean_bind]
  refine ⟨fun r hr => ?_, (mean_mono _ fun r hr => (h3 r hr).2).trans ?_⟩
  · obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := (h3 w hw).1 r hr; have h1 := h1 w hw
    exact ⟨this.1, by omega, this.2.2.trans h1.2.2.1⟩
  · rw [mean_add_const]; exact add_le_add (by simpa using h2) le_rfl⟩
theorem path_leaves {ok} {P : α → Prop} {c : Code p π α} (h : Path ok (Ans fun _ => True) P c) : Leaves P c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    refine fun r => ih r (h.2 r ?_)
    unfold Ans; split
    · exact fun _ => .inr trivial
    · trivial
variable (z : Seeds p.N π) (width : Batch p π → Script p π → ℕ) (enc : Text p π → Bytes)
theorem admit_leaves (n) (x : Proc p π) (M e a b c) :
    Leaves (fun r => r.isSome → x.members = none ∧ M x.party = some n) (checkList enc n x M e a b c) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by
    show _ → _; split
    · next h => exact fun _ => ⟨h.1, h.2.1⟩
    · simp
theorem publish_leaves (x : Proc p π) (M e links k coins mine κ item γ sigma) :
    Leaves (fun r => ∃ o, r.2 = { x with members := some (M, e), out := k, coins, own := o, mine })
      (publish enc x M e links k coins mine κ item γ sigma) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨_, rfl⟩
theorem Deals.core (hD : X.D = Dealt X.t) (f : Fine keys X.t) (hS : S.encard ≤ X.U.encard) {n : ℕ} {x : Proc p π}
    (hx : X.t.procs[n]? = some x) {M} (h1 : x.members = Option.none) (h2 : M x.party = some n) (e links coins mine)
    (l₀ : Party p)    (item : (Party p → Digest) → Party p → Rows p Fq) (γ sigma)
    (g : (Party p → Digest) → Sent p π × Proc p π → Shadow p π → Shadow p π)
    (hg : ∀ κ y s, (g κ y s).state.procs = s.state.procs.set n y.2 ∧ (g κ y s).hashed = s.hashed ∧ (g κ y s).entries = s.entries) :
    Deals keys X S (do
      let κ ← each p.N fun l => hidden (.kappa (keys n l) (x.job, M) x.party l)
      let y ← run z width (publish enc x M e links (keys n) coins mine κ (item κ) (fun _ => pure γ) sigma)
      modify (g κ y)
      pure (some (y.1, κ l₀))) := ⟨fun u i le => by
  let X' : Ctx p π := { X with D := insert ((x.job, M), x.party) X.D, dealt := fun a b h => .inr (X.dealt a b h) }
  have i' : X'.Inv u := ⟨i.state, i.logged, fun k a b l h => .inr (i.priv k a b l h), i.keys, i.nodup, i.loose⟩
  obtain ⟨a1, a2⟩ := (Good.each (X := X') (n := 0) (f := fun l => hidden (.kappa (keys n l) (x.job, M) x.party l)) fun l =>
    .hidden _ fun _ _ _ _ c => by cases c; exact .inl rfl).out u i' le
  have b (v) (hv : v ∈ (den (each p.N fun l => hidden (.kappa (keys n l) (x.job, M) x.party l)) u).support) :=
    (Good.run (X := X') z width ((mark_outside _).publish0 enc x M e links (keys n) coins mine v.1 (item v.1) γ sigma) (mark_isK.publish0 enc ..)
      (publish_leaves enc ..)).out v.2 (a1 v hv).1 (by have := (a1 v hv).2.1; show _ ≤ X.L; omega)
  simp only [den_bind, den_modify, den_pure, PMF.pure_bind, mean_bind, mean_pure]
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨v, hv, y, hy, rfl⟩ := hr
    obtain ⟨j, l, c, o, e'⟩ := (b v hv).1 y hy
    obtain ⟨g1, g2, g3⟩ := hg v.1 y.1 y.2.1.shadow
    rw [j.state] at g1
    obtain ⟨f1, f2, -, f4⟩ := f n x hx
    have gr : Grows X.t (g v.1 y.1 y.2.1.shadow).state :=
      grows_set hx (y := y.1.2) (e' ▸ ⟨rfl, rfl, by simp [h1], fun _ h => h, fun h => ⟨h, rfl⟩⟩) g1
    refine ⟨⟨_, fine_set f (y := y.1.2) (e' ▸ ⟨f1, f2, by simp [h2], f4⟩) g1, rfl, by simpa only [g2] using j.logged, fun k a b l h => ?_,
      by simpa only [g3] using j.keys, by simpa only [g3] using j.nodup, j.loose⟩,
      by have := (a1 v hv).2.1; simp only [len, g2] at *; omega, c.trans (a1 v hv).2.2.1⟩
    rcases j.priv k a b l h with h | h
    · cases h
      exact Option.isSome_iff_exists.2 ⟨(n, y.1.2), dealer_iff.2 ⟨h2,
        by rw [g1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], by simp [e'], by simp [e'], by simp [e']⟩⟩
    · exact Dealt.grows gr (hD ▸ h)
  · have new : u.2 (.inl (.inr (.kappa (keys n l₀) (x.job, M) x.party l₀))) = Option.none := by
      by_contra h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (show (_, _) ∈ Dealt X.t from hD ▸ i.priv _ _ _ _ h)
      obtain ⟨c1, c2, -, -, c5⟩ := dealer_iff.1 hw
      obtain rfl : n = w.1 := Option.some.inj (h2.symm.trans c1)
      obtain rfl : x = w.2 := Option.some.inj (hx.symm.trans c2)
      simp [h1] at c5
    refine (mean_mono _ (g' := fun v => ind (Met v.2.1.shadow) + ind (v.1 l₀ ∈ S)) fun v hv => ?_).trans ?_
    · refine (mean_mono _ (g' := fun y => ind (Met y.2.1.shadow) + ind (v.1 l₀ ∈ S)) fun y _ =>
        (ind_mono fun h => ?_).trans (ind_or_le _ _)).trans ?_
      · simpa only [Met, (hg ..).2.1, (hg ..).2.2, Option.mem_def, Option.some.injEq, exists_eq_left'] using h
      · rw [mean_add_const]; exact add_le_add (by simpa using (b v hv).2) le_rfl
    · rw [mean_add]
      exact add_le_add (by simpa using a2) (fresh (X.small S (hS.trans le_add_self)) _ _ _ id injective_id _ u new)⟩
end Gyre.Keyed.Rare
