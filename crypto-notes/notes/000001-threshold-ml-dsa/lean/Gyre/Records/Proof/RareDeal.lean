import Gyre.Records.Proof.RareReads
import Gyre.Keyed.Proof.FollowBlind
/-! # A dealing in game 4: the dealer's own digest is fresh -/
noncomputable section
namespace Gyre.Records.Rare
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim)
open Gyre.Keyed (leaves_bind leaves_true)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {X : Ctx p π}

def Dealt (t : State p π) : Set (Batch p π × Party p) := {a | (t.dealer a.1 a.2).isSome}
theorem mem_dealt {s : State p π} {sid : Batch p π} {i : Party p} : (sid, i) ∈ Dealt s ↔ ∃ n x,
    sid.2 i = some n ∧ s.procs[n]? = some x ∧ x.party = i ∧ x.job = sid.1 ∧ x.members.map (·.1) = some sid.2 := by
  simp only [Dealt, Set.mem_setOf_eq, Option.isSome_iff_exists, State.dealer, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨fun ⟨_, n, h1, x, ⟨h2, h3⟩, _⟩ => ⟨n, x, h1, h2, h3⟩, fun ⟨n, x, h1, h2, h3⟩ => ⟨_, n, h1, x, ⟨h2, h3⟩, rfl⟩⟩
/-- A process keeps its party and job, and its list once it has one. -/
def Stays (x y : Proc p π) : Prop := y.party = x.party ∧ y.job = x.job ∧ (x.members.isSome → y.members = x.members)
def Kept (s s' : State p π) : Prop := ∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, s'.procs[n]? = some y ∧ Stays x y
theorem kept_same {s s' : State p π} (e : s'.procs = s.procs) : Kept s s' := fun _ x h => ⟨x, e ▸ h, rfl, rfl, fun _ => rfl⟩
theorem kept_set {s s' : State p π} {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y)
    (k : Stays x y) : Kept s s' := fun m w hw => by
  rw [e]; by_cases h : n = m
  · subst h; rw [hx] at hw; cases hw
    exact ⟨y, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], k⟩
  · exact ⟨w, by rw [List.getElem?_set_ne h]; exact hw, rfl, rfl, fun _ => rfl⟩
theorem Dealt.grows {t t' : State p π} (g : Kept t t') : Dealt t ⊆ Dealt t' := fun a h => by
  obtain ⟨n, x, h1, h2, h3, h4, h5⟩ := mem_dealt.1 h
  obtain ⟨y, hy, k1, k2, k3⟩ := g _ _ h2
  have : x.members.isSome := by cases e : x.members <;> simp_all
  exact mem_dealt.2 ⟨n, y, h1, hy, k1.trans h3, k2.trans h4, by rw [k3 this]; exact h5⟩
section
variable {Q : Type} {R : Q → Type} {P : β → Prop} {c : Prog Q R α}
theorem leaves_pure {b : β} (h : P b) : Leaves P (pure b : Prog Q R β) := h
theorem leaves_then {F : α → Prog Q R β} (h : ∀ a, Leaves P (F a)) : Leaves P (c >>= F) := leaves_bind (leaves_true c) fun a _ => h a
theorem leaves_map {f : α → β} {P' : α → Prop} (h : Leaves P' c) (h' : ∀ a, P' a → P (f a)) : Leaves P (f <$> c) := by
  rw [← bind_pure_comp]; exact leaves_bind h h'
theorem leaves_any {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) := leaves_map (leaves_true c) fun a _ => h a
theorem leaves_elim {d : Prog Q R β} {f : α → Prog Q R β} (x : Option α) (h : Leaves P d) (hf : ∀ a, Leaves P (f a)) :
    Leaves P (x.elim d f) := by cases x; exact h; exact hf _
end
section
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem test_leaves (x : Proc p π) (sid D h s a) : Leaves (fun r => Stays x r.2) (test enc x sid D h s a) := by
  unfold test; dsimp only
  repeat' first
    | with_reducible first | apply leaves_then | apply leaves_pure | intro _
    | exact ⟨rfl, rfl, fun _ => rfl⟩ | split | (dsimp only; split)
theorem step_leaves {n} {x : Proc p π} {s : State p π} (hx : s.procs[n]? = some x) (sid e mv) :
    Leaves (fun r => Kept s r.2) (step enc Γ H E n x sid e mv s) := by
  have test (D h t a) : Leaves (fun r => Kept s r.2) ((fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$>
      test enc x sid D h t a) := leaves_map (test_leaves ..) fun _ k => kept_set hx rfl k
  unfold step; dsimp only
  repeat' first
    | with_reducible first | exact test .. | apply leaves_then | apply leaves_pure | apply leaves_any | apply leaves_elim | intro _
    | split | (dsimp only; split) | exact kept_same rfl | exact kept_set hx rfl ⟨rfl, rfl, fun _ => rfl⟩
theorem drive_leaves (mv) (s : State p π) (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none) :
    Leaves (fun r => Kept s r.2) (drive enc Γ H E mv s) := by
  have new (y : Proc p π) (s' : State p π) (e : s'.procs = s.procs ++ [y]) : Kept s s' := fun n x h =>
    ⟨x, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, rfl, rfl, fun _ => rfl⟩
  unfold drive
  split
  · exact leaves_any fun _ => kept_same rfl
  · split
    · exact leaves_then fun _ => leaves_then fun _ => kept_same rfl
    · exact kept_same rfl
  · split; swap; · exact kept_same rfl
    refine leaves_then fun _ => ?_
    split
    · exact leaves_then fun _ => leaves_then fun _ => new _ _ rfl
    · exact kept_same rfl
  · refine leaves_then fun _ => ?_
    split; swap; · exact kept_same rfl
    refine leaves_pure ?_
    cases Reshare.pick .. <;> exact kept_same rfl
  · next e => exact absurd ((hm _ _ _ _ _ rfl).symm.trans e) (by simp)
  · exact kept_same rfl
  · next hx => exact leaves_elim _ (kept_same rfl) fun _ => step_leaves enc Γ H E hx ..
  · exact kept_same rfl
end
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
structure Deals (X : Ctx p π) (S : Set Digest) (c : Sim p π (Option (α × Digest))) : Prop where
  out : ∀ u, X.Inv u → len u ≤ X.L →
    (∀ r ∈ (den c u).support, (∃ t, Inv t (Dealt t) X.U r.2) ∧ len r.2 ≤ len u ∧ r.2.1.clash = u.1.clash) ∧
    mean (den c u) (fun r => ind (Met r.2.1.shadow ∨ ∃ y ∈ r.1, y.2 ∈ S)) ≤ ind (Met u.1.shadow) + X.δ
variable {keys : ℕ → Party p → Key} {S : Set Digest}
theorem Deals.none (hD : X.D = Dealt X.t) : Deals (α := α) X S (pure none) := ⟨fun u i _ => by
  rw [den_pure, mean_pure]
  refine ⟨fun r hr => ?_, (ind_mono fun h => by simpa using h).trans le_self_add⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨⟨X.t, hD ▸ i⟩, le_rfl, rfl⟩⟩
theorem Deals.bind {c : Sim p π β} {P : β → Prop} {f : β → Sim p π (Option (α × Digest))} (h : Good X c 0 P)
    (hf : ∀ b, P b → Deals X S (f b)) : Deals X S (c >>= f) := ⟨fun u i e => by
  obtain ⟨h1, h2⟩ := h.out u i e
  have h3 (r) (hr : r ∈ (den c u).support) := (hf r.1 (h1 r hr).2.2.2).out r.2 (h1 r hr).1 (by have := (h1 r hr).2.1; omega)
  rw [den_bind, mean_bind]
  refine ⟨fun r hr => ?_, (mean_mono _ fun r hr => (h3 r hr).2).trans ?_⟩
  · obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := (h3 w hw).1 r hr; have h1 := h1 w hw
    exact ⟨this.1, by omega, this.2.2.trans h1.2.2.1⟩
  · rw [mean_add_const]; exact add_le_add (by simpa using h2) le_rfl⟩
variable (z : Seeds p.N π) (width : Batch p π → Script p π → ℕ) (enc : Text p π → Bytes)
theorem admit_leaves (σ n) (x : Proc p π) (M e a b c) :
    Leaves (fun r => r.isSome → x.members = none ∧ M x.party = some n) (checkList enc σ n x M e a b c) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by
    show _ → _; split
    · next h => exact fun _ => ⟨h.1, h.2.1⟩
    · simp
theorem publish_leaves (x : Proc p π) (M e links k coins mine κ item γ sigma) :
    Leaves (fun r => ∃ o, r.2 = { x with members := some (M, e), out := k, coins, own := o, mine })
      (publish enc x M e links k coins mine κ item γ sigma) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨_, rfl⟩
theorem Deals.core (hD : X.D = Dealt X.t) (hS : S.encard ≤ X.U.encard) {n : ℕ} {x : Proc p π}
    (hx : X.t.procs[n]? = some x) {M} (h1 : x.members = Option.none) (h2 : M x.party = some n) (e links coins mine)
    (l₀ : Party p) (item : (Party p → Digest) → Party p → Rows p Fq) (γ sigma)
    (g : (Party p → Digest) → Sent p π × Proc p π → Shadow p π → Shadow p π)
    (hg : ∀ κ y s, (g κ y s).state.procs = s.state.procs.set n y.2 ∧ (g κ y s).hashed = s.hashed ∧ (g κ y s).entries = s.entries) :
    Deals X S (do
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
    have gr : Kept X.t (g v.1 y.1 y.2.1.shadow).state := kept_set hx (y := y.1.2) g1 (e' ▸ ⟨rfl, rfl, by simp [h1]⟩)
    refine ⟨⟨_, rfl, by simpa only [g2] using j.logged, fun k a b l h => ?_,
      by simpa only [g3] using j.keys, by simpa only [g3] using j.nodup, j.loose⟩,
      by have := (a1 v hv).2.1; simp only [len, g2] at *; omega, c.trans (a1 v hv).2.2.1⟩
    rcases j.priv k a b l h with h | h
    · cases h
      exact mem_dealt.2 ⟨n, y.1.2, h2,
        by rw [g1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], by simp [e'], by simp [e'], by simp [e']⟩
    · exact Dealt.grows gr (hD ▸ h)
  · have new : u.2 (.inl (.inr (.kappa (keys n l₀) (x.job, M) x.party l₀))) = Option.none := by
      by_contra h
      obtain ⟨m, w, c1, c2, -, -, c5⟩ := mem_dealt.1 (show (_, _) ∈ Dealt X.t from hD ▸ i.priv _ _ _ _ h)
      obtain rfl : n = m := Option.some.inj (h2.symm.trans c1)
      obtain rfl : x = w := Option.some.inj (hx.symm.trans c2)
      simp [h1] at c5
    refine (mean_mono _ (g' := fun v => ind (Met v.2.1.shadow) + ind (v.1 l₀ ∈ S)) fun v hv => ?_).trans ?_
    · refine (mean_mono _ (g' := fun y => ind (Met y.2.1.shadow) + ind (v.1 l₀ ∈ S)) fun y _ =>
        (ind_mono fun h => ?_).trans (ind_or_le _ _)).trans ?_
      · simpa only [Met, (hg ..).2.1, (hg ..).2.2, Option.mem_def, Option.some.injEq, exists_eq_left'] using h
      · rw [mean_add_const]; exact add_le_add (by simpa using (b v hv).2) le_rfl
    · rw [mean_add]
      exact add_le_add (by simpa using a2) (fresh (X.small S (hS.trans le_add_self)) _ _ _ id injective_id _ u new)⟩
end Gyre.Records.Rare
