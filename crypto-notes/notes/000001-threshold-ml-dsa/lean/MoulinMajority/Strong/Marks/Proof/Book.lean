import MoulinMajority.Strong.Marks.Statement
import MoulinMajority.Strong.Proof.Book
/-! # The ideal signer with its list of released marks, at fixed oracles -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Stage)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure serve_bind)
open Common.Hop (leaves_map leaves_bind leaves_true)
open scoped ENNReal
variable {α β : Type}

variable (C : Caps) (g : Fixed)
def bookAnswer (x : IdealSigner.Call) (σ : Kept) : Box.X (x.Reply × Kept) :=
  (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> IdealSigner.answer C (IdealSigner.step C) x σ.1
def onBook (p : Over α) (σ : Kept) : PMF (α × Kept) := fixed g (p.serve (bookAnswer C) σ)
theorem onBook_pure (a : α) (σ) : onBook C g (pure a) σ = PMF.pure (a, σ) := rfl
theorem onBook_bind (p : Over α) (f : α → Over β) (σ) : onBook C g (p >>= f) σ = (onBook C g p σ).bind fun r => onBook C g (f r.1) r.2 := by
  unfold onBook; rw [serve_bind, fixed_bind]
theorem onBook_map (f : α → β) (p : Over α) (σ) : onBook C g (f <$> p) σ = (onBook C g p σ).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, onBook_bind]; rfl
theorem onBook_call (x : IdealSigner.Call) (σ) : onBook C g (call x) σ = fixed g (bookAnswer C x σ) :=
  congrArg (fixed g) (bind_pure (bookAnswer C x σ))
/-- Without the list, this is the ideal signer. -/
theorem onBook_drop (p : Over α) (σ : Kept) : (onBook C g p σ).map (fun r => (r.1, r.2.1)) =
    fixed g (p.serve (IdealSigner.answer C (IdealSigner.step C)) σ.1) := by
  induction p generalizing σ with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext fun b => ih b σ))
  | ask x k ih =>
    refine (congrArg _ (fixed_bind ..)).trans ((PMF.map_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm))
    rw [bookAnswer, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun y => ih _ _)
/-- A bound against the ideal signer holds with the list, for payoffs that may read what is known of the list. -/
theorem lift_le {X : Type} {x : PMF X} {p : Over α} {σ : Kept} {F : X → ℝ≥0∞} {F' : α × Kept → ℝ≥0∞} {Q : α × Kept → Prop}
    (hQ : ∀ r ∈ (onBook C g p σ).support, Q r)
    (h : avg x F ≤ avg (fixed g (p.serve (IdealSigner.answer C (IdealSigner.step C)) σ.1)) fun r => ⨅ B, ⨅ _ : Q (r.1, r.2, B), F' (r.1, r.2, B)) :
    avg x F ≤ avg (onBook C g p σ) F' := by
  rw [← onBook_drop, Up.mean_map] at h
  exact h.trans (Up.mean_mono _ fun r hr => iInf₂_le r.2.2 (hQ r hr))
theorem each_keeps : ∀ (n : ℕ) (f : Fin n → Over β) (P : ℕ → Kept → Prop) (σ : Kept), P 0 σ →
    (∀ (i : Fin n) σ, P i σ → ∀ r ∈ (onBook C g (f i) σ).support, P (i + 1) r.2) → ∀ r ∈ (onBook C g (each n f) σ).support, P n r.2
  | 0, _, _, _, h, _ => fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  | n + 1, f, P, σ, h, s => fun r hr => by
    simp only [each, onBook_bind, PMF.mem_support_bind_iff, onBook_pure, PMF.mem_support_pure_iff] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    exact each_keeps n (fun i => f i.succ) (fun m => P (m + 1)) a.2 (s 0 σ h a ha) (fun i => s i.succ) b hb

variable {C g} {M : ℕ → ℕ → Fin 4 → Bytes → Prop} {R : ℕ → Bytes → ℕ × ℕ → Prop} {σ : Kept}
theorem calm_call {x : IdealSigner.Call} (hx : Calm x) (σ : Kept) :
    Leaves (fun r => Same σ.1 r.2.1 ∧ r.2.2 = σ.2) (bookAnswer C x σ) := by
  have e (r) : shown σ.1 x r = [] := by rcases x with _ | _ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> first | rfl | cases hx
  refine leaves_bind (P := fun r => Same σ.1 r.2) ?_ fun r h => ⟨h, by simp only [e, List.nil_append]⟩
  rcases x with z | cls | ⟨of, x⟩ <;> simp only [IdealSigner.answer]
  · exact leaves_map _ fun _ => .refl _
  · split_ifs
    swap; · exact Same.refl _
    refine fun s => ⟨fun of b i T ⟨k, hk, e⟩ => .inr ?_, fun of b i T ⟨k, hk, e⟩ =>
      ⟨k, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1).trans hk, e⟩⟩
    by_cases c : of < σ.1.length
    · exact ⟨k, (List.getElem?_append_left c).symm.trans hk, e⟩
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hk); cases e
  · split
    swap; · exact Same.refl _
    rename_i k hk
    refine leaves_bind (calm_step x of hx k) fun
      | none, _ => Same.refl _
      | some r, h => same_set hk (h r rfl).1 (h r rfl).2
theorem calm_keeps {p : Over α} (hp : Tidy' Calm (fun _ => True) p) (h : Noted M R σ) : ∀ r ∈ (onBook C g p σ).support, Noted M R r.2 :=
  fun r hr => (ends_serve'' (g := g) (Inv := Noted M R) (fun _ s hx i y hy =>
    let ⟨a, b⟩ := Shared.Gauss.Core.support_fixed g (calm_call (C := C) hx s) y hy
    show Noted M R (y.2.1, y.2.2) from b ▸ i.same a) hp σ h r hr).2
variable {of b : ℕ} {i : Fin 4}
theorem use_cases (u : IdealSigner.Use) (σ : Kept) {E : Option u.Value × Kept → Prop} (none' : E (none, σ))
    (some' : ∀ k pk t, σ.1[of]? = some k → k.live = some (pk, t) → ∀ y ∈ (fixed g (IdealSigner.use C (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries)).support,
      ∀ r ∈ y, E (some r.1, σ.1.set of { k with tries := r.2 }, shown σ.1 (.under of (.use u)) (some r.1) ++ σ.2)) :
    ∀ r ∈ (onBook C g (call (IdealSigner.Call.under of (.use u))) σ).support, E r := by
  intro r hr
  have e : shown σ.1 (.under of (.use u)) none = [] := by cases u <;> rfl
  rw [onBook_call, bookAnswer, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  simp only [IdealSigner.answer] at hy
  split at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; exact (congrArg (fun B => E (none, σ.1, B ++ σ.2)) e).mpr none'
  rename_i k hk
  simp only [IdealSigner.step] at hy
  split at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; exact (congrArg (fun B => E (none, σ.1, B ++ σ.2)) e).mpr none'
  rename_i pk t hl
  rw [fixed_map, fixed_map, PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨_ | z, hz, rfl⟩ := hy
  exacts [by exact (congrArg (fun B => E (none, σ.1, B ++ σ.2)) e).mpr none', some' k pk t hk hl _ hz z rfl]
theorem commit_call (h : Noted M R σ) {m W} (new : ∀ k pk t T, σ.1[of]? = some k → k.live = some (pk, t) → k.tries.get b i = some T →
      M of b i (Up.Table.mu g pk m)) : ∀ r ∈ (onBook C g (call (IdealSigner.Call.under of (.use (.commit b i m W)))) σ).support,
    Noted M R r.2 ∧ Others of b i σ.1 r.2.1 := by
  refine use_cases _ σ ⟨h, .refl _ _ _ _⟩ fun k pk t hk hl y hy r hr => ?_
  simp only [IdealSigner.use] at hy
  split at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; cases hr
  rename_i x gn gr a e y₀ hT
  split_ifs at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; cases hr
  rw [fixed_bind, show fixed g (digest _ pk m) = PMF.pure (Up.Table.mu g pk m) from rfl, PMF.pure_bind, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨p, -, hy⟩ := hy
  cases (PMF.mem_support_pure_iff ..).1 hy; cases hr
  exact ⟨h.staged hk hT nofun (.opened _ _ p) _ fun _ e => Option.some.inj e ▸ new k pk t _ hk hl hT, others_staged hk hT _ _⟩
theorem test_call (h : Noted M R σ) {c} : ∀ r ∈ (onBook C g (call (IdealSigner.Call.under of (.use (.test b i c)))) σ).support,
    Noted M R r.2 ∧ Others of b i σ.1 r.2.1 := by
  refine use_cases _ σ ⟨h, .refl _ _ _ _⟩ fun k pk t hk hl y hy r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  split at hr
  swap; · cases hr
  rename_i x gn gr a e y₀ mu w p hT
  cases hr
  exact ⟨h.staged hk hT nofun (.gated mu w p c _) k.tries.mus fun _ e => Option.some.inj e ▸ h.mus _ _ _ _ _ ⟨k, hk, hT⟩ rfl,
    others_staged hk hT _ k.tries.mus⟩
theorem release_call (h : Noted M R σ) {no τ : ℕ} (new : ∀ k T mu w p y, σ.1[of]? = some k →
      k.tries.get (8 * no + τ / 4) (.ofNat 4 τ) = some T → T.stage = .gated mu w (some p) p.c y → Accepts k.cls.row y T.gr → R of (mu ++ p.ct) (no, τ)) :
    ∀ r ∈ (onBook C g (call (IdealSigner.Call.under of (.use (.release (8 * no + τ / 4) (.ofNat 4 τ))))) σ).support,
      Noted M R r.2 ∧ Others of (8 * no + τ / 4) (.ofNat 4 τ) σ.1 r.2.1 := by
  refine use_cases _ σ ⟨h, .refl _ _ _ _⟩ fun k pk t hk hl y hy r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  split at hr
  swap; · cases hr
  rename_i x gn gr a e y₀ mu w p c v hT
  split_ifs at hr with d acc
  all_goals cases hr
  all_goals refine ⟨?_, others_staged hk hT _ k.tries.mus⟩
  swap; · exact h.staged hk hT nofun .done k.tries.mus nofun
  have s := h.staged hk hT nofun .done k.tries.mus nofun
  obtain ⟨O, e1, n, c'⟩ := h.book
  have st (o ho) := done_stays hk hT nofun .done k.tries.mus (c' o ho).1
  subst d
  refine ⟨s.mus, ((of, mu ++ p.ct), no, τ) :: O, ?_, List.nodup_cons.2 ⟨fun m => ?_, n⟩, List.forall_mem_cons.2 ⟨⟨⟨_, (at_staged hk hT ..).2 ((if_pos ⟨rfl, rfl, rfl⟩).mpr rfl), rfl⟩,
    new k _ mu w p v hk hT rfl acc⟩, fun o ho => ⟨(st o ho).2, (c' o ho).2⟩⟩⟩
  · simp only [shown, hk, Option.bind_some, hT, Option.map_some, List.map_cons, ← e1]; rfl
  · obtain ⟨o, ho, e⟩ := List.mem_map.1 m
    exact (st o ho).1 (by obtain ⟨⟨_, _⟩, _, _⟩ := o; cases e; exact ⟨rfl, rfl, rfl⟩)
end MoulinMajority.Strong.Marks
