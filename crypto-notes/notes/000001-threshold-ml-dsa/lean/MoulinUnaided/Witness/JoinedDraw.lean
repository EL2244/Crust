import MoulinUnaided.Joined.Draw
import MoulinUnaided.Witness.Joined
/-! # A draw that skips the redraw is not right -/
noncomputable section
namespace MoulinUnaided.Joined.Drawing
open Classical Common Common.Threshold Moulin Finset Function
open Moulin.Engine (Account prior)
/-- The draw that skips the redraw and hands out the secrets of the run. -/
def stale (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) : Engine.Draw (rest Q Z C R) := fun v a u out w =>
  (rest Q Z C R).enter v (Engine.honestPart (a.entry u out)) w
/-- **Control.** On a key generation this draw is not `Right`. -/
def Stale : Prop := ∀ (Q : Caps) (Z : Members) C R, 1 ≤ Q.resharings → 1 ≤ Q.batches → Z.Ok C → ∀ ρ, (⟨.make ρ⟩ : Job Z C R).Ok →
  ¬ (stale Q Z C R).Right layout

variable {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem fitOf (ok : Z.Ok C) {ρ} (h : Z.T ρ ≤ #(Z.on ρ)) : Fit (· ∈ C) (Z.com ρ) := (ok.2 ρ).resolve_right fun e =>
  absurd (e.2.1.trans (h.trans_eq (card_eq_zero.2 (image_eq_empty.1 e.1)))) (by omega)
/-- Each valid task of the engine is a fit task of the scheme. -/
theorem task_fit (ok : Z.Ok C) (key) (t : Job Z C R) (ht : t.Ok) : (taskOf key t).Fit (· ∈ C) := by
  obtain ⟨ρ | ⟨S, ρ, no, K⟩ | ⟨S, ρ, no, ρ'⟩⟩ := t
  · exact fitOf ok (ht.1 ρ rfl)
  · have s : S ⊆ Z.on ρ := ht.2.1
    have c : #(S.image Z.card) = #S := card_image_of_injOn ((card_mono ok ρ).injOn.mono (coe_subset.2 s))
    exact ⟨fitOf ok (ht.2.2.1.trans (card_le_card s)), image_subset_image s, c ▸ ht.2.2.1⟩
  · have s : S ⊆ Z.on ρ := ht.2.1
    have c : #(S.image Z.card) = #S := card_image_of_injOn ((card_mono ok ρ).injOn.mono (coe_subset.2 s))
    exact ⟨fitOf ok (ht.2.2.1.trans (card_le_card s)), image_subset_image s, c ▸ ht.2.2.1, fitOf ok (ht.1 ρ' rfl)⟩
/-- So the branch that draws is taken on each kind of task, with corrupt parties, once the caps are 1 or more. -/
theorem takes (Q : Caps) (h1 : 1 ≤ Q.resharings) (h2 : 1 ≤ Q.batches) (ok : Z.Ok C) (key sid) (t : Job Z C R) (ht : t.Ok) :
    Takes Q C .empty sid (taskOf key t) := by
  have f := task_fit ok key t ht
  refine ⟨rfl, ?_⟩
  revert f
  generalize taskOf key t = s
  intro f
  cases s <;> simp [Prep.name, Prep.empty, Prod.le_def, h1, h2, f]
/-- The share of one MAC key. -/
def ψ (i : ℕ) (f : ℕ → Fetched) : F := ((f i).keying.2.2.2.1 0).1
theorem handed_fixed (v : Entry) (e : Moulin.Engine.Outputs (Z.setup C R)) (i) {f f'} (h : f ∈ (handed v e).support)
    (h' : f' ∈ (handed v e).support) : ψ i f = ψ i f' := by
  unfold handed at h h'
  obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨d', -, h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
  obtain ⟨x', -, h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
  rw [(PMF.mem_support_pure_iff ..).1 h, (PMF.mem_support_pure_iff ..).1 h']
  simp only [ψ, kept]
  split_ifs
  all_goals rfl
theorem mem_law (M : PMF Auth) (δ : F) : ∃ x ∈ (Keying.law M).support, x.Δ.2.2.1 0 = δ := by
  obtain ⟨m, hm⟩ := M.support_nonempty
  obtain ⟨w1, h1⟩ := (IdealSigner.wide (5 * 256)).support_nonempty
  obtain ⟨w2, h2⟩ := (IdealSigner.wide 21).support_nonempty
  refine ⟨⟨m, 0, 0, default, (0, 0, fun _ => δ, 0, 0), w1, w2⟩, ?_, rfl⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨(0, 0, default, (0, 0, fun _ => δ, 0, 0)), PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨m, hm, (PMF.mem_support_bind_iff ..).2 ⟨w1, h1, (PMF.mem_support_bind_iff ..).2
    ⟨w2, h2, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
attribute [local irreducible] names
theorem redrawn_free (v : Entry) (a : Account (Z.setup C R)) (u out) {c} (e : taskOf v.key a.t = .keygen c)
    (hi : (Task.keygen c).lead (· ∈ C) ∉ C ∧ (Task.keygen c).lead (· ∈ C) ∈ c.parties) :
    ∃ n : F, ∀ δ : F, ∃ f ∈ (redrawn v a u out).support, ψ ((Task.keygen c).lead (· ∈ C)) f = δ - n := by
  refine ⟨((∑ i ∈ (Task.keygen c).S.erase ((Task.keygen c).lead (· ∈ C)), (names v a u out).keying i +
    (names v a u out).keying none).2.2.2.1 0).1, fun δ => ?_⟩
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  obtain ⟨x, hx, hδ⟩ := mem_law (authOf s <$> unif F) δ
  obtain ⟨y, hy⟩ := (Extra.law (Task.keygen c).size).support_nonempty
  refine ⟨kept C (.keygen c) (Live a.t (Layout.unlisted out.told)) (deliver (· ∈ C) (.keygen c) (names v a u out)
    ⟨x.total s, 0, x.wide, 0⟩ y), ?_, ?_⟩
  · unfold redrawn
    simp only [e]
    exact (PMF.mem_support_bind_iff ..).2 ⟨s, hs, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩,
      (PMF.mem_support_bind_iff ..).2 ⟨y, hy, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  · rw [ψ, kept, if_pos ⟨hi.1, .inl hi.2⟩]
    simp only [trim, deliver, if_true, sub_sub]
    rw [← hδ]; rfl
theorem across {O α β : Type} {V : O → Type} {ν : (z : O) → PMF (V z)} {g : α → β} {p : PMF α} {T μ}
    (e : μ = lazyT ν (g <$> sample p : Prog O V β) T) {a} (h : a ∈ p.support) : (g a, T) ∈ μ.support :=
  e ▸ (PMF.mem_support_bind_iff ..).2 ⟨a, h, (PMF.mem_support_pure_iff ..).2 rfl⟩
attribute [local irreducible] layout handed redrawn
theorem stale_fails : Stale := fun Q Z C R h1 h2 ok ρ ht h => by
  obtain ⟨coins, a, u, out, e, hc⟩ := Witness.accounts Z C R _ ok ht
  let w : (rest Q Z C R).σ := (⟨⟨(), []⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False)
  let v : Entry := ⟨0, default, 0, 0⟩
  have tk := takes Q h1 h2 ok default 0 a.t (e ▸ ht)
  have eq := (h v a u out coins w (fun _ => none) trivial hc).trans
    ((joined_draws_right Q Z C R 0 ok).2.2 v a u out coins w (fun _ => none) trivial hc).symm
  have et : taskOf v.key a.t = .keygen (Z.com ρ) := by rw [e]; rfl
  have ld := lead_eq ok v.key (e ▸ ht : a.t.Ok) hc.2.2.1
  have hm := mem_sdiff.1 hc.2.1.2.2.2.1
  rw [et] at ld
  obtain ⟨n, hn⟩ := redrawn_free v a u out et (by
    rw [ld]; exact ⟨fun c => hm.2 (mem_bad.2 c), mem_image_of_mem _ (by have := hm.1; rw [e] at this; exact this)⟩)
  rw [draw, if_pos tk] at eq
  have all (δ : F) : ∃ f ∈ (handed v (Engine.honestPart (a.entry u out))).support,
      ψ ((Task.keygen (Z.com ρ)).lead (· ∈ C)) f = δ - n := by
    obtain ⟨f, hf, hψ⟩ := hn δ
    have m := across eq hf
    rw [stale, show (rest Q Z C R).enter v (Engine.honestPart (a.entry u out)) w = _ from if_pos tk] at m
    obtain ⟨g, hg, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    have := congrArg (fun y => y.1.2.1.shared.1.1.drawn 0) ((PMF.mem_support_pure_iff ..).1 m)
    simp only [v, update_self, Option.some.injEq] at this
    exact ⟨g, hg, this ▸ hψ⟩
  obtain ⟨f, hf, a0⟩ := all 0
  obtain ⟨g, hg, a1⟩ := all 1
  exact zero_ne_one (sub_left_injective (a0.symm.trans ((handed_fixed _ _ _ hf hg).trans a1)))
end MoulinUnaided.Joined.Drawing
