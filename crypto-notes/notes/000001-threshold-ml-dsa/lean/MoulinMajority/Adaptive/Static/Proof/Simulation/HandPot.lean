-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandPot`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandWell
open Moulin.Base MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
set_option exponentiation.threshold 700
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {n : ℕ} {D : Due G} {C : Crowd G}

section
variable {α γ : Type} (p : PMF α)
theorem av_comm (p' : PMF γ) (φ : α → γ → ℝ≥0∞) : avg p (fun a => avg p' (φ a)) = avg p' fun b => avg p fun a => φ a b :=
  mean_comm p p' φ
theorem av_mono {φ ψ : α → ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ ψ a) : avg p φ ≤ avg p ψ := mean_mono p h
theorem av_le {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ c) : avg p φ ≤ c := mean_le p h
theorem av_add (φ ψ : α → ℝ≥0∞) : avg p (fun a => φ a + ψ a) = avg p φ + avg p ψ := mean_add p φ ψ
theorem av_const (c : ℝ≥0∞) : avg p (fun _ => c) = c := mean_const p c
theorem av_bind (f : α → PMF γ) (φ : γ → ℝ≥0∞) : avg (p.bind f) φ = avg p fun a => avg (f a) φ := avg_bind p f φ
theorem av_map (f : α → γ) (φ : γ → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := mean_map p f φ
end

abbrev Coins (G : Setup) := Fin G.maxRuns → KP × ResharingField.Kq
def Sealed (s : State G) (ds : List (Due G)) (n : ℕ) : Prop := ∃ D ∈ ds[n]?, Shut s (crowdOf World.empty n D)
def mask (s : State G) (ds : List (Due G)) (δ : Coins G) (n : ℕ) : Vals := if Sealed s ds n then ResharingField.narrow (nth δ n) else 0
def member (w : World G) (s : State G) (ds : List (Due G)) (δ : Coins G) : World G × State G × Bool :=
  (shiftW (mask s ds δ) w, shiftS (mask s ds δ) s, false)
def budget (s : State G) (ds : List (Due G)) : ℕ := G.maxRuns - ds.length + #{n ∈ range ds.length | Sealed s ds n}
def pot (w : World G) (s : State G) (ds : List (Due G)) : ℝ≥0∞ :=
  (if ∃ C ∈ w.crowds ds, Rooted s C then 1 else 0) + budget s ds * (1 / 2 ^ 690)
def Good (g : Oracles) (w : World G) (s : State G) (ds : List (Due G)) : Prop := Well w g s ds ∧ ds.length ≤ G.maxRuns
structure Bounds (g : Oracles) (F : β × World G × State G × Bool → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  lost : ∀ r w s, F (r, w, s, true) = 0
  fam : ∀ r w s ds, Good g w s ds → avg (unif (Coins G)) (fun δ => F (r, member w s ds δ)) ≤ pot w s ds

theorem sealed_iff (w : World G) (h : ds[n]? = some D) : Sealed s ds n ↔ Shut s (crowdOf w n D) :=
  ⟨fun ⟨_, h', sh⟩ => Option.some.inj (h'.symm.trans h) ▸ sh, fun sh => ⟨D, h, sh⟩⟩
theorem crowd_mem (h : ds[n]? = some D) : crowdOf w n D ∈ w.crowds ds := mem_crowds.2 ⟨n, D, h, rfl⟩
theorem mask_ok (δ : Coins G) (n : ℕ) (C : Crowd G) (h : (w.crowds ds)[n]? = some C) : mask s ds δ n = 0 ∨ Shut s C := by
  rw [crowds_get] at h
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 h
  by_cases x : Sealed s ds n
  exacts [.inr ((sealed_iff w hD).1 x), .inl (if_neg x)]
theorem Sealed.of_tags (sub : s.tags ⊆ s'.tags) (h : Sealed s' ds n) : Sealed s ds n :=
  let ⟨D, hD, sh⟩ := h; ⟨D, hD, sh.1, fun ⟨τ, hτ, x⟩ => sh.2 ⟨τ, sub hτ, x⟩⟩
theorem Rooted.hand (h : Rooted s C) : C.t matches .reshare .. := by
  obtain ⟨⟨τ, hτ, u, h1⟩, all⟩ := h
  obtain ⟨_, _, _, e, -⟩ := all τ hτ u h1
  simp [e]
theorem Rooted.back (sub : s.tags ⊆ s'.tags) (h : Rooted s' C) (no : ¬ Shut s C) : Rooted s C :=
  ⟨not_not.1 fun x => no ⟨h.hand, x⟩, fun τ hτ => h.2 τ (sub hτ)⟩
def Calm (w : World G) (ds : List (Due G)) (s s' : State G) : Prop := s'.tags = s.tags ∨
  ∃ τ, s'.tags = τ :: s.tags ∧ ∀ C ∈ w.crowds ds, Shut s C → C.Under τ.2.1 → C.at τ.2.1 ≠ 1
theorem Calm.sub (h : Calm w ds s s') : s.tags ⊆ s'.tags := by
  rcases h with h | ⟨τ, h, -⟩ <;> rw [h]
  exact List.subset_cons_self ..
theorem Calm.shut (h : Calm w ds s s') (hC : C ∈ w.crowds ds) (sh : Shut s C) : Shut s' C := by
  refine ⟨sh.1, fun ⟨τ, hτ, u, h1⟩ => ?_⟩
  rcases h with h | ⟨τ', h, no⟩ <;> rw [h] at hτ
  · exact sh.2 ⟨τ, hτ, u, h1⟩
  · rcases List.mem_cons.1 hτ with rfl | hτ
    exacts [no C hC sh u h1, sh.2 ⟨τ, hτ, u, h1⟩]
theorem Calm.sealed (h : Calm w ds s s') : Sealed s' ds = Sealed s ds := funext fun _ => propext
  ⟨.of_tags h.sub, fun ⟨D, hD, sh⟩ => ⟨D, hD, h.shut (C := crowdOf w _ D) (crowd_mem hD) sh⟩⟩
theorem Bounds.stay {F : β × World G × State G × Bool → ℝ≥0∞} (B : Bounds g F) (h : Calm w ds s s') (good : Good g w s' ds) (r : β) :
    avg (unif (Coins G)) (fun δ => F (r, shiftW (mask s ds δ) w, shiftS (mask s ds δ) s', false)) ≤ pot w s ds := by
  have e : mask s' ds = mask s ds := by unfold mask; rw [h.sealed]
  rw [← e]
  refine (B.fam r w s' ds good).trans (add_le_add ?_ (by unfold budget; rw [h.sealed]))
  split_ifs with x y
  · rfl
  · obtain ⟨C, hC, rt⟩ := x
    exact absurd ⟨C, hC, rt.back h.sub fun sh => (h.shut hC sh).2 rt.1⟩ y
  all_goals exact zero_le

theorem tot_shift {x : Output} (hx : x ≠ .checkCoin) (e : Vals) (C : Crowd G) : (shiftC e C).tot x = C.tot x := by
  unfold Crowd.tot
  rw [total_apply, total_apply]
  exact congrArg (through G.point _ · 0) (funext fun j => lump_ne _ _ _ _ hx)
theorem r_shift (hG : G.Ok) (ok : C.t.Ok) (e : KP × ResharingField.Kq) : (shiftC (ResharingField.narrow e) C).r = C.r + e := by
  have : (shiftC (ResharingField.narrow e) C).tot .checkCoin = C.tot .checkCoin + ResharingField.narrow e := total_add_Z hG ok fun j hj => by
    simp [shiftC, lump, bump, (mem_sdiff.1 hj).1]
  rw [Crowd.r, this, ResharingField.wide_add, ResharingField.wide_narrow]; rfl
theorem root_rare (hG : G.Ok) (ok : C.t.Ok) (x : Vals) :
    avg (unif (KP × ResharingField.Kq)) (fun e => if Root (shiftC (ResharingField.narrow e) C) x then 1 else 0) ≤ 1 / 2 ^ 690 := by
  rcases ht : C.t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  iterate 2
    refine mean_le _ fun e _ => ?_
    rw [if_neg fun ⟨_, _, _, h, _⟩ => by cases ht.symm.trans h]; exact zero_le
  have new : C.t.receivers = G.members ρ := by rw [ht]; rfl
  have ne : (G.members ρ).Nonempty := by rw [ht] at ok; exact ok.2.2.2.2.2
  refine le_trans (mean_mono _ fun e _ => ?_) (rows_rare (x := G.point) (s := C.t.receivers \ G.corrupt)
    (by rw [new]; exact (point_injOn hG ρ).mono fun _ h => (mem_sdiff.1 h).1) (fun j _ => (point_le hG j).2)
    (f := G.f ρ) (new ▸ honest_on hG ne) (fun j => C.E j .keyMask) (C.tot .key) (C.tot .blind) x C.r)
  split_ifs with h1 h2
  · rfl
  · obtain ⟨_, _, _, h, rows, no⟩ := h1
    cases ht.symm.trans h
    have m : (fun j => (shiftC (ResharingField.narrow e) C).E j .keyMask) = fun j => C.E j .keyMask := funext fun j => lump_ne _ _ _ _ nofun
    change RowsAt G.point (C.t.receivers \ G.corrupt) _ (fun j => (shiftC (ResharingField.narrow e) C).E j .keyMask) _ _ x _ at rows
    rw [m, tot_shift (x := .key) nofun] at rows no
    rw [tot_shift (x := .blind) nofun, r_shift hG ok] at rows
    exact absurd ⟨rows, no⟩ h2
  all_goals exact zero_le
end MoulinMajority.Adaptive.Hand
