import LargeTables.Proof.Honest.Defs

/-! # An honest batch: points keep their shapes -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting.Fixed
open Program
variable {G : Setting} {F : G.Fixed} {ρ : G.Rg} {M : G.Moving} {sl sl' : G.H → G.Pts} {r : ℕ}
theorem Ok.low (ok : F.Ok) : G.f' < #(univ : Finset G.H) := by have := ok.ok.two_lt; omega
theorem Ok.deg (ok : F.Ok) (h : (G.kind ρ).Shape) : h.deg G.f < Fintype.card G.H := (h.deg_le G.f).trans_lt ok.low
theorem slice_prog (x : G.Wire ρ) : F.P.slice (.prog x) = 0 ∨ F.P.slice (.prog x) = F.P.round x := by
  simp only [Program.slice, Program.round]; cases F.P.role ρ x <;> simp
theorem pts_drafted {x : G.Held ρ} (h : F.P.Drafted x) (j : G.H) : F.pts sl j ρ x = (F.drafts j).1 ρ x + sl j ρ x := by
  obtain ⟨a, b, c⟩ := h
  cases x with
  | prog x => simp only [pts, points]; simp only [Program.slice] at a; cases e : F.P.role ρ x <;> simp_all
  | root l => exact absurd rfl (b l)
  | iota l => exact absurd rfl (c l)
  | _ => rfl
theorem pts_parity {x : G.Wire G.bit} {l : G.Lift ρ} (e : F.P.role G.bit x = .parity ρ l rfl) (j : G.H) :
    F.pts sl j G.bit (.prog x) = (G.down ρ l).red (F.pts sl j ρ (.seed l) + F.pts sl j ρ (.root l)) := by simp only [pts, points, e]
/-- Points read the slices of wires that stand. -/
theorem pts_congr (ok : F.Ok) (h : ∀ j ρ (x : G.Held ρ), F.P.slice x ≠ 0 → F.P.slice x ≤ r → sl j ρ x = sl' j ρ x) (j : G.H) (ρ : G.Rg) (x : G.Held ρ)
    (hx : F.P.Stands r ρ x) : F.pts sl j ρ x = F.pts sl' j ρ x := by
  cases x with
  | prog x =>
    have w := (ok.good.wires ρ x).2.2
    simp only [Stands, Program.round] at hx
    have k := h j ρ (.prog x)
    simp only [pts, points, Program.slice] at k ⊢
    cases e : F.P.role ρ x with
    | parity ρ' l b =>
      cases b
      rw [e] at w hx
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (isSome_of_liftRound w.2)
      have := ok.good.liftRound hu
      simp only
      rw [h j ρ' (.seed l) (by simp [Program.slice, hu]) (by simp only [Program.slice, hu, Option.isSome_some, if_true]; simp only at hx; omega), h j ρ' (.root l) w.2 hx]
    | kept n => rw [e] at w hx k; simp only at w hx k ⊢; rw [k (by omega) hx]
    | drawn => rw [e] at hx k; simp only at hx k ⊢; rw [k (by omega) hx]
    | chosen feed => rw [e] at hx k; simp only at hx k ⊢; rw [k (by omega) hx]
    | _ => rfl
  | root l => exact h j ρ _ hx.1 hx.2
  | iota l => exact h j ρ _ hx.1 hx.2
  | _ => simp only [pts, points]; rw [h j ρ _ hx.1 hx.2]
theorem pts_next (ok : F.Ok) (j : G.H) (ρ : G.Rg) (x : G.Held ρ) (hx : F.P.Stands M.taken ρ x) : F.pts (F.next M) j ρ x = F.pts M.slices j ρ x :=
  pts_congr ok (fun _ _ _ _ b => if_neg (by omega)) j ρ x hx
theorem through_next (ok : F.Ok) (s : G.σ) (ρ : G.Rg) (x : G.Held ρ) (hx : F.P.Stands M.taken ρ x) :
    through univ (F.pts (F.next M)) s ρ x = through univ (F.pts M.slices) s ρ x := Ring.extend_congr (fun j _ => pts_next ok j ρ x hx) _
theorem stands_of_slice {x : G.Held ρ} (a : F.P.slice x ≠ 0) (b : F.P.slice x ≤ r) : F.P.Stands r ρ x := by
  cases x with
  | prog x => have := slice_prog (F := F) x; simp only [Stands]; omega
  | _ => exact ⟨a, b⟩
/-- The second part of Alg. -/
def Shaped (F : G.Fixed) (r : ℕ) (sl : G.H → G.Pts) : Prop := ∀ ρ (x : G.Held ρ), F.P.slice x ≠ 0 → F.P.slice x ≤ r →
  (G.kind ρ).Fits univ ((F.P.held x).deg G.f) (F.pts sl · ρ x) ∧ (F.P.held x).values univ (F.pts sl · ρ x) ∈ (F.P.held x).domain
theorem fits_mono {k : Ring G.H G.σ} {d d' : ℕ} {S y} (h : k.Fits S d y) (le : d ≤ d') : k.Fits S d' y := let ⟨g, a, b⟩ := h; ⟨g, a.trans le, b⟩
theorem Shaped.fits (ok : F.Ok) (h : F.Shaped r sl) (ρ : G.Rg) (x : G.Held ρ) (hx : F.P.Stands r ρ x) : (G.kind ρ).Fits univ G.f' (F.pts sl · ρ x) := by
  have low {ρ : G.Rg} {x : G.Held ρ} (a : F.P.slice x ≠ 0) (b : F.P.slice x ≤ r) : (G.kind ρ).Fits univ G.f' (F.pts sl · ρ x) :=
    fits_mono (h ρ x a b).1 (Ring.Shape.deg_le ..)
  cases x with
  | prog x =>
    by_cases a : F.P.slice (.prog x) = 0
    swap
    · exact low a (by have := slice_prog (F := F) x; simp only [Stands] at hx; omega)
    have w := (ok.good.wires ρ x).2.2
    simp only [Stands, Program.round] at hx
    simp only [Program.slice] at a
    cases e : F.P.role ρ x with
    | idle => simpa only [pts, points, e] using (Ring.Has.zero (.id _) univ G.f').fits
    | stored l => simp only [pts, points, e]; exact fits_mono (ok.given ρ x (.inl ⟨l, e⟩)) (Ring.Shape.deg_le ..)
    | carried ρ' g x' m => simp only [pts, points, e]; exact fits_mono (ok.given ρ x (.inr ⟨_, _, _, _, e⟩)) (Ring.Shape.deg_le ..)
    | known m => simpa only [pts, points, e] using ((Ring.has_known m univ).mono (by unfold f'; omega)).fits
    | parity ρ' l b =>
      cases b
      rw [e] at w hx
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (isSome_of_liftRound w.2)
      have := ok.good.liftRound hu
      obtain ⟨_, a⟩ := Ring.fits_iff.1 (low (x := .seed l) (by simp [Program.slice, hu]) (by simp only [Program.slice, hu, Option.isSome_some, if_true]; simp only at hx; omega))
      obtain ⟨_, b⟩ := Ring.fits_iff.1 (low (x := .root l) w.2 hx)
      simpa only [pts_parity e] using ((a.add b).red (G.down ρ' l)).fits
    | kept n => rw [e] at w a; simp only at w a; omega
    | _ => simp [e] at a
  | _ => exact low hx.1 hx.2
theorem Shaped.guard (h : F.Shaped r sl) (x : G.Held ρ) (i) (hx : F.P.slice x ≤ r) : F.P.rowValue (through univ (F.pts sl)) (.guard x i) = 0 := by
  by_cases a : F.P.slice x = 0
  · exact F.P.rowValue_idle _ fun y => by simp [row, a]
  · rw [F.P.rowValue_guard _ a]; exact (h ρ x a hx).2.2 i

/-- What the slices add to the slots of a kept wire. -/
def added (F : G.Fixed) (M : G.Moving) (x : G.Wire ρ) : G.σ → G.P ρ :=
  ∑ v, ((F.P.value ρ v).map fun u => if u.wire = x then missing F.c (F.msgs M) ρ v u • u.unit else 0).getD 0
theorem added_mem (ok : F.Ok) (x : G.Wire ρ) : F.added M x ∈ (F.P.shape ρ x).domain := by
  refine sum_mem fun v _ => ?_
  rcases e : F.P.value ρ v with _ | u
  · exact zero_mem _
  · simp only [Option.map_some, Option.getD_some]; split_ifs with c
    exacts [c ▸ Ring.Shape.smul_mem _ (ok.good.values ρ v u e).2.2.1, zero_mem _]
theorem next_prog {x : G.Wire ρ} (h : F.P.slice (.prog x) = M.taken + 1) (j : G.H) : F.pts (F.next M) j ρ (.prog x) =
    (F.drafts j - F.c j).1 ρ (.prog x) + (G.kind ρ).fill (F.P.shape ρ x).used F.B (F.added M x) 0 j := by
  rw [pts_drafted (x := .prog x) ⟨by omega, nofun, nofun⟩, next, if_pos h]; simp only [Program.slices, added, Prod.fst_sub, Pi.sub_apply]; ring
theorem next_root {l : G.Lift ρ} (h : F.P.liftRound l = M.taken + 1) (j : G.H) : F.pts (F.next M) j ρ (.root l) =
    (G.kind ρ).fill univ F.B (fun s => (G.kind ρ).inn (F.P.roots F.c (F.msgs M) ρ l s)) 0 j := if_pos h
theorem next_iota {l : G.Lift ρ} (h : F.P.liftRound l = M.taken + 1) (j : G.H) : F.pts (F.next M) j ρ (.iota l) =
    (G.kind ρ).fill univ F.B (fun s => (G.kind ρ).inn fun b => _root_.Ring.inverse (-1 - 2 * F.P.roots F.c (F.msgs M) ρ l s b)) 0 j := if_pos h
theorem fill_laned (ok : F.Ok) (x : G.σ → (G.kind ρ).Lane → G.V ρ) :
    (G.kind ρ).Fits univ ((G.laned ρ).deg G.f) ((G.kind ρ).fill univ F.B (fun s => (G.kind ρ).inn (x s)) 0) ∧
    (G.laned ρ).values univ ((G.kind ρ).fill univ F.B (fun s => (G.kind ρ).inn (x s)) 0) = fun s => (G.kind ρ).inn (x s) := by
  have u := (ok.ok.shapes ρ).1.1
  have := Ring.fill_shape (m := fun s => (G.kind ρ).inn (x s)) (G.laned ρ) ok.card (ok.deg _) 0 (by simp [u])
  rwa [u] at this
theorem shaped_next (ok : F.Ok) (h : F.Shaped M.taken M.slices) : F.Shaped (M.taken + 1) (F.next M) := by
  intro ρ x a b
  by_cases c : F.P.slice x ≤ M.taken
  · simpa only [pts_next ok _ ρ x (stands_of_slice a c)] using h ρ x a c
  have e : F.P.slice x = M.taken + 1 := by omega
  have lan (y : G.σ → (G.kind ρ).Lane → G.V ρ) := And.intro (fill_laned ok y).1 ((fill_laned ok y).2 ▸ ((ok.ok.shapes ρ).1.2 _).2 fun s => ⟨y s, rfl⟩)
  have plain (d : F.P.Drafted x) (p : ∀ j, F.P.slices F.B F.c (F.msgs M) j ρ x = -(F.c j).1 ρ x) :
      (G.kind ρ).Fits univ ((F.P.held x).deg G.f) (F.pts (F.next M) · ρ x) ∧ (F.P.held x).values univ (F.pts (F.next M) · ρ x) ∈ (F.P.held x).domain := by
    have w := (ok.words ρ).1 x d
    have : (F.pts (F.next M) · ρ x) = fun j => (F.drafts j - F.c j).1 ρ x := funext fun j => by
      rw [pts_drafted d, next, if_pos e, p]; simp [sub_eq_add_neg]
    exact this ▸ w
  cases x with
  | prog x =>
    have w := (ok.words ρ).1 (.prog x) ⟨a, nofun, nofun⟩
    have m := added_mem (M := M) ok x
    have t := Ring.fill_shape (F.P.shape ρ x) ok.card (ok.deg _) 0 m.1
    simp only [next_prog e]
    obtain ⟨_, h1⟩ := Ring.fits_iff.1 w.1
    obtain ⟨_, h2⟩ := Ring.fits_iff.1 t.1
    exact ⟨(h1.add h2).fits, by rw [Ring.Shape.values_add]; exact add_mem w.2 (t.2.symm ▸ m)⟩
  | root l => simp only [next_root e]; exact lan _
  | iota l => simp only [next_iota e]; exact lan _
  | _ => exact plain ⟨a, nofun, nofun⟩ fun _ => rfl
end Setting.Fixed
end LargeTables
