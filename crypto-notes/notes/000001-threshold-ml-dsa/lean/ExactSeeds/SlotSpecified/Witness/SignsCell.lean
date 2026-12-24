import ExactSeeds.SlotSpecified.Witness.SignsPlan
import ExactSeeds.SlotSpecified.Proof.CellsRun
import ExactSeeds.SlotSpecified.Proof.Mirror
import ExactSeeds.SlotBatch.Proof.Joined.TransferTools
/-! # On uniform answers, the world under a stored key is the world with true points -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (hiddenKeys)
open Joined.Proof.Label
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (kidOf)
open Joined.Proof.Whole.Back (only_abs)
open Specified.Proof Specified.Proof.Cells
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out}
theorem via_agree {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {A : Q → Prop} {k k' : (c : Q) → Prog Q' R' (R c)}
    (e : ∀ c, A c → k c = k' c) {p : Prog Q R α} (o : Only A p) : p.via k = p.via k' := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample]; exact congrArg _ (funext fun b => ih b (o b))
  | hc c f ih => simp only [via_bind, via_call, e c o.1]; exact congrArg _ (funext fun r => ih r (o.2 r))
/-- Answers are read only after streams are named. -/
theorem onStore_same {kid : S.Kid} {v v' : Proof.Told Z (mat kid)} {key x} {w : Store Z kid} (s : Sound w.1)
    (e : w.1.1.known ≠ none → v = v') : onStore (Q := Empty) (R := fun _ => Unit) Z H ∅ kid (fun _ l => pure (v l)) key x w =
      onStore Z H ∅ kid (fun _ l => pure (v' l)) key x w := by
  rw [onStore_free, onStore_free, via_agree ?_ (tenant_fine (H := H) (C := ∅) (key := key) (ad := fun _ => True) s fun _ _ => trivial).1]
  rintro (z | ⟨j, l⟩) h
  · rfl
  · rw [e h.1]
/-- Answers from the first table under hidden keys, and else from the second. -/
def mixed {kid : S.Kid} (r told : Proof.Told Z (mat kid)) : Proof.Told Z (mat kid) := fun l =>
  if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus} then r l else told l

variable {rho : Rho} {s : Pair} (r told : Proof.Told Z (S.K.expandA rho)) (named : G.H → G.Wires)
/-- The facts on the world with true points. -/
structure Level (u : Cell Z (kidOf S rho s) × (G.H → G.Wires)) : Prop where
  hid : u.1.2.1 = r
  sound : Sound u.1.1.1
  blank : u.1.1.1.1.known = none → u.1.2.2 = none
  named : u.1.1.1.1.known ≠ none → u.1.2.2 = (some fun _ => .inr told) ∧ u.2 = named
variable {r told named}
theorem eager_eq (x : Under Z (S.K.expandA rho)) {u} (i : Level (s := s) r told named u) : Keyed.eager H ∅ s (told, named, x) u =
    (LowerBounds.Exact.law (onStore Z H ∅ (kidOf S rho s) (fun _ l => pure (mixed (kid := kidOf S rho s) r told l))
      (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) x u.1.1)).map fun y =>
        (y.1, (y.2, r, noted (kid := kidOf S rho s) told (u.1.1, u.1.2.2) x), pointed u.1.1.1.1 u.2 named x) := by
  obtain ⟨⟨w, r', o⟩, y⟩ := u
  obtain rfl : r' = r := i.hid
  have a := Cells.answer_eq (R := fun _ : Empty => Unit) H ∅ (kidOf S rho s) told
    (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s (pointed w.1.1 y named x)) x (w, o) r'
  have b : onStore (Q := Empty) (R := fun _ => Unit) Z H ∅ (kidOf S rho s) (fun _ l => pure (answers r' o l))
      (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s (pointed w.1.1 y named x)) x w = onStore Z H ∅ (kidOf S rho s)
        (fun _ l => pure (mixed (kid := kidOf S rho s) r' told l)) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) x w := by
    rw [onStore_same (v' := mixed (kid := kidOf S rho s) r' told) i.sound fun k => by
      obtain rfl : o = _ := (i.named k).1
      rfl]
    simp only [onStore]
    rw [Mirror.tenant_key (key' := truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) _ _ fun j hj => ?_]
    by_cases k : w.1.1.known = none
    · exact .inr ((i.sound.2 k).2 j)
    · have n : ¬ Mirror.Opens x := fun n => by obtain ⟨_, _, _, rfl⟩ := Mirror.opens_fix n; exact nomatch hj
      rw [Mirror.pointed_other n, show y = named from (i.named k).2]
      exact .inl rfl
  simp only [Keyed.eager]
  rw [a, b, Joined.Proof.Whole.Store.law_map, PMF.map_comp]
  rfl
theorem level_step (x : Under Z (S.K.expandA rho)) (u) (i : Level (s := s) r told named u) :
    ∀ y ∈ (Keyed.eager H ∅ s (told, named, x) u).support, Level (s := s) r told named y.2 := by
  intro y hy
  rw [eager_eq x i, PMF.mem_support_map_iff] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  have l : Leaves (fun y => Sound y.2.1 ∧ (y.2.1.1.known = u.1.1.1.1.known ∨ Fixes x ∧ u.1.1.1.1.known = none) ∧
      (Fixes x → y.2.1.1.known ≠ none)) (onStore (Q := Empty) (R := fun _ => Unit) Z H ∅ (kidOf S rho s)
        (fun _ l => pure (mixed (kid := kidOf S rho s) r told l)) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) x u.1.1) := by
    rw [onStore_free]
    exact leaves_map.2 (leaves_serve_result (Joined.Proof.Guess.leaves_via (tenant_fine (ad := fun _ => True) i.sound
      fun _ _ => trivial).2 _) _ _)
  obtain ⟨sound, k, n⟩ := Joined.Proof.Guess.law_leaves l b hb
  have opens : Fixes x ↔ Mirror.Opens x := by
    rcases x with _ | _ | _ | a | _
    case ask => cases a <;> rfl
    all_goals rfl
  refine ⟨rfl, sound, fun h => ?_, fun h => ?_⟩
  · have nf : ¬ Fixes x := fun a => n a h
    exact (noted_other (kid := kidOf S rho s) told (u.1.1, u.1.2.2) nf).trans (i.blank ((k.resolve_right fun a => nf a.1).symm.trans h))
  · by_cases k₀ : u.1.1.1.1.known = none
    · have fx : Fixes x := (k.resolve_left fun a => h (a.trans k₀)).1
      refine ⟨(noted_fix (kid := kidOf S rho s) told (u.1.1, u.1.2.2) fx).trans ((if_pos k₀).trans (by rw [show u.1.2.2 = none from i.blank k₀]; rfl)), ?_⟩
      obtain ⟨_, _, _, rfl⟩ := Mirror.opens_fix (opens.1 fx)
      exact if_pos k₀
    · by_cases fx : Fixes x
      · refine ⟨(noted_fix (kid := kidOf S rho s) told (u.1.1, u.1.2.2) fx).trans ((if_neg k₀).trans (i.named k₀).1), ?_⟩
        obtain ⟨_, _, _, rfl⟩ := Mirror.opens_fix (opens.1 fx)
        exact (if_neg k₀).trans (i.named k₀).2
      · exact ⟨(noted_other (kid := kidOf S rho s) told (u.1.1, u.1.2.2) fx).trans (i.named k₀).1,
          (Mirror.pointed_other (fun a => fx (opens.2 a)) ..).trans (i.named k₀).2⟩

theorem store_le (rid : S.E.Dg) (p : Prog (Under Z (S.K.expandA rho)) Under.Ans (Bytes × Sig)) :
    storeFails H (rid, rho, image (S.K.expandA rho) s) (mixed (kid := kidOf S rho s) r told) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) p ≤
      mean (lawWith (Keyed.eager H ∅ s) (handed told named p) ((Store.start Z (kidOf S rho s), r, none), 0)) fun z =>
        ind ¬ Done H (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s z.2.2) z.1 z.2.1.1.1.1 := by
  have first : Level (s := s) r told named ((Store.start Z (kidOf S rho s), r, none), 0) :=
    ⟨rfl, ⟨SeedEngine.Keyed.Proof.Inv.first _, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩, fun _ => rfl, fun h => absurd rfl h⟩
  have same (x w) : onStore (Q := Empty) (R := fun _ => Unit) Z H ∅ (rid, rho, image (S.K.expandA rho) s)
      (fun _ l => pure (mixed (kid := kidOf S rho s) r told l)) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) x w =
      onStore Z H ∅ (kidOf S rho s) (fun _ l => pure (mixed (kid := kidOf S rho s) r told l)) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) x w :=
    congrArg (fun p => _ <$> Prog.serve _ p _) (Mirror.tenant_eq _ _ _ x w.1)
  have abs := only_abs (A := fun _ => True) (h := fun x u => Keyed.eager H ∅ s (told, named, x) u)
    (h' := fun x w => LowerBounds.Exact.law (onStore Z H ∅ (kidOf S rho s) (fun _ l => pure (mixed (kid := kidOf S rho s) r told l))
      (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) x w)) (fun u => u.1.1) (Inv := Level (s := s) r told named)
    (fun x u _ i => by rw [eager_eq x i, PMF.map_comp]; exact PMF.map_id _) (fun x u _ i => level_step x u i) (only_true p) first
  rw [storeFails, Joined.Proof.Guess.law_serve, handed, lawWith_via]
  simp only [same, lawWith_call]
  refine (congrArg (mean · _) abs.symm).trans_le ((mean_map _ _ _).trans_le (mean_ind_mono _ fun z hz n d => n ?_))
  have i := lawWith_inv (Inv := Level (s := s) r told named) (fun x u i => level_step (H := H) x u i) p first z hz
  by_cases k : z.2.1.1.1.1.known = none
  · obtain ⟨j, -, u, hu, -⟩ := d.2.1
    rw [((i.sound.2 k).2 j).2.2] at hu
    cases hu
  · rw [(i.named k).2] at d
    exact d

theorem toCell : ToCell := by
  intro Γ G S Z H rid rho s named p A
  rw [← Joined.Proof.Transfer.Tools.mean_mix (mixed (kid := kidOf S rho s)) fun a b => funext fun l => by
    simp only [mixed]; split_ifs <;> rfl]
  exact mean_mono _ fun told _ => mean_mono _ fun r _ => store_le rid p
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
