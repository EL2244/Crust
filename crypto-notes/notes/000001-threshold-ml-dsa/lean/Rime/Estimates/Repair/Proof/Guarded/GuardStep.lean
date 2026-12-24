import Rime.Estimates.Proof.Guarded.GuardStep
import Rime.Estimates.Repair.Proof.Guarded.GuardDraw
open Common.Hop Rime.Estimates.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} {L : Type} {e : L} {st} {w : Watch T} {C' : PieceSet G}
  {R : Asks T → Dig → Party G → L → T.Link → w.M → Prop}
def spot : Dealt.Ora (T.redo L e st) → Dealt.Ora T | .s x => .s x | .f y => .f y | .own i u => .own i u | .pair i j u => .pair i j u
def read : (z : Dealt.Ora (T.redo L e st)) → (spot z).Ans → z.Ans | .s _, v | .f _, v | .own .., v | .pair .., v => v
def pulled (g : Table T) : Table (T.redo L e st) := fun z => read z (g (spot z))
theorem asks_pulled (g : Table T) (i k) : asks (pulled (e := e) (st := st) g) i k = asks g i k := by
  funext x
  cases x with
  | pair j u => simp only [asks, Dealt.serves]; split <;> rfl
  | _ => rfl
theorem ready_pulled (g : Table T) (sid : Dig) (sh : Party G → Option ((PieceSet G → Pair) × (Party G → Key))) (l : List (Party G)) :
    fixed (pulled (e := e) (st := st) g) (l.mapM fun i => (sh i).elim (pure true) fun a =>
      T.ready i a.1 <$> (noise (T.tag sid) (T.label sid) i).via (Dealt.serves (T := T.redo L e st) i a.2)) =
    fixed g (l.mapM fun i => (sh i).elim (pure true) fun a =>
      T.ready i a.1 <$> (noise (T.tag sid) (T.label sid) i).via (Dealt.serves i a.2)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mapM_cons, fixed_bind, ih, fixed_pure]
    congr 1
    cases sh i with
    | none => rfl
    | some a => simp only [Option.elim, fixed_map]; rw [fixed_serves, fixed_serves, asks_pulled]
export Rime.Estimates.Strict (avg_fmap)
def relink (s : Dealt.State (T.redo L e st)) (k : Party G × ℕ × ℕ → T.Link) : Dealt.State T :=
  ⟨s.rho, s.A, s.ks, s.star, s.img, s.shares, s.lost, s.group, k, s.log⟩
variable (R) in
def Linked (g : Table T) (s : Dealt.State (T.redo L e st)) (k : Party G × ℕ × ℕ → T.Link) (m : Party G × ℕ × ℕ → w.M) : Prop := ∀ l,
  (∃ γ E y, s.group = some γ ∧ s.shares l.1 = some (E, y) ∧ R (asks g l.1 y) γ.gid l.1 (s.links l) (k l) (m l)) ∨
    (s.links l = e ∧ k l = T.empty ∧ m l = w.empty)
variable (R) in
def Agree (g : Table T) (s : Dealt.State (T.redo L e st)) (t : State w) : Prop := t.s = relink s t.s.links ∧ Linked R g s t.s.links t.mem
theorem Linked.keep {g : Table T} {s s' : Dealt.State (T.redo L e st)} {k m} (h : Linked R g s k m) (a : s'.links = s.links)
    (b : ∀ γ, s.group = some γ → s'.group = some γ) (c : ∀ i y, s.shares i = some y → s'.shares i = some y) : Linked R g s' k m :=
  fun l => (h l).imp (fun ⟨γ, E, y, u, v, r⟩ => ⟨γ, E, y, b _ u, c _ _ v, a ▸ r⟩) fun r => a ▸ r
theorem step_le (H : w.Mirrors e st R) {g : Table T} {s t} (h : Agree R g s t) (x : Dealt.Call (T.redo L e st)) (F F' : _ → ℝ≥0∞)
    (le : ∀ r s' r' (t' : State w), t'.fire.isSome ∨ r = back x r' ∧ Agree R g s' t' → F (r, s') ≤ F' (r', t')) :
    avg (fixed (pulled g) (Dealt.answer C' x s)) F ≤ avg (fixed g (w.answer C' (lax x) t)) F' := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, k, _⟩, m, fire⟩ := t
  obtain ⟨eq, lk⟩ := h
  cases eq
  replace lk : Linked R g s k m := lk
  have stay (r') : F (back x r', s) ≤ F' (r', ⟨relink s k, m, fire⟩) := le _ _ _ _ (.inr ⟨rfl, rfl, lk⟩)
  have one {a b} (h : F a ≤ F' b) : avg (fixed (pulled (e := e) (st := st) g) (pure a)) F ≤ avg (fixed g (pure b)) F' :=
    (avg_pure ..).trans_le (h.trans_eq (avg_pure ..).symm)
  cases x with
  | s x => exact one (stay _)
  | f y => exact one (stay _)
  | tries =>
    by_cases c : s.star = none
    · simp only [lax, Watch.answer, Dealt.answer, c, if_true]
      refine (avg_fmap ..).trans_le (le_trans ?_ ((avg_fmap ..).trans (avg_fmap ..)).ge)
      refine Hyb.avg_mono _ fun r => le _ _ _ _ (.inr ⟨rfl, rfl, ?_⟩)
      exact lk.keep rfl (fun _ => id) fun _ _ => id
    · simp only [lax, Watch.answer, Dealt.answer, c, if_false]
      exact one (stay _)
  | deal img =>
    refine one ?_
    dsimp only; split
    · exact le _ _ _ _ (.inr ⟨rfl, rfl, lk.keep rfl (fun _ => id) fun _ _ => id⟩)
    · exact stay _
  | load i E y =>
    refine one ?_
    dsimp only; split
    · generalize (if i ∈ C'.1 then E else _) = E'
      split_ifs with a b
      · refine le _ _ _ _ (.inr ⟨rfl, rfl, lk.keep rfl (fun _ => id) fun j _ u => ?_⟩)
        have n : j ≠ i := fun c => by simp [← c, u] at a
        simpa only [update_of_ne n] using u
      · exact le _ _ _ _ (.inr ⟨rfl, rfl, lk.keep rfl (fun _ => id) fun _ _ => id⟩)
      · exact stay _
    · exact stay _
  | name gid sid vs =>
    rcases u : s.img with _ | img <;> simp only [lax, Watch.answer, Dealt.answer, u]
    · exact one (u ▸ stay _)
    by_cases c : s.group = none ∧ ∀ i, Honest i → (s.shares i).isSome
    · rw [if_pos c, if_pos c]
      refine (avg_fmap ..).trans_le (le_trans ?_ ((avg_fmap ..).trans (avg_fmap ..)).ge)
      rw [ready_pulled]
      refine Hyb.avg_mono _ fun r => le _ _ _ _ (.inr ⟨rfl, rfl, ?_⟩)
      exact lk.keep rfl (fun _ u => by simp [u] at c) fun _ _ => id
    · rw [if_neg c, if_neg c]
      exact one (u ▸ stay _)
  | request i l free y =>
    rcases u : s.group with _ | γ <;> rcases v : s.shares i with _ | ⟨E, y'⟩ <;> simp only [lax, Watch.answer, Dealt.answer, u, v]
    iterate 3 exact one (u ▸ stay _)
    · have r : R (asks g i y') γ.gid i (s.links (i, l)) (k (i, l)) (m (i, l)) := by
        rcases lk (i, l) with ⟨_, _, _, u', v', r⟩ | ⟨a, b, c⟩
        · cases u.symm.trans u'; cases v.symm.trans v'; exact r
        · rw [a, b, c]; exact H.start ..
      refine (avg_fmap ..).trans_le (le_trans ?_ (avg_fmap ..).ge)
      rw [fixed_serves, fixed_serves, asks_pulled]
      refine H.step _ γ ⟨i, _, E⟩ _ y _ _ _ _ _ r fun r' r o => le _ _ _ _ (o.imp (fun o => by simp [o]) fun ⟨a, b, c⟩ => ⟨?_, ?_, fun l' => ?_⟩)
      · exact Prod.ext a b
      · simp only [relink, b]
      · by_cases d : l' = (i, l)
        · subst d; exact .inl ⟨γ, E, y', rfl, v, by simpa only [update_self] using c⟩
        · simpa only [update_of_ne d, u] using lk l'
theorem fire_stays (g : Table T) (x : Dealt.Call T) {t : State w} (h : t.fire.isSome) :
    ∀ r ∈ (fixed g (w.answer C' x t)).support, r.2.fire.isSome := by
  have k : Ends g (w.answer C' x t) (·.2.fire.isSome) := by
    cases x with
    | request i l free y =>
      rw [Watch.answer]; split
      · exact ends_map (ends_any _) fun _ _ => by simp [h]
      · exact ends_pure h
    | _ => exact ends_map (ends_any _) fun _ _ => h
  exact k
theorem avg_lax (H : w.Mirrors e st R) (g : Table T) (x : Dealt.Call T) (t : State w) (F : _ → ℝ≥0∞) :
    avg (fixed g (w.answer C' x t)) (fun r => F (r.1, r.2.s)) = avg (fixed g (Dealt.answer C' x t.s)) F := by
  cases x with
  | request i l free y =>
    rcases u : t.s.group with _ | γ <;> rcases v : t.s.shares i with _ | ⟨E, y'⟩ <;> simp only [Watch.answer, Dealt.answer, u, v]
    iterate 3 exact (avg_pure ..).trans (avg_pure ..).symm
    rw [avg_fmap, avg_fmap, fixed_serves, fixed_serves, ← H.same _ _ _ _ _ _ (t.mem (i, l)), avg_fmap]
  | _ => rw [Watch.answer, fixed_map, avg_map]; rfl; all_goals nofun
end Rime.Estimates.Repair.Strict
