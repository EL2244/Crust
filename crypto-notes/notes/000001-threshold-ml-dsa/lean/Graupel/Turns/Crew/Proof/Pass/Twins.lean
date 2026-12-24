import Graupel.Turns.Crew.Proof.FollowEnds
import Graupel.Turns.Crew.Proof.Keeps
import Graupel.Turns.Crew.Proof.Pass.Kept
/-! # Graupel by turns, the count at a pass: each entry of Graupel's record has a twin by turns -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold Common.Hop Follow Paths
open Graupel.Proof.Text (leaves_then)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest}
  {c w : Config (scheme F Z)} {u : Late} {γ : Ghost E} {d : Low F Z} {side : Side E} {l l' : Noted}

/-- The pad inputs at the view v. -/
def moved (v : Digest) (z : Context × Context) : Context × Context := ({ z.1 with view := v }, { z.2 with view := v })
variable (c γ l l') in
def Twinned : Prop := ∀ i r z, (i, r, z) ∈ l' → ∃ e ∈ γ.opened, e.party = i ∧ e.run = r ∧ ∃ o v x,
  .openers (F.hash e.low) o ∈ γ.hashed ∧ .values (F.hash (.openers (F.hash e.low) o)) v ∈ γ.hashed ∧
  z.1.view = F.hash (.values (F.hash (.openers (F.hash e.low) o)) v) ∧ (v z.1.attempt).isSome ∧
  .step i r (.inr (.values v)) (Output.other (.responseShares x)) [] ∈ c.log.events ∧
  (i, r, moved (F.hash (.values (F.hash (.openers (F.hash e.high) o)) v)) z) ∈ l
variable (g table handle C) in
structure Both (s : Left F Z × Noted) (t : Farther F Z) : Prop where
  tied : Follow.Tied F Z C g table handle s.1 (t.1, t.2.1)
  shares : ∀ j ∈ C, (s.1.1.state j : State E).secrets = (t.2.1.1.state j : State E).secrets
  twins : Twinned s.1.1 s.1.2.2 s.2 t.2.2

/-! ## Moves -/
theorem left_grows (keeps : Keeps) (h : Rel F Z C g table handle c u γ d w side) (x) :
    Leaves (fun y => Grows u γ y.2.2.1 y.2.2.2 ∧ c.log.events ⊆ y.2.1.log.events) (leftHost F Z C x (c, u, γ)) := by
  have k := keeps E F Z C _ _ call lowCell handle c.state u γ h.sound
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact leaves_then (k.1 z) fun _ v => ⟨v.2, List.Subset.refl _⟩
  · rw [leftHost, hosting_step]
    split_ifs with ok
    swap; · exact ⟨.refl, List.Subset.refl _⟩
    rcases e : input Z (c.state i : State E).secrets x with _ | y
    · exact ⟨.refl, List.subset_cons_self ..⟩
    · exact leaves_then (k.2 i (fun m => ok.1 ((h.logs.corrupt.1 i).2 m)) r y fun _ _ _ _ v => input_noSign Z (y := .sign ..) (v ▸ e))
        fun _ v => ⟨v.2.1, List.subset_cons_self ..⟩
  · exact ⟨.refl, List.Subset.refl _⟩
  · exact x.elim
theorem left_closes (h : Rel F Z C g table handle c u γ d w side) (i r v) :
    Leaves (fun y => ∀ x n, y.1 = some (.other (.responseShares x), n) → i ∉ C ∧ .values (γ.under i r) v ∈ y.2.2.2.hashed ∧
      .step i r (.inr (.values v)) (Output.other (.responseShares x)) [] ∈ y.2.1.log.events)
      (leftHost F Z C (.step i r (.inr (.values v))) (c, u, γ)) := by
  rw [leftHost, hosting_step]
  split_ifs with ok
  swap; · exact nofun
  have hi : i ∉ C := fun m => ok.1 ((h.logs.corrupt.1 i).2 m)
  have same : u.guarded C (c.state i) r (.values v) = .values v := by
    rcases guarded_cases (u := u) (C := C) (r := r) (c.state i) (.values v) with a | ⟨_, _, _, _, _, _, _, -, a, -⟩
    exacts [a, nomatch a]
  have act := ghost_other (F := F) (Z := Z) (C := C) (u := u) (γ := γ) (r := r) (h.sound.secrets i hi).1 (.values v)
  simp only [same] at act
  refine leaves_then (P := fun y => ∀ x, y.1.1 = .other (.responseShares x) → .values (γ.under i r) v ∈ y.2.2.hashed)
    ((congrArg (Leaves _) act).mpr (leaves_then (walk_step F _ _ _ r (.values v) nofun).leaves ?_)) fun y k x n e => ?_
  · rintro ⟨⟨o, s⟩, m⟩ ⟨ρ, a⟩ x e
    obtain rfl : o = .responseShares x := Output.other.inj e
    cases a with
    | closed _ _ _ _ _ _ _ _ e' => cases e'; exact .tail _ (.head _)
  · have e : y.1.1 = .other (.responseShares x) := congrArg Prod.fst (Option.some.inj e)
    exact ⟨hi, k x e, e ▸ List.mem_cons_self ..⟩
theorem right_shares (x : Move (scheme F Z)) (t : Right F Z) : Leaves (fun y => ∀ j,
    (y.2.2.1.state j : State E).secrets = (t.2.1.state j : State E).secrets) (rightHost F Z C x t) := by
  have all {α : Type} (p : Below F Z α) (s : Under F Z) : Leaves (fun y => ∀ j,
      (y.2.1.state j : State E).secrets = (s.1.state j : State E).secrets) (p.serve (lowHost F Z C) s) := by
    induction p generalizing s with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun b => ih b s
    | ask y k ih =>
      refine leaves_bind (p := lowHost F Z C y s) (P := fun r => ∀ j, (r.2.1.state j : State E).secrets = (s.1.state j : State E).secrets)
        ?_ fun r v => leaves_imp (ih r.1 r.2) fun _ v' j => (v' j).trans (v j)
      rcases y with m | z
      exacts [leaves_imp (Release.Up.hosting_keeps _ _ _ _ _ m s.1 s.2) fun _ v j => (v j).1, leaves_map _ fun _ _ => rfl]
  exact leaves_then (all ..) fun _ v => v
theorem Twinned.mono (h : Twinned c γ l l') {c' : Config (scheme F Z)} {u' γ' n} (a : Grows u γ u' γ') (b : c.log.events ⊆ c'.log.events) :
    Twinned c' γ' (n ++ l) l' := fun i r z m =>
  let ⟨e, me, p, q, o, v, x, h1, h2, h3, h4, h5, h6⟩ := h i r z m
  ⟨e, a.opened me, p, q, o, v, x, a.hashed h1, a.hashed h2, h3, h4, b h5, List.mem_append_right _ h6⟩
theorem twinned_new (h : Rel F Z C g table handle c u γ d w side)
    (shares : ∀ j ∈ C, (c.state j : State E).secrets = (d.state j : State E).secrets) {i r v x n} {c' : Config (scheme F Z)} {u' γ'}
    (a : Grows u γ u' γ') (hi : i ∉ C) (listed : .values (γ.under i r) v ∈ γ'.hashed)
    (event : .step i r (.inr (.values v)) (Output.other (.responseShares x)) [] ∈ c'.log.events) :
    Twinned c' γ' (entries F Z c.state (.step i r (.inr (.values v))) (some (.other (.responseShares x), n)) ++ l)
      (entries F Z d.state (.step i r (.inr (.values v))) (some (.other (.responseShares x), n))) := fun i' r' z m => by
  obtain ⟨t, rid, view, live, b, k, y, run, hk, hy, opens, e⟩ := mem_entries.1 m
  cases e
  have same (j) : (d.state j : State E).secrets = (c.state j : State E).secrets := by
    by_cases m : j ∈ C
    exacts [(shares j m).symm, by rw [h.lowered j m]; rfl]
  have fit := h.sound.runs i hi r
  rw [h.lowered i hi] at run
  obtain ⟨view', run', rfl⟩ : ∃ view', (c.state i : State E).run r = .told t rid view' live ∧ view = γ.under i r := by
    revert run
    show lowRun _ ((c.state i : State E).run r) = _ → _
    cases (c.state i : State E).run r <;> rintro ⟨⟩
    exact ⟨_, rfl, rfl⟩
  rw [run'] at fit
  obtain ⟨e, runs, -, o, rfl, low, -, mem⟩ := fit
  refine ⟨e, a.opened runs.1, runs.2.1, runs.2.2.1, o, v, x, a.hashed mem, low ▸ listed, by rw [low]; rfl, ?_, event,
    List.mem_append_left _ (mem_entries.2 ⟨t, rid, _, live, b, k, y, run', hk, hy, ?_, by rw [same]; rfl⟩)⟩
  · show (v b).isSome
    rw [hy]; rfl
  · simpa only [Release.Opens, Release.plaintext, same] using opens
theorem sim_kept (keeps : Keeps) {x} (sim : Sim F Z C g table handle x) (s t) (X X' : _ → ℝ≥0∞) (h : Both C g table handle s t)
    (le : ∀ r s' t', Both C g table handle s' t' → X (r, s') ≤ X' (r, t')) (top : ∀ y, X y ≤ 1)
    (broken : ∀ r (t' : Farther F Z), ¬ Apart F.toPrimitives t'.1.2.hashed → 1 ≤ X' (r, t')) :
    avg (fixed g (keeping (leftHost F Z C) x s)) X ≤ avg (fixed g (rightKept F Z C x t)) X' := by
  obtain ⟨⟨c, u, γ⟩, l⟩ := s
  obtain ⟨⟨w, side⟩, ⟨d, k⟩, l'⟩ := t
  have rel : Rel F Z C g table handle c u γ d w side := h.tied
  have new : Leaves (fun y => Grows u γ y.2.2.1 y.2.2.2 → Twinned y.2.1 y.2.2.2 (entries F Z c.state x y.1 ++ l) (entries F Z d.state x y.1))
      (leftHost F Z C x (c, u, γ)) := by
    rcases x with _ | ⟨i, r, _ | (_ | _ | _ | _ | _ | _ | v)⟩ | _ | _ <;>
      try exact leaves_imp (leaves_true _) fun _ _ _ _ _ _ m => absurd m List.not_mem_nil
    refine leaves_imp (left_closes rel i r v) fun ⟨y, c', u', γ'⟩ p a => ?_
    rcases y with _ | ⟨_ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), n⟩ <;> first
      | exact fun _ _ _ m => absurd m List.not_mem_nil | exact let ⟨b, e, f⟩ := p _ _ rfl; twinned_new rel h.shares a b e f
  rw [keeping, right_kept x w side (d, k) l' fun i n => by
    have hi : i ∉ C := fun m => n (rel.log ▸ (rel.logs.corrupt.1 i).2 m)
    rw [rel.copies i hi, rel.lowered i hi]; exact (rel.sound.secrets i hi).1, fixed_map, fixed_map, avg_map, avg_map]
  refine avg_within (fun y m => And.intro (mem_fixed (left_grows keeps rel x) g y m)
    (And.intro (mem_fixed new g y m) (mem_fixed (hosting_keeps _ _ x (c, u, γ)) g y m))) (mem_fixed (right_shares x _) g)
    (sim (c, u, γ) ((w, side), d, k) _ _ rel (fun r s' t' tied => ?_) (fun y => ?_) fun r t' no => ?_) <;> dsimp only
  · split_ifs with a b
    exacts [le _ _ _ ⟨tied, fun j m => (congrArg State.secrets (a.2.2 j ((rel.logs.corrupt.1 j).2 m))).trans ((h.shares j m).trans (b j).symm),
      fun i r z m => (List.mem_append.1 m).elim (a.2.1 a.1.1 i r z) (h.twins.mono a.1.1 a.1.2 i r z)⟩, le_top, zero_le, zero_le]
  · split_ifs; exacts [top _, zero_le]
  · split_ifs; exacts [broken _ _ no, le_top]
end Graupel.Turns.Crew.Pass
