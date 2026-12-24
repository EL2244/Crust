import Ml87.Glaze.Groups.Proof.Pool.SimPoolSteps
import Ml87.Glaze.Groups.Proof.Pool.SimPoolReady
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimPool` for keys on small groups.
/-! # The last hop at Link, Check and the end of the final check -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {s : Left Γ ν} {t : Right Γ ν}

/-- A step of a pool in the last hybrid. -/
def poolL (k : Public) (i : Party Γ.ρ) (s : Own Γ) (id : Sid) (x : In₂ Γ) : Top Γ (Said₂ Γ × Own Γ) := do
  if (← mid (.look i id)) = none then pure (.inner .refused, s) else
    (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)
/-- A step of a pool by its code. -/
def poolR (i : Party Γ.ρ) (s : State₂ Γ) (id : Sid) (x : In₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x
/-- The two codes of the step `x` agree. -/
def Agree (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public) (i : Party Γ.ρ) (id : Sid) (x : In₂ Γ) : Prop :=
  ∀ {p g H u w st a b tr}, LowRel (ν := ν) C k g H u w st a b → u.seats i id = some p → u.tr = some tr → Till (lowL C) (lowR ν C Qa Qs (some i)) LowSt.Bad
    (pooling C i tr id p u x) a ((roundOf C (g, H, u, a) i id p).next tr i x) b (Stepped C k i id g H w st)
theorem till_pool (h : Rel C k s t) {i} (hi : i ∉ C) (run) {id x} (ag : Agree ν C Qa Qs k i id x) :
    Till (topHost ν C Qa) (outerR ν C Qa Qs k i run) Below.Bad (poolL k i (s.1.2 i) id x) s.2
      ((poolR i (t.st i) id x).via fun y => call (R := Steps.Ans Γ) (.inl y)) (t.stand, t.2) fun r r' =>
        r.1.1 = r'.1.1 ∧ r.1.2 = s.1.2 i ∧ Rel C k (s.1, r.2) ((t.log, update t.st i r'.1.2, r'.2.1), r'.2.2) := by
  have st := h.parties.stand i hi
  refine Till.left (top_look' ..) ?_
  unfold Till
  rw [outerR_low]
  rcases hp : s.up.seats i id with _ | p
  · have : (t.st i).2 id = none := by simp only [st, hp, Option.map_none]
    simp only [poolR, this, Option.map_none, if_true, Option.elim_none, lawWith_pure]
    exact Coupled.pure (.inr ⟨rfl, rfl, by rw [update_eq_self]; exact h⟩)
  have round : (t.st i).2 id = some (roundOf C s i id p) := by simp only [st, hp, Option.map_some]
  simp only [poolR, round, Option.map_some, reduceCtorEq, if_false, Option.elim_some, lawWith_seq, lawWith_map, top_hash', PMF.bind_map]
  erw [lowR_hash]
  rw [ro_eq, ro_eq, show (t.st i).1.1 = k by rw [st], show t.2.2 _ = _ from h.tables.hash _, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine Coupled.bind' (coupled_support (Coupled.refl _) fun a ha b e => (⟨e, ha⟩ : a = b ∧ a ∈ _)) ?_
  rintro o _ ⟨rfl, ho⟩
  have h₁ := (h.hash (peek_eq ho)).keyHash (update_self ..)
  simp only [Function.comp_apply]
  erw [top_pool' C Qa hi _ _ (update s.hash k.pk.encode (some o), s.2.2) hp]
  · rw [PMF.map_comp]
    refine Coupled.map (coupled_mono (ag (tr := take 64 o) h₁ hp rfl) ?_)
    rintro ⟨⟨y, u⟩, a⟩ ⟨y', b⟩ (e | ⟨e, r⟩)
    · exact .inl (.inr e)
    · obtain rfl : y = y'.map (·.1) := e
      cases y'
      · exact .inr ⟨rfl, rfl, by simp only [Option.elim_none, update_eq_self]; exact r⟩
      · exact .inr ⟨rfl, rfl, r⟩
  · rcases e : s.up.tr with _ | x
    · rfl
    · obtain ⟨o', h, rfl⟩ := h.tables.tr x e
      rw [peek_eq ho o' h]; rfl
theorem follows_of {i run x} (hx : ∀ id l, x ≠ .toss id l) (hx' : ∀ id S B, x ≠ .list id S B) (c : ∀ s t, Rel C k s t → i ∉ C →
    Till (topHost ν C Qa) (outerR ν C Qa Qs k i run) Below.Bad (stepping k i run (.inr x) (s.1.2 i)) s.2 (outer i (.inr x) (t.st i))
      (t.stand, t.2) fun r r' => r.1.1 = r'.1.1 ∧
        Rel (ν := ν) C k ((s.log, update s.1.2 i r.1.2), r.2) ((t.log, update t.st i r'.1.2, r'.2.1), r'.2.2)) :
    Follows ν C Qa Qs k (.step i run (.inr x)) := fun s t h => by
  by_cases ok : Runs C Qa Qs s.log i run (.inr x)
  swap
  · rw [left_refused _ _ _ _ ok, right_refused _ _ _ _ (h.log ▸ ok)]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  rw [left_step _ _ _ _ ok, right_step _ _ _ _ (h.log ▸ ok) hx]
  refine Coupled.map (coupled_mono (c s t h ok.1) fun r r' e => e.imp_right fun e => ?_)
  simp only [← e.1]
  exact ⟨trivial, e.2.logged _ _ _ _ fun _ _ _ e => absurd e (hx' _ _ _)⟩
theorem follows_pool {i run id x} (hx : ∀ id l, x ≠ .toss id l) (hx' : ∀ id S B, x ≠ .list id S B) (e : ∀ s, stepping k i run (.inr x) s = poolL k i s id x)
    (e' : ∀ s, outer i (.inr x) s = (poolR i s id x).via fun y => call (R := Steps.Ans Γ) (.inl y)) (ag : Agree ν C Qa Qs k i id x) :
    Follows ν C Qa Qs k (.step i run (.inr x)) := follows_of hx hx' fun s t h hi => by
  rw [e, e']
  exact (till_pool h hi run ag).mono fun r r' e => ⟨e.1, by rw [e.2.1, update_eq_self]; exact e.2.2⟩
theorem follows_ready (i run id) : Follows ν C Qa Qs k (.step i run (.inr (.ready id))) := follows_of (by simp) (by simp) fun s t h hi => by
  refine (till_pool h hi run (x := .ready id) fun h hp _ => till_pass h hp).seq (top_stays ν C Qa) fun r r' e => Till.map ?_
  have := till_ready Qa Qs e.2.2 hi run id fun _ => true
  rw [show Right.st ((t.log, update t.st i r'.1.2, r'.2.1), r'.2.2) i = r'.1.2 from update_self ..] at this
  simp only [Right.st, update_idem] at this
  exact Till.mono this fun y y' e => And.intro (congrArg _ e.1) e.2
theorem onPool : OnPool := fun Γ ν C Qa Qs k x _ _ hx => by
  rcases x with y | ⟨i, run, x | x⟩ | i | ⟨c, x⟩ <;> try cases hx
  cases x <;> cases hx
  · exact follows_pool (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) fun h hp e => till_link h hp e _
  · exact follows_pool (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) fun h hp _ => till_check h hp _ _ _
  · exact follows_ready _ _ _

end Glaze.Game.Joined.Hybrid
