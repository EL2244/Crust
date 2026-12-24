import Ml87.Glaze.Joined.Proof.Pool.SplitCell
-- A copy of `Glaze.Joined.Proof.Pool.SplitPads` at the constants of ML-DSA-87.
/-! # The private pads and masks, moved from the base into cells -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid.Apart
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

abbrev Masks (Γ : Setting) := Name Γ → Option (Option Four)
/-- The base `b` holds the pads `T` and the masks `W` in its private tables, and it agrees with `u` on all that other calls read. -/
structure Padded (tied : Set (Name Γ)) (W : Masks Γ) (b : BaseSt Γ) (T : Sid × ℕ → Party Γ.ρ × Party Γ.ρ → Option Quartet) (u : BaseSt Γ) : Prop where
  rest : b.2 = u.2
  keys : b.1.K = u.1.K
  ora : b.1.ora = u.1.ora
  pub : b.1.pub = u.1.pub
  pads : ∀ id n a c, b.1.hidden (.pads 0 id a c n) = T (id, n) (a, c)
  own : ∀ h, W h = if h ∈ tied then none else some (b.1.own h)
variable {C} {set split : Bool} {tied : Set (Name Γ)} {W : Masks Γ} {b u : BaseSt Γ} {T : Sid × ℕ → Party Γ.ρ × Party Γ.ρ → Option Quartet}
theorem Padded.readOra (h : Padded tied W b T u) (z : Ora Γ) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded tied W (r.2, b.2) T (r'.2, u.2)) (b.1.readOra z) (u.1.readOra z) := by
  rw [KeySt.readOra, KeySt.readOra, h.ora]
  exact .both _ fun _ => ⟨rfl, h.rest, h.keys, rfl, h.pub, h.pads, h.own⟩
theorem Padded.readPub (h : Padded tied W b T u) (z : Ora₂ Γ) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded tied W (r.2, b.2) T (r'.2, u.2)) (b.1.readPub z) (u.1.readPub z) := by
  rw [KeySt.readPub, KeySt.readPub, h.pub]
  exact .both _ fun _ => ⟨rfl, h.rest, h.keys, h.ora, rfl, h.pads, h.own⟩
theorem Padded.pair (h : Padded tied W b T u) : b.1.pair = u.1.pair := by funext a c; simp only [KeySt.pair, h.keys]
/-- Calls other than those for pads and masks. -/
theorem Padded.other (h : Padded tied W b T u) (x : Rest Γ) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded tied W r.2 T r'.2) (base C true set (.inr x) b) (base C true set (.inr x) u) := by
  rcases x with x | x | x
  · refine Exact.maps (Rel := fun r r' => r.1 = r'.1 ∧ Padded tied W (r.2, b.2) T (r'.2, u.2)) ?_ fun _ _ e => e
    cases x <;> simp only [keyHost]
    · exact h.readOra _
    · exact h.readPub _
    · exact h.pair ▸ Coupled.pure ⟨rfl, h⟩
    · split_ifs
      exacts [Coupled.pure ⟨rfl, h⟩, h.pair ▸ h.readOra (.mask ..)]
    · split_ifs with c
      · simp only [padHost]
        rw [if_neg c.1, if_neg c.1, if_neg (by tauto), if_neg (by tauto)]
        exact h.pair ▸ h.readPub (.pads ..)
      · exact Coupled.pure ⟨rfl, h⟩
  · simp only [base, h.rest]
    exact .both _ fun _ => ⟨rfl, rfl, h.keys, h.ora, h.pub, h.pads, h.own⟩
  · simp only [base, h.rest]
    exact .both _ fun _ => ⟨rfl, rfl, h.keys, h.ora, h.pub, h.pads, h.own⟩
/-- A pad of an honest pair is read from its cell. -/
theorem Padded.pad {id : Sid} {n : ℕ} {T₀} (h : Padded tied W b (update T (id, n) T₀) u) {a c : Party Γ.ρ}
    (ne : a ≠ c) (ha : a ∉ C) (hc : c ∉ C) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded tied W r.2 (update T (id, n) r'.2) u) (base C true set (.inl (id, a, c, n)) b)
      (ro (fun _ => Common.unif Quartet) (min a c, max a c) T₀) := by
  have e₀ : b.1.hidden (.pads 0 id (min a c) (max a c) n) = T₀ (min a c, max a c) := by rw [h.pads, update_self]
  simp only [base, padHost, if_neg ne, ha, hc, not_false_iff, and_self, if_true, KeySt.readHidden, PMF.map_comp]
  rcases e : T₀ (min a c, max a c) with _ | x
  · rw [ro_none _ e, ro_none _ (e₀.trans e), PMF.map_comp]
    refine .both _ fun x => ⟨rfl, h.rest, h.keys, h.ora, h.pub, fun id' n' a' c' => ?_, h.own⟩
    by_cases q : Ora₂.pads 0 id' a' c' n' = .pads 0 id (min a c) (max a c) n
    · cases q; simp only [comp_apply, update_self]
    · refine ((update_of_ne q ..).trans (h.pads ..)).trans ?_
      by_cases q' : (id', n') = (id, n)
      · cases q'
        rw [update_self, update_self]
        have z : (a', c') ≠ (min a c, max a c) := fun z => q (by rw [(Prod.mk.inj z).1, (Prod.mk.inj z).2])
        simp only [ne_eq, z, not_false_iff, update_of_ne]
      · rw [update_of_ne q', update_of_ne q']
  · rw [ro_some _ e, ro_some _ (e₀.trans e), PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
theorem Padded.part {id : Sid} {n : ℕ} {T₀} (h : Padded tied W b (update T (id, n) T₀) u) (S : Finset (Party Γ.ρ)) {i : Party Γ.ρ} (hi : i ∉ C) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded tied W r.2 (update T (id, n) r'.2) u) (lawWith (base C true set) (part C S id i n) b)
      (lawWith (ro fun _ => Common.unif Quartet) (portion (S \ C) i) T₀) := by
  simp only [Hybrid.part, portion, lawWith_map, forMembers]
  refine Exact.maps (Exact.loop (E := fun _ => Eq) (Inv := fun b T₀ => Padded tied W b (update T (id, n) T₀) u) (fun l b T₀ h => ?_) h)
    fun r r' e => ⟨by rw [funext e.1], e.2⟩
  split_ifs with c
  · rw [padCall, lawWith_call, lawWith_call]
    exact h.pad (ne_of_mem_erase c).symm hi (mem_sdiff.1 (mem_of_mem_erase c)).2
  · exact Coupled.pure ⟨rfl, h⟩
/-- The mask of a member is read from its cell. -/
theorem base_own (id : Sid) (i : Party Γ.ρ) (n : ℕ) : base C true set (.inl (id, i, i, n)) b = ((b.1.own (id, i)).elim (Common.unif Four) .pure).map fun v =>
    ((0, v), { b.1 with own := update b.1.own (id, i) (some v) }, b.2) := by
  simp only [base, padHost, if_true, PMF.map_comp]
  rcases e : b.1.own (id, i) with _ | x
  · rw [ro_none _ e, PMF.map_comp, Option.elim_none]
    refine congrArg (PMF.map · _) (funext fun v => ?_)
    simp only [comp_apply]; congr; exact Subsingleton.elim ..
  · rw [ro_some _ e, Option.elim_some, PMF.pure_map, PMF.pure_map, ← e, update_eq_self]; rfl
theorem Padded.touch (h : Padded tied W b T u) (id : Sid) (i : Party Γ.ρ) (n : ℕ) :
    Exact (fun r r' => Padded tied (update W (id, i) r'.2) r.2 T u) (base C true set (.inl (id, i, i, n)) b) (masked split ((id, i), none) (W (id, i))) := by
  have key (v x) (e : x = if (id, i) ∈ tied then none else some (some v)) :
      Padded tied (update W (id, i) x) ({ b.1 with own := update b.1.own (id, i) (some v) }, b.2) T u := by
    refine ⟨h.rest, h.keys, h.ora, h.pub, h.pads, fun z => ?_⟩
    by_cases c : z = (id, i)
    · subst c; simp only [update_self, e]
    · simp only [update_of_ne c, h.own]
  rw [base_own, h.own, masked]
  by_cases c : (id, i) ∈ tied
  · rw [if_pos c, Option.elim_none, ← PMF.map_const ((b.1.own (id, i)).elim (Common.unif Four) .pure)]
    exact .both _ fun v => key v _ (if_pos c).symm
  · rw [if_neg c]; exact .both _ fun v => key v _ (if_neg c).symm
theorem Padded.tie (h : Padded tied W b T u) {id : Sid} {i : Party Γ.ρ} (c : (id, i) ∉ tied) (shift : Four) :
    Exact (fun r r' => (r.1.2 + if split then 0 else shift) = r'.1 ∧ Padded (insert (id, i) tied) (update W (id, i) r'.2) r.2 T u)
      (base C true set (.inl (id, i, i, 0)) b) (masked split ((id, i), some shift) (W (id, i))) := by
  rw [base_own, h.own, masked, if_neg c]
  refine .both _ fun v => ⟨rfl, h.rest, h.keys, h.ora, h.pub, h.pads, fun z => ?_⟩
  by_cases e : z = (id, i)
  · subst e; simp only [update_self, Set.mem_insert, if_true]; rfl
  · simp only [update_of_ne e, h.own, Set.mem_insert_iff, e, false_or]
end Glaze.Game.Joined.Hybrid.Apart
