import MoulinMajority.Sealed.Adaptive.Late.Proof.WrapGood
/-! # The static adversary with late names has the value of the adversary with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap.Named
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {τ α β : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

/-- The static adversary, which takes the late names before it answers an act. -/
def wrapLate (g : Oracles) (C : Finset (Party G)) : Prog (Act G) Act.Reply Win → Mind G → Calls G Win
  | .ret o, b => .ret (final C b.z o)
  | .draw p k, b => .draw p fun y => wrapLate g C (k y) b
  | .ask x k, b => play g C x (Mind.late b x) >>= fun y => match y with | none => .ret junk | some y => wrapLate g C (k y.1) y.2
theorem followsLate (S : Set K g C) (x : Act G) (z b y) (good : Good K C z b y) :
    Pair (Fits K C) (flagged (Late.lateOf (K.lazy g C)) x (z, false)) (lawWith (staticLate K g C) (play g C x (Mind.late b x)) y) := by
  obtain ⟨w', good', e⟩ := good_late S good x
  rw [flagged_late, e]
  exact follows S x _ _ _ good'
theorem roles_late {z : Stand G} {x : Act G} : roles (z.late x).w = roles z.w := by
  let _ := Bad.of z.fallen
  have h := late_forall (ρ := Task.plan) (x := naming x) (w := z.w)
  unfold roles
  rw [late_w]
  generalize (z.w.late Task.plan (naming x)).runs = l' at h
  generalize z.w.runs = l at h
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, ih, r.party, r.transcript]
theorem dead_late (x : Act G) {z : (Stand G × τ) × Bool} (h : Dead C z) : ∀ r ∈ (flagged (Late.lateOf (K.lazy g C)) x z).support, Dead C r.2 := by
  rw [flagged_late]
  refine dead_stays x (h.imp_right (Or.imp (by rw [late_fallen]; exact id) fun u k => u ?_))
  exact capped_back (ge_prefix roles_late) (ge_prefix late_opened) k
theorem lost_late (x : Move G) {y : World G × Held G × τ} (h : y.2.1.lost = true) : ∀ r ∈ (staticLate K g C x y).support, r.2.2.1.lost = true :=
  lost_stays x h
theorem read_late {z : Stand G} {x : Act G} : Read C (z.late x).w = Read C z.w := by
  let _ := Bad.of z.fallen
  funext I
  rw [late_w]
  exact propext ⟨fun ⟨b, m, h⟩ => let ⟨a, m', r⟩ := late_mem_back m; ⟨a, m', r.party ▸ r.transcript ▸ h⟩,
    fun ⟨a, m, h⟩ => let ⟨b, m', r⟩ := late_mem m; ⟨b, m', r.party.symm ▸ r.transcript.symm ▸ h⟩⟩
theorem tabled_late {z : Stand G} {x : Act G} (L) : (tabled z L).late x = tabled (z.late x) L := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem grows_late {h : Falling G (Stand G × τ)} (grows : ∀ x z, ∀ y ∈ (h x z).support, z.1.fallen ⊆ y.2.1.fallen) (x z) :
    ∀ y ∈ (Late.lateOf h x z).support, z.1.fallen ⊆ y.2.1.fallen := fun y hy => late_fallen (z := z.1) (x := x) ▸ grows x _ y hy

section
variable (S : Set K g C) (pay : Win → Stand G × τ → ℝ≥0∞) (pay' : Win → Held G × τ → ℝ≥0∞) (A : Prog (Act G) Act.Reply Win) {t : τ} (inv : K.Inv t)
include S inv
theorem lazy_le_static (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C ∧ z.1.Counts o)
    (h1 : ∀ o z h, Far C z.1.s z.1.opened h → h.lost = false → z.1.fallen = C → z.1.Counts o → pay o z ≤ pay' (moved C z.1.s o) (h, z.2)) :
    val (flagged (Late.lateOf (K.lazy g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) ≤
      val (staticLate K g C) (fun o y => pay' o y.2) (wrapLate g C A ⟨.init, []⟩) (.empty, .init, t) := by
  suffices h : ∀ z b y, Good K C z b y → val (flagged (Late.lateOf (K.lazy g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A (z, false) ≤
      val (staticLate K g C) (fun o y => pay' o y.2) (wrapLate g C A b) y from h _ _ _ (good_init t inv)
  induction A with
  | ret o =>
    intro z b y good
    rw [wrapLate, val_ret, val_ret, if_pos rfl, good.mind, final_veil]
    by_cases h : pay o z = 0
    · exact h.trans_le zero_le
    · rw [if_pos (h0 o z h)]
      have := h1 o z y.2.1 good.far good.lost (h0 o z h).1 (h0 o z h).2
      rwa [← good.same.1] at this
  | draw p k ih => intro z b y good; rw [wrapLate, val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z b y good
  | ask x k ih =>
    intro z b y good
    rw [wrapLate, val_ask, val_seq]
    refine (followsLate S x z b y good).1 _ _ fun l r e => ?_
    rcases e with ⟨dead, -⟩ | ⟨b', e, flag, good'⟩
    · refine (val_zero (fun x s => dead_late x) (fun o s hs => ?_) _ dead).trans_le zero_le
      split_ifs with hf
      · by_contra hn
        obtain ⟨e, cap⟩ := h0 o s.1 hn
        rcases hs with hs | hs | hs
        exacts [by simp [hf] at hs, hs e.le, hs ((capped_iff e).1 cap.1)]
      · rfl
    · obtain ⟨ρ, z', fl⟩ := l
      cases flag
      simp only [e]
      exact ih ρ z' b' r.2 good'
theorem static_le_lazy (h0 : ∀ y, pay' junk y = 0) (hl : ∀ o y, y.1.lost = true → pay' o y = 0)
    (h1 : ∀ o z h, Far C z.1.s z.1.opened h → h.lost = false → z.1.fallen = C → z.1.Counts o → pay' (moved C z.1.s o) (h, z.2) ≤ pay o z) :
    val (staticLate K g C) (fun o y => pay' o y.2) (wrapLate g C A ⟨.init, []⟩) (.empty, .init, t) ≤
      val (flagged (Late.lateOf (K.lazy g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) := by
  suffices h : ∀ z b y, Good K C z b y → val (staticLate K g C) (fun o y => pay' o y.2) (wrapLate g C A b) y ≤
      val (flagged (Late.lateOf (K.lazy g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A (z, false) from h _ _ _ (good_init t inv)
  induction A with
  | ret o =>
    intro z b y good
    rw [wrapLate, val_ret, val_ret, if_pos rfl, good.mind, final_veil]
    split_ifs with h
    · have := h1 o z y.2.1 good.far good.lost h.1 h.2
      rwa [← good.same.1] at this
    · exact (h0 _).trans_le zero_le
  | draw p k ih => intro z b y good; rw [wrapLate, val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z b y good
  | ask x k ih =>
    intro z b y good
    rw [wrapLate, val_ask, val_seq]
    refine (followsLate S x z b y good).2 _ _ fun l r e => ?_
    rcases e with ⟨-, e | e⟩ | ⟨b', e, flag, good'⟩
    · simp only [e]; rw [val_ret]; exact (h0 _).trans_le zero_le
    · exact (val_zero (D := fun y => y.2.1.lost = true) (fun x s => lost_late x) (fun o s hs => hl o _ hs) _ e).trans_le zero_le
    · obtain ⟨ρ, z', fl⟩ := l
      cases flag
      simp only [e]
      exact ih ρ z' b' r.2 good'
end
end MoulinMajority.Adaptive.Wrap.Named
