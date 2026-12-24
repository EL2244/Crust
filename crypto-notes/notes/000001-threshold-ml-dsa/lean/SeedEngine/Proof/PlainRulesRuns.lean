import SeedEngine.Proof.PlainBuilt

/-! Two runs of a wired program on hands with the same sources. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting Setting.Program
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {L : G.Layout} {h h' : G.Hand} {e e' : G.Replies}

/-- The replies before round `n` agree once the masks are added. -/
def Agree (P : G.Program) (n : ℕ) (h h' : G.Hand) (e e' : G.Replies) : Prop :=
  ∀ p, P.round p < n → e p + P.shift h p = e' p + P.shift h' p

theorem pub_congr (he : ∀ p, ¬ Keeps P p → e p = e' p) : P.pub e = P.pub e' := by
  funext p
  unfold pub
  split
  all_goals first | rfl | exact he p fun k => by simpa only [Masked, *] using k.1

theorem Agree.other {n} (ha : Agree P n h h' e e') {p} (hp : P.round p < n) (hk : ¬ Keeps P p) : e p = e' p := by
  have := ha p hp
  rwa [shift_other hk, shift_other hk, add_zero, add_zero] at this

theorem Agree.pub {n} (ha : Agree P n h h' e e') : P.pub (P.before n e) = P.pub (P.before n e') := by
  refine pub_congr fun p hk => ?_
  unfold before
  split_ifs with c
  exacts [ha.other c hk, rfl]

theorem Agree.mono {n n'} (ha : Agree P n h h' e e') (hn : n' ≤ n) : Agree P n' h h' e e' := fun p hp => ha p (hp.trans_le hn)

section
variable (hk : Kin L h h') (hl : h.las = h'.las) (hV : P.Values h)
include hk hl

theorem still_eq {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Still L w) : P.wire w none h e = P.wire w none h' e' :=
  built_exact (view := 0) (e := e) (e' := e') hk hl rfl (fun _ f => False.elim f) (fun _ f => False.elim f) hw

include hV

theorem until_pr {n} (ha : Agree P n h h' e e') {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Until L n w) :
    k.pr (P.wire w none h (P.before n e)) = k.pr (P.wire w none h' (P.before n e')) :=
  built_pr hk hl hV ha.pub (fun p hp _ => by rw [before_apply P e hp, before_apply P e' hp, ha p hp]) (fun _ f => f.elim) hw

variable (hs : P.Shape X) (hw : P.Wired L)
include hs hw

/-- The form of a kept, open or loose place has one value. -/
theorem form_at {p S φ} (hp : P.role p = .kept S φ ∨ (∃ how, P.role p = .opened S φ how) ∨ ∃ j, P.role p = .loose S φ j)
    (ha : Agree P (P.round p) h h' e e') : (G.kind _).pr (P.form φ 1 none h (P.before (P.round p) e)) =
      (G.kind _).pr (P.form φ 1 none h' (P.before (P.round p) e')) := by
  have fit := (hs.places p).1
  have wired := hw.places p
  unfold Fitted at fit
  unfold WiredAt at wired
  rcases hp with hp | ⟨how, hp⟩ | ⟨j, hp⟩
  · rw [hp] at fit wired
    exact form_pr hk hl hV (fun _ => respects_of_checks P fit.2.2.2) (all_mono wired fun _ => until_pr hk hl hV ha)
  · rw [hp] at fit wired
    cases how
    · exact congrArg _ (form_exact (all_mono wired fun _ => still_eq hk hl))
    all_goals exact form_pr hk hl hV (fun _ => respects_of_checks P fit.2.2.2) (all_mono wired fun _ => until_pr hk hl hV ha)
  · rw [hp] at wired
    exact form_pr hk hl hV wired.2 (all_mono wired.1 fun _ => until_pr hk hl hV ha)

/-- A true reply plus its mask has one value. -/
theorem truth_mask (x : G.H → G.Priv) {p} (ha : Agree P (P.round p) h h' e e') :
    P.truth h x e p + (G.kind _).pr (P.masked p none h) = P.truth h' x e' p + (G.kind _).pr (P.masked p none h') := by
  have wired := hw.places p
  have other : ¬ P.Masked p → (0 : (G.kind (G.sort p)).V) + (G.kind _).pr (P.masked p none h) =
      0 + (G.kind _).pr (P.masked p none h') := fun m => by rw [masked_other P _ _ m, masked_other P _ _ m]
  unfold WiredAt at wired
  unfold truth
  unfold Masked at other
  rcases hp : P.role p with _ | ⟨j, value⟩ | _ | ⟨S, φ⟩ | ⟨S, φ, how⟩ | ⟨S, φ, j⟩ | _ <;> rw [hp] at wired other <;> simp only []
  · exact other id
  · rw [sub_add_cancel, sub_add_cancel, code_own hk wired, ha.pub]
  · exact other id
  · rw [map_sub, map_sub, sub_add_cancel, sub_add_cancel, form_at hk hl hV hs hw (.inl hp) ha]
  · rw [map_sub, map_sub, sub_add_cancel, sub_add_cancel, form_at hk hl hV hs hw (.inr (.inl ⟨_, hp⟩)) ha]
  · rw [map_sub, map_sub, sub_add_cancel, sub_add_cancel, form_at hk hl hV hs hw (.inr (.inr ⟨_, hp⟩)) ha]
  · exact other id

omit hs in
theorem summed_eq {p} (ha : Agree P (P.round p) h h' e e') : P.summed h e p = P.summed h' e' p := by
  have wired := hw.places p
  unfold WiredAt at wired
  unfold summed
  split
  · rename_i hp
    rw [hp] at wired
    refine linear_pr fun w m => ?_
    have := wired.2 w m
    split_ifs at this
    exacts [congrArg _ (still_eq hk hl this), until_pr hk hl hV ha this]
  · rfl

omit hk hl hV hs hw in
theorem not_loose_of_formed {p} (hf : P.Formed p) : ¬ P.Loose p := fun ⟨_, _, _, hp⟩ => by
  simp only [Formed, hp] at hf

/-- The invariant of two runs. -/
theorem runs (x : G.H → G.Priv) {named named' : G.Replies}
    (hn : ∀ p, ¬ P.Formed p → named p + P.shift h p = named' p + P.shift h' p) (r : ℕ) :
    Agree P (r + 1) h h' (P.run h x named r) (P.run h' x named' r) := by
  suffices ∀ n ≤ r + 1, Agree P n h h' (P.run h x named r) (P.run h' x named' r) from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ _ hp => absurd hp (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn' p hp
    by_cases h0 : P.round p = 0
    · have idle : ¬ Keeps P p := fun k => by
        have := (round_mem P hs (p := p) fun e => by simpa only [Masked, e] using k.1).1
        omega
      rw [run_of_zero P _ _ _ h0, run_of_zero P _ _ _ h0, shift_other idle, shift_other idle]
    · rw [run_eq P h x named (by omega) (by omega : P.round p ≤ r), run_eq P h' x named' (by omega) (by omega : P.round p ≤ r)]
      split_ifs with hf
      · rw [shift_of_not_loose (not_loose_of_formed hf), shift_of_not_loose (not_loose_of_formed hf)]
        exact truth_mask hk hl hV hs hw x ((ih (by omega)).mono (by omega))
      · exact hn p hf

omit hk hl hV hw in
/-- After the round of the weights only loose places are left, so two runs that agree so far agree at all places. -/
theorem Agree.whole {x x' : G.H → G.Priv} {named named' : G.Replies} {r : ℕ} (hr : P.depth ≤ r)
    (ha : Agree P (r + 1) h h' (P.run h x named r) (P.run h' x' named' r)) (n : ℕ) :
    Agree P n h h' (P.run h x named r) (P.run h' x' named' r) := fun p _ => by
  by_cases c : P.round p ≤ r
  · exact ha p (by omega)
  · have k : ¬ Keeps P p := fun k => c ((hs.round_depth k.2).trans hr)
    rw [run_of_lt P _ _ _ (not_le.1 c), run_of_lt P _ _ _ (not_le.1 c), shift_other k, shift_other k]

/-- Runs that agree at all places end alike. -/
theorem endAlike (x : G.H → G.Priv) (ha : Agree P (P.span + 1) h h' e e') : P.EndAlike h h' x e e' := by
  have all : ∀ n, Agree P n h h' e e' := fun n p _ => ha p (Nat.lt_succ_of_le (hs.places p).2)
  have m : ∀ {k : Kind G.H G.σ} (w : G.Wire k) e, P.wire w none h e ∈ k.W := fun w e =>
    wire_mem P _ _ (fun s c => (hV.1 s c).1) hV.2 w
  have m' : ∀ {k : Kind G.H G.σ} (w : G.Wire k) e, P.wire w none h' e ∈ k.W := fun w e =>
    wire_mem P _ _ (fun s c => hk.car ▸ (hV.1 s c).1) (hl ▸ hV.2) w
  refine ⟨fun c => ?_, funext fun ι => ?_, fun j => streams_held hk (hw.late j) j, fun hL s o u hu => ?_⟩
  · refine forall₃_congr fun j φ hc => ?_
    rw [form_pr hk hl hV (fun _ => respects_of_checks P (hs.claims c j φ hc).2.2)
      (all_mono (hw.claims c j φ hc) fun _ => until_pr hk hl hV (all _))]
  · unfold Program.gap
    refine congrArg₂ (· - ·) (sum_congr rfl fun j hj => sum_congr rfl fun l hl' => ?_) (until_pr hk hl hV (all _) (hw.sides ι))
    rw [(all _).pub]
    unfold num
    simp only [fun i => eq_of_exact bits_exact (m _ _) (m' _ _) (until_pr hk hl hV (all _) (hw.bits j hj l hl' i))]
  · refine eq_of_exact (hw.outputs s o u hu).2 (m _ _) (m' _ _) (built_pr hk hl hV
      (pub_congr fun p => ha.other (Nat.lt_succ_of_le (hs.places p).2)) (fun p _ _ => all (P.round p + 1) p (Nat.lt_succ_self _))
      (fun p _ hp => ?_) (hw.outputs s o u hu).1)
    have := truth_mask hk hl hV hs hw x (all (P.round p))
    rw [hL p hp] at this
    exact add_left_cancel this
end

end SeedEngine.Proof.Plain
