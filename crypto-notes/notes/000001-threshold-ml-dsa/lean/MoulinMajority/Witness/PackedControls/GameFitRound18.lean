import MoulinMajority.Witness.PackedControls.GameFitRound
import MoulinMajority.Witness.PackedControls.WalkOwn
import MoulinMajority.Witness.PackedControls.WalkPass
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member answerC stepC)
open MoulinMajority.Ablation.Game.Fit (U3 pay3)
open MoulinMajority.Packed.Ablation.Walk (hon num runC ridC γC pC oC LW afterW)
variable {G : Setup} {C : Walk.Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {r : ℕ → Broadcast G}
  {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → Vals} {Gv : Walk.Gives G}

theorem ownT_heard18 (ok : Ok t) (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) {j : Party G} (hj : j ∈ hon t) :
    ownT T (Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j) (γC t r T K δ bump Gv C 18)
      (pC C t r T K δ bump Gv 18 j) (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2) =
      oC t r T K δ bump Gv C j := by
  have e : (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 18 j).own =
      (Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j) (γC t r T K δ bump Gv C 18)
        (pC C t r T K δ bump Gv 18 j) (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2).own := by
    rw [Walk.runC_own_succ]; simp only [Walk.dithC, show ¬ (17 = 1 ∧ j ∈ t.rounders ∧ t.attempts ≠ 0) by omega, if_false]
  have h18 := Walk.ownT_runC (C := C) (ρ := ρ) (T := T) (r := r) (K := K) (bump := bump) (Gv := Gv) ok hδ0 hj (n := 18) (by omega)
  rw [show oC t r T K δ bump Gv C = (Walk.buildS t r T K δ bump (Walk.saidC t C) Gv 18).2 from rfl, ← h18]
  simp only [ownT, e, Witness.heard, Walk.runC_seat]

theorem R18.set {γ : ℕ → Broadcast G} {p : ℕ → Party G → Private G} {v : Party G → ℕ → Pair} {o : Party G → PartyState G} {j : Party G}
    {l : List (Party G)} {w : World G} (h : R18 C ρ t T γ p v o (j :: l) w) (hj : j ∈ hon t) (hjl : j ∉ l) (hl : ∀ i ∈ l, i ∈ hon t)
    (a : PrepRun G) (has : a.party = j) (har : a.transcript.sid = some (ridC t γ)) (hao : ownT T a = o j) :
    R18 C ρ t T γ p v o l { w with runs := w.runs.set (num t j) a } := by
  refine ⟨by simp [h.len], fun i hi => ?_, fun i hi => ?_, h.tags, h.look⟩
  · have hij : i ≠ j := fun e => hjl (e ▸ hi)
    have hne : num t j ≠ num t i := fun e => hij (Walk.num_inj (hl i hi) hj e.symm)
    simp only [List.getElem?_set_ne hne]
    exact h.pend i (List.mem_cons_of_mem _ hi)
  · by_cases hij : i = j
    · subst hij
      have hlt : num t i < w.runs.length := by
        rw [h.len]; exact List.idxOf_lt_length_iff.2 hi
      exact ⟨a, by simp [List.getElem?_set_self hlt], has, har, hao⟩
    · have hne : num t j ≠ num t i := fun e => hij (Walk.num_inj hi hj e.symm)
      simp only [List.getElem?_set_ne hne]
      exact h.all i hi

theorem ownT_kept (a : PrepRun G) (κ : Option (PrepResult G)) : ownT T { a with result := κ } = ownT T a := rfl
theorem dg_kept (a : PrepRun G) (κ : Option (PrepResult G)) : ({ a with result := κ } : PrepRun G).transcript = a.transcript := rfl
theorem seat_kept (a : PrepRun G) (κ : Option (PrepResult G)) : ({ a with result := κ } : PrepRun G).party = a.party := rfl

variable (μ : Mode G (Laws (U3 G)))
theorem round18_lost (hμ : LostMode μ) {aim : Aim G} {k0 : ℕ}
    (hfirst : ∀ w a κ, μ.firstCommit w a κ = (mode' ρ (U3 G) true aim k0).firstCommit w a κ)
    (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hq : Walk.Quiet r) (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0)
    (hC : G.corrupt = ∅)
    (hmis : ¬ ∃ c, ∀ j ∈ t.parties, cut (place t false 11, (count t false).2 - 16)
      (points t j (oC t r T K δ bump Gv C j) false) = curve (deg t) c (G.point j)) (l : List (Party G)) :
    ∀ (c : ℕ) (w : World G) (s : (U3 G).σ) (b : Party G → Message G), (hon t).drop c = l →
      R18 C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ (oC t r T K δ bump Gv C) l w →
      (s = true ∨ (s = false ∧ w.committed = [] ∧ ∃ j ∈ l, j ∈ t.signers)) →
      ∀ z ∈ (lawWith (stepC C.mem true ρ μ) (Walk.repliesTo (γC t r T K δ bump Gv C 18,
        fun j => pC C t r T K δ bump Gv 18 j) (fun _ => Prog.ret ()) c l b) (w, s)).support, z.2.2 = true := by
  induction l with
  | nil =>
    intro c w s b _ _ hs z hz
    simp only [Walk.repliesTo, lawWith, PMF.mem_support_pure_iff] at hz
    subst hz
    rcases hs with h | ⟨-, -, j, hj, -⟩
    · exact h
    · simp at hj
  | cons j l ih =>
    intro c w s b hl hR hs z hz
    rcases hs with rfl | ⟨rfl, hpass, hkeep⟩
    · exact lost_ends hμ C.mem true ρ _ (w, true) rfl z hz
    have hnd : (hon t).Nodup := sort_nodup _ _
    have hcl : c < (hon t).length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hl; cases hl
    rw [List.drop_eq_getElem_cons hcl] at hl
    obtain ⟨hj_eq, hl'⟩ := List.cons.inj hl
    have hj : j ∈ hon t := hj_eq ▸ List.getElem_mem hcl
    have hnum : num t j = c := by rw [← hj_eq]; exact hnd.idxOf_getElem c hcl
    have hjl : j ∉ l := by
      have := hnd.sublist (List.drop_sublist c _)
      rw [List.drop_eq_getElem_cons hcl, hj_eq, hl'] at this
      exact (List.nodup_cons.1 this).1
    have hlh : ∀ i ∈ l, i ∈ hon t := fun i hi => by
      rw [← hl'] at hi; exact List.mem_of_mem_drop hi
    have hst := Walk.reply18 (ρ := ρ) μ false ok hgo hq hδ0 hj (hR.pend j List.mem_cons_self) hR.tags hR.look
    rw [hnum] at hst
    rw [Walk.repliesTo] at hz
    have hz' : z ∈ ((stepC C.mem true ρ μ (.reply c (γC t r T K δ bump Gv C 18) (pC C t r T K δ bump Gv 18 j)) (w, false)).bind
        fun y => lawWith (stepC C.mem true ρ μ) (Walk.repliesTo (γC t r T K δ bump Gv C 18,
          fun j => pC C t r T K δ bump Gv 18 j) (fun _ => Prog.ret ()) (c + 1) l
          (Function.update b j (Walk.bodyOf y.1))) y.2).support := hz
    rw [PMF.mem_support_bind_iff, hst] at hz'
    obtain ⟨y, hy, hzy⟩ := hz'
    obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    have hheard := ownT_heard18 (C := C) (ρ := ρ) (T := T) (r := r) (K := K) (bump := bump) (Gv := Gv) ok hδ0 hj
    have hrid : (Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j) (γC t r T K δ bump Gv C 18)
        (pC C t r T K δ bump Gv 18 j) (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2).transcript.sid =
        some (ridC t (γC t r T K δ bump Gv C)) := by
      have e : (⟨t, γC t r T K δ bump Gv C 18 :: (LW (γC t r T K δ bump Gv C) 17).reverse⟩ : Transcript G) =
          ⟨t, (LW (γC t r T K δ bump Gv C) 18).reverse⟩ := by
        rw [Walk.LW_succ _ 17]; simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      simp only [Witness.heard, Walk.runC_dg]
      rw [e]; exact Walk.rid_LW 17
    by_cases hk : j ∈ t.signers
    · rw [if_pos hk] at hy'
      simp only [World.settle] at hy'
      have hR1 := hR.set hj hjl hlh { Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j)
          (γC t r T K δ bump Gv C 18) (pC C t r T K δ bump Gv 18 j)
          (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2 with
          result := some (ended t (γC t r T K δ bump Gv C)) } ((seat_kept _ _).trans (by simp [Witness.heard, Walk.runC_seat]))
        ((dg_kept _ _) ▸ hrid) ((ownT_kept _ _).trans hheard)
      rw [hnum] at hR1
      have hrid' := (dg_kept _ (some (ended t (γC t r T K δ bump Gv C)))) ▸ hrid
      have hlost := pass_lost hμ hfirst hrid' (by simp [hpass])
        (hR1.not_sound hC hrid' (by simp [Witness.heard, Walk.runC_dg]) ok.packed hmis ρ) false y' hy'
      exact lost_ends hμ C.mem true ρ _ _ hlost z hzy
    · rw [if_neg hk] at hy'
      change y' ∈ (PMF.pure ((Response.quiet, { w with runs := w.runs.set c (Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C)
        (pC C t r T K δ bump Gv) δ 17 j) (γC t r T K δ bump Gv C 18) (pC C t r T K δ bump Gv 18 j)
        (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2) }), false)).support at hy'
      have hy2 := (PMF.mem_support_pure_iff _ _).mp hy'
      subst hy2
      simp only at hzy
      refine ih (c + 1) { w with runs := w.runs.set c (Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j)
        (γC t r T K δ bump Gv C 18) (pC C t r T K δ bump Gv 18 j)
        (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2) } false _ hl' ?_ (.inr ⟨rfl, hpass, ?_⟩) z hzy
      · rw [← hnum]; exact hR.set hj hjl hlh _ (by simp [Witness.heard, Walk.runC_seat]) hrid hheard
      · obtain ⟨i, hi, hik⟩ := hkeep
        rcases List.mem_cons.1 hi with rfl | hi'
        · exact absurd hik hk
        · exact ⟨i, hi', hik⟩
end MoulinMajority.Packed.Ablation.Game.Fit
