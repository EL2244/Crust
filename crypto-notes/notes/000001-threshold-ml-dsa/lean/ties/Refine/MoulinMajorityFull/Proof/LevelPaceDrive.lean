import Refine.MoulinMajorityFull.Proof.LevelPaceCode
import Refine.MoulinMajorityFull.Proof.LevelPaceHost
import MoulinMajority.Proof.Combined.MetParts
open MoulinMajority
open MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Paced Tri Costs paced_bind Sized)
variable {G : Setup} (K : Kem)
attribute [local irreducible] jobCost findingCost replayCost

structure CallsOK {O : Type} (Cs : Calls Mo (Session G) O) (J : O → Prop) : Prop where
  take : ∀ s x d, SFit s → MC (Cs.take s x d) (5 + jobCost 33) fun r => SFit r.2
  complaint : ∀ s x d, SFit s → MC (Cs.complaint s x d) 0 fun r => SFit r.2
  show' : ∀ s x d, SFit s → MC (Cs.disclosure s x d) 0 fun r => SFit r.2
  asks : ∀ s, MC (Cs.asks s) 0
  owing : ∀ s, MC (Cs.owing s) 0
  finding : ∀ s late, SFit s → MC (Cs.finding s late) (findingCost 32) fun r => SFit r.2
  advance : ∀ s, SFit s → MC (Cs.advance s) (jobCost 33) fun r => SFit r.2 ∧ ∀ o, r.1 = some (some o) → J o
theorem mc_onParty (h : Session G) (hf : SFit h) (x : ℕ) (call : Party G → Option (Took × Session G))
    (hc : ∀ j r, call j = some r → SFit r.2) : MC (h.onParty x call) 0 fun r => SFit r.2 := by
  unfold Session.onParty
  refine mc_pure ?_
  rcases e : (h.party x).bind call with _ | r
  · exact hf
  · simp only [Option.getD_some]
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.1 e
    exact hc j r hj
theorem callsOK {O : Type} (out : Turn → Session G → Option O) (J : O → Prop)
    (hout : ∀ e h, SFit h → ∀ o, out e h = some o → J o) : CallsOK (Session.calls K out) J where
  take s x d hs := by
    show MC ((s.party x).elim (pure (.error, s)) (s.take · d)) _ _
    cases s.party x with
    | none => exact mc_pure hs
    | some j => exact mc_take s hs j d
  complaint s x d hs := mc_onParty s hs x _ fun j r e => sfit_takeComplaint s hs j d r e
  show' s x d hs := mc_onParty s hs x _ fun j r e => sfit_takeShow s hs j d r e
  asks s := mc_pure trivial
  owing s := mc_pure trivial
  finding s late hs := mc_finding' K s hs late
  advance s hs := (mc_turn s hs).map_all' _ fun r hr => ⟨hr, fun o e => by
    rcases r with ⟨y1, h'⟩
    rcases y1 with _ | _ | e'
    · simp at e
    · simp at e
    · simp only [Option.bind_some, Option.map_eq_some_iff] at e
      obtain ⟨o', ho', e2⟩ := e
      cases e2
      exact hout e' h' hr o ho'⟩
variable {w : ℕ}
theorem hc_feed {α : Type} (call : Session G → ℕ → Bytes → Mo (α × Session G)) {cc : ℕ}
    (hcall : ∀ s p d, SFit s → MC (call s p d) cc fun r => SFit r.2) :
    ∀ (l : List (ℕ × Bytes)) s, SFit s → HC w (feed (G := G) ofModel call l s) (l.length * cc) 0 fun r => SFit r.2 := by
  intro l
  induction l with
  | nil => intro s hs; exact hc_pure (a := ([], s)) hs
  | cons x l ih =>
    intro s hs
    rcases x with ⟨p, d⟩
    simp only [feed]
    refine ((hc_ofModel (hcall s p d hs)).bind (c' := l.length * cc) (d' := 0) fun r hr => ?_).mono
      (by simp only [List.length_cons]; rw [Nat.add_mul, one_mul, Nat.add_comm]) le_rfl (fun _ e => e)
    exact ((ih r.2 hr).bind (c := l.length * cc) (c' := 0) (d' := 0) fun r' hr' => hc_pure (a := (r.1 :: r'.1, r'.2)) hr').mono
      (by omega) le_rfl (fun _ e => e)
theorem sized_after {t : MoulinMajority.Task G} {i : Party G} (g : Sized (bareLink t 0 i)) : Sized (bareLink t.afterCommit 0 i) := by
  have u : TSmall t.afterCommit := TSmall.after ⟨g.olds, g.2, g.3⟩
  exact ⟨by simpa [Task.partyList, bareLink] using u.1, u.2.1, u.2.2, by simp [bareLink]⟩
theorem sized_stage {t : MoulinMajority.Task G} {i : Party G} (g : Sized (bareLink t 0 i)) (n) : Sized (bareLink (stage t n) 0 i) := by
  unfold stage; split_ifs; exacts [g, sized_after g]
theorem ht_words (t : MoulinMajority.Task G) (i : Party G) (g : Sized (bareLink t 0 i)) (v : ByteBlame.View G) (opens : Bool)
    (x : Party G → ByteMove G) (o : ℕ) : HT w (words t i v opens x) o 128 w 128 fun r => r.1.length ≤ 128 := by
  unfold words
  refine (ht_game (tri_gather g v opens x)).bind (fun y _ => ?_) le_rfl le_rfl
  refine ht_ite (ht_throw _ le_rfl le_rfl) (ht_pure ?_ le_rfl le_rfl)
  exact (List.length_filterMap_le _ _).trans g.olds
theorem ht_ended {O : Type} {Cs : Calls Mo (Session G) O} {J : O → Prop} (hC : CallsOK Cs J) (t : MoulinMajority.Task G) (i : Party G)
    (g : Sized (bareLink t 0 i)) (s : Session G) (hs : SFit s) (c : Party G → ℕ) (o : ℕ) (ho : findingCost 32 ≤ o) (hw : o ≤ w) :
    HT w (ended ofModel t i Cs s c) o 128 (o - findingCost 32) 128 := by
  unfold ended
  refine HT.bind (Q := fun _ => True) ((hc_ofModel (hC.asks s)).at (Nat.zero_le _) 128) (fun b _ => ?_) (by omega) le_rfl
  rw [Nat.sub_zero]
  have jp : ∀ s' o', SFit s' → findingCost 32 ≤ o' → o - findingCost 32 ≤ o' - findingCost 32 →
      HT w ((fun x => x.1) <$> ofModel (G := G) (Cs.finding s' true)) o' 128 (o - findingCost 32) 128 := by
    intro s' o' hs' h1 h2
    rw [← bind_pure_comp]
    exact ((hc_ofModel (hC.finding s' true hs')).at h1 128).bind (fun r _ => ht_pure trivial h2 le_rfl) h2 le_rfl
  dsimp only
  split
  · refine (ht_words t i g _ false _ o).bind (o' := w) (fun y _ => ?_) (by omega) le_rfl
    rcases y with ⟨wl, _⟩
    dsimp only
    refine (((hc_feed _ hC.show' wl s hs).at (Nat.zero_le _) 128).map' _).bind (fun s' hs' => ?_) (by omega) le_rfl
    rw [Nat.mul_zero, Nat.sub_zero]
    obtain ⟨a, ha, rfl⟩ := hs'
    exact jp a.2 w ha (by omega) (by omega)
  · rw [LawfulMonad.pure_bind]
    exact jp s o hs ho le_rfl
def segE : ℕ := 128 * (5 + jobCost 33) + jobCost 33 + findingCost 32
theorem ht_rounds {O : Type} {Cs : Calls Mo (Session G) O} {J : O → Prop} (hC : CallsOK Cs J) (t : MoulinMajority.Task G) (i : Party G)
    (g : Sized (bareLink t 0 i)) (hE : segE ≤ w) : ∀ k s v x opens c past, SFit s → ∀ o, w - segE ≤ o →
    HT w (rounds ofModel t i Cs k s v x opens c past) o 128 (w - segE) 128
      (fun y => ∀ r v', y.1 = .inr (r, v') → J r) := by
  intro k
  induction k with
  | zero => intro s v x opens c past _ o ho; exact ht_throw _ ho le_rfl
  | succ k ih =>
    intro s v x opens c past hs o ho
    unfold segE at hE ho ⊢
    rw [rounds]
    refine HT.bind (Q := fun _ => True) ((hc_ofModel (hC.owing s)).at (Nat.zero_le _) 128) (fun ow _ => ?_) (by omega) le_rfl
    rw [Nat.sub_zero]
    refine (ht_words _ i (sized_stage g _) v opens x o).bind (fun y hy => ?_) (by omega) le_rfl
    rcases y with ⟨wl, at'⟩
    dsimp only at hy ⊢
    refine ht_ite (ht_throw _ (by omega) le_rfl) ?_
    refine ((hc_feed _ hC.complaint _ s hs).at (Nat.zero_le _) 128).bind (fun r hr => ?_) (by omega) le_rfl
    rcases r with ⟨_, s₁⟩
    rw [Nat.mul_zero, Nat.sub_zero]
    have hl : (wl.filter fun y => y.2.length ≠ 1).length ≤ 128 := (List.length_filter_le _ _).trans hy
    refine ((((hc_feed _ hC.take _ s₁ hr).mono (c' := 128 * (5 + jobCost 33)) (Nat.mul_le_mul_right _ hl) le_rfl
      (fun _ e => e)).at (by omega) 128)).bind (fun r hr' => ?_) (by omega) le_rfl
    rcases r with ⟨y, s₂⟩
    dsimp only
    unfold onward
    split
    · refine ((hc_ofModel (hC.advance s₂ hr')).at (by omega) 128).bind (fun r hr'' => ?_) (by omega) le_rfl
      rcases r with ⟨oc, s₃⟩
      obtain ⟨hs₃, hJ⟩ := hr''
      dsimp only
      split
      · refine ht_ite ?_ (ht_ite ?_ (ht_throw _ (by omega) le_rfl))
        all_goals refine ht_pure (fun r v' e => ?_) (by omega) le_rfl
        all_goals simp only [Sum.inr.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e; exact hJ _ rfl
      · refine ht_ite ?_ (ht_throw _ (by omega) le_rfl)
        exact ih _ _ _ _ _ _ hs₃ _ (by unfold segE; omega)
      · exact ht_throw _ (by omega) le_rfl
    · refine ((ht_ended (w := w) hC _ i (sized_stage g _) s₂ hr' _ (w - 128 * (5 + jobCost 33)) (by omega) (by omega)).map' _).mono ?_ le_rfl
        ?_ le_rfl ?_
      · omega
      · omega
      · rintro _ ⟨a, -, rfl⟩ r v' e
        simp at e
theorem mc_model_complaint (key : KeyInfo) (r : Session G) (hr : SFit r) (x : ℕ) (d : Bytes) :
    MC ((model (G := G) K key).complaint r x d) 0 fun res => SFit res.2 := by
  show MC (pure _) 0 _
  refine mc_pure ?_
  rcases e : (r.party x).bind (r.takeLast · d) with _ | y
  · exact hr
  · obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := sfit_takeLast r hr j d y hj
    exact ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩
theorem attempts_length (h : Session G) : h.attempts.length ≤ 32 := by
  unfold Session.attempts
  cases h.ready with
  | none => simp
  | some y => exact (List.length_filter_le _ _).trans (by simp)
theorem mc_model_opens (key : KeyInfo) (r : Session G) (hr : SFit r) (n : ℕ) (m : Bytes) :
    MC ((model (G := G) K key).opens r n m) (1 + jobCost 33) fun res => SFit res.2 ∧ ∀ w o, res.1 = some (w, o) → SFit w := by
  show MC (do let (some (w, o), h) ← r.sign (r.attempts.take n) m | pure (none, r)
              (fun y => (y.map (·, o), h)) <$> w.opening) _ _
  refine (mc_online r hr (r.attempts.take n) m ((List.length_take_le' _ _).trans (attempts_length r))).bind (c' := jobCost 33)
    fun res hres => ?_
  rcases res with ⟨_ | ⟨w', o'⟩, h'⟩
  · exact mc_pure ⟨hr, fun w o e => by simp at e⟩
  · exact (mc_opening w' (hres.2 _ rfl)).map_all' _ fun y hy => ⟨hres.1, fun w o e => by
      cases y with
      | none => simp at e
      | some h'' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact hy _ rfl⟩
end Refine.MoulinMajorityFull.Level
