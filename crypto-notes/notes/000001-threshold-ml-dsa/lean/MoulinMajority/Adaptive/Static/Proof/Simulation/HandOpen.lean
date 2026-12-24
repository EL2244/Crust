-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandOpen`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandPot
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
set_option exponentiation.threshold 700
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Base (mean_flat_update)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {n : ℕ} {D : Due G}

attribute [local irreducible] fintypeP fintypeq
theorem coins_update (i : Fin G.maxRuns) (φ : Coins G → ℝ≥0∞) :
    avg (unif (Coins G)) φ = avg (unif (Coins G)) fun δ => avg (unif (KP × ResharingField.Kq)) fun e => φ (update δ i e) := by
  have := mean_flat_update i φ
  show mean _ _ = mean _ fun _ => mean _ _
  convert this
theorem ends_tags_fly {c : ℕ} {a : OnlineRun G} {p f k} (h : PartySteps.head g p = .send f k) (he : a.party ∈ f.echo) :
    (s.ends g c a p).2.tags = (a.party, a.transcript, (f.body a.own.2).entry) :: s.tags := by
  have e : (s.called g a p).tags = s.tags := foldl_tags g a _ s
  simp only [State.ends, h, State.sends, Run.send, if_pos he, e]
theorem sealed_other (W : Well w g s ds) (hD : ds[n]? = some D) {τ : Tag G} (ht : s'.tags = τ :: s.tags)
    (u : (crowdOf w n D).Under τ.2.1) {m : ℕ} (ne : m ≠ n) : Sealed s' ds m ↔ Sealed s ds m := by
  refine ⟨.of_tags (ht ▸ List.subset_cons_self ..), fun ⟨D', hD', sh⟩ => ⟨D', hD', sh.1, fun ⟨τ', hτ, u', h1⟩ => ?_⟩⟩
  rcases List.mem_cons.1 (ht ▸ hτ) with rfl | hτ
  · exact ne (congrArg Crowd.no (crowd_unique W.tidy (crowd_mem hD') (crowd_mem hD) u' u))
  · exact sh.2 ⟨τ', hτ, u', h1⟩
theorem pot_open (W : Well w g s ds) (hD : ds[n]? = some D) (sh : Shut s (crowdOf w n D)) (un : ¬ ∃ C ∈ w.crowds ds, Rooted s C)
    {j d v} (ht : s'.tags = (j, d, v) :: s.tags) (u : (crowdOf w n D).Under d) (h1 : (crowdOf w n D).at d = 1) (e : Vals) :
    pot (shiftW (Pi.single n e) w) s' ds + 1 / 2 ^ 690 ≤
      (if Root (shiftC e (crowdOf w n D)) ((crowdOf w n D).rep d 1).sum then 1 else 0) + budget s ds * (1 / 2 ^ 690) := by
  have op : ¬ Sealed s' ds n := fun x => ((sealed_iff w hD).1 x).2 ⟨(j, d, v), ht ▸ List.mem_cons_self, u, h1⟩
  have count : budget s' ds + 1 = budget s ds := by
    have hn : n ∈ {m ∈ range ds.length | Sealed s ds m} :=
      mem_filter.2 ⟨mem_range.2 (List.getElem?_eq_some_iff.1 hD).1, (sealed_iff w hD).2 sh⟩
    have : {m ∈ range ds.length | Sealed s' ds m} = {m ∈ range ds.length | Sealed s ds m}.erase n := ext fun m => by
      by_cases x : m = n
      · simp [x, op]
      · simp [x, sealed_other W hD ht u x]
    unfold budget
    rw [this, add_assoc, card_erase_add_one hn]
  rw [pot, add_assoc, ← count, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine add_le_add ?_ le_rfl
  split_ifs with x y
  · rfl
  · obtain ⟨C, hC, rt⟩ := x
    obtain ⟨m, D', hD', rfl⟩ := mem_crowds.1 hC
    by_cases em : m = n
    · subst em
      obtain rfl := Option.some.inj (hD.symm.trans hD')
      rw [crowdOf_shift W.owes hD (.inl sh.1), Pi.single_eq_same] at rt
      exact absurd (rt.2 (j, d, v) (ht ▸ List.mem_cons_self) u h1) y
    · rw [crowdOf_shift W.owes hD' (.inr (Pi.single_eq_of_ne em _)), Pi.single_eq_of_ne em, shiftC_zero] at rt
      refine absurd ⟨_, crowd_mem hD', rt.back (ht ▸ List.subset_cons_self ..) fun sh' => ?_⟩ un
      exact ((sealed_iff w hD').1 ((sealed_other W hD ht u em).2 ((sealed_iff w hD').2 sh'))).2 rt.1
  all_goals exact zero_le
theorem pay {α : Type} (p : PMF α) {φ ψ : α → ℝ≥0∞} {b c : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a + c ≤ ψ a + b) (hψ : avg p ψ ≤ c)
    (hc : c ≠ ⊤) : avg p φ ≤ b := by
  have := av_mono p h
  rw [av_add, av_add, av_const, av_const] at this
  exact (ENNReal.add_le_add_iff_right hc).1 (this.trans ((add_le_add hψ le_rfl).trans_eq (add_comm ..)))
theorem mask_split (hn : Sealed s ds n) (lt : n < G.maxRuns) (δ : Coins G) (e : KP × ResharingField.Kq) :
    mask s ds (update δ ⟨n, lt⟩ e) = Pi.single n (ResharingField.narrow e) + update (mask s ds δ) n 0 := funext fun m => by
  by_cases x : m = n
  · subst x
    rw [Pi.add_apply, Pi.single_eq_same, update_self, add_zero, mask, if_pos hn, nth_eq, dif_pos lt, update_self]
  · have : nth (update δ ⟨n, lt⟩ e) m = nth δ m := by
      rw [nth_eq, nth_eq]; split_ifs
      exacts [update_of_ne (fun z => x (congrArg Fin.val z)) .., rfl]
    rw [Pi.add_apply, Pi.single_eq_of_ne x, update_of_ne x, zero_add, mask, mask, this]
theorem mask_open (W : Well w g s ds) (hD : ds[n]? = some D) {τ : Tag G} (ht : s'.tags = τ :: s.tags)
    (u : (crowdOf w n D).Under τ.2.1) (h1 : (crowdOf w n D).at τ.2.1 = 1) (δ : Coins G) :
    mask s' ds δ = update (mask s ds δ) n 0 := funext fun m => by
  by_cases x : m = n
  · subst x
    rw [update_self]; exact if_neg fun z => ((sealed_iff w hD).1 z).2 ⟨τ, ht ▸ List.mem_cons_self, u, h1⟩
  · rw [update_of_ne x, mask, mask, sealed_other W hD ht u x]
theorem tags_open {C : Crowd G} {S key ρ} (ht : C.t = .reshare S key ρ) {c r p} {a : OnlineRun G} (ha : s.runs[c]? = some a)
    (old : a.party ∈ C.t.parties) (h1 : C.at (heard a r).transcript = 1)
    (tk : a.take s.tags (fun _ => False) r p = some (.inr (C.flow g a.party (heard a r).transcript))) :
    ∃ x, (nextOf g s c r p).2.tags = (a.party, (heard a r).transcript, x) :: s.tags := by
  simp only [nextOf, ha, tk, Sum.elim_inr]
  rw [flow_hand1 ht h1]
  exact ⟨_, ends_tags_fly (a := heard a r) rfl old⟩
theorem opening (hG : G.Ok) (kept : Kept') {F : β × World G × State G × Bool → ℝ≥0∞} (B : Bounds g F) (good : Good g w s ds)
    (un : ¬ ∃ C ∈ w.crowds ds, Rooted s C) {c r p} {a : OnlineRun G} (ha : s.runs[c]? = some a) (hn : a.own.1 = n) (hD : ds[n]? = some D)
    (sh : Shut s (crowdOf w n D)) (old : a.party ∈ (crowdOf w n D).t.parties) (u : (crowdOf w n D).Under (heard a r).transcript)
    (h1 : (crowdOf w n D).at (heard a r).transcript = 1)
    (tk : a.take s.tags (fun _ => False) r p = some (.inr ((crowdOf w n D).flow g a.party (heard a r).transcript))) (f : Response G → β) :
    avg (unif (Coins G)) (fun δ => F (f (nextOf g (shiftS (mask s ds δ) s) c r p).1, shiftW (mask s ds δ) w,
      (nextOf g (shiftS (mask s ds δ) s) c r p).2, false)) ≤ pot w s ds := by
  have lt : n < G.maxRuns := (List.getElem?_eq_some_iff.1 hD).1.trans_le good.2
  obtain ⟨S, key, ρ, ht⟩ := sh.hand
  have run (ε) : (shiftS ε s).runs[c]? = some (shiftRun ε a) := by rw [shiftS, List.getElem?_map, ha]; rfl
  have step (e : KP × ResharingField.Kq) : ∃ y : Response G × State G, (∃ x, y.2.tags = (a.party, (heard a r).transcript, x) :: s.tags) ∧
      Good g (shiftW (Pi.single n (ResharingField.narrow e)) w) y.2 ds ∧ ∀ ε : ℕ → Vals, ε n = 0 →
        nextOf g (shiftS ε (shiftS (Pi.single n (ResharingField.narrow e)) s)) c r p = (y.1, shiftS ε y.2) := by
    have W := well_shift (ε := Pi.single n (ResharingField.narrow e)) hG good.1 fun m C' h => by
      by_cases x : m = n
      · subst x; rw [crowds_get, hD] at h; exact .inr (Option.some.inj h ▸ sh)
      · exact .inl (Pi.single_eq_of_ne x _)
    refine ⟨nextOf g (shiftS (Pi.single n (ResharingField.narrow e)) s) c r p, tags_open (a := shiftRun _ a) ht (run _) old h1 tk,
      ⟨((kept G g hG).2 _ _ _ W).2.2.2 (.next c r p) (fun _ => pure 0) _ (by
        rw [fixed_next]; exact (PMF.mem_support_pure_iff ..).2 rfl), good.2⟩, fun ε z => next_shift g ε _ fun a' P ha' _ => ?_⟩
    obtain rfl := Option.some.inj ((run _).symm.trans ha')
    exact blind_of g _ (by show lump _ _ (ε a.own.1) = 0; rw [hn, z, lump_zero]) _
  choose y tags well next using step
  choose x tags using tags
  refine (coins_update ⟨n, lt⟩ _).trans_le ?_
  rw [av_comm]
  refine le_trans (av_mono _ fun e _ => le_trans (av_mono _ fun δ _ => le_of_eq ?_) (B.fam (f (y e).1) _ _ _ (well e))) ?_
  · rw [mask_split ((sealed_iff w hD).2 sh), shiftS_add, shiftW_add, next e _ (update_self ..), member,
      mask_open good.1 hD (tags e) u h1]
  refine pay _ (fun e _ => pot_open good.1 hD sh un (tags e) u h1 (ResharingField.narrow e))
    (root_rare hG (crowd_facts good.1.tidy (crowd_mem hD)).1 _) (by simp) |>.trans_eq ?_
  rw [pot, if_neg un, zero_add]
end MoulinMajority.Adaptive.Hand
