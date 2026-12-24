import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.WorldSteps
import MoulinMajority.Adaptive.Proof.LightTop
import MoulinMajority.Proof.Forms
/-! # Few forks lie within the budget, the levels of the common game, the answers of the game to calls, and the light reductions -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions (types Given)
open MoulinMajority.Sessions (serve_plain via_call')
open MoulinMajority.Threshold (via_serve')
variable {G : Setup} {V α : Type} {D : Form G V}

theorem signers_enough {t : Task G} (h : t.Ok) : t.signers ⊆ G.members t.committee ∧ G.threshold t.committee ≤ #t.signers := by
  refine ⟨Subset.trans ?_ h.1, ?_⟩ <;> unfold Task.signers <;> split
  · exact fun j m => (mem_sort (· ≤ ·)).1 (List.mem_of_mem_take (List.mem_toFinset.1 m))
  · exact Subset.refl _
  · obtain ⟨-, -, -, -, -, -, ⟨u, -⟩ | ⟨-, -, u, v⟩⟩ := h
    · cases u
    rwa [List.toFinset_card_of_nodup ((sort_nodup ..).sublist (List.take_sublist ..)), List.length_take, length_sort, min_eq_left v]
  · exact h.2.2.1
/-- Each step under an identifier names a task that passed its tests. No step has notes. -/
def Passed (w : Log (layered D)) : Prop := ∀ i run x y notes, .step i run x y notes ∈ w.events → notes = [] ∧ ∀ z ∈ y.2, z.1.Ok
/-- Each process has a task that passed its tests, and so has each step under an identifier. -/
def Tested (c : Config (layered D)) : Prop := (∀ i, (c.state i).2.All fun t _ => t.Ok) ∧ Passed c.log
theorem tested_step (g) (x) {c : Config (layered D)} (h : Tested c) : ∀ y ∈ (fixed g ((model D).answer x c)).support, Tested y.2 := by
  intro y m
  cases x with
  | oracle z => cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | ideal _ x => exact x.elim
  | corrupt i =>
    cases (PMF.mem_support_pure_iff ..).1 m
    split_ifs
    exacts [⟨h.1, fun _ _ _ _ _ m => (List.mem_cons.1 m).elim nofun (h.2 _ _ _ _ _)⟩, h]
  | step i run x =>
    rw [Model.answer] at m; split_ifs at m
    swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact h
    have u := (tidy_desk D (i := i) (l := (c.state i).1.1) (h.1 i) x fun _ _ _ _ _ v => v.2.1.1).eval fun w => eval g (w.real i (c.state i).1.2.1 (c.state i).1.2.2)
    rw [← eval_via] at u
    replace m : y ∈ ((PMF.pure ()).bind fun _ => fixed g (Prog.serve _ (onOracles (_ <$> Prog.via _ _)) c.shared >>= _)).support := m
    rw [PMF.pure_bind, onOracles, via_serve'] at m
    erw [serve_plain (fun x => call x)] at m
    rw [via_call', Functor.map_map, bind_map_left, fixed_bind, fixed_eval g (noDraw_via (noDraw_desk ..) (noDraw_real _ _)), PMF.pure_bind] at m
    cases (PMF.mem_support_pure_iff ..).1 m
    refine ⟨fun j => ?_, fun j r z w l m => (List.mem_cons.1 m).elim (fun e => ?_) (h.2 _ _ _ _ _)⟩
    · by_cases e : j = i
      · subst e; simp only [update_self]; exact u.1
      · exact (congrArg (fun s : (layered D).State => s.2.All _) (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state)).mpr (h.1 j)
    · injection e with _ _ _ e e'; exact ⟨e', fun z m => (u.2 z (e ▸ m)).elim fun _ v => v⟩
theorem Forked.budget {w : Log (layered D)} {e : ℕ → ℕ} (few : ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) (s : Passed w)
    (h : Forked w e) : Budget w := by
  refine ⟨h.1, fun i run x y t rid n notes m => ?_⟩
  have ok : t.Ok := (s _ _ _ _ _ m).2 _ rfl
  by_contra u
  have : t.signers ⊆ (G.members t.committee ∩ ({j | w.Corrupt j} : Finset (Party G))) ∪ {j ∈ t.signers | ¬ w.Corrupt j ∧ ¬ (ages w j rid).Nodup} := fun j v => by
    by_cases b : w.Corrupt j
    exacts [mem_union_left _ (mem_inter.2 ⟨(signers_enough ok).1 v, mem_filter.2 ⟨mem_univ _, b⟩⟩),
      mem_union_right _ (mem_filter.2 ⟨v, b, fun g => u ⟨j, v, b, g⟩⟩)]
  have := ((card_le_card this).trans (card_union_le ..)).trans (add_le_add (h.1 t.committee) (show _ ≤ e t.committee by convert h.2 _ _ _ _ _ _ _ _ m))
  have := (signers_enough ok).2; have := few _ (ok.2.1.mono ok.1)
  omega
theorem chance_tested {win win' : Goal (layered D) α}
    (h : ∀ g a c, Tested c → fixed g ((fun b => decide b) <$> win a c) true ≤ fixed g ((fun b => decide b) <$> win' a c) true) (A) :
    chance D win A ≤ chance D win' A := by
  have := countable_oracle (G := G)
  rw [adv_eq', adv_eq']
  refine on_le _ (fun _ c c' => c = c' ∧ Tested c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, tested_step g x s y m⟩) (fun g f c c' ⟨u, s⟩ => u ▸ h g f c s) A
  simp only [start', fixed_map, fixed_bind, fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, ⟨_, -, _, -, _, -, rfl⟩, rfl⟩ := m
  exact ⟨fun _ _ _ v => (by cases v), fun _ _ _ _ _ v => by simp at v⟩
theorem then_le {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (p : Prog Z W α) {P P' : α → Prop} (h : ∀ a, P a → P' a) :
    fixed g ((fun b => decide b) <$> (p >>= fun a => pure (P a))) true ≤ fixed g ((fun b => decide b) <$> (p >>= fun a => pure (P' a))) true := by
  simp only [_root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le (h b))
theorem borne : Borne := fun _ _ _ _ _ few =>
  ⟨chance_tested fun g _ _ s => then_le g _ fun _ v => ⟨v.1, v.2.1.budget few s.2, v.2.2⟩,
    chance_tested fun g _ _ s => then_le g _ fun _ v => ⟨v.1, v.2.1.budget few s.2, v.2.2⟩⟩
/-- An excuse is one at level 4 of the common game. -/
theorem Excused.trivial {w : Log (layered D)} {f : Forgery (types G V)} (h : Excused w f) (given : Given D.level w.pub f.origin) :
    (model D).Trivial w w.Approved false f.origin f.msg 4 := by
  obtain ⟨key, m, no, S, ts, sub, many, did⟩ := h
  obtain ⟨k, -, e, all⟩ := given
  have no' : key.keyNo = k.keyNo := no.trans (congrArg (·.com.label) e).symm
  have bad {j} (u : (model D).Honest w f.origin j) : ¬ w.Corrupt j := fun v => u.2 ⟨j, rfl, v, fun x => x.1⟩
  refine ⟨⟨f.origin, S, f.msg, .attempts ts⟩, ⟨rfl, rfl⟩, ((all key m no').2.trans many).trans (card_le_card fun j v => mem_filter.2 ⟨?_, ?_⟩),
    fun j v u => did j v (bad u), nofun⟩
  · rw [← e]; exact mem_filter.2 ⟨mem_univ _, key, m, no', (mem_filter.1 (sub v)).2.symm⟩
  · exact or_iff_not_imp_right.2 fun u => did j v (bad (not_not.1 u))
theorem levels : Levels := fun G V D level => chance_tested fun g f c s => by
  have hT : ∀ c B, (model D).tolerates c B → #B < c.T := fun _ _ h => h.1
  simp only [Model.unapproved, Model.forged, Model.valid, forges, LawfulMonad.bind_assoc, pure_bind]
  refine then_le g _ fun _ ⟨⟨⟨v, hp⟩, new⟩, b, fed, st⟩ => ?_
  have given : Given D.level c.log.pub f.origin := hp.1.resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, m, u⟩ => by
    rw [(s.2 _ _ _ _ _ m).1] at u; cases u
  exact ⟨⟨v, given, fun x => Model.New.up _ _ hT (Fin.le_last level) (fun _ _ => .inl rfl) hp new _ .first (x.trivial given), st⟩, b, fed⟩
theorem oraclesPassed : OraclesPassed := fun _ _ _ _ _ => rfl
theorem light : Light := fun G κ B all pre ok =>
  ⟨Forms.nma_same _ _ fun k => (((Light.same G ok).2 B).2 κ k).1 all, Forms.nma_same _ _ fun k => (((Light.same G ok).2 B).2 κ k).2 pre⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
