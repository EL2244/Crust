-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLate`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBumpLaws
import MoulinHelped.Adaptive.Static.Proof.Fast.TagMove
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagDraw
import MoulinHelped.Adaptive.Static.Proof.Simulation.TidyMoves
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {s s' : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {C : Crowd G}
  {F F' : β × Z3 G → ℝ≥0∞} {a : OnlineRun G} {i : Party G} {d : Transcript G}

variable (s Γ w ds) in
abbrev coins (n : Noise G) : Gap G := shift w (mask s Γ (crowds s w ds) n)
variable (s Γ w ds) in
abbrev above (n : Noise G) (s' : State G) : State G := lift (realGap s Γ (crowds s w ds) n) (fun _ => []) ((coins s Γ w ds n).state s')
theorem calm_le (stays : Stays) (hG : G.Ok) (B : Bounds g F F') (good : Good s Γ g w ds) {γ : Type} (μ : PMF (γ × State G))
    (h : ∀ r ∈ μ.support, Well (virt w s) g r.2 ds ∧ Calm s Γ w ds r.2 none) (f : γ → β) :
    avg (unif (Noise G)) (fun n => avg μ fun r => F (f r.1, (member s Γ w ds n).1, above s Γ w ds n r.2, false)) ≤
      avg (unif (Noise G)) (fun n => avg μ fun r => F' (f r.1, (ideal s Γ w ds n).1, (coins s Γ w ds n).state r.2, false)) + pot s Γ w ds := by
  rw [Up.mean_comm, Up.mean_comm (unif _), ← Up.mean_const μ (pot s Γ w ds), ← Up.mean_add]
  refine Up.mean_mono _ fun r hr => ?_
  obtain ⟨W, calm⟩ := h r hr
  have v : virt w r.2 = virt w s := by unfold virt notes drew; rw [calm.1]
  obtain ⟨good', le, e⟩ := (stays G g s r.2 Γ w w ds hG good (v ▸ W) rfl fun _ _ _ => id).1 calm
  have := (B.fam (f r.1) r.2 Γ w ds good').trans (add_le_add le_rfl le)
  simp only [member, ideal, (e _).1, (e _).2] at this
  exact this

theorem step_tag {f k n of x y} (h : (C.flow g i d).head g = .send f k) (e : f.step = .tag n of x y) :
    Tests C ∧ n ∈ Icc 2 5 ∧ C.at d = C.lag n ∧ f = C.tagSent i d n ∧ (C.flow g i d).asks g = [] := by
  have D := C.does g i d
  generalize (C.flow g i d).asks g = l at D ⊢
  rw [h] at D
  generalize e' : PartySteps.send f k = p at D
  cases D with
  | tag hb hk hn => cases e'; cases e; exact ⟨hb, hk, hn, rfl, rfl⟩
  | _ => cases e' <;> cases e
theorem done_batch {b} (h : (C.flow g i d).head g = .done (some b)) : ¬ Tests C := by
  have D := C.does g i d
  generalize (C.flow g i d).asks g = l at D
  rw [h] at D
  generalize e' : (PartySteps.done (some b) : PostCommit G (Option ReadyBatch)) = p at D
  cases D with
  | load2 m => exact fun t => t (by rw [m])
  | _ => cases e'
variable (g C i d) in
def Flies : Prop := ∃ f k, (C.flow g i d).head g = .send f k
theorem blind_dead {Γ : Gap G} (t : Tests C) (x : AtStep C d 2) (h : ¬ Flies g C i d) : Blind g Γ a (C.flow g i d) :=
  ⟨fun _ _ m => by have := (store_of m).2.1; rw [x.2] at this; unfold Crowd.lag at this; split at this <;> omega,
    fun f k e => absurd ⟨f, k, e⟩ h, fun _ e => absurd t (done_batch e)⟩
theorem post_batch (hC : (crowds s w ds)[C.no]? = some C) (h : ¬ Tests C) (n : Noise G) :
    (coins s Γ w ds n).post C.no = 0 ∧ (realGap s Γ (crowds s w ds) n).post C.no = 0 := by
  refine ⟨?_, funext fun j => by simp only [realGap, hC, Option.elim, if_neg h]; rfl⟩
  show lump _ (mask s Γ _ n C.no) = 0
  rw [mask, hC, Option.elim, if_neg fun c => h c.1, lump_zero]
theorem crowd_no (good : Good s Γ g w ds) {n : ℕ} (hC : (crowds s w ds)[n]? = some C) : C.no = n := (good.well.tidy.crowds.2 n C hC).1
theorem blind_both (blinds : Blinds) (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Bad s Γ w ds) (n : Noise G)
    (hC : (crowds s w ds)[a.own.1]? = some C) (re : s.Reached C a.party a.transcript) (own : ∃ u, a.own.2 = C.owns g a + Pi.single .wideMask u)
    (h0 : C.at a.transcript = 0 → ¬ Barred C.base w a.party) (dr : ∀ k ∈ Icc 3 5, Tests C → AtStep C a.transcript k → (drew s C.no k).isSome)
    (op : Shut s C Γ → AtStep C a.transcript 2 → a.party ∈ C.t.testers → nth n C.no 5 = 0)
    (last : Tests C → ∀ τ ∈ s.tags, τ.1 = a.party → C.Under τ.2.1 → C.at τ.2.1 < C.at a.transcript) :
    Blind g (coins s Γ w ds n) a (C.flow g a.party a.transcript) ∧
      Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run a) (C.flow g a.party a.transcript) := by
  obtain ⟨h1, h2, -⟩ := blinds G g s Γ w ds C a n hG good un hC re own h0 dr op last
  have no := crowd_no good hC
  have z {b} (e : (C.flow g a.party a.transcript).head g = .done (some b)) := post_batch (Γ := Γ) (no ▸ hC) (done_batch e) n
  exact ⟨⟨fun key share h => (h2 key share h).1.trans (by simp [shift]), fun f k h => (h1 f k h).1, fun b e => no ▸ congrFun (z e).1 _⟩,
    fun key share h => (h2 key share h).2.trans (by rw [(h2 key share h).1]; rfl), fun f k h => (h1 f k h).2.trans (h1 f k h).1.symm,
    fun b e => by show Gap.post _ a.own.1 _ = 0; exact no ▸ congrFun (z e).2 _⟩
theorem called_tags {β : Type} (p : PostCommit G β) : (s.called g a p).tags = s.tags ∧ (s.called g a p).fast = s.fast := by
  unfold State.called
  induction p.asks g generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => exact ⟨ih.1.trans (by cases x <;> rfl), ih.2.trans (by cases x <;> rfl)⟩
theorem ends_tags (c : ℕ) (p) : (s.ends g c a p).2.fast = s.fast ∧ ((s.ends g c a p).2.tags = s.tags ∨
    ∃ f k, p.head g = .send f k ∧ a.party ∈ f.echo ∧ (s.ends g c a p).2.tags = (a.party, a.transcript, (f.body a.own.2).entry) :: s.tags) := by
  obtain ⟨e, e'⟩ := called_tags (g := g) (s := s) (a := a) p
  unfold State.ends
  rcases p.head g with b | _ | ⟨f, k⟩ | _
  exacts [⟨e', .inl e⟩, ⟨e', .inl e⟩, ⟨e', by
    by_cases h : a.party ∈ f.echo
    · exact .inr ⟨f, k, rfl, h, by simp only [State.sends, Run.send, if_pos h, e]⟩
    · exact .inl (by simp only [State.sends, Run.send, if_neg h, e])⟩, ⟨e', .inl e⟩]
theorem calm_ends (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) {s₁ : State G} (e : s₁.tags = s.tags) (e' : s₁.fast.drawn = s.fast.drawn)
    {c p no} (u : C.Under a.transcript) (h : ∀ f k, PartySteps.head g p = .send f k → a.party ∈ f.echo → Tests C →
      (AtStep C a.transcript 2 → Shut s C Γ → some C.no = no) ∧ ∀ k ∈ Icc 3 5, AtStep C a.transcript k → (drew s C.no k).isSome) :
    Calm s Γ w ds (s₁.ends g c a p).2 no := by
  obtain ⟨h1, h2⟩ := ends_tags (g := g) (s := s₁) (a := a) c p
  refine ⟨h1 ▸ e', h2.imp (·.trans e) fun ⟨f, k, hf, he, h2⟩ => ⟨_, h2.trans (by rw [e]), fun C' hC' t => ?_⟩⟩
  by_cases u' : C'.Under a.transcript
  · obtain rfl := crowd_unique good.well.tidy hC' hC u' u
    exact h f k hf he t
  · exact ⟨fun x => absurd x.1 u', fun _ _ x => absurd x.1 u'⟩
theorem tags_before (good : Good s Γ g w ds) (ha : a ∈ s.runs) (hC : (crowds s w ds)[a.own.1]? = some C) (u : C.Under a.transcript) (r : Broadcast G)
    (t : Tests C) : ∀ τ ∈ s.tags, τ.1 = a.party → C.Under τ.2.1 → C.at τ.2.1 < C.at (a.took r).transcript := fun τ hτ e u' => by
  have m := List.mem_of_getElem? hC
  obtain ⟨-, -, b, hb, nb, sb, pb⟩ := tag_under good.well.tidy m hτ u'
  obtain rfl := one_run good.well.tidy m t hb ha nb (crowd_no good hC).symm (sb.trans e)
  exact (Crowd.at_mono pb).trans_lt (by show _ < C.at ⟨b.transcript.task, r :: b.transcript.past⟩; rw [u.at_cons]; exact Nat.lt_succ_self _)

variable {pad : Pad G} {c : ℕ} {r : Broadcast G} {p : Private G} (f : Response G → β)
abbrev realNext (s : State G) (Γ : Ghost G) (w : World G) (ds : List (Due G)) (F : β × Z3 G → ℝ≥0∞) (n : Noise G) : ℝ≥0∞ :=
  avg (fixed g (State.answer (plainly pad) (.next c r p) (member s Γ w ds n).2.1)) fun y => F (f y.1, (member s Γ w ds n).1, y.2, false)
abbrev idealNext (s : State G) (Γ : Ghost G) (w : World G) (ds : List (Due G)) (F' : β × Z3 G → ℝ≥0∞) (n : Noise G) : ℝ≥0∞ :=
  avg (fixed g (State.answer (ideally pad) (.next c r p) (ideal s Γ w ds n).2.1)) fun y => F' (f y.1, (ideal s Γ w ds n).1, y.2, false)
theorem next_both (n : Noise G) (h : ∀ b P, s.runs[c]? = some b → b.take s.tags (fun _ => False) r p = some (.inr P) →
      (Blind g (coins s Γ w ds n) (b.took r) P ∧ Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run (b.took r)) P) ∧
        UpTag.Still g s b.own.1 P) :
    realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F n =
      F (f (nextOf g s c r p).1, (member s Γ w ds n).1, above s Γ w ds n (nextOf g s c r p).2, false) ∧
    idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F' n =
      F' (f (nextOf g s c r p).1, (ideal s Γ w ds n).1, (coins s Γ w ds n).state (nextOf g s c r p).2, false) := by
  have e := next_lift g (coins s Γ w ds n) id s (c := c) (r := r) (p := p) fun b P hb tk => (h b P hb tk).1.1
  have back {b P} (hb : ((coins s Γ w ds n).state s).runs[c]? = some b) (tk : b.take s.tags (fun _ => False) r p = some (.inr P)) :
      ∃ b₀, s.runs[c]? = some b₀ ∧ b = (coins s Γ w ds n).run b₀ ∧ b₀.take s.tags (fun _ => False) r p = some (.inr P) := by
    obtain ⟨b₀, h0, rfl⟩ := Option.map_eq_some_iff.1 ((lift_get _ id s c).symm.trans hb)
    exact ⟨b₀, h0, rfl, tk⟩
  constructor
  · refine (congrArg (avg · _) (fixed_next g _ c r p)).trans ((Up.mean_pure ..).trans ?_)
    rw [show (member s Γ w ds n).2.1 = above s Γ w ds n s from rfl, next_lift g _ _ _ fun b P hb tk => ?_, ← lift_id, e]
    · rfl
    · obtain ⟨b₀, h0, rfl, tk⟩ := back hb tk
      exact (h b₀ P h0 tk).1.2
  · refine (congrArg (avg · _) ((UpTag.next_still fun b P hb tk => ?_).trans (fixed_next g _ c r p))).trans ((Up.mean_pure ..).trans ?_)
    · obtain ⟨b₀, h0, rfl, tk⟩ := back hb tk
      exact (h b₀ P h0 tk).2
    · rw [show (ideal s Γ w ds n).2.1 = lift (coins s Γ w ds n) id s from rfl, e]; rfl
theorem well_next (kept : Kept') (hG : G.Ok) (good : Good s Γ g w ds) : Well (virt w s) g (nextOf g s c r p).2 ds :=
  ((kept G g hG).2 _ _ _ good.well).2.2.2 (.next c r p) (fun _ => pure 0) _ (fits_padded g) _ (by
    rw [fixed_next]; exact (PMF.mem_support_pure_iff ..).2 rfl)
theorem own_took (good : Good s Γ g w ds) (ha : s.runs[c]? = some a) (hC : (crowds s w ds)[a.own.1]? = some C) {y}
    (tk : a.take s.tags (fun _ => False) r p = some y) : ∃ u, (a.took r).own.2 = C.owns g (a.took r) + Pi.single .wideMask u := by
  obtain ⟨k, hk⟩ : ∃ k, k ∈ a.wait := by
    rcases e : a.wait with _ | k
    · simp [Run.take, e] at tk
    · exact ⟨k, rfl⟩
  obtain ⟨C', hC', fine⟩ := (good.well.tidy.took ha hk r).1.runs _ (List.mem_of_getElem? (put_get ha _))
  obtain rfl := Option.some.inj (hC.symm.trans hC')
  exact fine.own
variable (stays : Stays) (blinds : Blinds) (truth : Truth) (kept : Kept') (hG : G.Ok) (B : Bounds g F F') (good : Good s Γ g w ds)
  (un : ¬ Bad s Γ w ds)
include blinds truth hG good un in
theorem next_blind (n : Noise G) (h : ∀ b C, s.runs[c]? = some b → (crowds s w ds)[b.own.1]? = some C →
      b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → s.Reached C b.party (b.took r).transcript →
      (∀ k ∈ Icc 3 5, Tests C → AtStep C (b.took r).transcript k → (drew s C.no k).isSome) ∧
        (Shut s C Γ → AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → nth n C.no 5 = 0)) :
    ∀ b P, s.runs[c]? = some b → b.take s.tags (fun _ => False) r p = some (.inr P) →
      (Blind g (coins s Γ w ds n) (b.took r) P ∧ Blind g (realGap s Γ (crowds s w ds) n) ((coins s Γ w ds n).run (b.took r)) P) ∧
        UpTag.Still g s b.own.1 P := fun b P hb tk => by
  have mem := List.mem_of_getElem? hb
  obtain ⟨C, hC, fine⟩ := good.well.tidy.runs b mem
  rcases (truth G g s _ hG good.well.tidy b mem C hC).1 r p P tk with rfl | ⟨rfl, re⟩
  · exact ⟨⟨blind_fail .., blind_fail ..⟩, nofun⟩
  obtain ⟨h1, h2⟩ := h b C hb hC tk re
  refine ⟨?_, fun f k m of x y hf st d => ?_⟩
  · by_cases dead : Tests C ∧ AtStep C (b.took r).transcript 2 ∧ ¬ Flies g C b.party (b.took r).transcript
    · exact ⟨blind_dead dead.1 dead.2.1 dead.2.2, blind_dead dead.1 dead.2.1 dead.2.2⟩
    refine blind_both (a := b.took r) blinds hG good un n hC re (own_took good hb hC tk) (fun z => ?_) h1
      (fun sh x m => h2 sh x m (not_not.1 fun c => dead ⟨sh.1, x, c⟩)) (tags_before good mem hC fine.under.1 r)
    have := fine.under.1.at_cons r
    exact absurd (this.symm.trans z) (Nat.succ_ne_zero _)
  · obtain ⟨t, hm, at', -⟩ := step_tag hf st
    have := mem_Icc.1 hm
    exact d ((_root_.em (m = 2)).imp_right fun c => crowd_no good hC ▸ h1 m (mem_Icc.2 ⟨by omega, this.2⟩) t ⟨re.under, at'⟩)
include truth hG good in
theorem calm_next {no} (h : ∀ b C, s.runs[c]? = some b → (crowds s w ds)[b.own.1]? = some C →
      b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → s.Reached C b.party (b.took r).transcript → Tests C →
      (AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → Shut s C Γ → some C.no = no) ∧
        ∀ k ∈ Icc 3 5, AtStep C (b.took r).transcript k → (drew s C.no k).isSome) : Calm s Γ w ds (nextOf g s c r p).2 no := by
  unfold nextOf
  rcases hb : s.runs[c]? with _ | b
  · exact ⟨rfl, .inl rfl⟩
  dsimp only
  rcases tk : b.take s.tags (fun _ => False) r p with _ | x | P
  iterate 2 exact ⟨rfl, .inl rfl⟩
  have mem := List.mem_of_getElem? hb
  obtain ⟨C, hC, fine⟩ := good.well.tidy.runs b mem
  refine calm_ends (a := b.took r) (s₁ := s.put c (b.took r)) good (List.mem_of_getElem? hC) rfl rfl (fine.under.1.cons r) fun f k hf he t => ?_
  rcases (truth G g s _ hG good.well.tidy b mem C hC).1 r p P tk with rfl | ⟨rfl, re⟩
  · cases hf
  have ok := (crowd_facts good.well.tidy (List.mem_of_getElem? hC)).1
  exact ⟨fun x => (h b C hb hC tk re t).1 x (by rw [echo_of ok hf] at he; exact echo_lag ok t (k := 2) (by decide) ▸ x.2 ▸ he) ⟨f, k, hf⟩, (h b C hb hC tk re t).2⟩
include stays blinds truth kept hG B good un in
theorem next_calm (h : ∀ b C, s.runs[c]? = some b → (crowds s w ds)[b.own.1]? = some C →
      b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → s.Reached C b.party (b.took r).transcript → Tests C →
      (AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → ¬ Shut s C Γ) ∧ ∀ k ∈ Icc 3 5, AtStep C (b.took r).transcript k → (drew s C.no k).isSome) :
    avg (unif (Noise G)) (realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F) ≤
      avg (unif (Noise G)) (idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F') + pot s Γ w ds := by
  have e (n) := next_both (F := F) (F' := F') (pad := pad) f n (next_blind blinds truth hG good un n (p := p) fun b C hb hC tk re =>
    ⟨fun k hk t => (h b C hb hC tk re t).2 k hk, fun sh x m y => absurd sh ((h b C hb hC tk re sh.1).1 x m y)⟩)
  have := calm_le stays hG B good (PMF.pure (nextOf g s c r p)) (fun y hy => by
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    exact ⟨well_next kept hG good, calm_next truth hG good fun b C hb hC tk re t =>
      ⟨fun x m y sh => absurd sh ((h b C hb hC tk re t).1 x m y), (h b C hb hC tk re t).2⟩⟩) f
  simp only [Up.mean_pure] at this
  exact (congrArg _ (funext fun n => (e n).1)).trans_le (this.trans_eq (congrArg (· + _) (congrArg _ (funext fun n => (e n).2.symm))))
end MoulinHelped.Adaptive.Tags
