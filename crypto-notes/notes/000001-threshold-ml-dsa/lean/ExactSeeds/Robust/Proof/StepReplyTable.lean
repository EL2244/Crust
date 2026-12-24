import ExactSeeds.Robust.Proof.StepReplyDefs
/-! The invariant under calls on tallies and under a seat that has taken its list. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}
open SlotRuns.Proof (beside)

namespace Beside
theorem refl (T : X.Tb) : Beside T T := fun _ _ => rfl
theorem trans {T'' : X.Tb} (b : Beside T T') (b' : Beside T' T'') : Beside T T'' := fun z h => (b' z h).trans (b z h)
variable (b : Beside T T')
include b
theorem chain (r g e) : T' (.chain r g e) = T (.chain r g e) := b _ fun _ => nofun
theorem name (z) : T' (.name z) = T (.name z) := b _ fun _ => nofun
theorem audit (z) : T' (.audit z) = T (.audit z) := b _ fun _ => nofun
theorem gives {z y d} (h : gives z y = some d) : T' z = T z := b _ fun w e => by subst e; cases h
theorem steps : X.Steps T' = X.Steps T := by funext u v; simp only [Steps, b.chain]
theorem closes : X.Closes T' = X.Closes T := by funext u z; simp only [Closes, b.chain]
theorem inRun : X.InRun m T' = X.InRun m T := by funext u; simp only [InRun, b.name, b.steps]
theorem due : X.Due m T' = X.Due m T := by funext l; simp only [Due, b.inRun, b.closes]
theorem leads : X.Leads m T' = X.Leads m T := by funext u; simp only [Leads, b.inRun, b.due, b.audit, b.steps]
theorem before : X.Before m T' = X.Before m T := by funext u v; simp only [Before, b.due, b.audit, b.steps, b.closes]
theorem safe {V} : X.Safe m T' V ↔ X.Safe m T V := by simp only [Safe, b.leads, b.chain, b.due, b.audit]
theorem tidy (t : X.Tidy m T) : X.Tidy m T' :=
  ⟨fun z z' y y' d h h' k k' => t.calls z z' y y' d (b.gives k ▸ h) (b.gives k' ▸ h') k k', t.batches, t.offers⟩
theorem clash {z y} (h : X.ClashCall T' z y) : X.ClashCall T z y := by
  obtain ⟨d, k, h⟩ := h
  refine ⟨d, k, h.imp (fun ⟨z', y', h, k'⟩ => ⟨z', y', b.gives k' ▸ h, k'⟩) fun h => ?_⟩
  simpa only [b.chain, b.audit] using h
end Beside

/-- The two states of tallies differ at most in the marks of lists. -/
structure Marked (t t' : X.G.tallies.State) : Prop where
  tight : t'.tight = t.tight
  freed : t'.freed = t.freed
  seat : ∀ g j, (t'.seat g j).map (fun s => (s.frame, s.m, s.root, s.gone)) = (t.seat g j).map fun s => (s.frame, s.m, s.root, s.gone)
namespace Marked
variable {t t' : X.G.tallies.State}
theorem refl (t : X.G.tallies.State) : Marked t t := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem back (k : Marked t t') {g z} (h : t'.seat g j = some z) :
    ∃ w, t.seat g j = some w ∧ w.frame = z.frame ∧ w.root = z.root ∧ w.gone = z.gone := by
  have e := k.seat g j
  rw [h, Option.map_some, eq_comm, Option.map_eq_some_iff] at e
  obtain ⟨w, a, e⟩ := e
  simp only [Prod.mk.injEq] at e
  exact ⟨w, a, e.1, e.2.2⟩
theorem none_iff (k : Marked t t') {g} : t'.seat g j = none ↔ t.seat g j = none := by
  simpa only [Option.map_eq_none_iff] using (congrArg (· = none) (k.seat g j)).to_iff
theorem made (k : Marked t t') (g j) :
    (t'.seat g j).map (fun s => (s.frame, s.m)) = (t.seat g j).map fun s => (s.frame, s.m) := by
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map fun z => (z.1, z.2.1)) (k.seat g j)
theorem listed {g z} (h : t.seat g j = some z) : Marked t (t.put g j { z with listed := True }) := by
  refine ⟨rfl, rfl, fun g' j' => ?_⟩
  unfold RobustTools.Committing.State.put
  by_cases e : g' = g
  · subst e
    by_cases e : j' = j
    · subst e; simp only [update_self, h, Option.map_some]
    · simp only [update_self]; rw [@update_of_ne _ _ (_) _ _ e]
  · simp only [update_of_ne e]
end Marked

section Carry
variable {t : X.G.tallies.State} (b : Beside p.T T') (h₀ : Marked p.tally t)
include b
theorem leads_table : Pub.Leads { p with T := T', tally := t } = p.Leads := b.leads
theorem whole_table : Pub.Whole { p with T := T', tally := t } = p.Whole := by
  funext u; unfold Pub.Whole; rw [leads_table b]
theorem done_table : Pub.Done { p with T := T', tally := t } = p.Done := by
  funext u a z; unfold Pub.Done; rw [leads_table b]; rfl
theorem newest_table : Pub.Newest { p with T := T', tally := t } = p.Newest := by
  funext j u; unfold Pub.Newest; rw [leads_table b]; simp only [b.steps]
include h₀
theorem came_table : Pub.Came { p with T := T', tally := t } = p.Came := by
  funext j u; unfold Pub.Came; rw [leads_table b, whole_table b]; simp only [b.before, h₀.tight]
theorem order_table (o : Order p pend) : Order { p with T := T', tally := t } pend := by
  refine ⟨o.reach, o.reqs, o.going, o.passed, o.known, o.shown, b.tidy o.tidy, o.length, ?_, o.shut, ?_, ?_, ?_, ?_, ?_, ?_,
    fun g j z h => ?_, fun u j l c s h => ?_, ?_, o.apart, fun g j z h => ?_⟩
  · simpa only [b.name] using o.named
  · rw [leads_table b, newest_table b]; exact o.tasks
  · rw [leads_table b, newest_table b, came_table b h₀]; exact o.pend
  · rw [leads_table b, came_table b h₀]; exact o.said
  · rw [leads_table b]; simpa only [b.steps] using o.line
  · simpa only [b.inRun, b.closes] using o.ended
  · simpa only [h₀.freed] using o.freed
  · obtain ⟨w, h, e, e', -⟩ := h₀.back h
    rw [leads_table b, ← e, ← e']
    simpa only [b.steps] using o.seats g j w h
  · exact o.seated u j (leads_table b ▸ l) c s (h₀.none_iff.1 h)
  · rw [whole_table b]; simpa only [h₀.tight] using o.tight
  · obtain ⟨w, h, -, -, e⟩ := h₀.back h
    exact e ▸ o.here g j w h
theorem tied_table (d : Tied μ p s L x W) (e : p.tally = x.tally) :
    Tied μ { p with T := T', tally := t } ((s.1.1, t), s.2) L { x with tally := t } W := by
  refine ⟨d.same, rfl, d.answers, d.filled, b.safe.2 d.safe, d.fair, ?_, ?_, fun g j => ?_, ?_, d.closed, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    d.low, d.band⟩
  · rw [leads_table b]; exact d.sent
  · rw [leads_table b]; exact d.stray
  · exact (d.made g j).trans (e ▸ (h₀.made g j).symm)
  · rw [leads_table b]; exact d.data
  · rw [leads_table b]; simpa only [h₀.tight] using d.sound
  · rw [done_table b]; exact d.record
  · rw [done_table b]; exact d.blank
  · rw [done_table b]; exact d.vault
  · rw [whole_table b]; exact d.errors
  · rw [whole_table b]; exact d.shift
  · rw [whole_table b]; exact d.mark
end Carry
/-- The invariant stays under calls on tallies and marks of lists. -/
theorem inv_table (I : Inv μ pend ((m, s), L, T) ((m, x), (st', W), T)) (b : Beside T T') {t} (k : Marked x.tally t) :
    Inv μ pend ((m, (s.1.1, t), s.2), L, T') ((m, { x with tally := t }), (st', W), T') :=
  ⟨rfl, rfl, order_table (p := pub ((m, s), L, T) ((m, x), (st', W), T)) b k I.order,
    tied_table (p := pub ((m, s), L, T) ((m, x), (st', W), T)) b k I.tied rfl⟩

/-! ## Code of tallies -/

/-- The law of code of tallies over the table. -/
def tallyLaw {α : Type} (c : X.G.tallies.Code α) (T : X.Tb) : PMF (α × X.Tb) :=
  lawWith (fun z T => ro X.G.uniform (.tally z) T) c T
theorem tallyLaw_beside {α : Type} {c : X.G.tallies.Code α} {z} (h : z ∈ (tallyLaw c T).support) : Beside T z.2 := by
  refine lawWith_inv (Inv := Beside T) (fun w T₁ b r hr => Beside.trans b fun q hq => ?_) c (.refl T) z h
  rw [(mem_ro _ hr).1, update_of_ne (hq w)]
theorem beside_code {Q σ α : Type} {R : Q → Type} (h : (q : Q) → σ → PMF (R q × σ)) (c : X.G.tallies.Code α) (z : σ) (T : X.Tb) :
    lawWith (beside h (ro X.G.uniform)) (c.via fun w => call (R := Two R Hash.Ans) (Sum.inr (Hash.tally w))) (z, T) =
      (tallyLaw c T).map fun r => (r.1, z, r.2) := by
  unfold tallyLaw
  induction c using Prog.induction_do generalizing T with
  | hp a => rw [lawWith_pure, PMF.pure_map]; rfl
  | hs β l f ih => simp only [via_bind, via_sample, lawWith_sample_seq, ih, PMF.map_bind]
  | hc w f ih =>
    rw [via_bind, via_call, lawWith_call_seq, lawWith_call_seq]
    simp only [beside, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]
end ExactSeeds.Robust.Proof.Setup.Taking
