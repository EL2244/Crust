import Ogive.Proof.Terms.UntilStep
/-! # Terms: the host that keeps values and the kernel are equal until a stop -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal
namespace Terms
variable {𝒯 : Terms} {late : Bool} {s : 𝒯.State} {T : Tab 𝒯.V} {K : Tab 𝒯.W} {U : Tab (Two 𝒯.W 𝒯.V)} {x : 𝒯.Call}

/-- The state after the call x, for some values on which the call meets what it meets on T. -/
def After (s : 𝒯.State) (T : Tab 𝒯.V) (x : 𝒯.Call) (s' : 𝒯.State) : Prop :=
  ∃ a y, s' = s.next a x y ∧ (s.Sane → s.Meets (fill T) x → s.Meets a x)
theorem After.plain (y : x.Reply) : After s T x (s.next (fill T) x y) := ⟨_, y, rfl, fun _ => id⟩
theorem After.make {h : 𝒯.H} (v : 𝒯.V h) : After s T (.make h) (s.next (fill (update T h (some v))) (.make h) ()) :=
  ⟨_, (), rfl, fun k e => ⟨e.1, by
    rw [point_update_link k e.1 v (List.mem_cons_self ..)]
    exact e.2.imp_right (·.imp fun d m => ⟨m.1, by rw [point_update_link k e.1 v (List.mem_cons_of_mem _ m.1)]; exact m.2⟩)⟩⟩
theorem After.bind {h : 𝒯.H} (v : 𝒯.V h) : After s T (.bind h) (s.next (fill (update T h (some v))) (.bind h) ()) :=
  ⟨_, (), rfl, fun k e => ⟨e.1, by
    rw [point_update_link k e.1 v (List.mem_cons_self ..)]
    exact e.2.imp fun d m => ⟨m.1, by rw [point_update_link k e.1 v (List.mem_cons_of_mem _ (List.mem_filter.1 m.1).1)]; exact m.2⟩⟩⟩
theorem after_kept : ∀ r ∈ (keptLaw late x ((s, T), U)).support, After s T x r.2.1.1 := by
  have : Leaves (fun r => After s T x r.2.1) (kept late x (s, T)) := by
    cases x with
    | make h => simp only [kept]; split_ifs; exacts [After.plain (), leaves_map _ After.make, leaves_map _ After.make]
    | bind h => simp only [kept]; split_ifs; exacts [After.plain (), leaves_map _ After.bind]
    | _ => exact leaves_map _ After.plain
  intro r m
  obtain ⟨r', m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact leaves_of_path this r' m'
theorem after_kernel : ∀ r ∈ (kernel x ⟨s, T, K⟩).support, After s T x r.2.s := by
  have pure {y : x.Reply} {k : 𝒯.Deep} (e : After s T x k.s) : ∀ r ∈ (PMF.pure (y, k)).support, After s T x r.2.s := fun r m => by
    rw [PMF.mem_support_pure_iff] at m; exact m ▸ e
  have map {β : Type} {q : PMF β} {u : β → x.Reply × 𝒯.Deep} (e : ∀ b, After s T x (u b).2.s) : ∀ r ∈ (q.map u).support, After s T x r.2.s := fun r m => by
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact e r
  cases x with
  | ask z => exact map fun r => .plain _
  | make h => simp only [kernel]; split_ifs; exacts [pure (.plain ()), map .make]
  | bind h => simp only [kernel]; split_ifs; exacts [pure (.plain ()), map fun _ => .bind _]
  | _ => exact pure (.plain _)
/-- The run has stopped with the charge c. -/
def Ended (c : ℝ≥0∞) (s : 𝒯.State) : Prop := s.Stop ∧ s.charge = c
theorem After.stays {c : ℝ≥0∞} {s' : 𝒯.State} (e : After s T x s') (d : Ended c s) : Ended c s' := by
  obtain ⟨a, y, rfl, -⟩ := e
  exact ⟨(d.1.next a x y).1, (d.1.next a x y).2.trans d.2⟩
theorem After.ends {s' : 𝒯.State} (e : After s T x s') (k : s.Sane) (n : ¬ s.Stop) (m : s.cost x = ⊤ ∨ s.Meets (fill T) x) :
    Ended (s.charge + s.cost x) s' := by
  obtain ⟨a, y, rfl, e⟩ := e
  have c := State.next_charge (fun h => n (.inl h)) a x y
  exact ⟨m.symm.imp (fun m => .inr (.inl (e k m))) fun m => by rw [c, m, add_top], c⟩
end Terms
open Terms
theorem termsUntil : TermsUntil := fun 𝒯 B late φ f => by
  have law : (𝒯.stored late (cut φ f)).law = keptLaw late := by
    funext x st; exact congrArg (fun p => (lazyT _ p st.2).map _) (raise_lower _)
  have fin : (𝒯.stored late (cut φ f)).fin = fun b st => ind (cut φ f b st.1.1) := by
    funext b st
    show (PMF.pure (decide (cut φ f b st.1.1)) : PMF Bool) true = _
    by_cases e : cut φ f b st.1.1 <;> simp [ind, e]
  rw [valued]
  refine (avg_pure ..).trans ?_
  rw [law, fin]
  refine val_eq_of_stop (Both late) (fun c st => ∃ d, Ended d st.1.1 ∧ ind (φ d) = c) (fun c k => ∃ d, Ended d k.s ∧ ind (φ d) = c)
    ?_ ?_ ?_ ?_ ?_ ?_ (B ()) _ _ ⟨rfl, rfl, State.sane_start, fun _ _ => rfl, Link.start⟩
  · rintro c x ⟨⟨s, T⟩, U⟩ ⟨d, e, k⟩ r m; exact ⟨d, (after_kept r m).stays e, k⟩
  · rintro c x ⟨s, T, K⟩ ⟨d, e, k⟩ r m; exact ⟨d, (after_kernel r m).stays e, k⟩
  · rintro c b st ⟨d, e, k⟩; rw [cut, if_pos e.1, e.2, k]
  · rintro c b st ⟨d, e, k⟩; rw [cut, if_pos e.1, e.2, k]
  · rintro x ⟨⟨s, T⟩, U⟩ ⟨s', T', K⟩ b
    obtain rfl : s' = s := b.state
    obtain rfl : T' = T := b.vals
    by_cases n : s'.Stop
    · exact .inl ⟨_, fun r m => ⟨_, (after_kept r m).stays ⟨n, rfl⟩, rfl⟩, fun r m => ⟨_, (after_kernel r m).stays ⟨n, rfl⟩, rfl⟩⟩
    by_cases e : s'.cost x = ⊤ ∨ s'.Meets (fill T') x
    · exact .inl ⟨_, fun r m => ⟨_, (after_kept r m).ends b.sane n e, rfl⟩, fun r m => ⟨_, (after_kernel r m).ends b.sane n e, rfl⟩⟩
    · exact .inr (linked b (fun k => e (.inl k)) fun k => e (.inr k))
  · rintro b st k e; rw [e.state]
end Ogive
