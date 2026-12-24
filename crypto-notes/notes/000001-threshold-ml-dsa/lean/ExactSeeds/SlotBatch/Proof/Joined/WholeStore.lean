import ExactSeeds.SlotBatch.Proof.Joined.WholeStoreTap
import ExactSeeds.SlotBatch.Proof.Joined.WholeMirror
/-! # One call under a key, on one table of hidden streams and in a world apart -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call)
open SeedEngine.Keyed.Proof (Inv IsFix)
open SeedEngine.Setup.Setting (Serves)
open WholeCounts (isAct isAct_cases calls_gathers)
open Glass (Blank Names names_fix asking_other answer_moves)

namespace Store
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H} {k : ℕ}
  {δ : ℝ} {apart : ℕ} {kid : S.Kid} {P : SeedEngine.Setup.Setting}
  {T : Serves S.E Y.keying P} {F : P.Dg → Y.keying.Fn} {W : P.Wiring} {f : Front Y W} {key : G.H → G.Wires}

theorem hostOn_calls {ok : Prop} {x : kid.J.Calls} {st : kid.J.State}
    (ad : ∀ y, x = .inr y → ∀ i ∈ y.party, (f.gate.runs (S.holder i)).isSome)
    (h : ok ∨ (¬ Names x ∧ ∀ j, Blank (st.party j))) :
    (Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st).Calls (odd f C ok) 0 := by
  by_cases r : Glass.Runs x
  · rcases h with o | ⟨-, b⟩
    · rcases x with x | y
      · exact r.elim
      refine act_quiet (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (read := gathers kid)
        (fun _ => Prog.Calls.call_zero rfl _) (by cases y <;> first | exact r.elim | rfl) fun i hi u =>
        (calls_gathers kid _ st i u).mono (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ q => ?_)))
      simpa [odd, o, ad y rfl i hi, owns_of_wanted q.1] using q.2
    · obtain ⟨_, _, e, -⟩ := Glass.hostOn_blank (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (H := H) (C := C)
        (pk := kid.pk) (key := key) (key' := key) (read := gathers kid) r fun i _ => b i
      rw [e]; trivial
  · rw [Glass.hostOn_other r]
    refine Prog.Calls.via (o := onEngine fun c => odd f C ok (.inl (.inl c))) (k := 1) (m := 0) (fun c => ?_)
      (host_quiet (fun z => ?_) (fun t u v e => ?_) (fun y e i hi c hc => ?_) st)
    · rcases c with c | z
      exacts [(Prog.Calls.call _).mono (Nat.one_mul _).ge, Prog.Calls.call_zero rfl _]
    · simp [odd, IsFix, holderOf]
    · subst e
      simp [odd, holderOf, h.resolve_right fun n => n.1 trivial]
    · have n : ¬ IsFix c := by rintro ⟨_, rfl⟩; cases hc
      simpa [odd, n, hc, Option.isSome_iff_ne_none] using ad y e i hi
theorem asking_calls {ok : Prop} {x : kid.J.Calls} {st : kid.J.State}
    (ad : ∀ y, x = .inr y → ∀ i ∈ y.party, (f.gate.runs (S.holder i)).isSome)
    (h : ok ∨ (¬ Names x ∧ ∀ j, Blank (st.party j))) : (asking H C kid key x st).Calls (odd f C ok) 0 := by
  by_cases n : Names x
  · obtain ⟨_, _, _, rfl⟩ := names_fix n
    exact hostOn_calls (key := key) (x := .inr (.fix _ _ _)) (fun y e i hi => by cases e; cases hi) (.inl (h.resolve_right fun q => q.1 n))
  · exact asking_other (H := H) (C := C) (key := key) n st ▸ hostOn_calls ad h

/-- The engine keeps its invariant, nothing runs before streams are named, and then their values are those of the set-up. -/
def Sound (kid : S.Kid) (named : Y.keying.Named) (c : Cell Y kid) : Prop :=
  Inv kid.J.X c.1.2.1 ∧ Glass.Shut c ∧ (c.1.1.known ≠ none → c.2.2 = some (told Y named kid))

variable {ε : Type} (engine : (c : S.E.Call) → ε → PMF (Call.Ans S.E c × ε)) (e : ε) (w : Cells Y)
theorem cell_step (g : Given Y C k δ apart) {x : kid.J.Calls} {c : Cell Y kid} (s : Sound kid f.step.2 c)
    (ad : ∀ y, x = .inr y → ∀ i ∈ y.party, (f.gate.runs (S.holder i)).isSome)
    (fix : ∀ t u v, x = .inr (.fix t u v) → (t, u) = told Y f.step.2 kid) {stores : S.Stores} (here : stores kid = c.1) :
    (∀ r ∈ (Cell.answer Y H C kid key x c).support, Sound kid f.step.2 r.2) ∧
    (Cell.answer Y H C kid key x c).map (fun r => (((r.1, update stores kid r.2.1), f, graft kid w r.2.2.1), e)) =
      lawWith engine ((onStore Y H C kid (streamed Y W kid) key x stores).serve (rooted Y T F W) (f, graft kid w c.2.1)) e := by
  have note (h : c.1.1.known ≠ none ∨ Names x) : noted Y kid c x = some (told Y f.step.2 kid) := by
    by_cases n : Names x
    · obtain ⟨t, u, v, rfl⟩ := names_fix n
      simp only [noted]
      split_ifs with q
      exacts [congrArg some (fix _ _ _ rfl), s.2.2 q]
    · refine Eq.trans ?_ (s.2.2 (h.resolve_right n))
      rcases x with x | x
      · rfl
      · cases x <;> first | rfl | exact absurd trivial n
  generalize hk : (noted Y kid c x).getD (Classical.arbitrary _) = known
  have two : known = told Y f.step.2 kid ∨ (¬ Names x ∧ c.1.1.known = none) := by
    by_cases h : c.1.1.known ≠ none ∨ Names x
    · exact .inl (by rw [← hk, note h]; rfl)
    · exact .inr ⟨fun n => h (.inr n), not_not.1 fun n => h (.inl n)⟩
  have quiet := asking_calls (H := H) (C := C) (key := key) ad (two.imp_right fun h => ⟨h.1, (s.2.1 h.2).2⟩)
  have calm : Calm (known = told Y f.step.2 kid) (c.1.2, c.2.1) := ⟨s.1, two.imp_right fun h => (s.2.1 h.2).1.1⟩
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨fr, sh⟩ := answer_moves s.2.1 r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [hk, Guess.law_serve] at hy
    refine ⟨(Keys.inv_quiet (fills_calm f) quiet calm y hy).1, sh, fun q => note ?_⟩
    exact fr.2.1.imp (fun e n => q (e.trans n)) And.left
  · simp only [Cell.answer, hk, Guess.law_serve, onStore, here, serve_map, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Eq.symm ((congrArg (PMF.map _) (abs_quiet (fun y : Tables kid × Raws Y kid => (y.1, (f, graft kid w y.2), e))
      (fills_law (T := T) (F := F) engine f e w g) (fills_calm f) quiet calm).symm).trans ((PMF.map_comp _ _ _).trans ?_))
    rfl
theorem storesOf_update (c : Cell Y kid) : storesOf Y (update w kid (some c)) = update (storesOf Y w) kid c.1 := by
  funext kid'
  by_cases q : kid' = kid
  · subst q; simp only [storesOf, update_self]; rfl
  · simp only [storesOf, update_of_ne q]
theorem call_step (g : Given Y C k δ apart) (cap strong) {x : kid.J.Calls}
    (s : Sound kid f.step.2 ((w kid).getD (Cell.start Y kid)))
    (ad : ∀ y, x = .inr y → ∀ i ∈ y.party, (f.gate.runs (S.holder i)).isSome)
    (fix : ∀ t u v, x = .inr (.fix t u v) → (t, u) = told Y f.step.2 kid) :
    let apart := LowerBounds.Exact.law (sample ((cells Y H C cap strong).call kid key x w))
    (∀ r ∈ apart.support, Sound kid f.step.2 ((r.2 kid).getD (Cell.start Y kid))) ∧
    apart.map (fun r => (((r.1, storesOf Y r.2), f, hidOf Y r.2), e)) =
      lawWith engine ((onStore Y H C kid (streamed Y W kid) key x (storesOf Y w)).serve (rooted Y T F W) (f, hidOf Y w)) e := by
  obtain ⟨a, b⟩ := cell_step (H := H) (key := key) (T := T) (F := F) engine e w g s ad fix (stores := storesOf Y w) rfl
  have eq : LowerBounds.Exact.law (sample ((cells Y H C cap strong).call kid key x w)) =
      (Cell.answer Y H C kid key x ((w kid).getD (Cell.start Y kid))).map fun y => (y.1, update w kid (some y.2)) := by
    refine (Env.law_sample _ _).trans (congrArg (PMF.map _) ?_)
    cases w kid <;> exact PMF.pure_bind _ _
  simp only [eq]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [update_self]
    exact a y hy
  · rw [hidOf_eq (kid := kid) w, ← b]
    refine (PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun y => ?_))
    show (((y.1, storesOf Y (update w kid (some y.2))), f, hidOf Y (update w kid (some y.2))), e) = _
    rw [storesOf_update, hidOf_update]
theorem retold_other {M : Type → Type 1} {x : kid.J.Calls} (n : ¬ Names x) (k : Known kid)
    (run : (x : kid.J.Calls) → M (kid.J.Answers x)) : retold k run x = run x := by
  rcases x with x | x
  · rfl
  · cases x <;> first | exact absurd trivial n | rfl
end Store

theorem storeStep : StoreStep := by
  intro Γ G S Y H C P T F W k δ apart cap strong g
  refine ⟨Store.Sound, fun kid named => ⟨.first _, fun _ => ⟨⟨rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun n => absurd rfl n⟩,
    fun kid _ _ c s n => ⟨s.1, s.2.1, fun q => absurd n q⟩, fun ε engine kid key x f w e s ad => ?_⟩
  by_cases n : Names x
  · obtain ⟨t, u, v, rfl⟩ := names_fix n
    have := Store.call_step (H := H) (key := key) (T := T) (F := F)
      (x := .inr (.fix (told Y f.step.2 kid).1 (told Y f.step.2 kid).2 v)) engine e w g cap strong s
      (fun y e i hi => by cases e; cases hi) fun _ _ _ e => by cases e; rfl
    simp only [retold, onStore, asking] at this ⊢
    exact this
  · have := Store.call_step (H := H) (key := key) (T := T) (F := F) engine e w g cap strong s ad fun _ _ _ e => absurd (e ▸ trivial) n
    rw [show retold (M := fun α => Prog Empty (fun _ => Unit) (α × Cells Y)) (told Y f.step.2 kid) _ x = _ from
      Store.retold_other n _ _]
    exact this
end ExactSeeds.SlotBatch.Joined.Proof.Whole
