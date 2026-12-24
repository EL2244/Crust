import Ogive.Proof.Terms.Play
import Ogive.Proof.Terms.Stops
/-! # Terms: the plain world with books, and the host that keeps values -/
noncomputable section
namespace Ogive
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal
namespace Terms
variable {𝒯 : Terms} {late : Bool} {α β : Type}

/-! ## The plain world -/
theorem fixed_pub (G : 𝒯.Table) (p : Prog 𝒯.Z 𝒯.W α) : fixed G (p.via pub) = fixed G.pub p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
theorem lazy_pub (p : Prog 𝒯.Z 𝒯.W α) : lazy (laws 𝒯.ν 𝒯.μ) (p.via pub) (fun _ => none) = lazy 𝒯.ν p fun _ => none :=
  tables.1 𝒯.Z (𝒯.Z ⊕ 𝒯.H) α 𝒯.W (Two 𝒯.W 𝒯.V) 𝒯.ν (laws 𝒯.ν 𝒯.μ) Sum.inl (fun _ => id) p Sum.inl_injective fun _ => PMF.map_id _
theorem steps_false (G : 𝒯.Table) (p : Prog 𝒯.Call Call.Reply α) (s : 𝒯.State) :
    (lawWith (steps false G) p s).map Prod.fst = fixed (answer G.pub (val₀ G.pub) fun _ => none) p := by
  induction p generalizing s with
  | ret b => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih =>
    refine (congrArg _ (PMF.pure_bind ..)).trans ((ih _ _).trans ?_)
    rw [step_fst, val_false]; rfl
theorem lazy_eq_of_fixed {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have key {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [h g, one_mul, add_zero]; exact le_self_add
  exact le_antisymm (key h) (key fun g => (h g).symm)

/-! ## Kept values -/
variable (G : 𝒯.Table)
/-- The table holds the values of the handles that are made. -/
def Right (s : 𝒯.State) (T : Tab 𝒯.V) : Prop := ∀ h ∈ s.made, T h = some (val late G h)
theorem noDraw_kept (x : 𝒯.Call) (st : 𝒯.State × Tab 𝒯.V) : NoDraw (kept late x st) := by
  obtain ⟨s, T⟩ := st
  cases x with
  | make h =>
    simp only [kept]; split_ifs
    exacts [trivial, noDraw_map _ (noDraw_cell _), noDraw_map _ (noDraw_map _ (noDraw_pub _))]
  | bind h =>
    simp only [kept]; split_ifs
    exacts [trivial, noDraw_map _ (noDraw_map _ (noDraw_pub _))]
  | _ => exact noDraw_map _ (noDraw_via (noDraw_reply _ _) noDraw_pub)
theorem eval_kept_next (x : 𝒯.Call) (s : 𝒯.State) (T : Tab 𝒯.V) : ∃ a y, (eval G (kept late x (s, T))).2.1 = s.next a x y := by
  cases x with
  | make h => simp only [kept]; split_ifs <;> exact ⟨_, _, by simp only [eval_map, eval_pure]; rfl⟩
  | bind h => simp only [kept]; split_ifs <;> exact ⟨_, _, by simp only [eval_map, eval_pure]; rfl⟩
  | _ => exact ⟨_, _, by simp only [kept, eval_map]; rfl⟩
variable {G} {s : 𝒯.State} {T : Tab 𝒯.V}
theorem Right.fill (r : Right (late := late) G s T) {d : 𝒯.H} (m : d ∈ s.made) : fill T d = val late G d := by rw [Terms.fill, r d m]; rfl
/-- Values that agree on what is made and on what the call names give one next state. -/
theorem next_eq (n : s.Sane) {a a' : 𝒯.Vals} (e : ∀ d ∈ s.made, a d = a' d) {x : 𝒯.Call} (e' : ∀ d ∈ x.names, a d = a' d) (y : x.Reply) :
    s.next a x y = s.next a' x y := State.next_congr (fun d m => by
  rcases List.mem_append.1 m with m | m
  · exact e' d m
  · obtain ⟨h, hh, m⟩ := List.mem_flatMap.1 m
    have hm : h ∈ s.made := (List.mem_append.1 hh).elim id (n.shut h)
    rcases List.mem_cons.1 m with rfl | m
    exacts [e d hm, e d (n.needs h hm d m)]) y
theorem fee_of_cost {l : List 𝒯.H} {y : ℝ≥0∞} (c : s.fee l + y ≠ ⊤) : ∀ d ∈ l, d ∈ s.made := State.fee_ne_top.1 (ENNReal.add_ne_top.1 c).1
/-- A new handle with its right value. -/
theorem Right.add (r : Right (late := late) G s T) (n : s.Sane) {h : 𝒯.H} (c : ∀ d ∈ 𝒯.needs h, d ∈ s.made) {x : 𝒯.Call} (hx : x.names = h :: 𝒯.needs h)
    (y : x.Reply) (hm : ∀ d ∈ (s.next (val late G) x y).made, d = h ∨ d ∈ s.made) :
    s.next (Terms.fill (update T h (some (val late G h)))) x y = s.next (val late G) x y ∧
      Right (late := late) G (s.next (val late G) x y) (update T h (some (val late G h))) := by
  have r' (d) (m : d = h ∨ d ∈ s.made) : update T h (some (val late G h)) d = some (val late G d) := by
    by_cases e : d = h
    · subst e; exact update_self ..
    · rw [update_of_ne e, r d (m.resolve_left e)]
  have f (d) (m : d = h ∨ d ∈ s.made) : Terms.fill (update T h (some (val late G h))) d = val late G d := by rw [Terms.fill, r' d m]; rfl
  exact ⟨next_eq n (fun d m => f d (.inr m)) (fun d m => f d ((List.mem_cons.1 (hx ▸ m)).imp_right (c d))) y, fun d m => r' d (hm d m)⟩
theorem eval_kept (r : Right (late := late) G s T) (n : s.Sane) {x : 𝒯.Call} (c : s.cost x ≠ ⊤) :
    ∃ T', eval G (kept late x (s, T)) = ((step late G x s).1, (step late G x s).2, T') ∧ Right (late := late) G (step late G x s).2 T' := by
  have c' : s.prices x ≠ ⊤ := (ENNReal.add_ne_top.1 c).1
  have other (hx : ∀ d ∈ x.names, d ∈ s.made) (hm : ∀ a y, (s.next a x y).made = s.made)
      (e : kept late x (s, T) = (fun y => (y, s.next (fill T) x y, T)) <$> (reply (fill T) (s.shown late) x).via pub) :
      ∃ T', eval G (kept late x (s, T)) = ((step late G x s).1, (step late G x s).2, T') ∧ Right (late := late) G (step late G x s).2 T' := by
    refine ⟨T, ?_, fun d m => r d (hm _ _ ▸ m)⟩
    rw [e, eval_map, eval_via, eval_reply, answer_congr _ fun d m => r.fill (hx d m), next_eq n (fun d m => r.fill m) fun d m => r.fill (hx d m)]
    rfl
  cases x with
  | ask z => exact other nofun (fun _ _ => rfl) rfl
  | unlock P => exact other nofun (fun _ _ => rfl) rfl
  | note d => exact other nofun (fun _ _ => rfl) rfl
  | get h => exact other (State.fee_ne_top.1 c') (fun _ _ => rfl) rfl
  | look b => exact other (State.fee_ne_top.1 c') (fun _ _ => rfl) rfl
  | test t => exact other (fee_of_cost c') (fun _ _ => rfl) rfl
  | make h =>
    by_cases m : h ∈ s.made
    · refine ⟨T, ?_, ?_⟩ <;> simp only [kept, if_pos m, step_snd, State.next_make_old _ _ m]
      exacts [rfl, r]
    · simp only [State.prices, if_neg m, add_assoc] at c'
      have v : eval G (if late ∧ 𝒯.own h then cell h else cast (𝒯.same h (fill T)) <$> pub (𝒯.point h (fill T))) = val late G h := by
        rw [val_eq]; split_ifs
        · rfl
        · exact (eval_map ..).trans (cast_point G.pub fun d hd => r.fill (fee_of_cost c' d hd))
      obtain ⟨e, r'⟩ := r.add n (fee_of_cost c') (x := .make h) rfl () fun d hd => by simpa [m] using hd
      exact ⟨_, by simp only [kept, if_neg m, eval_map, v, e]; rfl, r'⟩
  | bind h =>
    by_cases m : h ∈ s.made
    · refine ⟨T, ?_, ?_⟩ <;> simp only [kept, if_pos m, step_snd, State.next_bind_old _ _ m]
      exacts [rfl, r]
    · simp only [State.prices, if_neg m] at c'
      split_ifs at c' with o
      · exact (c' rfl).elim
      have v : cast (𝒯.same h (fill T)) (eval G (pub (𝒯.point h (fill T)))) = val late G h :=
        (cast_point G.pub fun d hd => r.fill (fee_of_cost c' d hd)).trans (val_kept G o).symm
      obtain ⟨e, r'⟩ := r.add n (fee_of_cost c') (x := .bind h) rfl () fun d hd => by simpa [m] using hd
      exact ⟨_, by simp only [kept, if_neg m, eval_map, v, e]; rfl, r'⟩
end Terms
open Terms

theorem termsPlain : TermsPlain := fun 𝒯 B => by
  rw [plain_eq_via, ← lazy_pub, game, chance_on]
  refine congrArg _ (lazy_eq_of_fixed _ fun G => ?_)
  simp only [play, pure_bind, decide_eq_true_eq, Bool.decide_eq_true, bind_pure_comp]
  rw [fixed_map, Terms.fixed_serve, fixed_pub, Terms.fixed_via, ← steps_false G _ .start]
  rfl
theorem termsStored : TermsStored := fun 𝒯 B late φ f => by
  rw [game, stored, chance_on, chance_on]
  refine congrArg _ (lazy_eq_of_fixed _ fun G => ?_)
  simp only [play, pure_bind]
  rw [fixed_run G (host late) fun b s => pure (decide (cut φ f b s)), fixed_run G (kept late) fun b st => pure (decide (cut φ f b st.1))]
  let Done (c : ℝ≥0∞) (s : 𝒯.State) : Prop := s.Stop ∧ (PMF.pure (decide (φ s.charge)) : PMF Bool) true = c
  have keep {c s} (d : Done c s) (a x y) : Done c (s.next a x y) := ⟨(d.1.next a x y).1, by rw [(d.1.next a x y).2]; exact d.2⟩
  have one {x s} : ∀ r ∈ (fixed G (host late x s)).support, r = step late G x s := fun r m => by
    rwa [fixed_host, PMF.mem_support_pure_iff] at m
  have two {x st} : ∀ r ∈ (fixed G (kept late x st)).support, r = eval G (kept late x st) := fun r m => by
    rwa [fixed_eval G (noDraw_kept x st), PMF.mem_support_pure_iff] at m
  have fin {c b s} (d : Done c s) : (PMF.pure (decide (cut φ f b s)) : PMF Bool) true = c := by simp only [cut, if_pos d.1]; exact d.2
  refine val_eq_of_stop (h := fun x s => fixed G (host late x s)) (h' := fun x st => fixed G (kept late x st))
    (fun s (st : 𝒯.State × Tab 𝒯.V) => s = st.1 ∧ (s.Stop ∨ s.Sane ∧ Right (late := late) G s st.2)) Done (fun c st => Done c st.1)
    (fun c x s d r m => by rw [one r m]; exact keep d _ _ _) (fun c x st d r m => ?_) (fun c b s d => fin d) (fun c b st d => fin d) ?_ ?_ (B ()) .start
    (.start, fun _ => none) ⟨rfl, .inr ⟨State.sane_start, fun _ m => (List.not_mem_nil m).elim⟩⟩
  · obtain ⟨a, y, e⟩ := eval_kept_next (late := late) G x st.1 st.2
    rw [two r m, e]; exact keep d _ _ _
  · rintro x s ⟨_, T⟩ ⟨rfl, k⟩
    obtain ⟨a, y, e⟩ := eval_kept_next (late := late) G x s T
    by_cases t : s.Stop
    · exact .inl ⟨_, fun r m => by rw [one r m]; exact keep ⟨t, rfl⟩ _ _ _, fun r m => by rw [two r m, e]; exact keep ⟨t, rfl⟩ _ _ _⟩
    obtain ⟨n, r⟩ := k.resolve_left t
    by_cases c : s.cost x = ⊤
    · have top (a y) : Done ((PMF.pure (decide (φ ⊤)) : PMF Bool) true) (s.next a x y) := by
        have : (s.next a x y).charge = ⊤ := by rw [State.next_charge fun k => t (.inl k), c, add_top]
        exact ⟨.inr this, by rw [this]⟩
      exact .inl ⟨_, fun r m => by rw [one r m]; exact top _ _, fun r m => by rw [two r m, e]; exact top _ _⟩
    · obtain ⟨T', e', r'⟩ := eval_kept r n c
      rw [fixed_host, fixed_eval G (noDraw_kept x _), e']
      exact .inr (Linked.pure ⟨rfl, .inr ⟨n.next _ _ c, r'⟩⟩)
  · rintro b s ⟨_, T⟩ ⟨rfl, -⟩; rfl
end Ogive
