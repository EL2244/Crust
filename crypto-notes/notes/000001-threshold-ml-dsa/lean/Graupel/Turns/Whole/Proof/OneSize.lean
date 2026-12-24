import Graupel.Proof.Challengers
import Graupel.Turns.Crew.Proof.NamedStep
import Graupel.Turns.Whole.Proof.OneSizeStep
import Graupel.Turns.Whole.Proof.OutHash
import Graupel.Turns.Whole.Statement.Costs
/-! # Graupel with tokens: the reduction to the PRF asks each token and each pad on z at one size -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_kept map_twice map_then then_map pure_then lazy_of_fixed)
open Graupel.Out (serve_onto lazy_side)
open Crew (Logs Logs.bind Logs.mono Logs.map Logs.leaves Only.logs logs_serve)
variable {Q Y α β : Type} {R : Q → Type} {V : Y → Type} {E : Evaluator}
namespace Rooted

theorem leaves_logs {P : β → List Q → Prop} {p : Prog Q R β} {m} (h : Logs P p m) :
    Leaves (fun y => P y.1 y.2) (p.serve (fun c l => (·, c :: l) <$> call c) m) := by
  induction p generalizing m with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
/-- Private oracles leave the calls below as they are. -/
theorem logs_keeps {ν : (y : Y) → PMF (V y)} {P : β → List (Q ⊕ Y) → Prop} {p : Prog (Q ⊕ Y) (Two R V) β} {m}
    (h : Logs P p m) (T m') (sub : ∀ c ∈ m', .inl c ∈ m) :
    Logs (fun y n' => ∃ n, P y.1 n ∧ ∀ c ∈ n', .inl c ∈ n) (p.serve (keeps ν) T) m' := by
  induction p generalizing m m' T with
  | ret a => exact ⟨m, h, sub⟩
  | draw q k ih => exact fun b => ih b (h b) T m' sub
  | ask x k ih =>
    rcases x with x | y
    · exact fun r => ih r (h r) T _ fun c u => (List.mem_cons.1 u).elim (fun e => e ▸ List.mem_cons_self)
        fun u => List.mem_cons_of_mem _ (sub c u)
    · have sub' : ∀ c ∈ m', Sum.inl c ∈ Sum.inr y :: m := fun c u => List.mem_cons_of_mem _ (sub c u)
      show Logs _ ((keeps ν (.inr y) T).bind fun r => (k r.1).serve (keeps ν) r.2) m'
      cases e : T y <;> simp only [keeps, e]
      exacts [fun v => ih v (h v) _ m' sub', ih _ (h _) _ m' sub']

variable (F : Primitives E) (Z : Sizes) (C : Finset Party)
abbrev Low := Prog (PairCall ⊕ Oracle) (Two PairCall.Ans Oracle.Ans)
def ora (z : Oracle) : Low z.Ans := call (Sum.inr z)
def hidden (c : PairCall) : Low c.Ans := call (Sum.inl c)
/-- Each call of the problem fits the list. -/
def Fitted (l : Seen E) (m : List (PairCall ⊕ Oracle)) : Prop := ∀ c, .inl c ∈ m → Sized F Z l c.2
variable {F Z C} {l l' : Seen E} {m : List (PairCall ⊕ Oracle)}
theorem Fitted.mono (h : Fitted F Z l m) (sub : l ⊆ l') : Fitted F Z l' m := fun c u => (h c u).mono sub
theorem Fitted.side (h : Fitted F Z l m) (z) : Fitted F Z l (.inr z :: m) := fun c u => h c (by simpa using u)
theorem Fitted.cons (h : Fitted F Z l m) {c : PairCall} (u : Sized F Z l c.2) : Fitted F Z l (.inl c :: m) :=
  fun c' v => (List.mem_cons.1 v).elim (fun e => Sum.inl.inj e ▸ u) (h c')
theorem Fitted.free (h : Fitted F Z l m) {p : Low β} (o : Only (·.isRight) p) : Logs (fun _ m' => Fitted F Z l m') p m :=
  (Only.logs o m).mono fun _ _ u c v => (u _ v).elim (h c) fun w => by cases w
theorem logs_listing (q : Secrets) (x) (h : Fitted F Z l m) (u : Fits F Z l x) :
    Logs (fun y m' => Right F x y.1 ∧ y.2 = note x l ∧ Fitted F Z l m') (listing F C ora hidden q x l) m := by
  rcases x with (z | y | ⟨j, y⟩) | (k | y | ⟨j, y⟩ | ⟨j, y⟩)
  all_goals refine Logs.map (P := fun y m' => Right F _ y ∧ Fitted F Z l m') ?_ fun _ _ v => ⟨v.1, rfl, v.2⟩
  · exact fun _ => ⟨trivial, h.side _⟩
  · exact ⟨rfl, h⟩
  · dsimp only [routed, keyed]; split_ifs
    exacts [⟨trivial, h⟩, fun _ => ⟨trivial, h.cons trivial⟩]
  · exact fun _ => ⟨trivial, h.side _⟩
  · exact ⟨rfl, h⟩
  · dsimp only [routed, keyed]; split_ifs
    exacts [⟨trivial, h⟩, fun _ => ⟨trivial, h.cons u⟩]
  · dsimp only [routed]; split_ifs
    exacts [⟨trivial, h⟩, fun _ => ⟨trivial, h.cons trivial⟩]
theorem Tracks.logs {P : β → Seen E → Prop} {p : Code E β} (q : Secrets) (t : Tracks F Z P p l) (h : Fitted F Z l m) :
    Logs (fun y m' => P y.1 y.2 ∧ l ⊆ y.2 ∧ Fitted F Z y.2 m') (p.serve (listing F C ora hidden q) l) m := by
  induction p generalizing l m with
  | ret a => exact ⟨t l (List.Subset.refl _), List.Subset.refl _, h⟩
  | draw _ k ih => exact fun b => ih b (t b) h
  | ask x k ih =>
    refine Logs.bind (logs_listing q x h t.1) ?_
    rintro ⟨r, _⟩ m' ⟨right, rfl, fit⟩
    exact (ih r (t.2 r right) (fit.mono (sub_note ..))).mono fun _ _ v => ⟨v.1, List.Subset.trans (sub_note ..) v.2.1, v.2.2⟩
theorem logs_listed (x) (g : Conf F Z × Seen E) (m) (h : (∀ i, Held F g.2 (g.1.state i)) ∧ Fitted F Z g.2 m) :
    Logs (fun y m' => (∀ i, Held F y.2.2 (y.2.1.state i)) ∧ Fitted F Z y.2.2 m') (listed F Z C ora hidden x g) m := by
  obtain ⟨g, l⟩ := g
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact fun _ => ⟨h.1, h.2.side _⟩
  · rw [listed_step]
    split_ifs
    swap; · exact h
    have t : Tracks F Z (fun y l' => Held F l' y.2) (moved Z (g.state i) r x) l := by
      unfold moved
      cases input Z (g.state i : State E).secrets x
      exacts [fun _ u => (h.1 i).mono u, (h.1 i).step r _]
    refine (t.logs _ h.2).map fun y _ v => ⟨fun k => ?_, v.2.2⟩
    by_cases c : k = i
    · subst c; exact (congrArg (Held F _) (dif_pos rfl)).mpr v.1
    · exact (congrArg (Held F _) (dif_neg c)).mpr ((h.1 k).mono v.2.1)
  · exact h
  · exact x.elim
variable (F Z C) (win : Goal (scheme F Z) α) (A : Adversary F Z α)
theorem listed_run : (toPairListed F Z C win).run A () =
    aside Oracle.dist (recorded F Z C ora hidden (fun a g => (fun b => (decide b, g.2)) <$> (win a g.1).via ora) A) := rfl
theorem sizes : Leaves (fun y => SameSize y.2 ∨ Collides F y.1.2) (withCalls ((toPairListed F Z C win).run A ())) := by
  have free {β : Type} (p : Prog Oracle Oracle.Ans β) : Only (·.isRight) (p.via ora) := (only_true p).via fun _ _ => only_call rfl
  refine leaves_logs (P := fun (y : Bool × Seen E) n => SameSize n ∨ Collides F y.2) (Logs.map (logs_keeps
    (P := fun (y : Bool × Seen E) m => Fitted F Z y.2 m) (m := []) ?_ _ [] (by simp)) ?_)
  · have first : Only (·.isRight) (opening F Z C fun z => ora (.inl z)) := Only.map ((only_true _).via fun _ _ => only_call rfl)
    refine Logs.bind (Logs.map (P' := fun (y : Given E × Conf F Z × Seen E) m => (∀ i, Held F y.2.2 (y.2.1.state i)) ∧
      Fitted F Z y.2.2 m) (((show Fitted F Z [] [] from fun _ u => by cases u).free first).leaves (leaves_opening F Z C _)) ?_)
      fun y m u => (logs_serve logs_listed _ _ m u).bind fun r _ v => (v.2.free (free _)).map fun _ _ w => w
    rintro y m ⟨fit, ⟨-, share, s1, K, e⟩, -⟩
    exact ⟨fun i => by rw [e]; exact ⟨fun _ => trivial, fun _ => trivial⟩, fit⟩
  · rintro y n ⟨m, fit, sub⟩
    refine or_iff_not_imp_right.2 fun none k => ?_
    have apart : Apart F y.1.2 := fun a ha b hb e => by_contra fun ne => none ⟨a, ha, b, hb, ne, e⟩
    refine ⟨fun i s T T' x u u' => ?_, fun i j g g' x u u' => ?_⟩
    all_goals
      obtain ⟨t, a, rfl⟩ := fit _ (sub _ u)
      obtain ⟨t', a', rfl⟩ := fit _ (sub _ u')
      rw [a.unique apart a']
theorem aside_map (ν : (y : Y) → PMF (V y)) {γ : Type} (f : β → γ) (p : Prog (Q ⊕ Y) (Two R V) β) :
    f <$> aside ν p = aside ν (f <$> p) := by
  rw [aside, aside, Proof.Text.serve_map, map_twice, map_twice]
theorem recorded_map {γ : Type} (f : β → γ) (ora : (z : Oracle) → Prog Q R z.Ans) (hidden) (last : α → _ → Prog Q R β) :
    f <$> recorded F Z C ora hidden last A = recorded F Z C ora hidden (fun a g => f <$> last a g) A := by
  simp only [recorded, play, then_map]
theorem run_recorded (ora : (z : Oracle) → Prog Q R z.Ans) (hidden) :
    run F Z C win ora (routed F C ora hidden (approving F hidden)) A =
      recorded F Z C ora hidden (fun a g => verdict F Z win ora a g.1) A := by
  simp only [run, recorded, play, map_then]
  refine congrArg _ (funext fun y => ?_)
  rw [← serve_onto (H := listed F Z C ora hidden) (fun s => (s.1, ())) ?_ (A y.1) (y.2, []), map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · refine (map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_))
    exact map_twice ..
  · rw [listed, hosting_step, hosting_step]
    split_ifs
    · cases input Z (g.state i : State E).secrets x
      · rfl
      simp only [Option.elim, stepping]
      rw [← serve_kept (h := fun x u => (·, u) <$> routed F C ora hidden (approving F hidden) _ x) fun _ => rfl,
        ← serve_onto (H := listing F C ora hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l]
      · refine (map_twice ..).trans (Eq.symm ?_)
        exact map_twice ..
      exact fun _ _ => map_twice ..
    · rfl
  · rfl
  · exact x.elim
theorem same : Prod.fst <$> (toPairListed F Z C win).run A () = (toPairPrf F Z C win).run A () := by
  rw [listed_run, aside_map, recorded_map, toPairPrf, playing_run]
  refine congrArg _ (Eq.trans ?_ (run_recorded F Z C win A ora hidden).symm)
  simp only [map_twice]
  rfl
theorem collides : (pairPrf F false).chance (fun _ => (fun y => decide (Collides F y.2)) <$> (toPairListed F Z C win).run A ()) ≤
    advCollision F Z C A := by
  have e : raise (recorded F Z C (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c)))
      (toCollision F Z C).last A) = stage F Z C tabled A >>= fun r =>
        pure ((r.2.2 ×ˢ r.2.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) :=
    (recorded_via ..).trans (recorded_stage F Z C tabled _ A)
  rw [pairPrf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, listed_run,
    aside_map, recorded_map, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, recorded_via, advCollision, collision, odds, fixed_map]
  erw [fixed_aside, e, ← lazy_map, recorded_stage F Z C tabled, then_map _ (stage F Z C tabled A)]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ?_
  by_cases h : Collides F r.2.2
  · refine (PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_))
    obtain ⟨a, ha, b, hb, ne, hit⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
  · simp only [map_twice, Hop.via_map, fixed_map, map_true, h, decide_false]
    exact (avg_const ..).trans_le zero_le
end Rooted
theorem oneSize : OneSize := fun _ F Z C _ win A =>
  ⟨Rooted.same F Z C win A, congrArg _ (Rooted.same F Z C win A), Rooted.sizes F Z C win A, Rooted.collides F Z C win A⟩
theorem Solver.pairHosted : Solver.PairHosted := fun _ _ b => by
  cases b
  exacts [Graupel.Solver.hosted fun c : PairCall => inferInstanceAs (Countable c.Ans), Graupel.Solver.hosted fun z => z.elim]
end Graupel.Turns.Whole
