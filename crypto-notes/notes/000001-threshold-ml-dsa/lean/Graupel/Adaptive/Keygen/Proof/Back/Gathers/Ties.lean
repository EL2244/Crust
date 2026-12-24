import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Replies
/-! # The layer over the code of h against the parties' own code: all calls, and whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Draw Point Padded View Reply Message Halves Public Stream honest handed lead)
open Graupel.Keygen.Whole.Mirror (bind_same map_same with_left of_left)
open Graupel.Adaptive.Keygen.Plays hiding Tied Alike Keeps Lone Linked both desk
open scoped ENNReal
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {U : Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {k a : Desk D} {u : Lone} {l : Low U}

theorem move_alike (x) (t : Tied N h k u a) (fell : U.fallen l.2 = a.fallen) :
    Coupled (Alike h u.1) 1 0 (lawWith (low U) ((playing T N h F loads D (.move x) k).serve (one h P d b o) u) l)
      (lawWith (low U) (offing h loads D P d b o (.inl (.move x)) (u.1, a)) l) := by
  obtain ⟨y, w, run, -⟩ := t.cover
  have same : Open T N F k.run x ↔ Open T N F a.run x := by rw [run]; cases x <;> rfl
  have e : offing h loads D P d b o (.inl (.move x)) (u.1, a) =
    (·, u.1, a) <$> if Open T N F a.run x then pass T N F x else pure (refusal T N F x) := rfl
  rw [e, playing, serve_ite, same]
  split_ifs with op
  swap
  · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, t, fell⟩
  have ask : (ask T N F (.move x)).serve (one h P d b o) u = (·, u) <$> pass T N F x := by
    obtain ⟨n, z, C⟩ := u
    rcases x with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
    exacts [serve_call .., serve_call .., op.elim, x.elim]
  rw [serve_map, ask, Functor.map_map, lawWith_map, lawWith_map]
  refine map_same _ fun r hr => ⟨rfl, rfl, rfl, rfl, t, ?_⟩
  rw [law_pass] at hr
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (U.keeps _ _ (fun i e => by cases e; exact op) q hq).trans fell
theorem stream_alike (z) (t : Tied N h k u a) (fell : U.fallen l.2 = a.fallen) :
    Coupled (Alike h u.1) 1 0 (lawWith (low U) ((playing T N h F loads D (.stream z) k).serve (one h P d b o) u) l)
      (lawWith (low U) (offing h loads D P d b o (.inl (.stream z)) (u.1, a)) l) := by
  have ask : (ask T N F (.stream z)).serve (one h P d b o) u = (·, u) <$> relay T N F P (.inr z) := serve_call ..
  have e : offing h loads D P d b o (.inl (.stream z)) (u.1, a) = (·, u.1, a) <$> relay T N F P (.inr z) := rfl
  rw [e, playing, serve_map, ask, Functor.map_map, lawWith_map, lawWith_map]
  exact map_same _ fun r hr => ⟨rfl, rfl, rfl, rfl, t, (lift_mem (z := .inr z) trivial hr).2.2.trans fell⟩
theorem fall_alike (fit : Plays.Fit T N h) (i) (t : Tied N h k u a) (fell : U.fallen l.2 = a.fallen)
    (spared : ¬ (i = h ∧ #a.fallen + 1 < T)) :
    Coupled (Alike h u.1) 1 0 (lawWith (low U) ((playing T N h F loads D (.fall i) k).serve (one h P d b o) u) l)
      (lawWith (low U) (offing h loads D P d b o (.inl (.fall i)) (u.1, a)) l) := by
  obtain ⟨n, z, C⟩ := u
  obtain ⟨y, w, run, -⟩ := t.cover
  have e : offing h loads D P d b o (.inl (.fall i)) (n, a) = if N ≤ i.val then pure (none, n, a) else
    (·.elim (none, n, a) fun u => (some ({ a.run.inside T a.coins i with keys := if a.run.handle.isSome then u.1.secrets.keys else 0 },
      if a.run.round i = 32 then u else blank T N i), n, { a with fallen := insert i a.fallen })) <$> pass T N F (.corrupt i) := rfl
  rw [e, playing, serve_ite]
  by_cases lt : N ≤ i.val
  · rw [if_pos lt, if_pos lt]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, t, fell⟩
  rw [if_neg lt, if_neg lt, serve_seq, serve_fall]
  refine (congrArg (Coupled _ 1 0 _) ((lawWith_map ..).trans (congrArg _ (law_pass ..)))).mpr ?_
  by_cases m : i = h
  · rw [if_pos m, U.refuses _ _ fun q => spared ⟨m, fell ▸ q.2⟩]
    refine (congrArg (Coupled _ 1 0 _) ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))).mpr ?_
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, t, fell⟩
  rw [if_neg m]
  refine (congrArg₂ (Coupled _ 1 0) ((congrArg (lawWith _ · l) (bind_map_left ..)).trans ((lawWith_seq ..).trans
    ((congrArg (PMF.bind · _) (law_pass ..)).trans (PMF.bind_map ..)))) (PMF.map_comp ..)).mpr (bind_same _ fun r hr => ?_)
  have next := (U.falls i _ r hr).2
  obtain ⟨_ | g, v⟩ := r
  · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, t, next.trans fell⟩
  simp only [comp_apply, Option.elim_some]
  rw [serve_map, serve_point, if_pos (mem_insert_self ..), map_pure]
  refine Coupled.pure ⟨congrArg some (Prod.ext ?_ ?_), rfl, rfl, rfl, ⟨fun q => (mem_insert.1 q).elim (fun q => m q.symm) t.safe,
    congrArg (insert i) t.fallen, congrArg (insert i) t.same, t.coins, t.order, t.cover, t.sync⟩, next.trans (congrArg (insert i) fell)⟩
  · have keys : (if z.changed then g else blank T N i).1.secrets.keys = if a.run.handle.isSome then g.1.secrets.keys else 0 := by
      rw [show z.changed = _ from t.sync.changed]; cases a.run.handle.isSome <;> rfl
    simp only [Desk.shows, Run.inside, run, masked_held, masked_given, update_of_ne m, t.coins i m, Option.getD_some, keys,
      Solo.point, show z.lift = 0 from t.sync.lift, show z.given = a.run.given h from t.sync.given, Pi.zero_apply, add_zero,
      Inside.mk.injEq, true_and, and_true]
    funext j
    by_cases q : j = h
    · rw [q, update_self, if_pos fit.2.2]
    · rw [update_of_ne q, update_of_ne q]
  · show (if k.run.round i = 32 then (if z.changed then g else blank T N i) else blank T N i) = if a.run.round i = 32 then g else blank T N i
    rw [run, masked_round]
    exact ite_congr rfl (fun r => if_pos (t.sync.changed.trans (t.order.stored i r).2)) fun _ => rfl

/-! ## The end of the engine -/
/-- All parties wait for the engine. -/
def Waits (s : Run) : Prop := (∀ j, s.round j = 21) ∧ s.handle = none
theorem offing_waits (x : Call T N F) (n) (w : Waits a.run) :
    ∀ r ∈ (lawWith (low U) (offing h loads D P d b o (.inl x) (n, a)) l).support, Waits r.1.2.2.run := by
  intro r hr
  rcases x with x | z | ⟨i, x, O, pad⟩ | i
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact w
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact w
  · rw [offing_reply] at hr
    split_ifs at hr
    · rw [step_none O (by rw [w.1 i]; cases x <;> rfl)] at hr
      erw [pure_bind] at hr
      rw [closes_still rfl] at hr
      rw [mem_lawWith_pure.1 hr]; exact w
    · rw [mem_lawWith_pure.1 hr]; exact w
  · change r ∈ (lawWith _ (ite (N ≤ i.val) _ _) l).support at hr
    by_cases lt : N ≤ i.val
    · rw [if_pos lt] at hr; rw [mem_lawWith_pure.1 hr]; exact w
    · rw [if_neg lt] at hr
      obtain ⟨⟨_ | _, _⟩, -, rfl⟩ := mem_lawWith_map.1 hr <;> exact w
theorem tied_enter {n z C} (t : Tied N h k (n, z, C) a) (w : Waits a.run) (x : Party → Keygen.Whole.Held) :
    Tied N h { k with run := { k.run with held := update x h 0, round := fun _ => 22 } } (true, { z with held := x h, round := 22 }, C)
      { a with run := { a.run with held := x, round := fun _ => 22 } } := by
  have none (j ι) : a.run.sent j ι = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by
    have := t.order.range j ι v e; have := w.1 j; omega
  obtain ⟨y, q, run, cover⟩ := t.cover
  exact ⟨t.safe, t.fallen, t.same, t.coins, ⟨fun j ι v e => (nomatch (none j ι).symm.trans e), nofun,
      fun v e => (nomatch (none h 31).symm.trans e), nofun⟩,
    ⟨y, q, by rw [run]; rfl, cover.share, cover.early, nofun, cover.vow, nofun⟩,
    ⟨t.sync.draw, rfl, t.sync.given, t.sync.lift, t.sync.changed, t.sync.sent, fun _ _ => rfl,
      fun v e => (nomatch (none h 31).symm.trans e)⟩⟩
/-- If f under p is coupled to g under p' with equal values, the means of a bounded test are also ordered the other way. -/
theorem turn {α α' β : Type} {p : PMF α} {p' : PMF α'} {f : α → β} {g : α' → β} (c : Coupled (fun a a' => f a = g a') 1 0 p p')
    {φ : β → ℝ≥0∞} (one : ∀ x, φ x ≤ 1) : mean p' (fun a => φ (g a)) ≤ mean p fun a => φ (f a) := by
  have whole {γ : Type} (q : PMF γ) (e : γ → β) : mean q (fun a => φ (e a)) + mean q (fun a => 1 - φ (e a)) = 1 := by
    rw [← mean_add]; simp only [add_tsub_cancel_of_le (one _), mean_const]
  have rest := c (fun a => 1 - φ (f a)) (fun a => 1 - φ (g a)) (fun _ => tsub_le_self) fun a a' e => by rw [e]
  rw [one_mul, add_zero] at rest
  refine (ENNReal.add_le_add_iff_right (a := mean p' fun a => 1 - φ (g a)) ((mean_le_one _ fun _ => tsub_le_self).trans_lt ENNReal.one_lt_top).ne).1 ?_
  exact ((whole p' g).trans (whole p f).symm).trans_le (add_le_add_right rest _)

/-! ## One call -/
variable (h) in
def Linked (s : ((Prop × Bool × Desk D) × Lone) × Low U) (s' : (Bool × Desk D) × Low U) : Prop :=
  s.2 = s'.2 ∧ s.1.1.2.1 = s'.1.1 ∧ s.1.2.1 = s'.1.1 ∧ Tied N h s.1.1.2.2 s.1.2 s'.1.2 ∧ U.fallen s'.2.2 = s'.1.2.fallen ∧
    (s'.1.1 = false → Waits s'.1.2.run)
theorem both_left (x : Call T N F) (lost : Prop) (n : Bool) (z C) : both h loads D P d b o (.inl x) ((lost, n, k), n, z, C) =
    (fun r => (r.1.1, (lost ∨ Sum.inl x = (.inl (.fall h) : Call T N F ⊕ Names) ∧ #k.fallen + 1 < T, n, r.1.2), r.2)) <$>
      (playing T N h F loads D x k).serve (one h P d b o) (n, z, C) := by
  rw [both, flagged, guessing]
  erw [serve_map, serve_map]
  exact (Functor.map_map ..).trans (Functor.map_map ..)
theorem linked_step (fit : Plays.Fit T N h) (x : Call T N F ⊕ Names) (s s') (e : Linked h s s') :
    Coupled (fun r r' => r.2.1.1.1 ∨ r.1 = r'.1 ∧ Linked h r.2 r'.2) 1 0
      (under (low U) (both h loads D P d b o) x s) (under (low U) (offing h loads D P d b o) x s') := by
  obtain ⟨⟨⟨lost, n₁, k⟩, n₂, z, C⟩, l⟩ := s
  obtain ⟨⟨n, a⟩, l'⟩ := s'
  obtain ⟨e₀, e₁, e₂, t, fell, waits⟩ := e
  dsimp only at e₀ e₁ e₂ t fell waits
  subst l' n₁ n₂
  refine Coupled.map ?_
  rcases x with x | σ
  · rw [both_left, lawWith_map]
    by_cases bad : x = .fall h ∧ #a.fallen + 1 < T
    · refine of_left _ fun r hr _ => .inl ?_
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inr ⟨congrArg _ bad.1, t.fallen ▸ bad.2⟩
    have alike : Coupled (Alike h n) 1 0 (lawWith (low U) ((playing T N h F loads D x k).serve (one h P d b o) (n, z, C)) l)
        (lawWith (low U) (offing h loads D P d b o (.inl x) (n, a)) l) := by
      rcases x with x | q | ⟨i, x, O, pad⟩ | i
      exacts [move_alike x t fell, stream_alike q t fell, reply_alike fit t fell,
        fall_alike fit i t fell fun m => bad ⟨congrArg _ m.1, m.2⟩]
    intro G G' h1 le
    rw [mean_map]
    refine (alike _ (fun r' => if n = false → Waits r'.1.2.2.run then G' r' else 1) (fun _ => h1 _) fun r r' m => ?_).trans
      (add_le_add_left (mul_le_mul_right (mean_mono _ fun r' hr' => (if_pos fun q => offing_waits x n (waits q) r' hr').le) _) _)
    split_ifs with w
    · exact le _ _ (.inr ⟨m.1, m.2.1, m.2.2.2.1.symm, m.2.2.1.trans m.2.2.2.1.symm, m.2.2.2.2.1, m.2.2.2.2.2,
        fun q => w (m.2.2.2.1.symm.trans q)⟩)
    · exact h1 _
  cases n
  swap
  · exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, t, fell, nofun⟩)
  intro G G' h1 le
  have c := (remainder (lead_honest fit t.safe) σ d.whole).mono (Rel' := fun u u' => handed N a.fallen (mixed a.fallen σ u) d.whole =
      fun j => if j = h then handed N (others N h) (mixed a.fallen σ u') d.whole h else mixed a.fallen σ u' (some j))
    (fun u u' m => funext fun j => by
      split_ifs with q
      · rw [q, m.2]
      · exact (update_of_ne q ..).symm.trans ((congrFun m.1 j).symm.trans (if_neg q))) le_rfl le_rfl
  let φ (x : Party → Keygen.Whole.Held) := G (((), (lost ∨ Sum.inr σ = (.inl (.fall h) : Call T N F ⊕ Names) ∧ #k.fallen + 1 < T, true,
    { k with run := { k.run with held := update x h 0, round := fun _ => 22 } }), true, { z with held := x h, round := 22 }, C), l)
  rw [one_mul, add_zero]
  refine le_trans (le_of_eq ((mean_bind ..).trans (congrArg _ (funext fun u' => (mean_pure ..).trans ?_))))
    ((turn c (φ := φ) fun _ => h1 _).trans (le_trans (mean_mono _ fun u _ => le _ (((), true, { a with run := { a.run with
      held := handed N a.fallen (mixed a.fallen σ u) d.whole, round := fun _ => 22 } }), l)
      (.inr ⟨rfl, rfl, rfl, rfl, tied_enter t (waits rfl) _, fell, nofun⟩)) (le_of_eq (Eq.symm ((mean_bind ..).trans
        (congrArg _ (funext fun _ => mean_pure ..)))))))
  have e : (fun j => if j = h then 0 else mixed a.fallen σ u' (some j)) = update (fun j => if j = h then
      handed N (others N h) (mixed a.fallen σ u') d.whole h else mixed a.fallen σ u' (some j)) h 0 := funext fun j => by
    rw [update_apply]; exact ite_congr rfl (fun _ => rfl) fun q => (if_neg q).symm
  simp only [φ, if_pos, ← e, t.fallen]
  rfl

/-! ## Whole runs -/
theorem ties : Ties := fun T N h loads D E F U P d b o y x a z l Q room most lt _ none => by
  have fit : Plays.Fit T N h := ⟨room, most, lt⟩
  have start : Tied N h (bare h D y x) (false, .start a.1 z 0, ∅) (desk D (update y h a) (update x h z)) := by
    refine ⟨notMem_empty h, rfl, rfl, fun j e => (congrArg Prod.snd (update_of_ne e ..)).symm, ⟨nofun, nofun, nofun, nofun⟩,
      ⟨0, 0, ?_, fun _ => rfl, fun _ => rfl, nofun, nofun, nofun⟩, ⟨(congrArg Prod.fst (update_self h a y)).symm, rfl,
        (update_self h z x).symm, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩⟩
    have e : (fun j => (update y h a j).1) = update (fun j => (y j).1) h a.1 := funext fun j => apply_update (fun _ => Prod.fst) y h a j
    simp only [bare, desk, masked, Run.start, e, update_idem,
      show update (0 : Party → Keygen.Whole.Held) h 0 = 0 from update_eq_self h 0, show update (0 : Party → Moulin.F) h 0 = 0 from update_eq_self h 0]
  have run := Keygen.Whole.Mirror.run (Lost := fun s : ((Prop × Bool × Desk D) × Lone) × Low U => s.1.1.1) (Rel := Linked h)
    (fun x s lost r hr => ?_) (linked_step (loads := loads) (P := P) (d := d) (b := b) (o := o) fit) Q
    (s := (((False, false, bare h D y x), false, .start a.1 z 0, ∅), l)) (t := ((false, desk D (update y h a) (update x h z)), l))
    ⟨rfl, rfl, rfl, start, none, fun _ => ⟨fun _ => rfl, rfl⟩⟩
  · refine (run _ _ (fun _ => U.le_one ..) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro ⟨f, s⟩ ⟨f', s'⟩ (e | ⟨e, e', -, -, t, -⟩)
    · exact (congrArg (U.wins · _) (if_pos e)).trans_le ((U.spoilt ..).trans_le zero_le)
    · dsimp only at e e' t ⊢
      rw [← e, ← e', inCell, kept, t.fallen]
      split_ifs with lost q
      exacts [(U.spoilt ..).trans_le zero_le, by rw [ind_pos q, one_mul], (U.spoilt ..).trans_le zero_le]
  · obtain ⟨_, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨_, h₂, rfl⟩ := mem_lawWith_map.1 h₁
    rw [flagged, serve_map] at h₂
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 h₂
    exact .inl lost
end Graupel.Adaptive.Keygen.Back.Gather
