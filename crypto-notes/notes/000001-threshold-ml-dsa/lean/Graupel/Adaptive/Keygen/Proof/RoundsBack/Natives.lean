import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives.Pass
/-! # Part (b) on real messages: the engine's simulator gives way to the parties' own code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins Body lawD Quiet scene)
open Moulin.Engine.End (stringP plantP lawM_string)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Opens named heard settled string task party_inj)
open Net.Exact (Linked Noted ahead state)
open NetBack (Long risk)
open scoped ENNReal
open Rounds (Line Pot Tidy Toss Same emit tags watched echo moves tracked tracked_eq fell)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {σ : Type}
  {lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ} {s : Crs (Far N h)} {π : Trapdoor (Far N h)}

variable (J h σ) in
abbrev Cell := (Prop × Rounds.Front J × Finset Party) × Right J h σ
variable (J h σ) in
abbrev Own := ((Prop × Rounds.Front J × Finset Party) × Porch J h) × σ
variable (loads c lo s) in
def inCell : (x : Rounds.Move T J F) → Cell J h σ → PMF (x.Ans T J F × Cell J h σ) :=
  under (upper loads c h lo) (serving T loads F c J h (string s))
variable (s π) in
def step (x : Rounds.Move T J F) (u : (Prop × Rounds.Front J × Finset Party) × Porch J h) :=
  (fun r => (r.1.1, (u.1.1 ∨ x = .late (.fall h.party) ∧ #u.1.2.2 + 1 < T ∨
    u.1.2.1.went h.party = none ∧ r.1.2.1.went h.party ≠ none ∧ r.2.2.2.2 = none, r.1.2), r.2)) <$>
    (agreeing (near T F J (string s) u.1.2.1.world) x u.1.2).serve (porch T J F h false (string s) π u.1.2.2) u.2
def Lost (u : Cell J h σ) : Prop := u.1.1 ∨ Dead h u.1.2.1 ∨ Long u.2.2.2.1.2
variable (s π) in
def Alongside (u : Cell J h σ) (v : Own J h σ) : Prop := (v.1.1.1 → u.1.1) ∧ u.1.2.2 = v.1.1.2.2 ∧ h.party ∉ u.1.2.2 ∧
  ∃ b, Held s π b v.1.1.2.1 u.1.2.1 (v.1.2, v.2) u.2
theorem serving_eq (x u) : serving T loads F c J h (string s) x u = (fun r => (r.1.1, u.1 ∨ r.2 ∨ x = .late (.fall h.party) ∧ #u.2.2 + 1 < T, r.1.2)) <$>
    (agreeing (far T loads F c J h (string s)) x u.2 >>= fun r => (r, ·) <$> refusing loads c u.2.1 r.2.1) := by
  simp only [serving, refusing, _root_.map_bind, Functor.map_map]
  exact congrArg _ (funext fun r => by split_ifs <;> simp only [bind_pure_comp, map_pure, Functor.map_map])
theorem alike (hN : N ≤ 128) {φ} (later : Later h.party lo φ) (x) (u : Cell J h σ) (v : Own J h σ) (e : Alongside s π u v) :
    Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Alongside s π r.2 r'.2) 1 0 (inCell loads c lo s x u) (under lo (step s π) x v) := by
  obtain ⟨⟨lost, u', C⟩, y'⟩ := u
  obtain ⟨⟨⟨lost', u, _⟩, y⟩, t⟩ := v
  obtain ⟨flag, rfl, safe, b, τ, W, ps, z, f, e, new, link⟩ := e
  have k := agreeing_both (loads := loads) (c := c) hN e new later safe x _ _ link
  refine NetBack.flip ?_
  rw [inCell, under, under, serving_eq, step, lawWith_map, lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine Coupled.map (k.mono ?_ le_rfl le_rfl)
  rintro ⟨⟨a, w, D⟩, y, t⟩ ⟨⟨⟨a', w', D'⟩, no⟩, y'⟩ ⟨(q | q | q) | ⟨rfl, held, sum⟩, fell⟩
  exacts [.inl (.inl (.inr (.inl q))), .inl (.inr (.inl q)), .inl (.inr (.inr q)), .inr ⟨rfl, fun g => g.elim (fun g => .inl (flag g))
    fun g => g.elim (fun g => .inr (.inr g)) fun g => (sum ⟨g.1, g.2.1⟩ g.2.2).elim, (fell rfl).1.symm, (fell rfl).1 ▸ (fell rfl).2, held⟩]

/-! ## A lost cell stays lost -/
theorem dead_put {u : Rounds.Front J} (e : Dead h u) {w : World N} (runs : w.runs h = u.world.runs h) (j i l) : Dead h (u.put w j i l) :=
  ⟨e.1, runs ▸ e.2.1, runs ▸ e.2.2⟩
theorem settle_runs {j : Seat N} (q : j ≠ h) {w : World N} {i d p r} (m : r ∈ (NetBack.settle w j i d p).support) : r.2.runs h = w.runs h := by
  obtain ⟨⟨(_ | k) | ⟨m, k⟩, l⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;> exact update_of_ne q.symm ..
theorem dead_moves (hN : N ≤ 128) {u : Rounds.Front J} (e : Dead h u) (C x) (t) :
    ∀ r ∈ (lawWith (upper loads c h lo) (moves 1 (far T loads F c J h (string s)) C x u) t).support, Dead h r.1.2 := fun r m => by
  have keep {α β : Type} {p : Rounds.Under T J loads F c h α} {g : α → β} {t r}
      (m : r ∈ (lawWith (upper loads c h lo) ((fun a => (g a, u)) <$> p) t).support) : Dead h r.1.2 := by
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact e
  have stop {β : Type} {a : β} {t r} (m : r ∈ (lawWith (upper loads c h lo) (pure (a, u) : Rounds.Under T J loads F c h _) t).support) :
      Dead h r.1.2 := by rw [mem_lawWith_pure.1 m]; exact e
  have mine {j : Seat N} {i : ℕ} {a} (run : (u.world.runs j)[i]? = some a) (live : a.wait.isSome ∨ a.kept.isSome) : j ≠ h := by
    rintro rfl
    obtain ⟨p, q⟩ := e.2.2 a (List.mem_of_getElem? run)
    simp [p, q] at live
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, x, held, g, names⟩ | ⟨j, i, g⟩ | x | x | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, ⟨_, _, _, keys⟩ | ⟨p, y, t⟩⟩ | x | x | _
    rotate_left 3
    · simp only [moves] at m
      generalize u.went _ = o at m
      cases o
      exacts [stop m, keep m]
    exacts [keep m, keep m, keep m, stop m, keep m, keep m, keep m]
  · simp only [moves] at m
    split_ifs at m with l
    · exact stop m
    have q : j ≠ h := by rintro rfl; exact l (.inr e.2.1)
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
    simp only [far, if_pos q, NetBack.begin_eq] at hy
    exact dead_put e ((settle_runs q (mem_lawWith_sample.1 hy).1).trans (update_of_ne q.symm ..)) ..
  · simp only [moves] at m
    split_ifs at m
    · exact stop m
    iterate 3 obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
    rw [mem_lawWith_pure.1 m]; exact dead_put e rfl ..
  · simp only [moves] at m
    rcases run : (u.world.runs j)[i]? with _ | a <;> rw [run] at m
    · exact stop m
    rcases wait : a.wait with _ | y <;> simp only [Option.bind_some, wait] at m
    · exact stop m
    have q := mine run (.inl (by rw [wait]; rfl))
    generalize (u.lines j i).nonces = o at m
    rcases o with _ | ns
    · exact stop m
    simp only [Option.map_some, Option.elim_some] at m
    by_cases l : j.party ∈ C ∨ x.aux j ≠ (u.lines j i).listed
    · rw [if_pos l] at m; exact stop m
    rw [if_neg l] at m
    obtain ⟨⟨ok, _⟩, -, m⟩ := mem_lawWith_seq.1 m
    by_cases f : ¬ ok
    · simp only [if_pos f] at m; exact stop m
    simp only [if_neg f] at m
    obtain ⟨⟨_ | y, _⟩, -, m⟩ := mem_lawWith_seq.1 m
    · exact stop m
    obtain ⟨y, hy, m⟩ := mem_lawWith_seq.1 m
    simp only [far, if_pos q] at hy
    iterate 2 obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
    rw [mem_lawWith_pure.1 m]
    exact dead_put e (settle_runs q (mem_lawWith_sample.1 hy).1) ..
  · simp only [moves] at m
    rcases run : (u.world.runs j)[i]? with _ | a <;> rw [run] at m
    · exact stop m
    rcases kept : a.kept with _ | k <;> simp only [Option.bind_some, kept] at m
    · exact stop m
    have q := mine run (.inr (by rw [kept]; rfl))
    simp only [Option.map_some, Option.elim_some] at m
    split_ifs at m
    · exact stop m
    obtain ⟨⟨ok, _⟩, -, m⟩ := mem_lawWith_seq.1 m
    split_ifs at m
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m
      exact ⟨(update_of_ne (fun g => q (party_inj hN g).symm) ..).trans e.1, e.2⟩
    · exact stop m
  · exact keep m
  · simp only [moves] at m; split_ifs at m; exacts [keep m, stop m]
  · exact stop m
  · simp only [moves] at m; split_ifs at m; exacts [keep m, stop m]
theorem dead_agreeing (hN : N ≤ 128) (x) {u : Rounds.Front J × Finset Party} (e : Dead h u.1) (t) :
    ∀ r ∈ (lawWith (upper loads c h lo) (agreeing (far T loads F c J h (string s)) x u) t).support, Dead h r.1.2.1 := fun r m => by
  have go {x r} (m : r ∈ (lawWith (upper loads c h lo) (tracked 1 (far T loads F c J h (string s)) x u) t).support) : Dead h r.1.2.1 := by
    rw [tracked_eq] at m
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
    exact dead_moves hN e _ _ _ y hy
  cases x <;> try exact go m
  simp only [agreeing] at m
  split_ifs at m
  exacts [go m, by rw [mem_lawWith_pure.1 m]; exact e]
theorem stays (hN : N ≤ 128) (x) (u : Cell J h σ) (e : Lost u) : ∀ r ∈ (inCell loads c lo s x u).support, Lost r.2 := fun r m => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases e with e | e | e
  rotate_right
  · have one (x) (t : Net.Exact.Stat h σ) (e : Long t.1.2) : ∀ r ∈ (remote loads c 1 h lo x t).support, Long r.2.1.2 := fun r m => by
      rw [far_any] at m
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact NetBack.long_stays x e y hy
    have two (x) (t : Rounds.Tags J × Net.Exact.Stat h σ) (e : Long t.2.1.2) :
        ∀ r ∈ (under (remote loads c 1 h lo) (keeps fun _ : Rounds.Tag J => unif Key) x t).support, Long r.2.2.1.2 := fun r m => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact lawWith_inv (Inv := fun t : Net.Exact.Stat h σ => Long t.1.2) one _ e y hy
    have three (x) (t : Right J h σ) (e : Long t.2.2.1.2) : ∀ r ∈ (upper loads c h lo x t).support, Long r.2.2.2.1.2 := fun r m => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact lawWith_inv (Inv := fun t : Rounds.Tags J × Net.Exact.Stat h σ => Long t.2.1.2) two _ e y hy
    exact .inr (.inr (lawWith_inv (Inv := fun t : Right J h σ => Long t.2.2.1.2) three _ e y hy))
  all_goals
    rw [serving_eq] at hy
    obtain ⟨y, hy', rfl⟩ := mem_lawWith_map.1 hy
  · exact .inl (.inl e)
  obtain ⟨a, ha, hb⟩ := mem_lawWith_seq.1 hy'
  obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hb
  exact .inr (.inl (dead_agreeing hN x e _ a ha))

/-! ## One string -/
theorem long_le (tails : NetBack.Tails) {α : Type} (X : Prog (Rounds.Move T J F) (Rounds.Move.Ans T J F) α) (u z g) (t : σ) :
    mean (lawWith (inCell loads c lo s) X (u, z, g, state s π ⟨[], [], [], []⟩ t)) (fun r => ind (Long r.2.2.2.2.1.2)) ≤ .ofReal (2 ^ (-200 : ℝ)) := by
  have one (x) (t : Net.Exact.Stat h σ) : mean (remote loads c 1 h lo x t) (fun r => risk 1 r.2.1.2) ≤ risk 1 t.1.2 := by
    rw [far_any, mean_map]; exact NetBack.risk_step (ρ := rules N N (Net.rivals N h) 0 1) tails x
  have two (x) (u : Rounds.Tags J × Net.Exact.Stat h σ) :
      mean (under (remote loads c 1 h lo) (keeps fun _ : Rounds.Tag J => unif Key) x u) (fun r => risk 1 r.2.2.1.2) ≤ risk 1 u.2.1.2 := by
    rw [under, mean_map]; exact NetBack.mean_risk _ (fun t : Net.Exact.Stat h σ => risk 1 t.1.2) one _ _
  have three (x) (u : Right J h σ) : mean (upper loads c h lo x u) (fun r => risk 1 r.2.2.2.1.2) ≤ risk 1 u.2.2.1.2 := by
    rw [upper, under, mean_map]; exact NetBack.mean_risk _ (fun u : Rounds.Tags J × Net.Exact.Stat h σ => risk 1 u.2.1.2) two _ _
  have four (x) (u : Cell J h σ) : mean (inCell loads c lo s x u) (fun r => risk 1 r.2.2.2.2.1.2) ≤ risk 1 u.2.2.2.1.2 := by
    rw [inCell, under, mean_map]; exact NetBack.mean_risk _ (fun u : Right J h σ => risk 1 u.2.2.1.2) three _ _
  have five := NetBack.mean_risk (inCell loads c lo s) (fun u : Cell J h σ => risk 1 u.2.2.2.1.2) four X (u, z, g, state s π ⟨[], [], [], []⟩ t)
  refine le_trans (mean_mono _ fun r _ => by rw [risk]; exact le_self_add) (five.trans ?_)
  simp [risk, state, NetBack.marks, Long, ind_neg]
def spoilt (f : Forgery types) (u : Prop × Rounds.Front J × Finset Party) : Forgery types :=
  if u.1 ∨ u.2.1.went h.party = none then { f with sig := ⟨[], 0, fun _ => false⟩ } else f
theorem string_le (tails : NetBack.Tails) (hN : N ≤ 128) {φ} (later : Later h.party lo φ)
    (X : Prog (Rounds.Move T J F) (Rounds.Move.Ans T J F) (Forgery types)) (t : σ) :
    (mean (lawWith (inCell loads c lo s) X ((False, .start J, ∅), .init _, fun _ => none, state s π ⟨[], [], [], []⟩ t)) fun r =>
      φ (spoilt (h := h) r.1 r.2.1) r.2.2.2.2.2.2.2) ≤
    (mean (lawWith (under lo (step s π)) X (((False, .start J, ∅), .init _, fun _ => none, fun _ => [], none), t)) fun r =>
      φ (spoilt (h := h) r.1 r.2.1.1) r.2.2) + .ofReal (2 ^ (-200 : ℝ)) := by
  refine le_trans ?_ (add_le_add_right (long_le (loads := loads) (c := c) (lo := lo) (s := s) (π := π) tails X (False, .start J, ∅) (.init _)
    (fun _ => none) t) _)
  have run := Keygen.Whole.Mirror.run (stays (loads := loads) (c := c) (lo := lo) (s := s) hN) (alike (π := π) hN later) X
    (s := ((False, .start J, ∅), .init _, fun _ => none, state s π ⟨[], [], [], []⟩ t))
    (t := (((False, .start J, ∅), .init _, fun _ => none, fun _ => [], none), t))
    ⟨id, rfl, notMem_empty _, false, fun _ => none, ⟨[], [], [], []⟩, [], .init _, fun _ => [], ⟨rfl, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      nofun, nofun, nofun, nofun, fun _ q => absurd rfl q, fun _ => rfl, fun _ _ => rfl, nofun⟩, nofun,
      ⟨nofun, fun _ q => absurd rfl q, nofun, nofun, nofun, nofun⟩, rfl, Nat.zero_le _, ⟨rfl, nofun⟩, nofun⟩, fun _ => rfl, _, _, _, rfl, rfl⟩
  refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add ..).trans_le (add_le_add_left ((run (fun r => ind (¬ Long r.2.2.2.2.1.2) *
    φ (spoilt (h := h) r.1 r.2.1) r.2.2.2.2.2.2.2) _ (fun _ => mul_le_one' (ind_le_one _) (later.one ..)) ?_).trans_eq
      ((add_zero _).trans (one_mul _))) _))
  · by_cases q : Long r.2.2.2.2.1.2
    · exact le_add_left ((later.one ..).trans_eq (ind_pos q).symm)
    · rw [ind_pos q, one_mul]; exact le_self_add
  rintro ⟨f, ⟨lost, u', C⟩, y'⟩ ⟨f', ⟨⟨lost', u, C'⟩, y⟩, t⟩ ((e | e | e) | ⟨e, flag, -, -, b, τ, W, ps, z, g, k, -, _, _, _, e₁, e₂⟩)
  · exact (congrArg (_ * φ · _) (if_pos (.inl e))).trans_le ((congrArg _ (later.spoilt ..)).trans_le (by simp))
  · exact (congrArg (_ * φ · _) (if_pos (.inr e.1))).trans_le ((congrArg _ (later.spoilt ..)).trans_le (by simp))
  · exact (mul_eq_zero_of_left (ind_neg (not_not.2 e)) _).le.trans zero_le
  · dsimp only at e e₁ e₂ flag k ⊢
    cases e₁
    subst e e₂
    refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
    unfold spoilt
    by_cases q : lost ∨ u'.went h.party = none
    · rw [if_pos q, later.spoilt]; exact zero_le
    · rw [if_neg q, if_neg fun g => q (g.imp flag fun g => k.went ▸ g)]; rfl
end Graupel.Adaptive.Keygen.RoundsBack.Native
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Common Native
open Moulin.Engine.End (stringP plantP lawM_string)
open Net (string rivals)
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.trapdoor stringP plantP in
theorem natives_of (tails : NetBack.Tails) : Natives := fun T N J loads E F c h A τ H φ t _ most later => by
  refine ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans
    ((mean_lawWith_serve ..).trans (mean_lawWith_seq ..))))).trans_le ?_
  refine (congrArg (mean · _) (NetBack.first_law (X := face T J loads F c h) (Native.below loads c h H) (fun s π => (((), s.withTrapdoor π),
    (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Moulin.Engine.World _))) (fun _ => .none, [], t))).trans_le ?_
  rw [NetBack.strings, lawM_string, ← Net.string_law (rivals N h) ∅, NetBack.trapdoors_law (h := h)]
  refine ((mean_map ..).trans ((mean_bind ..).trans (congrArg _ (funext fun s => (mean_bind ..).trans
    (congrArg _ (funext fun π => mean_pure ..)))))).trans_le ?_
  simp only [mean_map, mean_bind, ← mean_add_const]
  refine mean_mono _ fun s _ => mean_mono _ fun π _ => ?_
  rw [← NetBack.string_planted most, mean_add_const]
  refine le_trans (le_of_eq ?_) ((string_le (loads := loads) (c := c) (s := s.withTrapdoor π) (π := π) tails most later
    (A (string (s.withTrapdoor π))) t).trans_eq (congrArg (· + _) (Eq.symm ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)))))
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_)
  simp only [cell, aside, mean_lawWith_map, mean_lawWith_serve]
  exact congrArg _ (funext fun r => mean_pure ..)
end Graupel.Adaptive.Keygen.RoundsBack
