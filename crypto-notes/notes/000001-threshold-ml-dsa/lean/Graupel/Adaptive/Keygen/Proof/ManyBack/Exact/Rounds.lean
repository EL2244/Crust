import Graupel.Adaptive.Keygen.Proof.ManyBack.Exact.Project
/-! # Many key generations on exact draws: tosses and single steps, beside the simulator -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many.Exact
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor Echo Coins Body)
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Mirror (bind_same map_same)
open Net (Seat Base Heard World Far Tosses Opens Caller Next Ended named tossed settled root)
open Net.Exact (Linked Stat Steps far state toss_some toss_none aheadWith)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {m : ℕ} {σ Q₀ μ₀ : Type} {R₀ : Q₀ → Type}
  {lo : (x : Solo.Call T N F ⊕ Names) → σ → PMF (Tamper.Named (Solo.Call.Ans T N F) Names x × σ)} {g₀ : (x : Q₀) → μ₀ → PMF (R₀ x × μ₀)}
  {m₀ : μ₀} {τ τ' : Tosses N} {b : Bool} {s : Crs (Far N h)} {π : Trapdoor (Far N h)} {z : σ}

/-! ## The static game beside the private tosses -/
variable (c h lo) in
abbrev farther := under (far c 1 h lo) (keeps fun _ : Echo × Net.Digest N => unif (Coins (Base N)))
theorem law_up {α : Type} (p : Caller T N F c h α) (u) : lawWith (farther c h lo) (up T N F c h p) (τ', u) =
    (lawWith (far c 1 h lo) p u).map fun r => (r.1, τ', r.2) := by
  rw [up, lawWith_via]
  refine (lawWith_abs (h := far c 1 h lo) (τ', ·) (fun x u => ?_) p u).symm
  rw [lawWith_call]
  exact Eq.symm ((congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_call ..)))).trans (PMF.map_comp ..))
theorem private_some {x y u} (e : τ' x = some y) :
    lawWith (farther c h lo) (call (Sum.inr x) : Under T N F c h _) (τ', u) = .pure (y, τ', u) := by
  rw [lawWith_call]; simp only [under, keeps, e]; exact PMF.pure_map ..
theorem private_none {x u} (e : τ' x = none) : lawWith (farther c h lo) (call (Sum.inr x) : Under T N F c h _) (τ', u) =
    (unif (Coins (Base N))).map fun y => (y, update τ' x (some y), u) := by
  rw [lawWith_call]; simp only [under, keeps, e]
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (PMF.map_comp ..))).trans ?_
  exact (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun y => by simp only [comp_apply]; congr; exact Subsingleton.elim ..))
/-! ## Tosses -/
variable (h m) in
/-- Draws the toss of the newest tag, if it is a tag of run m that opens one. -/
def touch (w : World N) : Net.Exact.Near Q₀ R₀ N Unit :=
  (w.tags.head?.filter fun x => x.1 = h ∧ Target N h m x.2.2 ∧ Opens x.2.1).elim (pure ()) fun x =>
    (fun _ => ()) <$> call (Sum.inr (x.2.1, root x.2.2))
theorem touch_drawn {w : World N} (all : ∀ e d, Target N h m d → Opens e → (h, e, d) ∈ w.tags.head? → (τ (e, root d)).isSome) :
    lawWith (Net.Exact.near g₀) (touch h m w) (τ, m₀) = .pure ((), τ, m₀) := by
  unfold touch
  rcases q : w.tags.head? with _ | ⟨j, e, d⟩
  · rfl
  rw [Option.filter_some]
  split_ifs with p
  · obtain ⟨rfl, g, o⟩ := of_decide_eq_true p
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all e d g o q)
    rw [Option.elim_some, lawWith_map, toss_some hy, PMF.pure_map]
  · rfl
variable (hN : N ≤ 128) {w w' : World N} {W : Moulin.Engine.World (Far N h)} (near : Beside h m w τ w' τ' W b)
include hN near
theorem Beside.coin {e d} (g : Target N h m d) (o : Opens e) (q : (h, e, d) ∈ w.tags) :
    τ (e, root d) = some (Net.coins (W.coin e (named N h (d.map (renamed N h m))))) :=
  (seen_root g).symm.trans (near.link.coin hN o ((mem_proj g).2 q))
theorem touch_old : lawWith (Net.Exact.near g₀) (touch h m w) (τ, m₀) = .pure ((), τ, m₀) :=
  touch_drawn fun _ _ g o q => by rw [near.coin hN g o (List.mem_of_mem_head? q)]; rfl
/-- Both sides read the same toss. -/
theorem toss_both {e d} (o : Opens e) (q : (h, e, d) ∈ w.tags) : Coupled (fun r r' => r.1 = r'.1 ∧ ∃ τ τ', r.2 = (τ, m₀) ∧
      r'.2 = (τ', state s π W z) ∧ Beside h m w τ w' τ' W b ∧
      (Target N h m d → r.1 = Net.coins (W.coin e (named N h (d.map (renamed N h m)))))) 1 0
    (lawWith (Net.Exact.near g₀) (call (Sum.inr (e, root d)) : Net.Exact.Near Q₀ R₀ N _) (τ, m₀))
    (lawWith (farther c h lo) (toss T N F c h m e d) (τ', state s π W z)) := by
  unfold toss
  split_ifs with g
  · rw [toss_some (near.coin hN g o q), law_up, Net.Exact.far_toss hN near.link o ((mem_proj g).2 q), PMF.pure_map]
    exact Coupled.pure ⟨rfl, τ, τ', rfl, rfl, near, fun _ => rfl⟩
  have same := near.rest (e, root d) (mt target_root.1 g)
  rcases v : τ (e, root d) with _ | y
  · rw [toss_none v, private_none (same.trans v)]
    exact map_same _ fun y _ => ⟨rfl, _, _, rfl, rfl, near.toss (z := (e, root d)) (mt target_root.1 g), fun n => absurd n g⟩
  · rw [toss_some v, private_some (same.trans v)]
    exact Coupled.pure ⟨rfl, τ, τ', rfl, rfl, near, fun n => absurd n g⟩
/-- Both sides show the same toss. -/
theorem look_both {e d} (o : Opens e) (q : ∀ r ∈ List.getLast? d, ∀ i, r.nonces h = .inl i → w.Sent h e i) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ τ τ', r.2 = (τ, m₀) ∧ r'.2 = (τ', state s π W z) ∧ Beside h m w τ w' τ' W b) 1 0
    (lawWith (Net.Exact.near g₀) (call (Sum.inr (e, root d)) : Net.Exact.Near Q₀ R₀ N _) (τ, m₀))
    (lawWith (farther c h lo) (look T N F c h m w' e d) (τ', state s π W z)) := by
  rw [look, near.tags]
  generalize f : List.find? _ w.tags = x
  rcases x with _ | ⟨j, e', d'⟩
  swap
  · have found := List.find?_some f
    obtain ⟨rfl, rfl, same⟩ := of_decide_eq_true found
    rw [← same]
    exact (toss_both hN near o (List.mem_of_find?_eq_some f)).mono (fun _ _ ⟨a, τ, τ', b, c, d, _⟩ => ⟨a, τ, τ', b, c, d⟩) le_rfl le_rfl
  have none (d') (tag : (h, e, d') ∈ w.tags) : root d' ≠ root d := fun r => by simpa [r] using List.find?_eq_none.1 f _ tag
  have same : τ' (e, root d) = τ (e, root d) := by
    by_cases g : Target N h m d
    exacts [(seen_root g).symm.trans ((near.link.spare _ (near.free g none)).trans (seen_root g)), near.rest _ (mt target_root.1 g)]
  rcases v : τ (e, root d) with _ | y
  · rw [toss_none v, Option.elim_none, private_none (same.trans v)]
    refine map_same _ fun y _ => ⟨rfl, _, _, rfl, rfl, ?_⟩
    by_cases g : Target N h m d
    · obtain ⟨r, last, nonce⟩ := id g
      exact near.draw g (q r last m nonce) none y
    · exact near.toss (z := (e, root d)) (mt target_root.1 g)
  · rw [toss_some v, Option.elim_none, private_some (same.trans v)]
    exact Coupled.pure ⟨rfl, τ, τ', rfl, rfl, near⟩

/-! ## Steps -/
omit hN near
variable (h m) in
def touched {α : Type} (p : Net.Exact.Near Q₀ R₀ N (α × World N)) : Net.Exact.Near Q₀ R₀ N (α × World N) := p >>= fun r => touch h m r.2 >>= fun _ => pure r
variable (m) in
/-- The replies are equal, and the worlds stand beside each other. -/
def Went {α : Type} (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (z : σ) (m₀ : μ₀) (b : Bool) (r : (α × World N) × Tosses N × μ₀)
    (r' : (α × World N) × Tosses N × Stat h σ) : Prop :=
  r.1.1 = r'.1.1 ∧ ∃ τ τ' W, r.2 = (τ, m₀) ∧ r'.2 = (τ', state s π W z) ∧ Beside h m r.1.2 τ r'.1.2 τ' W b
include hN near
theorem touched_pure {α : Type} {a : α} : Coupled (Went m s π z m₀ b) 1 0
    (lawWith (Net.Exact.near g₀) (touched h m (pure (a, w))) (τ, m₀))
    (lawWith (farther c h lo) (pure (a, w')) (τ', state s π W z)) := by
  rw [touched, pure_bind, lawWith_seq, touch_old hN near, PMF.pure_bind]
  exact Coupled.pure ⟨rfl, τ, τ', W, rfl, rfl, near⟩
/-- A step of another run is the same on both sides. -/
theorem settle_other {j i d} (q : ¬ (j = h ∧ i = m)) (nonce : j = h → ∀ r ∈ List.getLast? d, r.nonces h = .inl i) (p) :
    Coupled (Went m s π z m₀ b) 1 0 (lawWith (Net.Exact.near g₀) (touched h m (sample (NetBack.settle w j i d p))) (τ, m₀))
      (lawWith (farther c h lo) (sample (NetBack.settle w' j i d p)) (τ', state s π W z)) := by
  have first : Coupled (fun y y' => y.1 = y'.1 ∧ (j ≠ h → y.2 = y'.2)) 1 0 (NetBack.advance p.run (w.tape j)) (NetBack.advance p.run (w'.tape j)) := by
    by_cases l : j = h
    · have := Coupled.refl (Net.Exact.ahead p.run)
      rw [← Net.Exact.exact_law _ (w.tape j)] at this
      conv at this => rhs; rw [Net.Exact.exact_law, ← Net.Exact.exact_law _ (w'.tape j)]
      exact this.of_map.mono (fun _ _ e => ⟨e, fun n => absurd l n⟩) le_rfl le_rfl
    · rw [near.tape l]; exact (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, fun _ => rfl⟩) le_rfl le_rfl
  rw [touched, lawWith_sample_seq, NetBack.settle_eq, NetBack.settle_eq, PMF.bind_map, lawWith_sample, PMF.map_comp]
  have := first.bind (Rel₂ := Went m s π z m₀ b) (k₂ := 1) (ε₂ := 0)
    (f := fun y => lawWith (Net.Exact.near g₀) (touched h m (pure (w.after j i d y))) (τ, m₀))
    (f' := fun y => .pure (w'.after j i d y, τ', state s π W z)) ?_
  · rw [one_mul, add_zero] at this; exact this
  rintro ⟨y, l⟩ ⟨_, l'⟩ ⟨⟨⟩, e⟩
  obtain (_ | k) | ⟨u, k⟩ := y <;> exact touched_pure (c := c) (lo := lo) hN ((near.tapes j l l' e).put_other q nonce)
/-- The tosses after a step of run m. -/
theorem touch_new {d} (y) :
    lawWith (Net.Exact.near g₀) (touch h m (w.after h m d y).2 >>= fun _ => pure (w.after h m d y)) (τ, m₀) =
      (unif (Coins (Base N))).map fun x => (w.after h m d y, (if Target N h m d then tossed τ d y.1 x else τ), m₀) := by
  have old {w₂ : World N} {r : Option (Body (Base N)) × World N} (e : ∀ x ∈ w₂.tags.head?, Target N h m x.2.2 → Opens x.2.1 → x ∈ w.tags) :
      lawWith (Net.Exact.near g₀) (touch h m w₂ >>= fun _ => pure r) (τ, m₀) = (unif (Coins (Base N))).map fun _ => (r, τ, m₀) := by
    rw [lawWith_seq, touch_drawn fun _ _ g o q => by rw [near.coin hN g o (e _ q g o)]; rfl, PMF.pure_bind]
    exact (PMF.map_const ..).symm
  obtain ⟨(_ | k) | ⟨⟨u, _ | e, x, v⟩, k⟩, l⟩ := y
  · exact (old fun _ q _ _ => List.mem_of_mem_head? q).trans (congrArg (PMF.map · _) (funext fun _ => by rw [tossed]; simp))
  · exact (old fun _ q _ o => by cases q; rcases o with o | o | o <;> cases o).trans
      (congrArg (PMF.map · _) (funext fun _ => by rw [tossed]; simp))
  · exact (old fun _ q _ _ => List.mem_of_mem_head? q).trans (congrArg (PMF.map · _) (funext fun _ => by rw [tossed]; simp))
  by_cases o : Target N h m d ∧ Opens e
  swap
  · rw [old fun _ q g o' => by cases q; exact absurd ⟨g, o'⟩ o]
    refine congrArg (PMF.map · _) (funext fun _ => ?_)
    split_ifs with g
    · simp only [tossed, Sum.getRight?_inr, Option.bind_some, Option.filter_some, show ¬ Opens e from fun o' => o ⟨g, o'⟩, decide_false,
        Bool.false_eq_true, if_false, Option.elim_none]
    · rfl
  simp only [tossed, touch, World.after, World.put, Sum.getRight?_inr, Option.bind_some, Option.filter_some, o.1, o.2, decide_true, if_true,
    Option.elim_some, Option.toList_some, List.map_cons, List.cons_append, List.head?_cons, and_self, bind_map_left]
  rcases q : τ (e, root d) with _ | v
  · rw [lawWith_seq, toss_none q, PMF.bind_map]
    simp only [if_true]
    rfl
  · rw [lawWith_seq, toss_some q, PMF.pure_bind]
    simp only [reduceCtorEq, if_false]
    exact (PMF.map_const ..).symm
omit near in
theorem law_watch (d) (y) (W : Moulin.Engine.World (Far N h)) : lawWith (far c 1 h lo) (watch T N F c h m d w' y) (state s π W z) =
      .pure (y.elim (none, w'.put h m ⟨d, none, none⟩ none) fun y => (some (Net.body y.1),
        if (W.tag .final (named N h (d.map (renamed N h m))) h).isSome then
          w'.put h m ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
        else let e := W.runs[0]?.bind fun a => a.wait.bind (·.1); w'.put h m ⟨d, some (e, fun _ => failure), none⟩ e),
        state s π W z) := by
  refine (lawWith_call_seq (far c 1 h lo) .look _ _).trans ((congrArg (PMF.bind · _) (Net.Exact.far_look s π W z)).trans ((PMF.pure_bind ..).trans ?_))
  refine (lawWith_call_seq (far c 1 h lo) (.coin .final (named N h _)) _ _).trans ((congrArg (PMF.bind · _)
    (Net.Exact.far_coin hN s π W z (e := .final) (fun e => nomatch e) _)).trans ((PMF.pure_bind ..).trans ?_))
  refine congrArg (fun x => PMF.pure (x, state s π W z)) ?_
  rcases y with _ | y
  · rfl
  simp only [Option.elim_some, List.getElem?_map, Option.bind_map, comp_def]
  split_ifs with a b <;> first | rfl | simp_all
/-- The results of a step of run m on both sides. -/
theorem own_point {a : Net.Run N} {d} (run : (w.runs h)[m]? = some a) (unfinished : a.kept = none ∨ a.wait.isSome)
    (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl m) (new : ∀ e, (h, e, d.map (renamed N h m)) ∉ (proj h m b w).tags)
    {u : Moulin.Engine.Run (Far N h)} (dg : u.dg = named N h (d.map (renamed N h m))) (party : u.party = h) (given : u.given = 0) {y x y'}
    (step : Steps Ended (y.1, x) y') (first : d = [] → ∃ v k, y' = .inr (v, k) ∧ v.echo = none)
    (rise : Net.Rises (proj h m b w) 0 y') :
    Coupled (Went m s π z m₀ b) 1 0 (.pure (w.after h m d y, (if Target N h m d then tossed τ d y.1 x else τ), m₀))
      ((lawWith (far c 1 h lo) (watch T N F c h m d w' (settled W 0 u y').1) (state s π (settled W 0 u y').2 z)).map
        fun r => (r.1, τ', r.2)) := by
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have lt' : m < (w'.runs h).length := near.len h ▸ lt
  have last : ∀ r ∈ (d.map (renamed N h m)).getLast?, r.nonces h = .inl 0 := by
    by_cases q : d = []
    exacts [by subst q; nofun, (target_of q nonce).last]
  have old := Net.Exact.own_point (c := c) (n := 1) (lo := lo) (m₀ := m₀) (s := s) (π := π) (z := z) hN near.link (proj_run run) unfinished (suffix.map _) last new dg party
    given step (fun q => first (List.map_eq_nil_iff.1 q)) rise
  rw [Net.Exact.law_watch hN] at old
  obtain ⟨reply, -, τ₂, W₂, e₁, e₂, link⟩ := of_pure old
  obtain rfl : τ₂ = tossed (seen h m τ) (d.map (renamed N h m)) y.1 x := (congrArg Prod.fst e₁).symm
  obtain rfl : W₂ = (settled W 0 u y').2 := (congrArg (·.1.2) e₂).symm
  have quiet (q : ¬ Target N h m d) : ∃ v k v' k', y.1 = .inr (v, k) ∧ y' = .inr (v', k') ∧ v.echo = none ∧ v'.echo = none := by
    obtain ⟨v', k', rfl, e⟩ := first (by_contra fun l => q (target_of l nonce))
    obtain ⟨_ | ⟨v, k⟩, l⟩ := y
    exacts [step.elim, ⟨v, k, v', k', rfl, rfl, step.1.echo ▸ e, e⟩]
  have tosses : seen h m (if Target N h m d then tossed τ d y.1 x else τ) = tossed (seen h m τ) (d.map (renamed N h m)) y.1 x := by
    split_ifs with g
    · unfold tossed
      cases (y.1.getRight?.bind (·.1.echo)).filter Opens
      · rfl
      · simp only [Option.elim_some, seen_root g]
        split_ifs
        exacts [(seen_update (target_root.2 g)).trans (by rw [root_map]), rfl]
    · obtain ⟨v, k, -, -, e, -, none, -⟩ := quiet g
      simp only [tossed, e, Sum.getRight?_inr, Option.bind_some, none, Option.filter_none, Option.elim_none]
  have rest (v) (q : ¬ Target N h m v.2) : (if Target N h m d then tossed τ d y.1 x else τ) v = τ v := by
    split_ifs with g
    · unfold tossed
      cases (y.1.getRight?.bind (·.1.echo)).filter Opens
      · rfl
      · simp only [Option.elim_some]
        split_ifs
        exacts [update_of_ne (by rintro rfl; exact q (target_root.2 g)) .., rfl]
    · rfl
  rw [law_watch hN, PMF.pure_map]
  refine Coupled.pure ?_
  rw [← tosses] at link
  generalize (if Target N h m d then tossed τ d y.1 x else τ) = τ₂ at link rest ⊢
  generalize (settled W 0 u y').2 = W₂ at link reply ⊢
  clear e₁ e₂ old tosses
  have put {a a' : Net.Run N} {e e' : Option Echo} {l} (da : a.dg = d) (da' : a'.dg = d) (g : ∀ e₀ ∈ e, Target N h m d)
      (g' : ∀ e₀ ∈ e', Target N h m d)
      (link : Linked h (seen h m τ') (World.put { proj h m b w with tape := update w.tape h l } h 0 (moved h m a) e)
        (seen h m τ₂) ((proj h m b w').put h 0 (moved h m a') e') W₂) :
      Beside h m (World.put { w with tape := update w.tape h l } h m a e) τ₂ (w'.put h m a' e') τ' W₂ b := by
    obtain rfl : e' = e := by
      have := link.tags
      simp only [World.put, near.link.tags, moved, da, da', List.append_cancel_right_eq] at this
      rcases e with _ | e <;> rcases e' with _ | e' <;> simp_all
    have base := near.tapes h l (w'.tape h) fun n => absurd rfl n
    rw [update_eq_self] at base
    refine base.put ?_ (da'.trans da.symm) (fun n => absurd ⟨rfl, rfl⟩ n) (fun _ => da ▸ nonce) rest
    rw [proj_put (by exact lt) (da ▸ g), proj_put lt' (da' ▸ g)]
    exact link
  have hit (n : ¬ ∃ v k v' k', y.1 = .inr (v, k) ∧ y' = .inr (v', k') ∧ v.echo = none ∧ v'.echo = none) : Target N h m d :=
    by_contra fun q => n (quiet q)
  obtain ⟨(_ | k) | ⟨v, k⟩, l⟩ := y <;> rcases y' with (_ | k') | ⟨v', k'⟩ <;> try exact step.elim
  · exact ⟨rfl, _, _, _, rfl, rfl, put rfl rfl nofun nofun link⟩
  · have g := hit (by simp)
    refine ⟨reply, _, _, _, rfl, rfl, ?_⟩
    simp only [settled, Option.elim_some] at link ⊢
    split_ifs at link ⊢ <;> exact put rfl rfl (fun _ _ => g) (fun _ _ => g) link
  · refine ⟨reply, _, _, _, rfl, rfl, ?_⟩
    by_cases g : Target N h m d
    · simp only [settled, Option.elim_some] at link ⊢
      split_ifs at link ⊢ <;> exact put rfl rfl (fun _ _ => g) (fun _ _ => g) link
    · obtain ⟨_, _, _, _, ⟨⟩, ⟨⟩, e, e'⟩ := quiet g
      have tags := link.tags
      simp only [settled, Option.elim_some] at link tags ⊢
      split_ifs at link tags ⊢ with f
      · simp [World.after, World.put, e, near.link.tags] at tags
      · refine put rfl rfl (by simp [e]) (fun e₀ q => ?_) link
        simp only [World.after, World.put, e, near.link.tags, Option.toList_none, List.map_nil, List.nil_append,
          List.append_left_eq_self, List.map_eq_nil_iff, Option.toList_eq_nil_iff] at tags
        rw [tags] at q; cases q
/-- A step of run m, where the static game draws the next state with side values. -/
theorem settle_own {d p} {X : Type} {Rel} (μ : PMF X)
    (next : X → Next (Far N h) (Option (Moulin.Engine.Kept (Far N h))))
    (right : X → PMF ((Option (Body (Base N)) × World N) × Tosses N × Stat h σ))
    (law : Coupled (Steps Ended) 1 0 (aheadWith (OptionT.run p)) (μ.map next))
    (point : ∀ u ∈ μ.support, ∀ y x, Steps Ended (Prod.fst y, x) (next u) → Coupled (Rel) 1 0
      (.pure (w.after h m d y, (if Target N h m d then tossed τ d y.1 x else τ), m₀)) (right u)) :
    Coupled (Rel) 1 0 (lawWith (Net.Exact.near g₀) (touched h m (sample (NetBack.settle w h m d p))) (τ, m₀)) (μ.bind right) := by
  have joint : ((NetBack.advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)).map (fun u => (u.1.1, u.2)) =
      aheadWith p.run := by
    rw [aheadWith, ← Net.Exact.exact_law _ (w.tape h), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => PMF.map_comp ..)
  have left : lawWith (Net.Exact.near g₀) (touched h m (sample (NetBack.settle w h m d p))) (τ, m₀) =
      ((NetBack.advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)).bind fun u =>
        .pure (w.after h m d u.1, (if Target N h m d then tossed τ d u.1.1 u.2 else τ), m₀) := by
    rw [touched, lawWith_sample_seq, NetBack.settle_eq, PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (funext fun y => (touch_new hN near y).trans (Eq.symm (PMF.bind_map ..)))
  rw [left]
  have first : Coupled (fun u v => v ∈ μ.support ∧ Steps Ended (u.1.1, u.2) (next v)) 1 0
      ((NetBack.advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)) μ := fun G G' le rel => by
    have := (joint ▸ law).of_map G (fun v => if v ∈ μ.support then G' v else 1) le fun u v e => by
      split_ifs with q; exacts [rel u v ⟨q, e⟩, le u]
    rwa [mean_congr μ fun v q => if_pos q] at this
  simpa using first.bind (f' := right) fun u v e => point v e.1 u.1 u.2 e.2
end Graupel.Adaptive.Keygen.Many.Exact
