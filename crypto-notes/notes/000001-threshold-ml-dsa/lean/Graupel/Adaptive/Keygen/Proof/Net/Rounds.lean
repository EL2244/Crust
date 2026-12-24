import Graupel.Adaptive.Keygen.Proof.Net.Link
import Graupel.Keygen.Whole.Proof.Mirrors.Run
/-! # Key generation on the lattice engine under adaptive corruption: one step of a run in rounds 0 to 22 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins Body Steps)
open Graupel.Keygen.Whole.Start (merge merge_right)
open Graupel.Keygen.Whole.Mirror (bind_same map_same with_left)
open Plays (Lone)
open MoulinUnaided.EngineWire (Shape Echo.rank)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}

/-! ## Tosses -/
variable (N) in
/-- The laws of the oracles and of the tosses. -/
abbrev tables : (z : Ask ⊕ Echo × Digest N) → PMF (Two Ask.Ans (fun _ => Coins (Base N)) z) := laws dist fun _ => unif _
abbrev Tables (N : ℕ) := Tab (Two Ask.Ans fun _ : Echo × Digest N => Coins (Base N))
variable (h) in
/-- Draws the toss of the newest tag, if it is a tag of h that opens one. -/
def touch (w : World N) : Code N Unit :=
  (w.tags.head?.filter fun x => x.1 = h ∧ Opens x.2.1).elim (pure ()) fun x => (fun _ => ()) <$> call (Sum.inr (x.2.1, root x.2.2))
variable {t : Answers} {τ : Tosses N}
theorem toss_some {z y} (e : τ z = some y) :
    lawWith (ro (tables N)) (call (Sum.inr z) : Code N _) (merge t τ) = .pure (y, merge t τ) :=
  (lawWith_call ..).trans (ro_some (tables N) (z := .inr z) e)
theorem toss_none {z} (e : τ z = none) : lawWith (ro (tables N)) (call (Sum.inr z) : Code N _) (merge t τ) =
    (unif (Coins (Base N))).map fun y => (y, merge t (update τ z (some y))) := by
  refine (lawWith_call ..).trans ((ro_none (tables N) (z := .inr z) e).trans (congrArg (PMF.map · _) (funext fun y => ?_)))
  exact congrArg (y, ·) (merge_right (i := fun _ _ => propDecidable _) t τ z (some y)).symm
theorem touch_drawn {w : World N} (all : ∀ e d, Opens e → (h, e, d) ∈ w.tags.head? → (τ (e, root d)).isSome) :
    lawWith (ro (tables N)) (touch h w) (merge t τ) = .pure ((), merge t τ) := by
  unfold touch
  rcases q : w.tags.head? with _ | ⟨j, e, d⟩
  · rfl
  rw [Option.filter_some]
  split_ifs with p
  · obtain ⟨rfl, o⟩ := of_decide_eq_true p
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all e d o q)
    rw [Option.elim_some, lawWith_map, toss_some hy, PMF.pure_map]
  · rfl
variable (hN : N ≤ 128) {q₀ : Spare N} {w w' : World N} {W : Moulin.Engine.World (Far N h)} (net : Linked h q₀ w τ w' W)
include hN net in
theorem touch_old : lawWith (ro (tables N)) (touch h w) (merge t τ) = .pure ((), merge t τ) :=
  touch_drawn fun _ _ o m => by rw [net.coin hN o (List.mem_of_mem_head? m)]; rfl

/-! ## The results of a step -/
/-- The reply and the world after run i of party j goes on, on the digest d, to the next state y.1 with the coins y.2. -/
def World.after (w : World N) (j : Seat N) (i : ℕ) (d : Digest N) (y : Next (Base N) (Option (Ends N)) × List ℕ) :
    Option (Body (Base N)) × World N :=
  let w := { w with tape := update w.tape j y.2 }
  match y.1 with
  | .inr (m, k) => (some m.body, w.put j i ⟨d, some (m.echo, k), none⟩ m.echo)
  | .inl (some kept) => (some {}, w.put j i ⟨d, none, kept⟩ (some .final))
  | .inl none => (none, w.put j i ⟨d, none, none⟩ none)
theorem settle_eq (j i d p) : w.settle j i d p = (advance p.run (w.tape j)).map (w.after j i d) := rfl
variable (h) in
/-- A step, and then the draw of a new toss. -/
def touched {α : Type} (p : Code N (α × World N)) : Code N (α × World N) := p >>= fun r => touch h r.2 >>= fun _ => pure r
variable (n t q₀) in
/-- The replies are equal, and the worlds are linked. -/
def Went {α : Type} (s : Crs (Far N h)) (b : Bool) (z : Lone T N F) (r : (α × World N) × Tables N)
    (r' : (α × World N) × Stat T N F c h × Answers) : Prop :=
  r.1.1 = r'.1.1 ∧ r.1.2.passed = b ∧ ∃ τ W, r.2 = merge t τ ∧ r'.2 = state n s W b z t ∧ Linked h q₀ r.1.2 τ r'.1.2 W
variable {s : Crs (Far N h)} {z : Lone T N F}
include hN in
theorem touched_pure {α : Type} {a : α} {w w' τ W} (net : Linked h q₀ w τ w' W) : Coupled (Went n t q₀ s w.passed z) 1 0
    (lawWith (ro (tables N)) (touched h (pure (a, w))) (merge t τ))
    (lawWith (far T N F c n h) (pure (a, w')) (state n s W w.passed z t)) := by
  rw [touched, pure_bind, lawWith_seq, touch_old hN net, PMF.pure_bind]
  exact Coupled.pure ⟨rfl, rfl, τ, W, rfl, rfl, net⟩
include hN net in
/-- A step of a party other than h is the same on both sides. -/
theorem settle_other {j : Seat N} (q : j ≠ h) (i d p) : Coupled (Went n t q₀ s w.passed z) 1 0
    (lawWith (ro (tables N)) (touched h (sample (w.settle j i d p))) (merge t τ))
    (lawWith (far T N F c n h) (sample (w'.settle j i d p)) (state n s W w.passed z t)) := by
  rw [touched, lawWith_sample_seq, settle_eq, settle_eq, (net.others j q).2, PMF.bind_map, lawWith_sample, PMF.map_comp]
  refine bind_same _ fun y _ => ?_
  have key : (w.after j i d y).1 = (w'.after j i d y).1 ∧ (w.after j i d y).2.passed = w.passed ∧
      Linked h q₀ (w.after j i d y).2 τ (w'.after j i d y).2 W := by
    obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> exact ⟨rfl, rfl, (net.tape_other j l).put_other q ..⟩
  rw [comp_apply, lawWith_seq, touch_old hN key.2.2, PMF.pure_bind]
  exact Coupled.pure ⟨key.1, key.2.1, τ, W, rfl, rfl, key.2.2⟩

/-! ## A step of h -/
/-- The tosses after a step of h to the next state x, where y is the fresh value. -/
def tossed (τ : Tosses N) (d : Digest N) (x : Next (Base N) (Option (Ends N))) (y : Coins (Base N)) : Tosses N :=
  ((x.getRight?.bind (·.1.echo)).filter Opens).elim τ fun e => if τ (e, root d) = none then update τ (e, root d) (some y) else τ
include hN net in
theorem touch_new {i d} (y) :
    lawWith (ro (tables N)) (touch h (w.after h i d y).2 >>= fun _ => pure (w.after h i d y)) (merge t τ) =
      (unif (Coins (Base N))).map fun x => (w.after h i d y, merge t (tossed τ d y.1 x)) := by
  have old {w₂ : World N} {r : Option (Body (Base N)) × World N} (e : ∀ x ∈ w₂.tags.head?, Opens x.2.1 → x ∈ w.tags) :
      lawWith (ro (tables N)) (touch h w₂ >>= fun _ => pure r) (merge t τ) = (unif (Coins (Base N))).map fun _ => (r, merge t τ) := by
    rw [lawWith_seq, touch_drawn fun _ _ o m => by rw [net.coin hN o (e _ m o)]; rfl, PMF.pure_bind]
    exact (PMF.map_const ..).symm
  obtain ⟨(_ | k) | ⟨⟨b, _ | e, x, u⟩, k⟩, l⟩ := y
  · exact old fun _ m _ => List.mem_of_mem_head? m
  · exact old fun _ m o => by cases m; rcases o with o | o | o <;> cases o
  · exact old fun _ m _ => List.mem_of_mem_head? m
  by_cases o : Opens e
  swap
  · rw [old fun _ m o' => by cases m; exact absurd o' o]
    simp only [tossed, Sum.getRight?_inr, Option.bind_some, Option.filter_some, o, decide_false, Bool.false_eq_true, if_false, Option.elim_none]
  simp only [tossed, touch, World.after, World.put, Sum.getRight?_inr, Option.bind_some, Option.filter_some, o, decide_true, if_true,
    Option.elim_some, Option.toList_some, List.map_cons, List.cons_append, List.head?_cons, and_self, bind_map_left]
  rcases q : τ (e, root d) with _ | v
  · rw [lawWith_seq, toss_none q, PMF.bind_map]
    simp only [if_true]
    rfl
  · rw [lawWith_seq, toss_some q, PMF.pure_bind]
    simp only [reduceCtorEq, if_false]
    exact (PMF.map_const ..).symm
/-- What the order of echoes says of the next state y of run i. -/
def Rises (w : World N) (i : ℕ) (y : Next (Far N h) (Option (Moulin.Engine.Kept (Far N h)))) : Prop := ∀ m k, y = .inr (m, k) →
  (∀ e ∈ m.echo, ¬ w.Sent h e i) ∧ ∃ a b, (∀ r, Shape a b (k r)) ∧ ∀ e, e ∈ m.echo ∨ w.Sent h e i → Echo.rank e ≤ b
theorem rises {w : World N} {i a b} {p} (s : Shape a b p) (l : ∀ e, w.Sent h e i → Echo.rank e ≤ b) :
    ∀ y ∈ (ahead p).support, Rises (h := h) w i y := by
  induction s with
  | ret a b x => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]; nofun
  | coin m f _ ih => intro y m; obtain ⟨i, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih i l y m
  | draw m f _ ih => intro y m; obtain ⟨i, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih i l y m
  | send m f _ up next =>
    intro y u
    rw [(PMF.mem_support_pure_iff ..).1 u]
    rintro _ _ ⟨⟩
    refine ⟨fun e q s => (l e s).not_gt (up e q).1, _, _, next, ?_⟩
    rintro e (q | s)
    · rw [show m.echo = some e from q]; exact le_rfl
    · rcases q : m.echo with _ | x
      exacts [l e s, (l e s).trans (up x q).1.le]
include hN in
theorem law_watch (i d) (w' : World N) (m) (W : Moulin.Engine.World (Far N h)) (b) :
    lawWith (far T N F c n h) (watch T N F c h i d w' m) (state n s W b z t) =
      .pure (m.elim (none, w'.put h i ⟨d, none, none⟩ none) fun m => (some (body m.1),
        if (W.tag .final (named N h d) h).isSome then w'.put h i ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
        else let e := W.runs[i]?.bind fun a => a.wait.bind (·.1); w'.put h i ⟨d, some (e, fun _ => failure), none⟩ e),
        state n s W b z t) := by
  refine (lawWith_call_seq (far T N F c n h) .look _ _).trans ((congrArg (PMF.bind · _) (far_look s W b z t)).trans ((PMF.pure_bind ..).trans ?_))
  refine (lawWith_call_seq (far T N F c n h) (.coin .final (named N h d)) _ _).trans ((congrArg (PMF.bind · _)
    (far_coin hN s W b z t (e := .final) (fun e => nomatch e) d)).trans ((PMF.pure_bind ..).trans ?_))
  refine congrArg (fun x => PMF.pure (x, state n s W b z t)) ?_
  rcases m with _ | m
  · rfl
  simp only [Option.elim_some, List.getElem?_map, Option.bind_map, comp_def]
  split_ifs with a b <;> first | rfl | simp_all
include hN net in
/-- The results of a step of h on both sides. -/
theorem own_point {i : ℕ} {a : Run N} {d} (run : (w.runs h)[i]? = some a) (unfinished : a.kept = none ∨ a.wait.isSome)
    (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl i) (new : ∀ e, (h, e, d) ∉ w.tags)
    {b : Moulin.Engine.Run (Far N h)} (dg : b.dg = named N h d) (party : b.party = h) (given : b.given = 0) {y x y'}
    (step : Steps Ended (y.1, x) y') (first : d = [] → ∃ m k, y' = .inr (m, k) ∧ m.echo = none)
    (rise : Rises w i y') :
    Coupled (Went n t q₀ s w.passed z) 1 0 (.pure (w.after h i d y, merge t (tossed τ d y.1 x)))
      (lawWith (far T N F c n h) (watch T N F c h i d w' (settled W i b y').1) (state n s (settled W i b y').2 w.passed z t)) := by
  have lt : i < W.runs.length := net.len.2 ▸ (List.getElem?_eq_some_iff.1 run).1
  rw [law_watch hN]
  refine Coupled.pure ?_
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> rcases y' with (_ | k') | ⟨m', k'⟩ <;> try exact step.elim
  · exact ⟨rfl, rfl, _, _, rfl, rfl, (net.tape l).put_own (e := none) (X := []) run unfinished suffix
      ⟨rfl, dg, party, given, rfl, nofun, nonce, nofun, nofun⟩ nofun (fun _ => .inl rfl) nofun nofun nofun⟩
  · have ne : d ≠ [] := fun e => by obtain ⟨_, _, q, -⟩ := first e; cases q
    have linked := (net.tape l).put_own (e := some .final) (τ₂ := τ) (a₂ := ⟨d, none, some k⟩)
      (a₂' := ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩) (b₂ := { b with wait := none, kept := some k' })
      (X := [⟨b.party, .final, b.dg, 0, none⟩]) run unfinished suffix
      ⟨rfl, dg, party, given, rfl, fun _ q => by cases q; rfl, nonce, nofun, fun _ q => by cases q; exact step⟩
      (fun _ _ => ⟨ne, fun _ => ⟨rfl, rfl⟩⟩) (fun _ => .inl rfl) nofun
      (fun x q => by
        cases List.mem_singleton.1 q
        exact ⟨rfl, party, rfl, dg, fun _ => rfl, fun o => by rcases o with o | o | o <;> cases o⟩)
      (fun _ q => by cases q; exact ⟨_, List.mem_singleton_self _, rfl⟩)
    refine ⟨rfl, rfl, _, _, rfl, rfl, ?_⟩
    have tag := linked.tag_iff.2 (List.mem_cons_self (a := (h, Echo.final, d)))
    exact (if_pos tag).symm ▸ linked
  obtain ⟨heads, goes⟩ := step
  have ne (e) (q : e ∈ m.echo) : d ≠ [] := fun l => by
    obtain ⟨_, _, q', none⟩ := first l
    cases q'
    rw [← heads.echo, none] at q; cases q
  obtain ⟨unsent, shape⟩ := rise m' k' rfl
  have blank (e) (q : e ∈ m.echo) : τ (e, root d) = none := by_contra fun u =>
    have last := List.getLast?_eq_some_getLast (ne e q)
    unsent e (heads.echo ▸ q) (net.fresh _ u _ (Option.mem_toList.2 last) i (nonce _ last))
  have value (e) (q : e ∈ m.echo) : tossed τ d (.inr (m, k)) x = update τ (e, root d) (some x) := by
    simp only [tossed, Sum.getRight?_inr, Option.bind_some, show m.echo = some e from q, Option.filter_some, heads.opens e q,
      decide_true, if_true, Option.elim_some, blank e q]
  have still (q : m.echo = none) : tossed τ d (.inr (m, k)) x = τ := by
    simp only [tossed, Sum.getRight?_inr, Option.bind_some, q, Option.filter_none, Option.elim_none]
  have sends (e) (q : e ∈ m.echo) : b.party ∈ e.senders b.dg.1 := by
    rw [dg]; rcases heads.opens e q with rfl | rfl | rfl <;> simp [Echo.senders, named, task, Moulin.Engine.Task.old]
  have linked := (net.tape l).put_own (e := m.echo) (τ₂ := tossed τ d (.inr (m, k)) x) (a₂ := ⟨d, some (m.echo, k), none⟩)
    (a₂' := ⟨d, some (m.echo, fun _ => failure), none⟩)
    (b₂ := { b with wait := some (m'.echo, k'), first := if b.dg.2 = [] then m'.body.ring else b.first })
    (X := (m'.echo.filter (b.party ∈ ·.senders b.dg.1)).toList.map (⟨b.party, ·, b.dg, m'.dealing, m'.coin⟩)) run unfinished suffix
    ⟨rfl, dg, party, given, rfl, nofun, nonce, fun _ _ q => by
      cases q
      exact ⟨fun e q => ⟨heads.opens e q, List.mem_append_left _ (List.mem_map_of_mem (Option.mem_toList.2 q))⟩, k',
        by rw [heads.echo], goes⟩, nofun⟩
    (fun e q => ⟨ne e q, fun f => by subst f; rcases heads.opens _ q with o | o | o <;> cases o⟩)
    (fun u => by
      rcases e : m.echo with _ | e'
      · exact .inl (congrFun (still e) u)
      · by_cases f : u = (e', root d)
        · subst f; exact .inr ⟨rfl, rfl, blank e' e⟩
        · exact .inl (by rw [value e' e, update_of_ne f]))
    (fun _ _ q => by cases q; exact heads.echo ▸ shape)
    (fun u q => by
      obtain ⟨e, q₁, rfl⟩ := List.mem_map.1 q
      have q : e ∈ m.echo := heads.echo ▸ (Option.mem_filter_iff.1 (Option.mem_toList.1 q₁)).1
      obtain ⟨y, c, rfl⟩ := heads.coin (Option.isSome_of_mem q)
      exact ⟨q, party, heads.dealing, dg, fun f => by (cases f; rcases heads.opens _ q with o | o | o <;> cases o),
        fun _ => ⟨y, c, by rw [value e q, update_self]⟩⟩)
    (fun e q => ⟨_, List.mem_map_of_mem (Option.mem_toList.2 (Option.mem_filter_iff.2 ⟨heads.echo ▸ q, decide_eq_true (sends e q)⟩)), rfl⟩)
  refine ⟨congrArg some heads.body, rfl, _, _, rfl, rfl, ?_⟩
  have tag : ¬ _ := fun q => (List.mem_append.1 (linked.tag_iff (e := .final) (d := d).1 q)).elim (fun q => by
    obtain ⟨e, q, f⟩ := List.mem_map.1 q
    cases f
    rcases heads.opens _ (Option.mem_toList.1 q) with o | o | o <;> cases o) (new _)
  simp only [settled, Option.elim_some]
  refine (if_neg tag).symm ▸ ?_
  rw [List.getElem?_set_self lt, Option.bind_some, Option.bind_some]
  exact (congrArg (fun e => w'.put h i ⟨d, some (e, fun _ => failure), none⟩ e) heads.echo).symm ▸ linked
include hN net in
/-- A step of h, where the static game draws the next state with side values. -/
theorem settle_own {i d p} {X : Type} (μ : PMF X)
    (next : X → Next (Far N h) (Option (Moulin.Engine.Kept (Far N h))))
    (right : X → PMF ((Option (Body (Base N)) × World N) × Stat T N F c h × Answers))
    (law : Coupled (Steps Ended) 1 0 (aheadWith (OptionT.run p)) (μ.map next))
    (point : ∀ u ∈ μ.support, ∀ y x, Steps Ended (Prod.fst y, x) (next u) →
      Coupled (Went n t q₀ s w.passed z) 1 0 (.pure (w.after h i d y, merge t (tossed τ d y.1 x))) (right u)) :
    Coupled (Went n t q₀ s w.passed z) 1 0 (lawWith (ro (tables N)) (touched h (sample (w.settle h i d p))) (merge t τ)) (μ.bind right) := by
  have joint : ((advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)).map (fun u => (u.1.1, u.2)) =
      aheadWith p.run := by
    rw [aheadWith, ← advance_law _ (w.tape h), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => PMF.map_comp ..)
  have left : lawWith (ro (tables N)) (touched h (sample (w.settle h i d p))) (merge t τ) =
      ((advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)).bind fun u =>
        .pure (w.after h i d u.1, merge t (tossed τ d u.1.1 u.2)) := by
    rw [touched, lawWith_sample_seq, settle_eq, PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (funext fun y => (touch_new hN net y).trans (Eq.symm (PMF.bind_map ..)))
  rw [left]
  have first : Coupled (fun u v => v ∈ μ.support ∧ Steps Ended (u.1.1, u.2) (next v)) 1 0
      ((advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)) μ := fun G G' le rel => by
    have := (joint ▸ law).of_map G (fun v => if v ∈ μ.support then G' v else 1) le fun u v e => by
      split_ifs with q; exacts [rel u v ⟨q, e⟩, le u]
    rwa [mean_congr μ fun v q => if_pos q] at this
  simpa using first.bind (f' := right) fun u v e => point v e.1 u.1 u.2 e.2
end Graupel.Adaptive.Keygen.Net
