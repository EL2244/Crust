import Graupel.Adaptive.Keygen.Proof.NetBack.Far
import Graupel.Adaptive.Keygen.Proof.NetBack.Ratio
/-! # One step of a run on exact draws, beside the simulator -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Exact
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor Echo Coins Body PartyProg)
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Mirror (bind_same map_same with_left)
open MoulinUnaided.EngineWire (Shape Echo.rank)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {σ Q₀ μ₀ : Type} {R₀ : Q₀ → Type}
  {lo : (x : Solo.Call T N F ⊕ Names) → σ → PMF (Tamper.Named (Solo.Call.Ans T N F) Names x × σ)} {g : (x : Q₀) → μ₀ → PMF (R₀ x × μ₀)}
theorem exact_law {G : Moulin.Engine.Setup} {α : Type} (p : PartyProg G α) (t : List ℕ) : (NetBack.advance p t).map Prod.fst = ahead p := by
  induction p generalizing t with
  | ret a => exact PMF.pure_map ..
  | coin n k ih => exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun i => ih i _))
  | ask x k ih =>
    cases x with
    | draw l => exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun z => (PMF.map_bind ..).trans
        ((congrArg (PMF.bind _) (funext fun y => ih z _)).trans (PMF.bind_const ..))))
    | send m => exact PMF.pure_map ..

/-! ## Tosses -/
abbrev Near (Q₀ : Type) (R₀ : Q₀ → Type) (N : ℕ) := Prog (Q₀ ⊕ Echo × Digest N) (Two R₀ fun _ => Coins (Base N))
variable (g) in
/-- The host g with the table of the tosses. -/
abbrev near := under g (keeps fun _ : Echo × Digest N => unif (Coins (Base N)))
variable (h) in
def touch (w : World N) : Near Q₀ R₀ N Unit :=
  (w.tags.head?.filter fun x => x.1 = h ∧ Opens x.2.1).elim (pure ()) fun x => (fun _ => ()) <$> call (Sum.inr (x.2.1, root x.2.2))
variable {m₀ : μ₀} {τ : Tosses N}
theorem toss_some {z y} (e : τ z = some y) : lawWith (near g) (call (Sum.inr z) : Near Q₀ R₀ N _) (τ, m₀) = .pure (y, τ, m₀) := by
  simp only [lawWith_call, under, keeps, e, lawWith_pure, PMF.pure_map]
theorem toss_none {z} (e : τ z = none) : lawWith (near g) (call (Sum.inr z) : Near Q₀ R₀ N _) (τ, m₀) =
    (unif (Coins (Base N))).map fun y => (y, update τ z (some y), m₀) := by
  simp only [lawWith_call, under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  simp only [comp_apply]; congr; exact Subsingleton.elim _ _
theorem touch_drawn {w : World N} (all : ∀ e d, Opens e → (h, e, d) ∈ w.tags.head? → (τ (e, root d)).isSome) :
    lawWith (near g) (touch h w) (τ, m₀) = .pure ((), τ, m₀) := by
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
theorem touch_old : lawWith (near g) (touch h w) (τ, m₀) = .pure ((), τ, m₀) :=
  touch_drawn fun _ _ o m => by rw [net.coin hN o (List.mem_of_mem_head? m)]; rfl
variable (h) in
def touched {α : Type} (p : Near Q₀ R₀ N (α × World N)) : Near Q₀ R₀ N (α × World N) := p >>= fun r => touch h r.2 >>= fun _ => pure r
variable (q₀) in
/-- The replies are equal, and the worlds are linked. -/
def Went {α : Type} (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (z : σ) (m₀ : μ₀) (b : Bool) (r : (α × World N) × Tosses N × μ₀)
    (r' : (α × World N) × Stat h σ) : Prop :=
  r.1.1 = r'.1.1 ∧ r.1.2.passed = b ∧ ∃ τ W, r.2 = (τ, m₀) ∧ r'.2 = state s π W z ∧ Linked h q₀ r.1.2 τ r'.1.2 W
variable {s : Crs (Far N h)} {π : Trapdoor (Far N h)} {z : σ}

/-! ## A step of h -/
include hN net in
theorem touch_new {i d} (y) :
    lawWith (near g) (touch h (w.after h i d y).2 >>= fun _ => pure (w.after h i d y)) (τ, m₀) =
      (unif (Coins (Base N))).map fun x => (w.after h i d y, tossed τ d y.1 x, m₀) := by
  have old {w₂ : World N} {r : Option (Body (Base N)) × World N} (e : ∀ x ∈ w₂.tags.head?, Opens x.2.1 → x ∈ w.tags) :
      lawWith (near g) (touch h w₂ >>= fun _ => pure r) (τ, m₀) = (unif (Coins (Base N))).map fun _ => (r, τ, m₀) := by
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
theorem law_watch (i d) (w' : World N) (m) (W : Moulin.Engine.World (Far N h)) :
    lawWith (far c n h lo) (watch T N F c h i d w' m) (state s π W z) =
      .pure (m.elim (none, w'.put h i ⟨d, none, none⟩ none) fun m => (some (body m.1),
        if (W.tag .final (named N h d) h).isSome then w'.put h i ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
        else let e := W.runs[i]?.bind fun a => a.wait.bind (·.1); w'.put h i ⟨d, some (e, fun _ => failure), none⟩ e),
        state s π W z) := by
  refine (lawWith_call_seq (far c n h lo) .look _ _).trans ((congrArg (PMF.bind · _) (far_look s π W z)).trans ((PMF.pure_bind ..).trans ?_))
  refine (lawWith_call_seq (far c n h lo) (.coin .final (named N h d)) _ _).trans ((congrArg (PMF.bind · _)
    (far_coin hN s π W z (e := .final) (fun e => nomatch e) d)).trans ((PMF.pure_bind ..).trans ?_))
  refine congrArg (fun x => PMF.pure (x, state s π W z)) ?_
  rcases m with _ | m
  · rfl
  simp only [Option.elim_some, List.getElem?_map, Option.bind_map, comp_def]
  split_ifs with a b <;> first | rfl | simp_all
include hN net in
theorem own_point {i : ℕ} {a : Run N} {d} (run : (w.runs h)[i]? = some a) (unfinished : a.kept = none ∨ a.wait.isSome)
    (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl i) (new : ∀ e, (h, e, d) ∉ w.tags)
    {b : Moulin.Engine.Run (Far N h)} (dg : b.dg = named N h d) (party : b.party = h) (given : b.given = 0) {y x y'}
    (step : Steps Ended (y.1, x) y') (first : d = [] → ∃ m k, y' = .inr (m, k) ∧ m.echo = none)
    (rise : Rises w i y') :
    Coupled (Went q₀ s π z m₀ w.passed) 1 0 (.pure (w.after h i d y, tossed τ d y.1 x, m₀))
      (lawWith (far c n h lo) (watch T N F c h i d w' (settled W i b y').1) (state s π (settled W i b y').2 z)) := by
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
theorem settle_own {i d p} {X : Type} {Rel} (μ : PMF X)
    (next : X → Next (Far N h) (Option (Moulin.Engine.Kept (Far N h))))
    (right : X → PMF ((Option (Body (Base N)) × World N) × Stat h σ))
    (law : Coupled (Steps Ended) 1 0 (aheadWith (OptionT.run p)) (μ.map next))
    (point : ∀ u ∈ μ.support, ∀ y x, Steps Ended (Prod.fst y, x) (next u) →
      Coupled (Rel) 1 0 (.pure (w.after h i d y, tossed τ d y.1 x, m₀)) (right u)) :
    Coupled (Rel) 1 0 (lawWith (near g) (touched h (sample (NetBack.settle w h i d p))) (τ, m₀)) (μ.bind right) := by
  have joint : ((NetBack.advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)).map (fun u => (u.1.1, u.2)) =
      aheadWith p.run := by
    rw [aheadWith, ← exact_law _ (w.tape h), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => PMF.map_comp ..)
  have left : lawWith (near g) (touched h (sample (NetBack.settle w h i d p))) (τ, m₀) =
      ((NetBack.advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)).bind fun u =>
        .pure (w.after h i d u.1, tossed τ d u.1.1 u.2, m₀) := by
    rw [touched, lawWith_sample_seq, NetBack.settle_eq, PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (funext fun y => (touch_new hN net y).trans (Eq.symm (PMF.bind_map ..)))
  rw [left]
  have first : Coupled (fun u v => v ∈ μ.support ∧ Steps Ended (u.1.1, u.2) (next v)) 1 0
      ((NetBack.advance p.run (w.tape h)).bind fun y => (unif (Coins (Base N))).map (y, ·)) μ := fun G G' le rel => by
    have := (joint ▸ law).of_map G (fun v => if v ∈ μ.support then G' v else 1) le fun u v e => by
      split_ifs with q; exacts [rel u v ⟨q, e⟩, le u]
    rwa [mean_congr μ fun v q => if_pos q] at this
  simpa using first.bind (f' := right) fun u v e => point v e.1 u.1 u.2 e.2
end Graupel.Adaptive.Keygen.Net.Exact
