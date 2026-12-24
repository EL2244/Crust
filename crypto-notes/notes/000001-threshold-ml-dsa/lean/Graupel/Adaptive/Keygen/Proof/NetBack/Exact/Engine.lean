import Graupel.Adaptive.Keygen.Proof.NetBack.Exact.Steps
/-! # Starts and replies on exact draws, beside the simulator, for one start of each party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Exact
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor Echo Coins Body Got FirstDraws lawD Quiet scene readKeys)
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Mirror (bind_same map_same with_left)
open Graupel.Keygen.Program (rules)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {σ Q₀ μ₀ : Type} {R₀ : Q₀ → Type}
  {lo : (x : Solo.Call T N F ⊕ Names) → σ → PMF (Tamper.Named (Solo.Call.Ans T N F) Names x × σ)} {g : (x : Q₀) → μ₀ → PMF (R₀ x × μ₀)}

/-! ## What holds beside the link -/
variable (h) in
/-- The one run of h has stopped, so no session can pass. -/
def Dead (w : World N) : Prop := w.passed = false ∧ 1 ≤ (w.runs h).length ∧ (∀ a ∈ w.runs h, a.wait = none) ∧ ∀ d, (h, .final, d) ∉ w.tags
variable (h) in
def Sane (w : World N) : Prop := (w.runs h).length ≤ 1 ∧ (w.passed → ∃ d, (h, Echo.final, d) ∈ w.tags)
variable (s : Crs (Far N h)) (π : Trapdoor (Far N h))
/-- What the simulator has read of a run. -/
structure Read (b : Moulin.Engine.Run (Far N h)) : Prop where
  first : b.first = (scene (rules N N (rivals N h) 0 1) s (task _)).first b.x 0
  rest : ∀ y ∈ b.rest, y = readKeys π univ h b.sums (fun _ => b.first) fun _ => 0
  early : b.dg.2 = [] → b.kept = none
  sound : ∀ k ∈ b.kept, (scene (rules N N (rivals N h) 0 1) s b.dg.1).Sound b.sums b.first b.rest k
def Noted (f : List (Option (FirstDraws (Base N)))) (W : Moulin.Engine.World (Far N h)) : Prop :=
  f.length = W.runs.length ∧ ∀ (i : ℕ) b, W.runs[i]? = some b → f[i]? = some (some (drawsDown b.x)) ∧ Read s π b
/-- The results of a move of the engine, where f lists the first draws of h. -/
def Gone {α : Type} (q₀ : Spare N) (z : σ) (m₀ : μ₀) (b : Bool) (f : List (Option (FirstDraws (Base N)))) (r : (α × World N) × Tosses N × μ₀)
    (r' : (α × World N) × Stat h σ) : Prop := Dead h r'.1.2 ∨ Went q₀ s π z m₀ b r r' ∧ Sane h r.1.2 ∧ Noted s π f r'.2.1.2
variable {s π} {m₀ : μ₀} {τ : Tosses N} (hN : N ≤ 128) {q₀ : Spare N} {w w' : World N} {W : Moulin.Engine.World (Far N h)}
  (net : Linked h q₀ w τ w' W) {z : σ} {f : List (Option (FirstDraws (Base N)))} (sane : Sane h w) (noted : Noted s π f W) {C : Finset Party}
theorem Sane.put {w : World N} (e : Sane h w) (j i a x) : Sane h (w.put j i a x) := by
  refine ⟨?_, fun p => (e.2 p).imp fun d m => List.mem_append_right _ m⟩
  by_cases q : h = j
  · subst q; simpa only [World.put, update_self, List.length_set] using e.1
  · simpa only [World.put, update_of_ne q] using e.1
theorem Sane.after {w : World N} (e : Sane h w) (j i d y) : Sane h (w.after j i d y).2 := by
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> exact Sane.put (w := { w with tape := update w.tape j l }) e ..
theorem of_pure {α β : Type} {Rel : α → β → Prop} {a b} (e : Coupled Rel 1 0 (.pure a) (.pure b)) : Rel a b := by
  by_contra n
  have := e (fun x => ind (x = a)) (fun y => ind (y ≠ b)) (fun _ => ind_le_one _) fun x y r => by
    by_cases p : x = a
    · subst p; exact (ind_le_one _).trans_eq (ind_pos fun q : y = b => n (q ▸ r)).symm
    · exact (ind_neg p).le.trans zero_le
  simp [mean_pure, ind_pos, ind_neg] at this
include hN in
theorem touched_pure {α : Type} {a : α} {w w' τ W} (net : Linked h q₀ w τ w' W) (sane : Sane h w) (noted : Noted s π f W) :
    Coupled (Gone s π q₀ z m₀ w.passed f) 1 0 (lawWith (near g) (touched h (pure (a, w))) (τ, m₀))
      (lawWith (far c 1 h lo) (pure (a, w')) (state s π W z)) := by
  rw [touched, pure_bind, lawWith_seq, touch_old hN net, PMF.pure_bind]
  exact Coupled.pure (.inr ⟨⟨rfl, rfl, τ, W, rfl, rfl, net⟩, sane, noted⟩)
include hN net sane noted
set_option maxHeartbeats 400000 in
theorem settle_other {j : Seat N} (q : j ≠ h) (i d p) : Coupled (Gone s π q₀ z m₀ w.passed f) 1 0
    (lawWith (near g) (touched h (sample (NetBack.settle w j i d p))) (τ, m₀))
    (lawWith (far c 1 h lo) (sample (NetBack.settle w' j i d p)) (state s π W z)) := by
  rw [touched, lawWith_sample_seq, NetBack.settle_eq, NetBack.settle_eq, (net.others j q).2, PMF.bind_map, lawWith_sample, PMF.map_comp]
  refine bind_same _ fun y _ => ?_
  have := sane.after j i d y
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> exact touched_pure (c := c) (lo := lo) hN ((net.tape_other j l).put_other q ..) this noted
omit noted in
/-- A step of h, which the simulator may stop. -/
theorem own_cut {i : ℕ} {a : Run N} {d} (run : (w.runs h)[i]? = some a) (unfinished : a.kept = none ∨ a.wait.isSome)
    (open' : ∀ d, (h, .final, d) ∉ w.tags) (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl i) (new : ∀ e, (h, e, d) ∉ w.tags)
    {b : Moulin.Engine.Run (Far N h)} (dg : b.dg = named N h d) (party : b.party = h) (given : b.given = 0) {y x y'}
    (step : Steps Ended (y.1, x) y') (first : d = [] → ∃ m k, y' = .inr (m, k) ∧ m.echo = none) (rise : Rises w i y')
    (note : Noted s π f (settled W i b (NetBack.cut (rules N N (rivals N h) 0 1) s b y')).2) :
    let r := settled W i b (NetBack.cut (rules N N (rivals N h) 0 1) s b y')
    Coupled (Gone s π q₀ z m₀ w.passed f) 1 0 (.pure (w.after h i d y, tossed τ d y.1 x, m₀))
      (lawWith (far c 1 h lo) (watch T N F c h i d w' r.1) (state s π r.2 z)) := by
  intro r
  by_cases same : NetBack.cut (rules N N (rivals N h) 0 1) s b y' = y'
  · have := own_point (T := T) (F := F) (c := c) (n := 1) (lo := lo) (m₀ := m₀) (s := s) (π := π) (z := z) hN net run unfinished suffix nonce new dg party given step first rise
    simp only [r, same] at note ⊢
    rw [law_watch hN] at this ⊢
    exact Coupled.pure (.inr ⟨of_pure this, sane.after .., note⟩)
  · have e : NetBack.cut (rules N N (rivals N h) 0 1) s b y' = .inl none := by
      rcases y' with (_ | k) | y'
      exacts [rfl, by rw [NetBack.cut] at same ⊢; split_ifs at same ⊢ with q; exacts [(same rfl).elim, rfl], (same rfl).elim]
    simp only [r, e]
    rw [law_watch hN]
    have lt := (List.getElem?_eq_some_iff.1 run).1
    refine Coupled.pure (.inl ⟨?_, ?_, fun x m => ?_, fun d m => open' d (net.tags ▸ m)⟩)
    · exact net.passed.trans (Bool.eq_false_iff.2 fun p => (sane.2 p).elim open')
    · simp only [settled, Option.elim_none, World.put, update_self, List.length_set, net.len.1]; omega
    · simp only [settled, Option.elim_none, World.put, update_self] at m
      obtain ⟨j, l, rfl⟩ := List.getElem_of_mem m
      have : j = i := by have := sane.1; rw [List.length_set, net.len.1] at l; omega
      subst this
      rw [List.getElem_set_self]
omit hN noted in
theorem unended {i : ℕ} {a : Run N} (run : (w.runs h)[i]? = some a) (live : a.wait.isSome ∨ a.dg = []) (d) : (h, .final, d) ∉ w.tags := fun m => by
  obtain ⟨ne, j, b, run', -, last⟩ := net.tagged _ d m
  have : j = i := by
    have := sane.1; have := (List.getElem?_eq_some_iff.1 run).1; have := (List.getElem?_eq_some_iff.1 run').1; omega
  subst this
  cases run.symm.trans run'
  obtain ⟨e, -, stop⟩ := last rfl
  exact live.elim (by rw [stop]; nofun) fun q => ne (e ▸ q)
omit hN net sane in
theorem Noted.set {i b b₂} (run : W.runs[i]? = some b) (x : b₂.x = b.x) (read : Read s π b₂) (X) :
    Noted s π f { W with runs := W.runs.set i b₂, tags := X } := by
  refine ⟨noted.1.trans (List.length_set ..).symm, fun j u m => ?_⟩
  by_cases q : i = j
  · subst q
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1] at m
    cases m
    exact ⟨x ▸ (noted.2 i b run).1, read⟩
  · exact noted.2 j u ((List.getElem?_set_ne q).symm.trans m)
/-- A start of h from the first draws x. -/
theorem start_from (l : (w.runs h).length < 1) (x : FirstDraws (Far N h)) (t) : let i := (w.runs h).length
    Coupled (Gone s π q₀ z m₀ w.passed (f ++ [some (drawsDown x)])) 1 0
    (lawWith (near g) (touched h (sample (NetBack.settle { w.fresh h with tape := update w.tape h t } h i []
      ((scene (rules N N ∅ 0 0) (string s) (task _)).party h (drawsDown x))))) (τ, m₀))
    ((ahead ((scene (rules N N (rivals N h) 0 1) s (task _)).party h x).run).bind fun y =>
      let a := Net.opened (G := Far N h) h (task _) x
      let r := settled { W with runs := W.runs ++ [a] } i a (NetBack.cut (rules N N (rivals N h) 0 1) s a y)
      lawWith (far c 1 h lo) (watch T N F c h i [] (w'.fresh h) r.1) (state s π r.2 z)) := by
  intro i
  have nil : w.runs h = [] := List.length_eq_zero_iff.1 (by omega)
  have nil' : W.runs = [] := List.length_eq_zero_iff.1 (net.len.2.trans (by omega))
  have net' := (net.fresh_own x).tape t
  have sane' : Sane h { w.fresh h with tape := update w.tape h t } := ⟨by simp [World.fresh, nil], sane.2⟩
  have run : ({ w.fresh h with tape := update w.tape h t }.runs h)[i]? = some ⟨[], none, none⟩ := by simp [World.fresh, i]
  obtain ⟨k, code⟩ := first_message (scene (rules N N (rivals N h) 0 1) s (task _)) h x
  refine settle_own hN net' _ id _ (by rw [PMF.map_id]; exact (run_sim h 1 s x).law) fun u m y v e => ?_
  have rise : Rises { w.fresh h with tape := update w.tape h t } i u := by
    refine rises ((MoulinUnaided.EngineWire.shapes _ (rules N N (rivals N h) 0 1) s _ h (fun t _ => Keygen.Program.fits _ t) task_ok).1 x) ?_ u m
    rintro e ⟨d, tag, -⟩
    obtain ⟨-, j, a, run, -⟩ := net.tagged e d tag
    rw [nil] at run; cases run
  rw [code] at m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  refine own_cut hN net' sane' run (.inl rfl) (unended net' sane' run (.inr rfl)) List.suffix_rfl nofun
    (fun e m => (net.tagged e _ m).1 rfl) rfl rfl rfl e (fun _ => ⟨_, _, rfl, rfl⟩) rise ?_
  have f0 : f = [] := List.length_eq_zero_iff.1 (noted.1.trans (by rw [nil']; rfl))
  have i0 : i = 0 := by omega
  subst f0
  refine ⟨by simp [settled, NetBack.cut, nil'], fun j b m => ?_⟩
  simp only [settled, NetBack.cut, nil', i0, List.nil_append, List.set_cons_zero] at m
  rcases j with _ | j <;> cases m
  exact ⟨rfl, rfl, nofun, fun _ => rfl, nofun⟩
omit sane noted in
theorem far_toss {e d} (o : Opens e) (m : (h, e, d) ∈ w.tags) : lawWith (far c 1 h lo) (toss T N F c h e d) (state s π W z) =
    .pure (coins (W.coin e (named N h d)), state s π W z) := by
  refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((lawWith_call ..).trans
    (far_coin hN s π W z (by rcases o with o | o | o <;> simp [o]) d))).trans ((PMF.pure_map ..).trans ?_))
  rw [if_pos (net.tag_iff.2 m)]; rfl
omit sane noted in
theorem toss_both {α β : Type} {e : Option Echo} {d} (m : ∀ e' ∈ e, (h, e', d) ∈ w.tags) (f : Coins (Base N) → Near Q₀ R₀ N (α × World N))
    (f' : Coins (Base N) → Caller T N F c h β) :
    let x := (e.filter Opens).elim (0, 0, 1, 0) fun e => coins (W.coin e (named N h d))
    lawWith (near g) (touched h ((e.filter Opens).elim (pure (0, 0, 1, 0)) (fun e => call (Sum.inr (e, root d))) >>= f)) (τ, m₀) =
      lawWith (near g) (touched h (f x)) (τ, m₀) ∧
    lawWith (far c 1 h lo) ((e.filter Opens).elim (pure (0, 0, 1, 0)) (toss T N F c h · d) >>= f') (state s π W z) =
      lawWith (far c 1 h lo) (f' x) (state s π W z) := by
  rcases e with _ | e
  · exact ⟨rfl, rfl⟩
  by_cases o : Opens e
  swap
  · simp only [Option.filter_some, o, decide_false, Bool.false_eq_true, if_false, Option.elim_none, pure_bind, and_self]
  simp only [Option.filter_some, o, decide_true, if_true, Option.elim_some, touched, LawfulMonad.bind_assoc]
  rw [lawWith_seq, lawWith_seq (far c 1 h lo), toss_some (net.coin hN o (m _ rfl)), far_toss hN net o (m _ rfl), PMF.pure_bind,
    PMF.pure_bind]
  exact ⟨rfl, rfl⟩
omit net sane noted in
/-- What the simulator reads at a reply. -/
theorem Read.reply {i b d} (read : Read s π b) (run : W.runs[i]? = some b) (dg : b.dg = named N h d) (party : b.party = h) (r : Heard N)
    (nonce : d = [] → r.nonces h = .inl i) (y) (X) : let b₁ := { b with
      dg := named N h (r :: d), rest := if b.dg.2 = [] then W.read π b (heard h r) else b.rest, given := 0 }
    ∃ b₂ X', settled { W with tags := X } i b₁ (NetBack.cut (rules N N (rivals N h) 0 1) s b₁ y) =
      ((settled { W with tags := X } i b₁ (NetBack.cut (rules N N (rivals N h) 0 1) s b₁ y)).1, { W with runs := W.runs.set i b₂, tags := X' }) ∧
      b₂.x = b.x ∧ Read s π b₂ := by
  intro b₁
  have one : Read s π b₁ := by
    by_cases q : d = []
    · subst q
      have nil : b.dg.2 = [] := by rw [dg]; rfl
      refine ⟨read.first, fun y m => ?_, nofun, fun k m => by rw [show b₁.kept = none from read.early nil] at m; cases m⟩
      have m : W.read π b (heard h r) = some y := (if_pos nil).symm.trans m
      unfold Moulin.Engine.World.read at m
      dsimp only at m
      split_ifs at m with u
      · rw [← Option.some.inj m]
        have own : (heard (C := rivals N h) h r).nonces h = .inl i := (if_pos rfl).trans (nonce rfl)
        have old : b.dg.1.old = univ := by rw [dg]; rfl
        simp only [readKeys, old, party, only hN, sum_singleton, erase_singleton, sum_empty, own, Sum.getLeft?_inl, Option.bind_some, run,
          Option.elim_some]
        rfl
    · have ne : b.dg.2 ≠ [] := by rw [dg]; exact fun e => q (List.map_eq_nil_iff.1 e)
      have sums : b₁.sums = b.sums := by
        obtain ⟨u, l, rfl⟩ := List.exists_cons_of_ne_nil q
        simp only [Moulin.Engine.Run.sums, b₁, dg, named, List.map_cons, List.getLast?_cons_cons]
      have rest : b₁.rest = b.rest := if_neg ne
      exact ⟨read.first, by rw [sums, rest]; exact read.rest, nofun, by rw [sums, rest]; exact fun k m => by have := read.sound k m; rw [dg] at this; exact this⟩
  rcases y with (_ | k) | ⟨m, k⟩
  · exact ⟨_, _, rfl, rfl, ⟨one.first, one.rest, one.early, one.sound⟩⟩
  · rw [NetBack.cut]
    split_ifs with q
    · exact ⟨_, _, rfl, rfl, ⟨one.first, one.rest, nofun, fun _ m => by cases m; exact q⟩⟩
    · exact ⟨_, _, rfl, rfl, ⟨one.first, one.rest, one.early, one.sound⟩⟩
  · exact ⟨_, _, rfl, rfl, ⟨one.first, one.rest, one.early, one.sound⟩⟩
omit hN net sane noted in
theorem heard_alike {e : Option Echo} (net : Linked h q₀ w τ w' W) (hN : N ≤ 128) (opens : ∀ e' ∈ e, Opens e') (d : Digest N) (r : Heard N)
    (held : Cells) (x) : Replies ⟨r.body, held, 0, (e.filter Opens).elim (0, 0, 1, 0) fun e => coins (W.coin e (named N h d)), 0, none⟩
      ⟨body r.body, held, 0, W.coin (e.getD .final) (named N h d), 0, x⟩ := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  rcases e with _ | e
  · rw [Option.getD_none, net.coin_final hN]; rfl
  · simp only [Option.filter_some, opens e rfl, decide_true, if_true, Option.elim_some, Option.getD_some]
theorem reply_own {i : ℕ} {a a' : Run N} {b e k} (run : (w.runs h)[i]? = some a) (far' : W.runs[i]? = some b)
    (twin : Triple h w.tags i a a' b) (wait : a.wait = some (e, k)) (r : Heard N) (held : Cells) (nonce : a.dg = [] → r.nonces h = .inl i) :
    Coupled (Gone s π q₀ z m₀ w.passed f) 1 0 (lawWith (near g) (touched h (sample (NetBack.goes N h i r
        ⟨r.body, held, 0, (e.filter Opens).elim (0, 0, 1, 0) fun e => coins (W.coin e (named N h a.dg)), 0, none⟩ a w))) (τ, m₀))
      (lawWith (far c 1 h lo) (static T N F c h (.reply i (heard h r) held 0) >>= watch T N F c h i (r :: a.dg) w') (state s π W z)) := by
  obtain ⟨opens, k', wait', sim⟩ := twin.live e k wait
  have law := (sim _ _ (heard_alike net hN (fun e m => (opens e m).1) a.dg r held (if b.dg.2 = [] then W.read π b (heard h r) else b.rest))).law
  have four : e ≠ some .four := fun q => by rcases (opens _ q).1 with o | o | o <;> cases o
  have right := far_reply (T := T) (F := F) (c := c) (n := 1) (lo := lo) hN s π W z a.dg r held far' wait' twin.party twin.digest twin.given four
    (((List.getElem?_eq_some_iff.1 run).1).trans_le sane.1)
    (fun x m => (net.source x m).choose_spec.2.dealing) nonce fun e' m => net.tag_iff.2 (opens e' m).2
  rw [NetBack.goes, wait, Option.elim_some]
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ((lawWith_call_seq (far c 1 h lo) ..).trans
    ((congrArg (PMF.bind · _) right).trans (PMF.bind_map ..)))) ?_
  obtain ⟨_, _, shape, ranks⟩ := net.order i b e k' far' wait'
  refine settle_own hN net _ id _ (by rwa [PMF.map_id]) fun u m y v e => ?_
  obtain ⟨b₂, X, eq, x, read⟩ := (noted.2 i b far').2.reply hN far' twin.digest twin.party r nonce u W.tags
  exact own_cut hN net sane run (.inr (by rw [wait]; rfl)) (unended net sane run (.inl (by rw [wait]; rfl))) (List.suffix_cons ..)
    (nonce_last twin.nonce nonce) (net.unused run nonce)
    (b := { b with dg := named N h (r :: a.dg), rest := if b.dg.2 = [] then W.read π b (heard h r) else b.rest, given := 0 }) rfl twin.party rfl e
    (fun q => absurd q (List.cons_ne_nil _ _)) (rises (shape _) ranks u m) ((congrArg Prod.snd eq).symm ▸ noted.set far' x read X)
/-- **A reply** keeps the relation, or the run of h has stopped. -/
theorem reply_gone (safe : h.party ∉ C) (j i r held) (u u') : Coupled (Gone s π q₀ z m₀ w.passed f) 1 0
    (lawWith (near g) (touched h (engine N 1 C (fun e d => call (Sum.inr (e, root d))) u
      (fun j i r x a w => sample (NetBack.goes N j i r x a w)) (.inr (j, i, r, held)) w)) (τ, m₀))
    (lawWith (far c 1 h lo) (engine N 1 C (toss T N F c h) u' (fun j i r x a w => if j ≠ h then sample (NetBack.goes N j i r x a w) else
      static T N F c h (.reply i (heard h r) x.held 0) >>= watch T N F c h i (r :: a.dg) w) (.inr (j, i, r, held)) w') (state s π W z)) := by
  simp only [engine, net.takes_iff]
  by_cases q : j = h
  swap
  · rw [(net.others j q).1]
    rcases ((w.runs j)[i]?.filter fun _ => j.party ∉ C) with _ | a
    · exact touched_pure hN net sane noted
    simp only [Option.elim_some, if_pos q]
    rcases a.wait with _ | ⟨e, k⟩
    · exact touched_pure hN net sane noted
    simp only [Option.elim_some]
    split_ifs with l
    · obtain ⟨left, right⟩ := toss_both (c := c) (lo := lo) (g := g) (s := s) (π := π) (z := z) (m₀ := m₀) hN net (fun e' m => l.2 e' m h safe)
        (fun x => sample (NetBack.goes N j i r ⟨r.body, held, 0, x, 0, none⟩ a w)) fun x => sample (NetBack.goes N j i r ⟨r.body, held, 0, x, 0, none⟩ a w')
      rw [left, right]
      exact settle_other hN net sane noted q _ _ _
    · exact touched_pure hN (net.put_other q ..) (sane.put ..) noted
  subst q
  simp only [safe, not_false_eq_true, decide_true, ne_eq, not_true_eq_false, if_false]
  rcases run : (w.runs j)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    exact touched_pure hN net sane noted
  obtain ⟨a', b, run', far', twin⟩ := net.each i a run
  have echo := twin.echo
  simp only [run', Option.filter_some, if_true, Option.elim_some, twin.dg]
  rcases wait : a.wait with _ | ⟨e, k⟩ <;> rcases wait' : a'.wait with _ | ⟨e', k'⟩ <;> rw [wait, wait'] at echo <;> cases echo
  · exact touched_pure hN net sane noted
  simp only [Option.elim_some]
  split_ifs with l
  · obtain ⟨left, right⟩ := toss_both (c := c) (lo := lo) (g := g) (s := s) (π := π) (z := z) (m₀ := m₀) hN net (fun e' m => l.2 e' m j safe)
      (fun x => sample (NetBack.goes N j i r ⟨r.body, held, 0, x, 0, none⟩ a w))
      fun _ => static T N F c j (.reply i (heard j r) held 0) >>= watch T N F c j i (r :: a.dg) w'
    rw [left, right]
    exact reply_own hN net sane noted run far' twin wait r held fun e => (l.1 e).1
  · have linked := net.put_own (e := none) (τ₂ := τ) (X := []) (a₂ := ⟨a.dg, none, none⟩) (a₂' := ⟨a.dg, none, none⟩) (b₂ := b) run
      (.inr (by rw [wait]; rfl)) List.suffix_rfl ⟨rfl, twin.digest, twin.party, twin.given, rfl, nofun, twin.nonce, nofun, nofun⟩ nofun
      (fun _ => .inl rfl) (fun x k q => let ⟨m, n, s, l⟩ := net.order i b x k far' q; ⟨m, n, s, fun e u => l e (u.resolve_left nofun)⟩) nofun nofun
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 far'
    rw [List.set_getElem_self] at linked
    exact touched_pure hN linked (sane.put ..) noted
end Graupel.Adaptive.Keygen.Net.Exact
