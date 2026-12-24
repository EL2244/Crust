import Graupel.Adaptive.Keygen.Proof.ManyBack.Exact.Rounds
/-! # Many key generations on exact draws: starts and replies, beside the simulator -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many.Exact
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor Echo Coins Body Got FirstDraws lawD Quiet scene)
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Heard Cells World Far Tosses Opens Ended named static heard settled string task root tossed rivals drawsDown)
open Net.Exact (Linked Stat Steps far state ahead Dead Noted)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ} {σ Q₀ μ₀ : Type} {R₀ : Q₀ → Type}
  {lo : (x : Solo.Call T N F ⊕ Names) → σ → PMF (Tamper.Named (Solo.Call.Ans T N F) Names x × σ)} {g₀ : (x : Q₀) → μ₀ → PMF (R₀ x × μ₀)}
  {m₀ : μ₀} {τ τ' : Tosses N} {b : Bool} {s : Crs (Far N h)} {π : Trapdoor (Far N h)} {z : σ} {f : List (Option (FirstDraws (Base N)))}

variable (m s π b f) in
/-- What holds beside the relation, where f lists the first draws of run m. -/
structure More (w : World N) (W : Moulin.Engine.World (Far N h)) : Prop where
  early : b → ∃ d, Target N h m d ∧ (h, Echo.final, d) ∈ w.tags
  noted : Noted s π f W
variable (h m) in
/-- Run m has stopped, and the first reply of each run of h names this run. -/
def Stopped (w : World N) : Prop := Dead h (proj h m w.passed w) ∧
  ∀ (i : ℕ) (a : Net.Run N), (w.runs h)[i]? = some a → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i
variable (m s π z m₀ b f) in
def Gone {α : Type} (r : (α × World N) × Tosses N × μ₀) (r' : (α × World N) × Tosses N × Stat h σ) : Prop :=
  Stopped h m r'.1.2 ∨ Went m s π z m₀ b r r' ∧ More m b s π f r.1.2 r'.2.2.1.2
variable (hN : N ≤ 128) {w w' : World N} {W : Moulin.Engine.World (Far N h)} (near : Beside h m w τ w' τ' W b) (more : More m b s π f w W)
  {C : Finset Party}
theorem More.put {w : World N} (e : More m b s π f w W) (j i a x) : More m b s π f (w.put j i a x) W :=
  ⟨fun p => (e.early p).imp fun _ q => ⟨q.1, List.mem_append_right _ q.2⟩, e.noted⟩
theorem More.after {w : World N} (e : More m b s π f w W) (j i d y) : More m b s π f (w.after j i d y).2 W := by
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> exact More.put (w := { w with tape := update w.tape j l }) ⟨e.early, e.noted⟩ ..
theorem sane_proj (e : More m b s π f w W) : Net.Exact.Sane h (proj h m b w) :=
  ⟨by simp only [proj, if_true, List.length_map]; cases (w.runs h)[m]? <;> simp, fun p => let ⟨_, g, q⟩ := e.early p; ⟨_, (mem_proj g).2 q⟩⟩
include hN near more
theorem still {α : Type} {a : α} : Coupled (Gone m m₀ b s π z f) 1 0 (lawWith (Net.Exact.near g₀) (touched h m (pure (a, w))) (τ, m₀))
    (lawWith (farther c h lo) (pure (a, w')) (τ', state s π W z)) := by
  rw [touched, pure_bind, lawWith_seq, touch_old hN near, PMF.pure_bind]
  exact Coupled.pure (.inr ⟨⟨rfl, τ, τ', W, rfl, rfl, near⟩, more⟩)
theorem other_gone {j i d} (q : ¬ (j = h ∧ i = m)) (nonce : j = h → ∀ r ∈ List.getLast? d, r.nonces h = .inl i) (p) :
    Coupled (Gone m m₀ b s π z f) 1 0 (lawWith (Net.Exact.near g₀) (touched h m (sample (NetBack.settle w j i d p))) (τ, m₀))
      (lawWith (farther c h lo) (sample (NetBack.settle w' j i d p)) (τ', state s π W z)) := by
  have one := with_left (settle_other (c := c) (lo := lo) (g₀ := g₀) (m₀ := m₀) (s := s) (π := π) (z := z) hN near q nonce p)
    (I := fun r => More m b s π f r.1.2 W) fun r hr => by
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨u, -, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hy).1
      rw [mem_lawWith_pure.1 hr, ← e]; exact more.after ..
  have two := NetBack.flip (with_left (NetBack.flip one) (I := fun r' => r'.2.2.1.2 = W) fun r hr => by rw [(mem_lawWith_sample.1 hr).2]; rfl)
  exact two.mono (fun r r' e => .inr ⟨e.2.2, e.1 ▸ e.2.1⟩) le_rfl le_rfl
/-- A step of run m, which the simulator may stop. -/
theorem own_cut {f'} {a : Net.Run N} {d} (run : (w.runs h)[m]? = some a) (unfinished : a.kept = none ∨ a.wait.isSome)
    (live : a.wait.isSome ∨ a.dg = []) (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl m)
    (new : ∀ e, (h, e, d.map (renamed N h m)) ∉ (proj h m b w).tags)
    {u : Moulin.Engine.Run (Far N h)} (dg : u.dg = named N h (d.map (renamed N h m))) (party : u.party = h) (given : u.given = 0) {y x y'}
    (step : Steps Ended (y.1, x) y') (first : d = [] → ∃ v k, y' = .inr (v, k) ∧ v.echo = none) (rise : Net.Rises (proj h m b w) 0 y')
    (note : Noted s π f' (settled W 0 u (NetBack.cut (rules N N (rivals N h) 0 1) s u y')).2) :
    let r := settled W 0 u (NetBack.cut (rules N N (rivals N h) 0 1) s u y')
    Coupled (Gone m m₀ b s π z f') 1 0 (.pure (w.after h m d y, (if Target N h m d then tossed τ d y.1 x else τ), m₀))
      ((lawWith (far c 1 h lo) (watch T N F c h m d w' r.1) (state s π r.2 z)).map fun r => (r.1, τ', r.2)) := by
  intro r
  by_cases same : NetBack.cut (rules N N (rivals N h) 0 1) s u y' = y'
  · have := own_point (T := T) (F := F) (c := c) (lo := lo) (m₀ := m₀) (s := s) (π := π) (z := z) hN near run unfinished suffix nonce new dg party
      given step first rise
    simp only [r, same] at note ⊢
    rw [law_watch hN, PMF.pure_map] at this ⊢
    exact Coupled.pure (.inr ⟨of_pure this, (more.after ..).early, note⟩)
  · have e : NetBack.cut (rules N N (rivals N h) 0 1) s u y' = .inl none := by
      rcases y' with (_ | k) | y'
      exacts [rfl, by rw [NetBack.cut] at same ⊢; split_ifs at same ⊢ with q; exacts [(same rfl).elim, rfl], (same rfl).elim]
    simp only [r, e]
    rw [law_watch hN, PMF.pure_map]
    have lt : m < (w'.runs h).length := near.len h ▸ (List.getElem?_eq_some_iff.1 run).1
    have none := Net.Exact.unended near.link (sane_proj more) (proj_run run) (live.imp id fun q => List.map_eq_nil_iff.2 q)
    have off : b = false := Bool.eq_false_iff.2 fun p => ((sane_proj more).2 p).elim none
    refine Coupled.pure (.inl ⟨?_, fun i x e => ?_⟩) <;> simp only [settled, Option.elim_none] at *
    swap
    · rw [get_put] at e
      split_ifs at e with p
      · cases e; exact p.2.1 ▸ nonce
      · exact near.nonce i x ((near.runs h i fun u => p ⟨rfl, u.2, lt⟩).symm.trans e)
    rw [proj_put (e := .none) lt nofun]
    refine ⟨near.passed.2.trans off, ?_, fun x q => ?_, fun d q => none d ?_⟩
    · simp [World.put, proj, List.getElem?_eq_getElem lt]
    · simp only [World.put, proj, update_self, if_true, List.getElem?_eq_getElem lt, Option.toList_some, List.map_cons, List.map_nil,
        List.set_cons_zero, List.mem_singleton] at q
      rw [q]; rfl
    · simpa only [World.put, proj, near.tags, Option.toList_none, List.map_nil, List.nil_append] using q
/-- A start of run m from the first draws x. -/
theorem start_from (len : (w.runs h).length = m) (x : FirstDraws (Far N h)) (t) :
    Coupled (Gone m m₀ b s π z [some (drawsDown x)]) 1 0
    (lawWith (Net.Exact.near g₀) (touched h m (sample (NetBack.settle { w.fresh h with tape := update w.tape h t } h m []
      ((scene (rules N N ∅ 0 0) (string s) (task _)).party h (drawsDown x))))) (τ, m₀))
    ((ahead ((scene (rules N N (rivals N h) 0 1) s (task _)).party h x).run).bind fun y =>
      let a := Net.opened (G := Far N h) h (task _) x
      let r := settled { W with runs := W.runs ++ [a] } 0 a (NetBack.cut (rules N N (rivals N h) 0 1) s a y)
      (lawWith (far c 1 h lo) (watch T N F c h m [] (w'.fresh h) r.1) (state s π r.2 z)).map fun r => (r.1, τ', r.2)) := by
  have nil : W.runs = [] := List.length_eq_zero_iff.1 (near.link.len.2.trans (by simp [proj, len]))
  have fresh : Beside h m (w.fresh h) τ (w'.fresh h) τ' { W with runs := W.runs ++ [Net.opened (G := Far N h) h (task _) x] } b :=
    near.fresh (by rw [proj_fresh len, proj_fresh ((near.len h).trans len)]; exact near.link.fresh_own x)
  have near' := fresh.tapes h t (w'.tape h) fun q => absurd rfl q
  rw [show update (w'.fresh h).tape h (w'.tape h) = (w'.fresh h).tape from update_eq_self ..] at near'
  obtain ⟨k, code⟩ := Net.first_message (scene (rules N N (rivals N h) 0 1) s (task _)) h x
  refine settle_own hN near' _ id _ (by rw [PMF.map_id]; exact (Net.Exact.run_sim h 1 s x).law) fun u q y v e => ?_
  have rise : Net.Rises (proj h m b { w.fresh h with tape := update w.tape h t }) 0 u := by
    refine Net.Exact.rises ((MoulinUnaided.EngineWire.shapes _ (rules N N (rivals N h) 0 1) s _ h (fun t _ => Keygen.Program.fits _ t)
      Net.task_ok).1 x) ?_ u q
    rintro e ⟨d, tag, -⟩
    obtain ⟨-, i, a, run, -⟩ := near.link.tagged e d tag
    simp [proj, len] at run
  rw [code] at q
  obtain rfl := (PMF.mem_support_pure_iff ..).1 q
  have note : Noted s π [some (drawsDown x)] (settled { W with runs := W.runs ++ [Net.opened (G := Far N h) h (task _) x] } 0
      (Net.opened (G := Far N h) h (task _) x) (NetBack.cut (rules N N (rivals N h) 0 1) s (Net.opened (G := Far N h) h (task _) x)
        (.inr ({ body.ring := (scene (rules N N (rivals N h) 0 1) s (task _)).first x }, k)))).2 := by
    refine ⟨by simp [settled, NetBack.cut, nil], fun j u q => ?_⟩
    simp only [settled, NetBack.cut, nil, List.nil_append, List.set_cons_zero] at q
    rcases j with _ | j <;> cases q
    exact ⟨rfl, rfl, nofun, fun _ => rfl, nofun⟩
  have := own_point (T := T) (F := F) (c := c) (lo := lo) (m₀ := m₀) (s := s) (π := π) (z := z) hN near' (a := ⟨[], none, none⟩)
    (by simp [World.fresh, len]) (.inl rfl) List.suffix_rfl nofun (fun e q => (near'.link.tagged e _ q).1 rfl)
    (u := Net.opened (G := Far N h) h (task _) x) rfl rfl rfl e (fun _ => ⟨_, _, rfl, rfl⟩) rise
  simp only [NetBack.cut] at note ⊢
  rw [law_watch hN, PMF.pure_map] at this ⊢
  exact Coupled.pure (.inr ⟨of_pure this, (More.after (w := { w.fresh h with tape := update w.tape h t }) ⟨more.early, more.noted⟩ ..).early, note⟩)
theorem reply_own {a a' : Net.Run N} {u e k} (run : (w.runs h)[m]? = some a) (far' : W.runs[0]? = some u)
    (twin : Net.Exact.Triple h (proj h m b w).tags 0 (moved h m a) a' u) (wait : a.wait = some (e, k)) (r : Heard N) (held : Cells)
    (nonce : a.dg = [] → r.nonces h = .inl m) : Coupled (Gone m m₀ b s π z f) 1 0
      (lawWith (Net.Exact.near g₀) (touched h m (sample (NetBack.goes N h m r ⟨r.body, held, 0, (e.filter Opens).elim (0, 0, 1, 0) fun e =>
        Net.coins (W.coin e (named N h (a.dg.map (renamed N h m)))), 0, none⟩ a w))) (τ, m₀))
      (lawWith (farther c h lo) (up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) held 0) >>=
        watch T N F c h m (r :: a.dg) w')) (τ', state s π W z)) := by
  obtain ⟨opens, k', wait', sim⟩ := twin.live e k wait
  have law := (sim _ _ (Net.Exact.heard_alike near.link hN (fun e q => (opens e q).1) (moved h m a).dg (renamed N h m r) held
    (if u.dg.2 = [] then W.read π u (heard h (renamed N h m r)) else u.rest))).law
  have four : e ≠ some .four := fun q => by rcases (opens _ q).1 with o | o | o <;> cases o
  have first (q : (moved h m a).dg = []) : (renamed N h m r).nonces h = .inl 0 := renamed_nonce (nonce (List.map_eq_nil_iff.1 q))
  have right := Net.Exact.far_reply (T := T) (F := F) (c := c) (n := 1) (lo := lo) hN s π W z (moved h m a).dg (renamed N h m r) held far' wait'
    twin.party twin.digest twin.given four one_pos (fun x q => (near.link.source x q).choose_spec.2.dealing) first
    fun e' q => near.link.tag_iff.2 (opens e' q).2
  have unused := near.link.unused (proj_run run) first
  rw [NetBack.goes, wait, Option.elim_some, law_up]
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ((congrArg (PMF.map _) ((lawWith_call_seq (far c 1 h lo) ..).trans
    ((congrArg (PMF.bind · _) right).trans (PMF.bind_map ..)))).trans (PMF.map_bind ..))) ?_
  obtain ⟨_, _, shape, ranks⟩ := near.link.order 0 u e k' far' wait'
  refine settle_own hN near _ id _ (by rwa [PMF.map_id]) fun v q y x e => ?_
  obtain ⟨b₂, X, eq, same, read⟩ := (more.noted.2 0 u far').2.reply hN far' twin.digest twin.party (renamed N h m r) first v W.tags
  exact own_cut hN near more run (.inr (by rw [wait]; rfl)) (.inl (by rw [wait]; rfl)) (List.suffix_cons ..)
    (Net.nonce_last (near.nonce m a run) nonce) unused
    (u := { u with
      dg := named N h (renamed N h m r :: (moved h m a).dg)
      rest := if u.dg.2 = [] then W.read π u (heard h (renamed N h m r)) else u.rest
      given := 0 }) rfl twin.party rfl e (fun q => absurd q (List.cons_ne_nil _ _)) (Net.Exact.rises (shape _) ranks v q)
    ((congrArg Prod.snd eq).symm ▸ more.noted.set far' same read X)
omit more in
/-- A toss, and then a step on it. -/
theorem after_toss {e : Option Echo} {d} (q : ∀ e' ∈ e, (h, e', d) ∈ w.tags) {α : Type} (k : Coins (Base N) → Net.Exact.Near Q₀ R₀ N (α × World N))
    (g : Coins (Base N) → Under T N F c h (α × World N)) (step : ∀ x τ τ', Beside h m w τ w' τ' W b →
      (Target N h m d ∨ e = none → x = (e.filter Opens).elim (0, 0, 1, 0) fun e => Net.coins (W.coin e (named N h (d.map (renamed N h m))))) →
      Coupled (Gone m m₀ b s π z f) 1 0 (lawWith (Net.Exact.near g₀) (touched h m (k x)) (τ, m₀))
        (lawWith (farther c h lo) (g x) (τ', state s π W z))) :
    Coupled (Gone m m₀ b s π z f) 1 0
      (lawWith (Net.Exact.near g₀) (touched h m ((e.filter Opens).elim (pure (0, 0, 1, 0)) (fun e => call (Sum.inr (e, root d))) >>= k)) (τ, m₀))
      (lawWith (farther c h lo) ((e.filter Opens).elim (pure (0, 0, 1, 0)) (toss T N F c h m · d) >>= g) (τ', state s π W z)) := by
  rcases e with _ | e
  · exact step _ τ τ' near fun _ => rfl
  by_cases o : Opens e
  swap
  · simp only [Option.filter_some, o, decide_false, Bool.false_eq_true, if_false, Option.elim_none, pure_bind] at step ⊢
    exact step _ τ τ' near fun _ => rfl
  simp only [Option.filter_some, o, decide_true, if_true, Option.elim_some, touched, LawfulMonad.bind_assoc] at step ⊢
  rw [lawWith_seq, lawWith_seq (farther c h lo)]
  have := (toss_both (c := c) (lo := lo) (g₀ := g₀) (m₀ := m₀) (s := s) (π := π) (z := z) hN near o (q _ rfl)).bind (Rel₂ := Gone m m₀ b s π z f) (k₂ := 1) (ε₂ := 0)
    (f := fun r => lawWith (Net.Exact.near g₀) (k r.1 >>= fun r => touch h m r.2 >>= fun _ => pure r) r.2)
    (f' := fun r => lawWith (farther c h lo) (g r.1) r.2) ?_
  · rw [one_mul, add_zero] at this; exact this
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨⟨⟩, τ, τ', ⟨⟩, ⟨⟩, near, value⟩
  exact step x τ τ' near fun l => value (l.resolve_right nofun)
/-- **A reply** keeps the relation, or run m has stopped. -/
theorem reply_gone (safe : h.party ∉ C) (j i r held) (u u') : Coupled (Gone m m₀ b s π z f) 1 0
    (lawWith (Net.Exact.near g₀) (touched h m (Net.engine N n C (fun e d => call (Sum.inr (e, root d))) u
      (fun j i r x a w => sample (NetBack.goes N j i r x a w)) (.inr (j, i, r, held)) w)) (τ, m₀))
    (lawWith (farther c h lo) (Net.engine N n C (toss T N F c h m) u' (fun j i r x a w => if j = h ∧ i = m then
      up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) x.held 0) >>= watch T N F c h m (r :: a.dg) w)
      else sample (NetBack.goes N j i r x a w)) (.inr (j, i, r, held)) w') (τ', state s π W z)) := by
  simp only [Net.engine, near.takes_iff]
  by_cases q : j = h ∧ i = m
  swap
  · rw [near.runs j i q]
    rcases run : (w.runs j)[i]? with _ | a
    · exact still hN near more
    rw [Option.filter_some]
    split_ifs
    swap
    · exact still hN near more
    have nonce (l : j = h) := near.nonce i a (l ▸ run)
    simp only [Option.elim_some]
    rcases a.wait with _ | ⟨e, k⟩
    · exact still hN near more
    simp only [Option.elim_some]
    split_ifs with l
    · exact after_toss hN near (fun e' u => l.2 e' u h safe) _ _ fun x τ τ' near _ =>
        other_gone hN near more q (fun u => Net.nonce_last (nonce u) fun v => u ▸ (l.1 v).1) _
    · exact still hN (near.put_other (a := ⟨a.dg, none, none⟩) q nonce) (more.put ..)
  obtain ⟨rfl, rfl⟩ := q
  simp only [safe, not_false_eq_true, decide_true, and_self, if_true]
  rcases run : (w.runs j)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (near.len j ▸ List.getElem?_eq_none_iff.1 run)]
    exact still hN near more
  obtain ⟨a', u, run', dg, far', twin⟩ := near.own run
  have echo : a'.wait.map (·.1) = a.wait.map (·.1) := twin.echo
  simp only [run', Option.filter_some, if_true, Option.elim_some, dg]
  rcases wait : a.wait with _ | ⟨e, k⟩ <;> rcases wait' : a'.wait with _ | ⟨e', k'⟩ <;> rw [wait, wait'] at echo <;> cases echo
  · exact still hN near more
  simp only [Option.elim_some]
  split_ifs with l
  · refine after_toss hN near (fun e' q => l.2 e' q j safe) _ _ fun x τ τ' near value => ?_
    have known : Target N j i a.dg ∨ e = none := by
      rcases e with _ | e
      · exact .inr rfl
      · have ne := (near.link.tagged e _ ((twin.live _ k wait).1 e rfl).2).1
        exact .inl (target_of (fun q => ne (List.map_eq_nil_iff.2 q)) (near.nonce i a run))
    rw [value known]
    exact reply_own hN near more run far' twin wait r held fun e => (l.1 e).1
  · have lt := (List.getElem?_eq_some_iff.1 run).1
    have linked := near.link.put_own (e := none) (τ₂ := seen j i τ) (X := []) (a₂ := moved j i ⟨a.dg, none, none⟩)
      (a₂' := moved j i ⟨a.dg, none, none⟩) (b₂ := u) (proj_run run) (.inr (by rw [moved, wait]; rfl)) List.suffix_rfl
      ⟨rfl, twin.digest, twin.party, twin.given, rfl, nofun, twin.nonce, nofun, nofun⟩ nofun (fun _ => .inl rfl)
      (fun x k q => let ⟨m, n, s, l⟩ := near.link.order 0 u x k far' q; ⟨m, n, s, fun e u => l e (u.resolve_left nofun)⟩) nofun nofun
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 far'
    rw [List.set_getElem_self, ← proj_put (e := none) lt nofun, ← proj_put (e := none) (near.len j ▸ lt) nofun] at linked
    exact still hN (near.put linked rfl (fun _ => rfl) (fun _ => near.nonce i a run) fun _ _ => rfl) (more.put ..)
end Graupel.Adaptive.Keygen.Many.Exact
