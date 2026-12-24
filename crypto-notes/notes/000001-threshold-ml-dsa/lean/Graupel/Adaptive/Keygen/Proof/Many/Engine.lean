import Graupel.Adaptive.Keygen.Proof.Many.Rounds
/-! # Many key generations: starts and replies in rounds 0 to 22 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins Body Got lawD Quiet scene)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Heard Cells World Far Linked Tosses Tables Opens Stat Transports far state tables named begin goes static heard
  settled ahead string task root)
open Plays (Lone)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ} {t : Answers} {τ τ' : Tosses N} {b : Bool}
  (hN : N ≤ 128) {w w' : World N} {W : Moulin.Engine.World (Far N h)} (near : Beside h m w τ w' τ' W b) {s : Crs (Far N h)}
  {z : Lone T N F} {C : Finset Party}

variable (T F c n m C s) in
/-- The moves of the layer. -/
def rightward := Net.engine N n C (toss T N F c h m)
  (fun j i w => if j = h ∧ i = m then up T N F c h (static T N F c h (.start h (task _)) >>= watch T N F c h m [] w)
    else sample (begin N (string s) j i w))
  fun j i r x a w => if j = h ∧ i = m then up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) x.held 0) >>=
    watch T N F c h m (r :: a.dg) w) else sample (goes N j i r x a w)
include hN near
theorem start_own (tr : Transports) (len : (w.runs h).length = m) : Coupled (Went m t s b z) 1 0
    (lawWith (ro (tables N)) (touched h m (sample (begin N (string s) h m (w.fresh h)))) (merge t τ))
    (lawWith (farther T N F c h) (up T N F c h (static T N F c h (.start h (task _)) >>= watch T N F c h m [] (w'.fresh h)))
      (τ', state 1 s W b z t)) := by
  let μ := (lawD false (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
    (ahead ((scene (rules N N (Net.rivals N h) 0 1) s (task _)).party h x).run).map (x, ·)
  have law : μ.map Prod.snd = ahead (Net.code 1 s h) := by
    rw [Net.code, Net.ahead_quiet_bind (Quiet.drawn (G := Far N h) h), PMF.map_bind]
    exact congrArg _ (funext fun x => (PMF.map_comp ..).trans (PMF.map_id _))
  have zero : W.runs.length = 0 := near.link.len.2.trans (by simp [proj, len])
  have fresh (x) : Beside h m (w.fresh h) τ (w'.fresh h) τ' { W with runs := W.runs ++ [Net.opened (G := Far N h) h (task _) x] } b :=
    near.fresh (by rw [proj_fresh len, proj_fresh ((near.len h).trans len)]; exact near.link.fresh_own x)
  have rise (u) (q : u ∈ μ.support) : Net.Rises (proj h m b (w.fresh h)) 0 u.2 := by
    obtain ⟨x, -, q⟩ := (PMF.mem_support_bind_iff ..).1 q
    obtain ⟨y, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    refine Net.rises ((MoulinUnaided.EngineWire.shapes _ (rules N N (Net.rivals N h) 0 1) s _ h (fun t _ => Keygen.Program.fits _ t)
      Net.task_ok).1 x) ?_ y q'
    rintro e ⟨d, tag, -⟩
    obtain ⟨-, i, a, run, -⟩ := near.link.tagged e d tag
    simp [proj, len] at run
  have := settle_own (c := c) (t := t) (s := s) (z := z) hN (fresh μ.support_nonempty.some.1) (d := [])
    (p := do (scene (rules N N ∅ 0 0) (string s) (task _)).party h (← OptionT.lift (Moulin.Engine.drawn (G := Base N) h)))
    μ Prod.snd
    (fun u => let a := Net.opened (G := Far N h) h (task _) u.1
      let r := settled { W with runs := W.runs ++ [a] } 0 a u.2
      (lawWith (far T N F c 1 h) (watch T N F c h m [] (w'.fresh h) r.1) (state 1 s r.2 b z t)).map fun r => (r.1, τ', r.2))
    (by rw [law, Moulin.Engine.run_lift_bind]; exact (tr N _ 1 s h).1.law) fun u q y x e =>
      own_point hN (fresh u.1) (a := ⟨[], none, none⟩) (by simp [World.fresh, len]) (.inl rfl) List.suffix_rfl nofun
        (fun e q => ((fresh u.1).link.tagged e _ q).1 rfl) rfl rfl rfl e
        (fun _ => (tr N _ 1 s h).2 _ (law ▸ (PMF.mem_support_map_iff ..).2 ⟨u, q, rfl⟩)) (rise u q)
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ?_) this
  refine (law_up ..).trans ((congrArg (PMF.map _) ((lawWith_call_seq (far T N F c 1 h) ..).trans
    (congrArg (PMF.bind · _) (Net.far_start hN s W _ z t (zero ▸ one_pos))))).trans ?_)
  simp only [μ, PMF.bind_bind, PMF.bind_map, PMF.map_bind, zero]
  rfl
theorem reply_own {a a' : Net.Run N} {u e k} (run : (w.runs h)[m]? = some a) (far' : W.runs[0]? = some u)
    (twin : Net.Triple h (proj h m b w).tags 0 (moved h m a) a' u) (wait : a.wait = some (e, k)) (r : Heard N) (held : Cells)
    (nonce : a.dg = [] → r.nonces h = .inl m) : Coupled (Went m t s b z) 1 0
      (lawWith (ro (tables N)) (touched h m (sample (goes N h m r ⟨r.body, held, 0, (e.filter Opens).elim (0, 0, 1, 0) fun e =>
        Net.coins (W.coin e (named N h (a.dg.map (renamed N h m)))), 0, none⟩ a w))) (merge t τ))
      (lawWith (farther T N F c h) (up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) held 0) >>=
        watch T N F c h m (r :: a.dg) w')) (τ', state 1 s W b z t)) := by
  obtain ⟨opens, k', wait', sim⟩ := twin.live e k wait
  have law := (sim _ _ (Net.replies hN near.link (fun e q => (opens e q).1) (moved h m a).dg (renamed N h m r) held
    (if u.dg.2 = [] then none else u.rest))).law
  have four : e ≠ some .four := fun q => by rcases (opens _ q).1 with o | o | o <;> cases o
  have first (q : (moved h m a).dg = []) : (renamed N h m r).nonces h = .inl 0 := renamed_nonce (nonce (List.map_eq_nil_iff.1 q))
  have right := Net.far_reply (T := T) (F := F) (c := c) (n := 1) hN s W b z t (moved h m a).dg (renamed N h m r) held far' wait' twin.party
    twin.digest twin.given four (fun x q => (near.link.source x q).choose_spec.2.dealing) first fun e' q => near.link.tag_iff.2 (opens e' q).2
  have unused := near.link.unused (proj_run run) first
  rw [goes, wait, Option.elim_some, law_up]
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ((congrArg (PMF.map _) ((lawWith_call_seq (far T N F c 1 h) ..).trans
    ((congrArg (PMF.bind · _) right).trans (PMF.bind_map ..)))).trans (PMF.map_bind ..))) ?_
  obtain ⟨_, _, shape, ranks⟩ := near.link.order 0 u e k' far' wait'
  refine settle_own hN near _ id _ (by rwa [PMF.map_id]) fun v q y x e => ?_
  exact own_point hN near run (.inr (by rw [wait]; rfl)) (List.suffix_cons ..) (Net.nonce_last (near.nonce m a run) nonce) unused
    (u := { u with dg := named N h (renamed N h m r :: (moved h m a).dg), rest := if u.dg.2 = [] then none else u.rest, given := 0 })
    rfl twin.party rfl e (fun q => absurd q (List.cons_ne_nil _ _)) (Net.rises (shape _) ranks v q)
/-- A toss, and then a step on it. -/
theorem after_toss {e : Option Echo} {d} (q : ∀ e' ∈ e, (h, e', d) ∈ w.tags) {α : Type} (f : Coins (Base N) → Net.Code N (α × World N))
    (g : Coins (Base N) → Under T N F c h (α × World N)) (step : ∀ x τ τ', Beside h m w τ w' τ' W b →
      (Target N h m d ∨ e = none → x = (e.filter Opens).elim (0, 0, 1, 0) fun e => Net.coins (W.coin e (named N h (d.map (renamed N h m))))) →
      Coupled (Went m t s b z) 1 0 (lawWith (ro (tables N)) (touched h m (f x)) (merge t τ))
        (lawWith (farther T N F c h) (g x) (τ', state 1 s W b z t))) :
    Coupled (Went m t s b z) 1 0
      (lawWith (ro (tables N)) (touched h m ((e.filter Opens).elim (pure (0, 0, 1, 0)) (fun e => call (Sum.inr (e, root d))) >>= f)) (merge t τ))
      (lawWith (farther T N F c h) ((e.filter Opens).elim (pure (0, 0, 1, 0)) (toss T N F c h m · d) >>= g) (τ', state 1 s W b z t)) := by
  rcases e with _ | e
  · exact step _ τ τ' near fun _ => rfl
  by_cases o : Opens e
  swap
  · simp only [Option.filter_some, o, decide_false, Bool.false_eq_true, if_false, Option.elim_none, pure_bind] at step ⊢
    exact step _ τ τ' near fun _ => rfl
  simp only [Option.filter_some, o, decide_true, if_true, Option.elim_some, touched, LawfulMonad.bind_assoc] at step ⊢
  rw [lawWith_seq, lawWith_seq (farther T N F c h)]
  have := (toss_both (c := c) (t := t) (s := s) (z := z) hN near o (q _ rfl)).bind (Rel₂ := Went m t s b z) (k₂ := 1) (ε₂ := 0)
    (f := fun r => lawWith (ro (tables N)) (f r.1 >>= fun r => touch h m r.2 >>= fun _ => pure r) r.2)
    (f' := fun r => lawWith (farther T N F c h) (g r.1) r.2) ?_
  · rw [one_mul, add_zero] at this; exact this
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨⟨⟩, τ, τ', ⟨⟩, ⟨⟩, near, value⟩
  exact step x τ τ' near fun l => value (l.resolve_right nofun)
/-- **A start or a reply** keeps the relation. -/
theorem engine_went (tr : Transports) (safe : h.party ∉ C) (y) : Coupled (Went m t s b z) 1 0
    (lawWith (ro (tables N)) (touched h m (Net.leftward n s C y w)) (merge t τ))
    (lawWith (farther T N F c h) (rightward T F c n m s C y w') (τ', state 1 s W b z t)) := by
  rcases y with j | ⟨j, i, r, held⟩
  · simp only [Net.leftward, rightward, Net.engine, near.len]
    split_ifs with l q
    · obtain ⟨rfl, len⟩ := q
      rw [len]; exact start_own hN near tr len
    · exact settle_other hN (near.fresh_other q) q (d := []) (fun _ => nofun) _
    · exact touched_pure hN near
  simp only [Net.leftward, rightward, Net.engine, near.takes_iff]
  by_cases q : j = h ∧ i = m
  swap
  · rw [near.runs j i q]
    rcases run : (w.runs j)[i]? with _ | a
    · exact touched_pure hN near
    rw [Option.filter_some]
    split_ifs
    swap
    · exact touched_pure hN near
    have nonce (l : j = h) := near.nonce i a (l ▸ run)
    simp only [Option.elim_some]
    rcases a.wait with _ | ⟨e, k⟩
    · exact touched_pure hN near
    simp only [Option.elim_some]
    split_ifs with l
    · exact after_toss hN near (fun e' u => l.2 e' u h safe) _ _ fun x τ τ' near _ =>
        settle_other hN near q (fun u => Net.nonce_last (nonce u) fun v => u ▸ (l.1 v).1) _
    · exact touched_pure hN (near.put_other (a := ⟨a.dg, none, none⟩) q nonce)
  obtain ⟨rfl, rfl⟩ := q
  simp only [safe, not_false_eq_true, decide_true, and_self, if_true]
  rcases run : (w.runs j)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (near.len j ▸ List.getElem?_eq_none_iff.1 run)]
    exact touched_pure hN near
  obtain ⟨a', u, run', dg, far', twin⟩ := near.own run
  have echo : a'.wait.map (·.1) = a.wait.map (·.1) := twin.echo
  simp only [run', Option.filter_some, if_true, Option.elim_some, dg]
  rcases wait : a.wait with _ | ⟨e, k⟩ <;> rcases wait' : a'.wait with _ | ⟨e', k'⟩ <;> rw [wait, wait'] at echo <;> cases echo
  · exact touched_pure hN near
  simp only [Option.elim_some]
  split_ifs with l
  · refine after_toss hN near (fun e' q => l.2 e' q j safe) _ _ fun x τ τ' near value => ?_
    have known : Target N j i a.dg ∨ e = none := by
      rcases e with _ | e
      · exact .inr rfl
      · have ne := (near.link.tagged e _ ((twin.live _ k wait).1 e rfl).2).1
        exact .inl (target_of (fun q => ne (List.map_eq_nil_iff.2 q)) (near.nonce i a run))
    rw [value known]
    exact reply_own hN near run far' twin wait r held fun e => (l.1 e).1
  · have lt := (List.getElem?_eq_some_iff.1 run).1
    have linked := near.link.put_own (e := none) (τ₂ := seen j i τ) (X := []) (a₂ := moved j i ⟨a.dg, none, none⟩)
      (a₂' := moved j i ⟨a.dg, none, none⟩) (b₂ := u) (proj_run run) (.inr (by rw [moved, wait]; rfl)) List.suffix_rfl
      ⟨rfl, twin.digest, twin.party, twin.given, rfl, nofun, twin.nonce, nofun, nofun⟩ nofun (fun _ => .inl rfl)
      (fun x k q => let ⟨m, n, s, l⟩ := near.link.order 0 u x k far' q; ⟨m, n, s, fun e u => l e (u.resolve_left nofun)⟩) nofun nofun
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 far'
    rw [List.set_getElem_self, ← proj_put (e := none) lt nofun, ← proj_put (e := none) (near.len j ▸ lt) nofun] at linked
    exact touched_pure hN (near.put linked rfl (fun _ => rfl) (fun _ => near.nonce i a run) fun _ _ => rfl)
end Graupel.Adaptive.Keygen.Many
