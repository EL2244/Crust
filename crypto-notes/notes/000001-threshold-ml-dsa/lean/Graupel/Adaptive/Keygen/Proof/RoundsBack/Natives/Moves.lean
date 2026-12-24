import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives.Steps
/-! # Part (b) on real messages: starts and replies of h, beside the simulator -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins Body lawD Quiet scene)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Opens named heard settled string task)
open Net.Exact (Linked Noted ahead state)
open NetBack (settle_eq)
open Rounds (Line Pot Tidy emit tags watched echo)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {σ : Type}
  {lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ} {C : Finset Party} {s : Crs (Far N h)} {π : Trapdoor (Far N h)}
  {u u' : Rounds.Front J} {τ : Net.Tosses N} {W : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h} {f : Firsts N} {w₀ : World N}
  (hN : N ≤ 128) (e : Fronts s π u u' τ W b z (f h)) (new : b = false → ps = [])

include e in
theorem Fronts.pot (t : Tidy h u.world (u.lines h) τ z') : Fronts s π u u' τ W b z' (f h) := { e with tidy := t }
include e new in
theorem stay {α : Type} (a : α) : Both (T := T) (F := F) loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b) (pure (a, u)) (pure (a, u')) :=
  .pure fun _ _ k => .inr ⟨rfl, _, _, _, _, _, e, new, k⟩
theorem law_begin (j i w) (g v) (t : σ) : lawWith (lower lo s π C) ((near T F J (string s) w₀).begin j i w) ((z, g, f, v), t) =
    (NetBack.begin N (string s) j i w).map fun r => (r.2, (z, g, update f j (f j ++ [r.1]), v), t) := by
  simp only [near, lawWith_sample_seq]
  refine congrArg (PMF.bind _) (funext fun r => (lawWith_call_seq ..).trans ?_)
  simp only [under, porch, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  rfl
include hN e new
attribute [local irreducible] NetBack.advance NetBack.settle Moulin.Engine.drawn Moulin.Engine.Scene.party in
theorem start_own (l : (u.world.runs h).length < 1) : let i := (u.world.runs h).length
    Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
      ((fun r => (r.1.isSome, u.put r.2 h i { u.lines h i with first := r.1.getD {} })) <$> (near T F J (string s) w₀).begin h i (u.world.fresh h))
      ((fun r => (r.1.isSome, u'.put r.2 h i { u.lines h i with first := r.1.getD {} })) <$> (far T loads F c J h (string s)).begin h i (u'.world.fresh h)) := by
  rintro i _ _ ⟨g, v, t, rfl, rfl⟩
  have net := e.net
  have nil : u.world.runs h = [] := List.length_eq_zero_iff.1 (by omega)
  have nil' : W.runs = [] := List.length_eq_zero_iff.1 (net.len.2.trans (by omega))
  rw [lawWith_map, lawWith_map, law_begin, NetBack.begin]
  simp only [far, Rounds.far, ne_eq, not_true_eq_false, if_false]
  rw [lawWith_seq, law_static, far_start hN s π _ t (net.len.2 ▸ l)]
  simp only [PMF.map_bind, PMF.bind_bind]
  refine Coupled.mono ((NetBack.first_alike _).bind (k₂ := 1) (ε₂ := 0) ?_) (fun _ _ => id) (one_mul _).le (add_zero _).le
  rintro ⟨_, p⟩ x rfl
  let w : World N := { u.world.fresh h with tape := update u.world.tape h p }
  have net' : Linked h (fun _ => none) w τ (u'.world.fresh h) _ := (net.fresh_own x).tape p
  have run : (w.runs h)[i]? = some ⟨[], none, none⟩ := by simp [w, Net.World.fresh, i]
  obtain ⟨k, code⟩ := Net.first_message (scene (rules N N (Net.rivals N h) 0 1) s (task _)) h x
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ?_ ?_) (own_law _ (w.tape h) _ id
    (fun y _ => let r := w.after h i [] y
      .pure ((r.1.isSome, u.put r.2 h i { u.lines h i with first := r.1.getD {} }), (z, g, update f h (f h ++ [some (Net.drawsDown x)]), v), t))
    (fun y => let a := Net.opened (G := Far N h) h (task _) x
      let x := settled { W with runs := W.runs ++ [a] } i a (NetBack.cut (rules N N (Net.rivals N h) 0 1) s a y)
      let r := watched h (u'.world.fresh h) i [] x.1 x.2
      .pure ((r.1.isSome, u'.put r.2 h i { u.lines h i with first := r.1.getD {} }), z, g, state s π { x.2 with passed := ps } t))
    (by rw [PMF.map_id]; exact (Net.Exact.run_sim h 1 s x).law) fun y m x' k' step => ?_)
  · simp only [PMF.bind_const, Sum.elim_inl, settle_eq, PMF.map_comp]
    rfl
  · simp only [PMF.bind_map, PMF.map_comp, comp_def, law_watch hN, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    rw [show W.runs.length = i from net.len.2]
    generalize NetBack.cut _ _ _ y = y
    rcases y with (_ | _) | _ <;> rfl
  have rise : Net.Rises w i y := by
    refine Net.Exact.rises ((MoulinUnaided.EngineWire.shapes _ (rules N N (Net.rivals N h) 0 1) s _ h (fun t _ => Keygen.Program.fits _ t) Net.task_ok).1 x) ?_ y m
    rintro e ⟨d, tag, -⟩
    obtain ⟨-, j, a, run, -⟩ := net.tagged e d tag
    rw [nil] at run; cases run
  rw [code] at m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  obtain ⟨a, a', st⟩ := own_step (d := []) hN net' run (.inl rfl) List.suffix_rfl nofun (fun e m => (net.tagged e _ m).1 rfl)
    (b := Net.opened (G := Far N h) h (task _) x) rfl rfl rfl step (fun _ => ⟨_, _, rfl, rfl⟩) rise F s π
  have quiet : echo a = none := by
    rcases q : echo a with _ | k
    exacts [rfl, absurd rfl (st.net.tagged k [] (by rw [st.tags, q]; exact List.mem_cons_self)).1]
  refine Coupled.pure (.inr ?_)
  dsimp only [NetBack.cut, id] at st ⊢
  rw [← st.same]
  have f0 : f h = [] := List.length_eq_zero_iff.1 (e.noted.1.trans (by rw [nil']; rfl))
  have i0 : i = 0 := by omega
  refine ⟨rfl, _, _, _, _, _, e.own (w := w) rfl (fun k y y' p p' ne => ?_) st _
    (((e.tidy.fresh _).world (w₂ := w) rfl fun _ _ => Iff.rfl).still run st.runs.1 st.dg (by rw [st.tags, quiet]; rfl) st.old)
    (by simp [w, Net.World.fresh, nil]) ?_, new, g, v, t, rfl, rfl⟩
  · simp only [w, Net.World.fresh, update_self, nil, List.nil_append] at p
    rcases k with _ | k
    exacts [absurd i0.symm ne, nomatch p]
  · rw [update_self, f0]
    refine ⟨by simp [settled, nil'], fun j b m => ?_⟩
    simp only [settled, nil', i0, List.nil_append, List.set_cons_zero] at m
    rcases j with _ | j <;> cases m
    exact ⟨rfl, rfl, nofun, fun _ => rfl, nofun⟩
theorem goes_own {i : ℕ} {a a' : Net.Run N} {x k ns} (run : (u.world.runs h)[i]? = some a) (wait : a.wait = some (x, k)) (r : Heard N) (held : Cells)
    (q : (u.lines h i).nonces = some ns) {l : Line J} (q' : l.nonces = some ns) (first : a.dg = [] → r.nonces = ns ∧ r.aux h = (u.lines h i).listed)
    (dg : a'.dg = a.dg) (y') : Both loads c lo s π C (Link s π { W with passed := ps } z f) (After s π b)
      ((near T F J (string s) w₀).goes h i r ⟨r.body, held, 0, (x.filter Opens).elim (0, 0, 1, 0) fun e => Net.coins (W.coin e (named N h a.dg)), 0, none⟩ a u.world >>=
        emit (near T F J (string s) w₀) u h i l ns (r :: a.dg))
      ((far T loads F c J h (string s)).goes h i r ⟨r.body, held, 0, y', 0, none⟩ a' u'.world >>= emit (far T loads F c J h (string s)) u' h i l ns (r :: a.dg)) := by
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  have net := e.net
  have lt := (List.getElem?_eq_some_iff.1 run).1
  obtain ⟨_, p, -, far', twin⟩ := net.each i a run
  obtain ⟨opens', k', wait', sim⟩ := twin.live x k wait
  have nonce : a.dg = [] → r.nonces h = .inl i := fun f => (first f).1 ▸ (e.tidy.own i ns q).1
  have law := (sim _ _ (Net.Exact.heard_alike net hN (fun e m => (opens' e m).1) a.dg r held (if p.dg.2 = [] then W.read π p (heard h r) else p.rest))).law
  have four : x ≠ some .four := fun q => by rcases (opens' _ q).1 with o | o | o <;> cases o
  have right := far_reply (loads := loads) (c := c) (n := 1) (lo := lo) hN s π { W with passed := ps } t a.dg r held far' wait' twin.party twin.digest
    twin.given four (lt.trans_le e.one) (fun x m => (net.source x m).choose_spec.2.dealing) nonce fun e' m => net.tag_iff.2 (opens' e' m).2
  obtain ⟨_, _, shape, ranks⟩ := net.order i p x k' far' wait'
  let p' : Moulin.Engine.Run (Far N h) :=
    { p with dg := named N h (r :: a.dg), rest := if p.dg.2 = [] then W.read π p (heard h r) else p.rest, given := 0 }
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ?_ ?_) (own_law _ (u.world.tape h) _ id
    (fun y w => let y := u.world.after h i (r :: a.dg) y; let k := (y.2.runs h)[i]?.bind echo
      (opens lo C s π w₀ ns (r :: a.dg) k ((z, g, f, v), t) w).bind fun o => lawWith (lower lo s π C) (do
        let t ← k.elim (pure 0) fun e => tags (near T F J (string s) w₀).tag l h e (r :: a.dg) o.1
        pure (y.1.map (⟨·, o.1, t⟩), u.put y.2 h i { l with listed := o.1 })) o.2)
    (fun y => let w := settled W i p' (NetBack.cut (rules N N (Net.rivals N h) 0 1) s p' y)
      lawWith (upper loads c h lo) (emit (far T loads F c J h (string s)) u' h i l ns (r :: a.dg) (watched h u'.world i (r :: a.dg) w.1 w.2))
      (z, g, state s π { w.2 with passed := ps } t)) (by rwa [PMF.map_id]) fun y m x w step => ?_)
  · simp only [near, NetBack.goes, wait, Option.elim_some, lawWith_sample_seq, settle_eq, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    exact (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (opens_eq ..)).trans (PMF.bind_bind ..))
  · simp only [far, Rounds.far, ne_eq, not_true_eq_false, if_false, LawfulMonad.bind_assoc, dg]
    rw [lawWith_seq, law_static, right]
    simp only [PMF.bind_map, PMF.map_comp, comp_def, lawWith_seq, law_watch hN, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    simp only [settled_passed]
    rfl
  by_cases same : NetBack.cut (rules N N (Net.rivals N h) 0 1) s p' y = y
  · obtain ⟨b₂, X, eq, x₂, read⟩ := (e.noted.2 i p far').2.reply hN far' twin.digest twin.party r nonce y W.tags
    have noted : Noted s π (f h) (settled W i p' (NetBack.cut (rules N N (Net.rivals N h) 0 1) s p' y)).2 :=
      (congrArg Prod.snd eq).symm ▸ e.noted.set far' x₂ read X
    simp only [same] at noted ⊢
    obtain ⟨a₂, a₂', st⟩ := own_step hN net run (.inr (by rw [wait]; rfl)) (List.suffix_cons ..) (Net.nonce_last twin.nonce nonce)
      (net.unused run nonce) (b := p') rfl twin.party rfl step (fun q => absurd q (List.cons_ne_nil _ _)) (Net.Exact.rises (shape _) ranks y m) F s π
    exact emit_own hN e new run st q q' first noted g v t
  have cut : NetBack.cut (rules N N (Net.rivals N h) 0 1) s p' y = .inl none := by
    rcases y with (_ | k) | y
    exacts [rfl, by rw [NetBack.cut] at same ⊢; split_ifs at same ⊢ with q; exacts [(same rfl).elim, rfl], (same rfl).elim]
  simp only [cut]
  refine of_right _ fun o m _ => .inl ?_
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
  rw [mem_lawWith_pure.1 m]
  refine ⟨e.went ▸ Option.not_isSome_iff_eq_none.1 fun p => ?_, ?_, fun y m => ?_⟩
  · obtain ⟨d, tag⟩ := e.ended (e.gone.trans p)
    obtain ⟨-, j, y, run', -, last⟩ := net.tagged _ d tag
    obtain rfl : j = i := by have := e.one; have := (List.getElem?_eq_some_iff.1 run').1; omega
    cases run.symm.trans run'
    cases wait.symm.trans (last rfl).2.2
  · simp only [watched, settled, Option.elim_none, Rounds.Front.put, Net.World.put, update_self, List.length_set, net.len.1]; omega
  · simp only [watched, settled, Option.elim_none, Rounds.Front.put, Net.World.put, update_self] at m
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem m
    have : j = i := by have := e.one; rw [List.length_set, net.len.1] at l; omega
    subst this
    rw [List.getElem_set_self]; exact ⟨rfl, rfl⟩
end Graupel.Adaptive.Keygen.RoundsBack.Native
