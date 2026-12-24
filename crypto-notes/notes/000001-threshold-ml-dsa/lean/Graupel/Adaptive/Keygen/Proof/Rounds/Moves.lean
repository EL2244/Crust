import Graupel.Adaptive.Keygen.Proof.Rounds.Steps
import Graupel.Adaptive.Keygen.Proof.Net.Moves
/-! # All rounds on real messages: each move keeps the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins Body lawD Quiet scene)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Linked Opens Transports named heard settled string task ahead code settle_eq party_inj)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  {s : Crs (Far N h)} {u u' : Front J} {τ : Net.Tosses N} {W : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h}
  (hN : N ≤ 128) (e : Fronts h u u' τ W b z) (new : b = false → ps = [])

theorem Tidy.still {w w₂ : World N} {L : ℕ → Line J} {τ₂} (tidy : Tidy h w L τ z) {i : ℕ} {a a₂ : Net.Run N} (run : (w.runs h)[i]? = some a)
    (runs : w₂.runs h = (w.runs h).set i a₂) (dg : a₂.dg = a.dg) (tags : w₂.tags = w.tags) (old : ∀ y v, τ y = some v → τ₂ y = some v) :
    Tidy h w₂ L τ₂ z := by
  have back {k : ℕ} {y} (q : (w₂.runs h)[k]? = some y) : ∃ y', (w.runs h)[k]? = some y' ∧ y.dg = y'.dg := by
    rw [runs] at q
    by_cases f : i = k
    · subst f
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1] at q; cases q
      exact ⟨a, run, dg⟩
    · exact ⟨y, (List.getElem?_set_ne f).symm.trans q, rfl⟩
  refine ⟨tidy.others, tidy.source, fun i ns q => by rw [runs, List.length_set]; exact tidy.own i ns q, fun k y r q m => ?_,
    fun k y ns e q m o => ?_, fun e d r m o k => ?_⟩
  · obtain ⟨y', q', f⟩ := back q; exact tidy.named k y' r q' (f ▸ m)
  · obtain ⟨y', q', f⟩ := back q
    simp only [World.Sent, tags, f]; exact tidy.vowed k y' ns e q' m o
  · obtain ⟨y, v, done⟩ := tidy.done e d r (tags ▸ m) o k; exact ⟨y, old _ _ v, done⟩
include e in
theorem Fronts.pot (t : Tidy h u.world (u.lines h) τ z') : Fronts h u u' τ W b z' := { e with tidy := t }
include e new in
theorem stay {α : Type} (a : α) : Both (T := T) (F := F) loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s) (pure (a, u)) (pure (a, u')) :=
  .pure fun _ _ k => ⟨rfl, _, _, _, _, _, e, new, k⟩
include hN e new
theorem start_own (tr : Transports) (l : (u.world.runs h).length < n) : let i := (u.world.runs h).length
    Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
      ((fun r => (r.1.isSome, u.put r.2 h i { u.lines h i with first := r.1.getD {} })) <$> (own T J F (string s)).begin h i (u.world.fresh h))
      ((fun r => (r.1.isSome, u'.put r.2 h i { u.lines h i with first := r.1.getD {} })) <$> (far T J loads F c h (string s)).begin h i (u'.world.fresh h)) := by
  rintro i _ _ ⟨v, t, g, rfl, rfl⟩
  have net := e.net
  let μ := (lawD false (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
    (ahead ((scene (rules N N (Net.rivals N h) 0 n) s (task _)).party h x).run).map (x, ·)
  have law : μ.map Prod.snd = ahead (code n s h) := by
    rw [code, Net.ahead_quiet_bind (Quiet.drawn (G := Far N h) h), PMF.map_bind]
    exact congrArg _ (funext fun x => (PMF.map_comp ..).trans (PMF.map_id _))
  have rise (y) (m : y ∈ μ.support) : Net.Rises (u.world.fresh h) i y.2 := by
    obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine Net.rises ((MoulinUnaided.EngineWire.shapes _ (rules N N (Net.rivals N h) 0 n) s _ h (fun t _ => Keygen.Program.fits _ t) Net.task_ok).1 x) ?_ y m'
    rintro e ⟨d, tag, r, last, named⟩
    obtain ⟨-, i, a, run, ⟨u, e⟩, -⟩ := net.tagged e d tag
    obtain ⟨_, _, -, -, twin⟩ := net.each i a run
    have := twin.nonce r (by rw [← e, List.getLast?_append, show d.getLast? = some r from last]; rfl)
    exact absurd (List.getElem?_eq_some_iff.1 run).1 (by rw [Sum.inl.inj (this.symm.trans named)]; exact lt_irrefl _)
  have run : ((u.world.fresh h).runs h)[i]? = some ⟨[], none, none⟩ := by simp [World.fresh, i]
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ?_ ?_) (own_law _ ((u.world.fresh h).tape h) μ Prod.snd
    (fun y _ => let r := (u.world.fresh h).after h i [] y
      .pure ((r.1.isSome, u.put r.2 h i { u.lines h i with first := r.1.getD {} }), v, Keygen.Whole.Start.merge t g, z))
    (fun y => let a := Net.opened (G := Far N h) h (task _) y.1; let x := settled { W with runs := W.runs ++ [a] } i a y.2
      let r := watched h (u'.world.fresh h) i [] x.1 x.2
      .pure ((r.1.isSome, u'.put r.2 h i { u.lines h i with first := r.1.getD {} }), z, g, state loads c n s { x.2 with passed := ps } b v t))
    (law ▸ (tr N _ n s h).1.law) fun y m x k step => Coupled.pure ?_)
  · simp only [PMF.bind_const]
    rw [lawWith_map]
    erw [lawWith_sample, Net.begin, settle_eq, PMF.map_comp, PMF.map_comp, Moulin.Engine.run_lift_bind]
    rfl
  · simp only [far, ne_eq, not_true_eq_false, if_false]
    rw [lawWith_map, lawWith_seq, law_static, remote_start hN s _ b v t (net.len.2 ▸ l)]
    simp only [μ, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, comp_def, law_watch hN, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y => ?_))
    rw [show W.runs.length = i from net.len.2]
    rcases y with (_ | _) | _ <;> rfl
  obtain ⟨a, a', st⟩ := own_step (d := []) hN (net.fresh_own y.1) run (.inl rfl) List.suffix_rfl nofun (fun e m => (net.tagged e _ m).1 rfl)
    (b := Net.opened (G := Far N h) h (task _) y.1) rfl rfl rfl
    step (fun _ => (tr N _ n s h).2 _ (law ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩)) (rise y m) F
  have quiet : echo a = none := by
    rcases q : echo a with _ | k
    exacts [rfl, absurd rfl (st.net.tagged k [] (by rw [st.tags, q]; exact List.mem_cons_self)).1]
  dsimp only
  rw [← st.same]
  refine ⟨rfl, _, _, _, _, _, e.own (w := u.world.fresh h) rfl (fun k y y' p p' ne => ?_) st _
    ((e.tidy.fresh _).still run st.runs.1 st.dg (by rw [st.tags, quiet]; rfl) st.old), new, v, t, g, rfl, rfl⟩
  simp only [World.fresh, update_self] at p p'
  have lt : k < i := by
    have := (List.getElem?_eq_some_iff.1 p).1
    simp only [List.length_append, List.length_singleton] at this; omega
  exact ⟨(List.getElem?_append_left lt).symm.trans p, (List.getElem?_append_left (net.len.1 ▸ lt)).symm.trans p'⟩
theorem goes_own {i : ℕ} {a a' : Net.Run N} {x k ns} (run : (u.world.runs h)[i]? = some a) (wait : a.wait = some (x, k)) (r : Heard N) (held : Cells)
    (q : (u.lines h i).nonces = some ns) {l : Line J} (q' : l.nonces = some ns) (first : a.dg = [] → r.nonces = ns ∧ r.aux h = (u.lines h i).listed)
    (dg : a'.dg = a.dg) (y') : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
      ((own T J F (string s)).goes h i r ⟨r.body, held, 0, (x.filter Opens).elim (0, 0, 1, 0) fun e => Net.coins (W.coin e (named N h a.dg)), 0, none⟩ a u.world >>=
        emit (own T J F (string s)) u h i l ns (r :: a.dg))
      ((far T J loads F c h (string s)).goes h i r ⟨r.body, held, 0, y', 0, none⟩ a' u'.world >>= emit (far T J loads F c h (string s)) u' h i l ns (r :: a.dg)) := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have net := e.net
  obtain ⟨_, p, -, far', twin⟩ := net.each i a run
  obtain ⟨opens', k', wait', sim⟩ := twin.live x k wait
  have nonce : a.dg = [] → r.nonces h = .inl i := fun f => (first f).1 ▸ (e.tidy.own i ns q).1
  have law := (sim _ _ (Net.replies hN net (fun e m => (opens' e m).1) a.dg r held (if p.dg.2 = [] then none else p.rest))).law
  have four : x ≠ some .four := fun q => by rcases (opens' _ q).1 with o | o | o <;> cases o
  have right := remote_reply (loads := loads) (c := c) (n := n) hN s { W with passed := ps } b v t a.dg r held far' wait' twin.party twin.digest
    twin.given four (fun x m => (net.source x m).choose_spec.2.dealing) nonce fun e' m => net.tag_iff.2 (opens' e' m).2
  obtain ⟨_, _, shape, ranks⟩ := net.order i p x k' far' wait'
  let p' : Moulin.Engine.Run (Far N h) := { p with dg := named N h (r :: a.dg), rest := if p.dg.2 = [] then none else p.rest, given := 0 }
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ?_ ?_) (own_law _ (u.world.tape h) _ id
    (fun y w => let y := u.world.after h i (r :: a.dg) y; let k := (y.2.runs h)[i]?.bind echo
      (opens loads c (string s) ns (r :: a.dg) k (v, Keygen.Whole.Start.merge t g, z) w).bind fun o => lawWith (lower T J loads F c h) (do
        let t ← k.elim (pure 0) fun e => tags (own T J F (string s)).tag l h e (r :: a.dg) o.1
        pure (y.1.map (⟨·, o.1, t⟩), u.put y.2 h i { l with listed := o.1 })) o.2)
    (fun y => let w := settled W i p' y; lawWith (upper T J loads F c n h) (emit (far T J loads F c h (string s)) u' h i l ns (r :: a.dg) (watched h u'.world i (r :: a.dg) w.1 w.2))
      (z, g, state loads c n s { w.2 with passed := ps } b v t)) (by rwa [PMF.map_id]) fun y m x w step => ?_)
  · simp only [own, Net.goes, wait, Option.elim_some, lawWith_sample_seq, settle_eq, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    exact (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (opens_eq ..)).trans (PMF.bind_bind ..))
  · simp only [far, ne_eq, not_true_eq_false, if_false, LawfulMonad.bind_assoc, dg]
    rw [lawWith_seq, law_static, right]
    simp only [PMF.bind_map, PMF.map_comp, comp_def, lawWith_seq, law_watch hN, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    rcases y with (_ | _) | _ <;> rfl
  obtain ⟨a₂, a₂', st⟩ := own_step hN net run (.inr (by rw [wait]; rfl)) (List.suffix_cons ..) (Net.nonce_last twin.nonce nonce)
    (net.unused run nonce) (b := p') rfl twin.party rfl step (fun q => absurd q (List.cons_ne_nil _ _)) (Net.rises (shape _) ranks y m) F
  exact emit_own hN e new run st q q' first v t g
theorem pass_own {i : ℕ} {a : Net.Run N} {k k'} (run : (u.world.runs h)[i]? = some a) (kept : a.kept = some k) (tag : (h, .final, a.dg) ∈ u.world.tags)
    (fresh : ¬ (u.went h.party).isSome) (y : Line J × Net.Digest N) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
      ((fun _ => (true, { u with went := update u.went h.party (some y) })) <$> (own T J F (string s)).enter h i k)
      ((fun _ => (true, ⟨u'.world, u.lines, update u.went h.party (some y)⟩)) <$> (far T J loads F c h (string s)).enter h i k') := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have net := e.net
  obtain rfl : b = false := e.gone.trans (Bool.eq_false_iff.2 fresh)
  obtain rfl := new rfl
  obtain ⟨_, p, -, far', twin⟩ := net.each i a run
  have three := (Net.first_of (p := fun x => x.party = h ∧ x.dg = named N h a.dg) far' (decide_eq_true ⟨twin.party, twin.digest⟩) fun j x q f => by
    obtain ⟨y, q'⟩ := net.up net.len.2 q
    obtain ⟨_, _, -, same, t⟩ := net.each j y q'
    cases q.symm.trans same
    exact net.index q' run (net.tagged _ _ tag).1 (Net.named_injective (t.digest.symm.trans (of_decide_eq_true f).2) ▸ List.suffix_rfl)
      List.suffix_rfl).1
  have ended := twin.kept k kept
  rcases kept' : p.kept with _ | k₂ <;> rw [kept'] at ended
  · exact ended.elim
  obtain ⟨out, o⟩ := Option.isSome_iff_exists.1 ended.2.2
  have right := remote_pass (loads := loads) (c := c) (n := n) hN s { W with passed := [] } v t a.dg far' three twin.party twin.digest kept'
    (ended.2.1.symm.trans o) rfl (net.tag_iff.2 tag)
  have left : lawWith (lower T J loads F c h) ((own T J F (string s)).enter h i k) (v, Keygen.Whole.Start.merge t g, z) = .pure ((),
      (true, update v.2.1 h.party { v.2.1 h.party with held := rows (string s) h k, round := 22 }, v.2.2), Keygen.Whole.Start.merge t g, z) := by
    refine (lawWith_call ..).trans ((congrArg (PMF.map _ <| lawWith _ · _) (if_pos rfl)).trans ?_)
    exact PMF.pure_map ..
  have right' : lawWith (upper T J loads F c n h) ((far T J loads F c h (string s)).enter h i k') (z, g, state loads c n s { W with passed := [] } false v t) =
      .pure ((), z, g, state loads c n s { W with passed := [i] } true
        (true, update v.2.1 h.party { v.2.1 h.party with held := rows (string s) h k, round := 22 }, v.2.2) t) := by
    refine (congrArg (lawWith _ · _) (if_neg fun q => q rfl)).trans ((lawWith_map ..).trans ((congrArg (PMF.map _) ((law_static ..).trans
      ((congrArg (PMF.map _) right).trans (PMF.pure_map ..)))).trans ((PMF.pure_map ..).trans ?_)))
    simp only [rows, o, Option.elim_some, ended.1]
    rfl
  rw [lawWith_map, lawWith_map, left, right', PMF.pure_map, PMF.pure_map]
  exact Coupled.pure ⟨rfl, τ, W, [i], true, z, ⟨rfl, rfl, net, e.kept, e.tidy, by simp⟩, nofun, _, t, g, rfl, rfl⟩
end Graupel.Adaptive.Keygen.Rounds
