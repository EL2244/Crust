import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.WorldSteps
/-! # The scheme's game is the machines over keys and oracles, around the outer layer

At a fixed table the outer layer forms the processes of a machine that falls, since the steps are functions of the inputs. The service refuses nothing,
since a fallen machine takes no step and a process reads seeds on the source of its draw. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (avg_swap mean_sample mean_ret serve_plain serve_bind' serve_nest via_call')
open MoulinMajority.Threshold (serve_map' via_serve')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}

/-! ## The outer layer -/
/-- A program with no private oracle. -/
def unaided {Q : Type} {R : Q → Type} (p : Prog (Q ⊕ Empty) (Two R Nothing) α) : Prog Q R α := p.via fun | .inl x => call x | .inr e => e.elim
theorem aside_unaided {Q : Type} {R : Q → Type} (ν) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) : aside ν p = unaided p := by
  have : ∀ t, Prod.fst <$> p.serve (Common.keeps ν) t = unaided p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      rcases x with x | e
      exacts [congrArg (Prog.ask x) (funext ih), e.elim]
  exact this _
/-- The steps that the outer layer has noted. -/
abbrev Inputs (G : Setup) (V : Type) := List (Party G × (Command (types G V) ⊕ Order G V))
def replaying (x : Threshold.Move (layered D)) (n : Inputs G V) : Prog (Threshold.Move (layered D)) Threshold.Move.Reply (x.Reply × Inputs G V) :=
  unaided ((replayer D Unit).host x n)
theorem replay_run (A i) : (replayer D α).run A i = Prod.fst <$> (A i).serve replaying [] := by
  exact (aside_unaided ..).trans ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))
theorem replay_on {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Start D × τ))
    (h : (x : Threshold.Move (layered D)) → τ → Prog Z W (x.Reply × τ)) (l : α → τ → Prog Z W Bool) (A) :
    (Game.on ν f h l).chance ((replayer D α).run A) =
      (Game.on ν ((fun y => (y.1, [], y.2)) <$> f) (Law.nest replaying h) fun a s => l a s.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [replay_run, serve_map', serve_nest, Functor.map_map, bind_map_left]
abbrev Table (G : Setup) := (z : Oracle G) → Oracle.Ans G z
/-- One step of machine i with the store s, at the table g. -/
def Desk.after (g : Table G) (D : Form G V) (i : Party G) (s : Store G) (d : Desk G V) (x : Command (types G V) ⊕ Order G V) : Said G × Desk G V :=
  eval g ((d.step i D s.1 x).via (Want.real i s.2.1 s.2.2))
theorem fixed_step (g : Table G) (i : Party G) (s : Store G) (d : Desk G V) (x) :
    fixed g ((d.step i D s.1 x).via (Want.real i s.2.1 s.2.2)) = .pure (d.after g D i s x) :=
  fixed_eval g (noDraw_via (noDraw_desk D d x) (noDraw_real _ _))
/-- The processes after the inputs l, newest first. -/
def redone (g : Table G) (D : Form G V) (i : Party G) (s : Store G) : List (Command (types G V) ⊕ Order G V) → Desk G V
  | [] => {}
  | x :: l => ((redone g D i s l).after g D i s x).2
theorem serve_oracles (t : Seats D × Vault G) (p : Prog (Oracle G) (Oracle.Ans G) α) :
    (unaided (p.via fun z => (.ask (.inl (.oracle z)) .ret : Played D _))).serve (Law.nest moving' withKeys) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => rcases z with z | z <;> exact congrArg (Prog.ask _) (funext ih)
theorem mean_redo (g : Table G) (t : Seats D × Vault G) (i s l F) :
    avg (fixed g ((unaided (redo D i s l)).serve (Law.nest moving' withKeys) t)) F = F (redone g D i s l, t) := by
  induction l generalizing F with
  | nil => exact avg_pure ..
  | cons x l ih =>
    rw [redo, unaided, Hop.via_bind, serve_bind', Sessions.mean_bind, ← unaided, ih, Hop.via_map, serve_map', ← unaided, serve_oracles, Sessions.mean_map, Sessions.mean_map, fixed_step]
    exact avg_pure ..

/-! ## The service -/
theorem serve_wants {K : Vault G} {i : Party G} {p : Steps G α} {P} (h : Tidy (fun w => ¬ K.Refuses i w ∧ K.noted i w = K) P p) :
    (p.via fun w => (.ask (.want i w) .ret : Serving G _)).serve withKeys K = (·, K) <$> p.via (Want.real i (K.ring i).1 (K.ring i).2) := by
  induction h with
  | ret => rfl
  | @ask x k u _ ih =>
    show withKeys (.want i x) K >>= _ = _ <$> (Want.real i _ _ x >>= _)
    rw [withKeys, if_neg u.1, u.2, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem serve_desk {K : Vault G} {i : Party G} {d : Desk G V} (hi : i ∉ K.fallen) (h : d.All fun _ u => (i, u) ∈ K.sources) (l x) :
    ∃ K' : Vault G, K'.keys = K.keys ∧ K'.fallen = K.fallen ∧ K.sources ⊆ K'.sources ∧
      (∀ p t s parts, x = .inr (.start p t s parts) → d.procs p = none ∧ Admits i l t ∧ D.wire.task (l.map (·.2.1)) parts = some t → (i, s) ∈ K'.sources) ∧
      ((d.step i D l x).via fun w => (.ask (.want i w) .ret : Serving G _)).serve withKeys K =
        (·, K') <$> (d.step i D l x).via (Want.real i (K.ring i).1 (K.ring i).2) := by
  by_cases c : ∃ p t s parts, x = .inr (.start p t s parts)
  · obtain ⟨p, t, s, parts, rfl⟩ := c
    rw [Desk.step]; split_ifs with c
    · refine ⟨K.noted i (.nonce s), rfl, rfl, fun _ m => .tail _ m, fun _ _ _ _ e _ => by cases e; exact .head _, ?_⟩
      show withKeys (.want i (.nonce s)) K >>= _ = _ <$> (Want.real i _ _ (.nonce s) >>= _)
      rw [withKeys, if_neg fun u => u.elim hi nofun, bind_map_left, _root_.map_bind]; rfl
    · exact ⟨K, rfl, rfl, fun _ m => m, fun _ _ _ _ e u => by cases e; exact (c u).elim, rfl⟩
  · refine ⟨K, rfl, rfl, fun _ m => m, fun _ _ _ _ e => (c ⟨_, _, _, _, e⟩).elim,
      serve_wants ((tidy_desk D h x fun _ _ _ _ e => (c ⟨_, _, _, _, e⟩).elim).mono (fun w u => ?_) fun _ u => u)⟩
    obtain ⟨_, u, m, v⟩ := u.resolve_left c
    refine ⟨fun r => r.elim hi fun ⟨s, th, e, n⟩ => ?_, ?_⟩
    · subst e; exact n (v ▸ m)
    · cases w <;> first | rfl | exact v.elim
theorem serve_falls (l : List (Party G)) (K : Vault G) : ∃ K' : Vault G, (K'.keys = K.keys ∧ ∀ i, i ∈ K'.fallen ↔ i ∈ K.fallen ∨ i ∈ l) ∧
    Prog.serve withKeys (l.mapM fun i => (.ask (.fall i) fun k => .ret (i, k) : Serving G (Party G × (Party G → Dig) × Dig))) K =
      pure (l.map fun i => (i, K.ring i), K') := by
  induction l generalizing K with
  | nil => exact ⟨K, ⟨rfl, by simp⟩, rfl⟩
  | cons j l ih =>
    obtain ⟨K', ⟨k, f⟩, e⟩ := ih (if j ∈ K.fallen then K else { K with fallen := K.fallen ++ [j] })
    have r : Vault.ring (if j ∈ K.fallen then K else { K with fallen := K.fallen ++ [j] }) = K.ring := by split_ifs <;> rfl
    refine ⟨K', ⟨k.trans (by split_ifs <;> rfl), fun i => (f i).trans ?_⟩, ?_⟩
    · split_ifs with c
      · exact ⟨fun u => u.imp_right (.tail _), fun u => u.elim .inl fun m => (List.mem_cons.1 m).elim (fun e => .inl (e ▸ c)) .inr⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    · rw [List.mapM_cons]
      show Prog.serve withKeys (List.mapM _ l >>= _) _ = _
      rw [serve_bind', e, r]; rfl
theorem lookup_map {γ : Type} (f : Party G → γ) (l : List (Party G)) (i) : (l.map fun j => (j, f j)).lookup i = if i ∈ l then some (f i) else none := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases c : i = j
    · simp [c]
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne c, ih]; simp [c]

/-! ## The simulation -/
/-- The state of the scheme's game, beside the notes of the outer layer, the machines and the keys. -/
structure Mirrors (g : Table G) (c : Config (layered D)) (n : Inputs G V) (s : Seats D) (K : Vault G) : Prop where
  log : c.log = s.log
  pub : s.log.pub.1 = s.recs.map (·.2.1)
  fallen : ∀ i, i ∈ K.fallen ↔ s.log.Corrupt i
  state : ∀ i, ¬ s.log.Corrupt i → c.state i = ((mine s.recs i, K.ring i), s.desk i)
  drawn : ∀ i, ¬ s.log.Corrupt i → (s.desk i).All fun _ u => (i, u) ∈ K.sources
  redo : ∀ i, ¬ s.log.Corrupt i → s.desk i = redone g D i (mine s.recs i, K.ring i) ((n.filter (·.1 = i)).map (·.2))
theorem opens_by {fin : α → Seats D → X Bool} (win : Goal (layered D) α)
    (same : ∀ g f c n s K, Mirrors g c n s K → fixed g ((fun b => decide b) <$> win f c) true ≤ fixed g (lifted (fin f s)) true) (A) :
    chance D win A ≤ (keyed G).chance ((worldBy D fin).run ((replayer D α).run A)) := by
  have := countable_oracle (G := G)
  rw [adv_eq' win A, keyed, world_on', replay_on]
  refine on_le _ (fun g c s => Mirrors g c s.1 s.2.1 s.2.2) (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · choose felled hf hs using serve_falls (G := G)
    have (K : Vault G) : (opening' D).serve withKeys K = lifted (D.driver.serve Stand.answer .init) >>= fun y => pure (let l := y.2.s.stored.filter (y.1.2 ·.2.1)
        (((l.map (·.2.1), y.1.1), fun i => if i ∈ y.2.falls then some ((l.map fun y => (y.1, y.2.1, 0), K.ring i), {}) else none),
        ⟨⟨(l.map (·.2.1), y.1.1), y.2.falls.map .corrupt⟩, l, fun _ => {}⟩), felled y.2.falls K) := by
      rw [opening', serve_bind', serve_aside, bind_map_left]
      refine congrArg _ (funext fun y => (Law.serve_bind ..).trans ?_)
      rw [hs]
      refine congrArg (fun u => Prog.ret (((_, u), _), _)) (funext fun i => ?_)
      rw [lookup_map]; split_ifs <;> rfl
    simp only [this, start', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    rw [avg_swap]
    refine avg_le_avg fun K _ => ?_
    rw [avg_swap]
    refine avg_le_avg fun H _ => avg_le_avg fun y _ => ?_
    have bad (i) (pub) : Log.Corrupt (S := layered D) ⟨pub, y.2.falls.map .corrupt⟩ i ↔ i ∈ y.2.falls :=
      ⟨fun m => by obtain ⟨j, m, e⟩ := List.mem_map.1 m; cases e; exact m, fun m => List.mem_map.2 ⟨i, m, rfl⟩⟩
    refine (congrArg (fun u => F ((_, u), _)) (funext fun i => ?_)).trans_le (h _ _ _ ⟨rfl, rfl, fun i => ?_, fun i u => ?_, fun _ _ _ _ m => ?_, fun _ _ => rfl⟩)
    · split_ifs <;> rfl
    · rw [(hf ..).2, bad]; exact or_iff_right List.not_mem_nil
    · simp only [if_neg fun m => u ((bad i _).2 m), Vault.ring, (hf ..).1]
    · cases m
  · obtain ⟨w, st, C⟩ := c
    obtain ⟨n, ⟨w', l, d⟩, K⟩ := s
    obtain rfl : w = w' := e.log
    replace e : Mirrors g ⟨w, st, C⟩ n ⟨w, l, d⟩ K := e
    have stay {r} : avg (PMF.pure (r, (⟨w, st, C⟩ : Config (layered D)))) F ≤ avg (PMF.pure (r, n, (⟨w, l, d⟩ : Seats D), K)) F' :=
      (avg_pure ..).trans_le ((h _ _ _ e).trans_eq (avg_pure ..).symm)
    cases x with
    | oracle z => rcases z with z | z <;> exact stay
    | ideal _ x => exact x.elim
    | corrupt i =>
      by_cases u : w.Corrupt i
      · rw [Model.answer, if_neg fun v => v.2 u]
        show _ ≤ avg (fixed g (_ <$> (Law.nest moving' withKeys (.corrupt i) _ >>= _))) F'
        rw [Law.nest, moving', if_pos u]; exact stay
      · rw [Model.answer, if_pos ⟨trivial, u⟩]
        show _ ≤ avg (fixed g (_ <$> (Law.nest moving' withKeys (.corrupt i) _ >>= _))) F'
        rw [Law.nest, moving', if_neg u]
        show _ ≤ avg (fixed g (_ <$> Prog.serve _ (unaided (_ <$> redo D i (mine l i, K.ring i) _)) (_, if i ∈ K.fallen then K else _))) F'
        rw [if_neg fun m => u ((e.fallen i).1 m), unaided, Hop.via_map, serve_map', ← unaided, Sessions.mean_map, Sessions.mean_map, mean_redo]
        have now (j) : (w.add (.corrupt i)).Corrupt j ↔ j = i ∨ w.Corrupt j := List.mem_cons.trans (or_congr_left ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩)
        refine (avg_pure ..).trans_le ((congrArg (fun u => F (some u, _)) ((e.state i u).trans (congrArg _ (e.redo i u)))).trans_le
          (h _ _ _ ⟨rfl, e.pub, fun j => ?_, fun j v => e.state j fun m => v ((now j).2 (.inr m)), fun j v => e.drawn j fun m => v ((now j).2 (.inr m)), fun j v => ?_⟩))
        · rw [now, ← e.fallen]; simp [or_comm]
        · rw [now, not_or] at v
          refine (e.redo j v.2).trans (congrArg (fun m => redone g D j _ (List.map _ m)) ?_)
          rw [List.filter_filter]; exact List.filter_congr fun y _ => by by_cases c : y.1 = j <;> simp [c, v.1]
    | step i run x =>
      show _ ≤ avg (fixed g (_ <$> (Law.nest moving' withKeys (.step i run x) _ >>= _))) F'
      rw [Model.answer, Law.nest, moving']
      by_cases u : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; exact stay
      rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      obtain ⟨K', keys, fell, more, new, this⟩ := serve_desk (D := D) (fun m => u.1 ((e.fallen i).1 m)) (e.drawn i u.1) (mine l i) x
      have ring : K'.ring = K.ring := by unfold Vault.ring; rw [keys]
      have here : st i = ((mine l i, K.ring i), d i) := e.state i u.1
      show avg (fixed g (Prog.serve _ (onOracles (_ <$> Prog.via _ (Desk.step i D (st i).1.1 (st i).2 x))) C >>= _)) F ≤
        avg (fixed g (_ <$> ((_ <$> Prog.serve withKeys (_ <$> _) K) >>= _))) F'
      rw [serve_map', this, onOracles, via_serve']
      erw [serve_plain (fun x => call x)]
      simp only [Sessions.mean_map, Sessions.mean_bind, via_call', here]
      rw [fixed_step g i (mine l i, K.ring i), avg_pure, avg_pure]
      have now (j y) : (w.add (.step i run x y [])).Corrupt j ↔ w.Corrupt j := List.mem_cons.trans (or_iff_right nofun)
      refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      refine h _ _ _ ⟨rfl, e.pub, fun j => ?_, fun j v => ?_, fun j v => ?_, fun j v => ?_⟩
      · rw [now, ← e.fallen, fell]
      · rw [ring]
        by_cases c : j = i
        · subst c; simp only [update_self]
        · simp only [update_of_ne c]; exact (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c _ _).trans (e.state j fun m => v ((now ..).2 m))
      · by_cases c : j = i
        · subst c; simp only [update_self]
          rw [Desk.after, eval_via]
          exact ((tidy_desk D (P := fun _ u => (j, u) ∈ K'.sources) (fun p a m => more (e.drawn j u.1 p a m)) x new).eval _).1
        · simp only [update_of_ne c]; exact fun p a m => more (e.drawn j (fun m => v ((now ..).2 m)) p a m)
      · rw [ring]
        by_cases c : j = i
        · subst c; simp only [update_self, Option.isSome_some, if_true, List.filter_cons, decide_true, List.map_cons, redone, ← e.redo j u.1]
        · simp only [update_of_ne c, Option.isSome_some, if_true, List.filter_cons, decide_eq_true_eq, if_neg (Ne.symm c)]
          exact e.redo j fun m => v ((now ..).2 m)
  · rw [serve_aside, bind_map_left]
    exact (same g f c _ _ _ e).trans_eq (congrArg (fun p => fixed g p true) (bind_pure _).symm)

/-! ## The two goals -/
theorem of_mine {l : Shares G} {i : Party G} {y} (m : y ∈ mine l i) (e : y.1 = i) : y ∈ l := by
  obtain ⟨x, m, rfl⟩ := List.mem_map.1 m
  by_cases c : x.1 = i
  · rwa [if_pos c]
  · rw [if_neg c] at e; exact (c e).elim
variable {g : Table G} {c : Config (layered D)} {n : Inputs G V} {s : Seats D} {K : Vault G}
theorem Mirrors.holds (e : Mirrors g c n s K) {no P} (h : Holds c no P) : ∃ y ∈ s.recs[no]?, ¬ s.log.Corrupt y.1 ∧ P y.2.2 := by
  obtain ⟨i, u, y, m, ey, p⟩ := h
  rw [e.log] at u
  rw [e.state i u, mine, Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at m
  obtain ⟨x, m, rfl⟩ := m
  by_cases v : x.1 = i
  · rw [if_pos v] at p; exact ⟨x, m, v ▸ u, p⟩
  · rw [if_neg v] at ey; exact (v ey).elim
theorem Mirrors.judged (e : Mirrors g c n s K) (f) :
    fixed g ((fun b => decide b) <$> (do pure ((← forges f c) ∧ Budget c.log ∧ Fed c.log))) true ≤ fixed g (lifted (judged' f s)) true := by
  show fixed g (_ <$> ((lifted _ >>= _) >>= _)) true ≤ _
  simp only [judged', lifted, Hop.via_bind, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, Hop.via_pure, fixed_bind, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun A => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun ⟨⟨hv, hp, h, i, u, y, m, ey, k⟩, b⟩ => ?_))
  rw [← e.log]
  refine ⟨hv, hp, h, b, y, ?_, ey ▸ u, k⟩
  rw [e.state i (e.log ▸ u)] at m; exact of_mine m ey
theorem Mirrors.sighted (e : Mirrors g c n s K) (a : Guess) :
    fixed g ((fun b => decide b) <$> (do pure ((← found a c) ∧ Budget c.log ∧ Fed c.log))) true ≤ fixed g (lifted (sighted a s)) true := by
  cases a with
  | key no x =>
    simp only [found, OnBytes.sighted, e.log, e.pub, List.getElem?_map]
    cases h : s.recs[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some y => exact pure_le fun u => let ⟨z, m, v, _⟩ := e.holds u.1.2; ⟨u.1.1, by rw [h] at m; cases m; exact v, u.2⟩
  | modP no x => exact pure_le fun u => ⟨e.holds u.1, e.log ▸ u.2⟩
  | modQ no x => exact pure_le fun u => ⟨e.holds u.1, e.log ▸ u.2⟩
theorem opens : Opens := fun _ _ _ =>
  ⟨fun A => opens_by _ (fun _ f _ _ _ _ e => e.judged f) A, fun A => opens_by _ (fun _ a _ _ _ _ e => e.sighted a) A⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
