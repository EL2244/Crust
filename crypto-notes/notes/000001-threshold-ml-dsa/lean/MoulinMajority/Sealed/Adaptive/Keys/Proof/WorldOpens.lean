import MoulinMajority.Sealed.Adaptive.Keys.Proof.World
import MoulinMajority.Sealed.Adaptive.Keys.Proof.NodesSource
import MoulinMajority.Sealed.Adaptive.Proof.WorldOpens
/-! # The scheme's game is the machines over keys, purses and oracles, around the outer layer

At a fixed table the outer layer forms the state of a machine that falls, since the steps are functions of the inputs. The service refuses nothing,
since a fallen machine takes no step and a process reads its secret on the source of its draw. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (avg_swap mean_sample mean_ret serve_plain serve_bind' serve_nest via_call')
open MoulinMajority.Threshold (serve_map' via_serve')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G}

/-! ## The outer layer -/
/-- The steps that the outer layer has noted. -/
abbrev Inputs (G : Setup) := List (Party G × (Command (types G Unit) ⊕ Order G))
def replaying (x : Threshold.Move (layered W)) (n : Inputs G) : Prog (Threshold.Move (layered W)) Threshold.Move.Reply (x.Reply × Inputs G) :=
  unaided ((replayer W Unit).host x n)
theorem replay_run (A i) : (replayer W α).run A i = Prod.fst <$> (A i).serve replaying [] := by
  exact (aside_unaided ..).trans ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))
theorem replay_on {Z τ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (Start W × τ))
    (h : (x : Threshold.Move (layered W)) → τ → Prog Z V (x.Reply × τ)) (l : α → τ → Prog Z V Bool) (A) :
    (Game.on ν f h l).chance ((replayer W α).run A) =
      (Game.on ν ((fun y => (y.1, [], y.2)) <$> f) (Law.nest replaying h) fun a s => l a s.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [replay_run, serve_map', serve_nest, Functor.map_map, bind_map_left]
abbrev Table (G : Setup) := (z : Oracle G) → Oracle.Ans G z
theorem noDraw_keyOf (i : Party G) (spare j h) : NoDraw (keyOf W i spare j h) := by
  cases h
  exacts [trivial, fun _ _ _ _ => trivial]
theorem noDraw_real' (i : Party G) (spare hedge) (x : Wish G) : NoDraw (x.real W i spare hedge) := by
  cases x with
  | old κ x =>
    exact Hop.noDraw_bind (noDraw_mapM (fun _ => Hop.noDraw_map _ (noDraw_keyOf ..)) _) fun _ => noDraw_via (noDraw_real ..) fun _ => by exact fun _ => trivial
  | cts => exact fun _ => trivial
  | send => exact fun _ _ _ _ => trivial
  | flow _ _ _ out => exact Hop.noDraw_bind (noDraw_keyOf ..) fun _ _ => by cases out <;> exact fun _ => trivial
  | wide => exact fun _ _ _ _ => trivial
theorem noDraw_use (i : Party G) (x b) : NoDraw (Purse.use W i x b) := by
  rcases x with _ | _ | _
  exacts [fun _ => trivial, trivial, trivial]
theorem noDraw_running (i : Party G) (s x) : NoDraw (running W i s x) :=
  Hop.noDraw_map _ (noDraw_serve (noDraw_via (still_desk ..).1 (noDraw_real' _ _ _)) (noDraw_use i) _)
/-- The state after the inputs l, newest first, from the store s. -/
def redone (g : Table G) (W : Gear G) (i : Party G) (s : Store G) : List (Command (types G Unit) ⊕ Order G) → Store G × Desk G
  | [] => (s, {})
  | x :: l => (eval g (running W i (redone g W i s l) x)).2
abbrev Purses (G : Setup) := Vault G × (Party G → Purse G)
theorem serve_oracles (t : Seats W × Purses G) (p : Prog (Oracle G) (Oracle.Ans G) α) :
    (unaided (p.via fun z => (.ask (.inl (.oracle z)) .ret : Prog (Threshold.Move (layered W) ⊕ Empty) (Two Threshold.Move.Reply Nothing) _))).serve
      (Law.nest moving' (withKeys W)) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => rcases z with (z | z) | z <;> exact congrArg (Prog.ask _) (funext ih)
theorem mean_redo (g : Table G) (t : Seats W × Purses G) (i s l F) :
    avg (fixed g ((unaided (redo W i s l)).serve (Law.nest moving' (withKeys W)) t)) F = F (redone g W i s l, t) := by
  induction l generalizing F with
  | nil => exact avg_pure ..
  | cons x l ih =>
    rw [redo, unaided, Hop.via_bind, serve_bind', Sessions.mean_bind, ← unaided, ih, Hop.via_map, serve_map', ← unaided, serve_oracles, Sessions.mean_map,
      Sessions.mean_map, fixed_eval g (noDraw_running ..)]
    exact avg_pure ..

/-! ## The service -/
theorem noting_keys (k : Vault G) (i) (x : Wish G) : (noting k i x).ring = k.ring := by
  rcases x with ⟨_, x⟩ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
/-- At a fixed table the service gives what the machine computes, and the result meets Q with the vault at the end. -/
theorem Obeys.keyed (g : Table G) {i : Party G} {Q : α → Vault G → Prop} {p : Acts G α} {K : Vault G} (h : Obeys i Q p K) (hi : i ∉ K.fallen) (u : Party G → Purse G) :
    let y := eval g ((p.via (Wish.real W i (K.ring i).1 (K.ring i).2)).serve (Purse.use W i) (u i))
    ∃ K', Q y.1 K' ∧ fixed g ((p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (withKeys W) (K, u)) = .pure (y.1, K', update u i y.2) := by
  induction p generalizing K u with
  | ret a => exact ⟨K, h, congrArg (fun v => PMF.pure (a, K, v)) (update_eq_self ..).symm⟩
  | draw => exact h.elim
  | ask x f ih =>
    let r := eval g ((x.real W i (K.ring i).1 (K.ring i).2).serve (Purse.use W i) (u i))
    have fell : (noting K i x).fallen = K.fallen := noting_fallen x
    obtain ⟨K', q, e⟩ := ih r.1 (h.2 _) (fell ▸ hi) (update u i r.2)
    have one : fixed g (withKeys W (.wish i x) (K, u)) = .pure (r.1, noting K i x, update u i r.2) := by
      rw [withKeys, if_neg fun v => hi (h.1 v), fixed_map, fixed_eval g (noDraw_serve (noDraw_real' ..) (noDraw_use i) _), PMF.pure_map]
      cases x <;> rfl
    rw [noting_keys, update_self, update_idem] at e
    rw [noting_keys, update_self] at q
    have two : eval g (((Prog.ask x f).via (Wish.real W i (K.ring i).1 (K.ring i).2)).serve (Purse.use W i) (u i)) =
        eval g (((f r.1).via (Wish.real W i (K.ring i).1 (K.ring i).2)).serve (Purse.use W i) r.2) := by
      show eval g (Prog.serve _ (Wish.real W i _ _ x >>= _) (u i)) = _
      rw [serve_bind', eval_bind]
    rw [two]
    refine ⟨K', q, ?_⟩
    show fixed g (withKeys W (.wish i x) (K, u) >>= _) = _
    rw [fixed_bind, one, PMF.pure_bind]; exact e
/-- A step keeps the seed and the public keys. -/
theorem use_keeps (g : Table G) (i : Party G) (p : Real G α) (b : Purse G) :
    ({ (eval g (p.serve (Purse.use W i) b)).2 with made := [] } : Purse G) = { b with made := [] } := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact ih _ b
  | ask x k ih => erw [eval_bind]; rw [ih]; rcases x with _ | _ | _ <;> rfl
theorem serve_link (bad) (i : Party G) (p : Prog (Oracle G) (Oracle.Ans G) α) (z) : (onOracles p).serve ((layered W).link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

/-! ## The simulation -/
/-- The state of the scheme's game, beside the notes of the outer layer, the machines, the keys and the purses. -/
structure Mirrors (g : Table G) (c : Config (layered W)) (n : Inputs G) (s : Seats W) (K : Purses G) : Prop where
  log : c.log = s.log
  shared : ∀ j, c.shared j = (K.2 j).pk j
  fallen : ∀ i, i ∈ K.1.fallen ↔ s.log.Corrupt i
  state : ∀ i, ¬ s.log.Corrupt i → c.state i = ((K.1.ring i, K.2 i), s.desk i)
  drawn : ∀ i, ¬ s.log.Corrupt i → (s.desk i).Drew i K.1
  redo : ∀ i, ¬ s.log.Corrupt i → ((K.1.ring i, K.2 i), s.desk i) = redone g W i (K.1.ring i, { K.2 i with made := [] }) ((n.filter (·.1 = i)).map (·.2))
theorem opens_by {fin : α → Seats W → X Bool} (win : Goal (layered W) α)
    (same : ∀ g f c n s K, Mirrors g c n s K → fixed g ((fun b => decide b) <$> win f c) true ≤ fixed g (lifted (fin f s)) true) (A) :
    chance W win A ≤ (keyed W).chance ((worldBy W fin).run ((replayer W α).run A)) := by
  have := countable_oracle (G := G)
  rw [adv_eq' win A, keyed, world_on, replay_on]
  refine on_le _ (fun g c s => Mirrors g c s.1 s.2.1 s.2.2) (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · simp only [start', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    exact avg_le_avg fun k _ => avg_le_avg fun H _ => avg_le_avg fun x _ => h _ _ ([], (opened W).2, { keys := (k, H) }, fun i => { seed := x i, pk := publicKeys W x })
      ⟨rfl, fun _ => rfl, fun _ => ⟨nofun, nofun⟩, fun _ _ => rfl, fun _ _ => nofun, fun _ _ => rfl⟩
  · obtain ⟨w, st, C⟩ := c
    obtain ⟨n, ⟨w', d⟩, K, b⟩ := s
    obtain rfl : w = w' := e.log
    replace e : Mirrors g ⟨w, st, C⟩ n ⟨w, d⟩ (K, b) := e
    have stay {r} : avg (PMF.pure (r, (⟨w, st, C⟩ : Config (layered W)))) F ≤ avg (PMF.pure (r, n, (⟨w, d⟩ : Seats W), K, b)) F' :=
      (avg_pure ..).trans_le ((h _ _ _ e).trans_eq (avg_pure ..).symm)
    cases x with
    | oracle z => rcases z with (z | z) | z <;> exact stay
    | ideal c j =>
      show _ ≤ avg (fixed g (_ <$> (Law.nest moving' (withKeys W) (.ideal c j) _ >>= _))) F'
      rw [Model.answer, Law.nest, moving']
      split
      · exact (congrArg (fun v => avg (PMF.pure (some v, _)) F) (e.shared j)).trans_le stay
      · exact stay
    | corrupt i =>
      by_cases u : w.Corrupt i
      · rw [Model.answer, if_neg fun v => v.2 u]
        show _ ≤ avg (fixed g (_ <$> (Law.nest moving' (withKeys W) (.corrupt i) _ >>= _))) F'
        rw [Law.nest, moving', if_pos u]; exact stay
      · rw [Model.answer, if_pos ⟨trivial, u⟩]
        show _ ≤ avg (fixed g (_ <$> (Law.nest moving' (withKeys W) (.corrupt i) _ >>= _))) F'
        rw [Law.nest, moving', if_neg u]
        show _ ≤ avg (fixed g (_ <$> Prog.serve _ (unaided (_ <$> redo W i (K.ring i, { b i with made := [] }) _)) (_, if i ∈ K.fallen then K else _, b))) F'
        rw [if_neg fun m => u ((e.fallen i).1 m), unaided, Hop.via_map, serve_map', ← unaided, Sessions.mean_map, Sessions.mean_map, mean_redo]
        have now (j) : (w.add (.corrupt i)).Corrupt j ↔ j = i ∨ w.Corrupt j := List.mem_cons.trans (or_congr_left ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩)
        refine (avg_pure ..).trans_le ((congrArg (fun u => F (some u, _)) ((e.state i u).trans (e.redo i u))).trans_le
          (h _ _ _ ⟨rfl, e.shared, fun j => ?_, fun j v => e.state j fun m => v ((now j).2 (.inr m)), fun j v => e.drawn j fun m => v ((now j).2 (.inr m)), fun j v => ?_⟩))
        · rw [now, ← e.fallen]; simp [or_comm]
        · rw [now, not_or] at v
          refine (e.redo j v.2).trans (congrArg (fun m => redone g W j _ (List.map _ m)) ?_)
          rw [List.filter_filter]; exact List.filter_congr fun y _ => by by_cases c : y.1 = j <;> simp [c, v.1]
    | step i run x =>
      show _ ≤ avg (fixed g (_ <$> (Law.nest moving' (withKeys W) (.step i run x) _ >>= _))) F'
      rw [Model.answer, Law.nest, moving']
      by_cases u : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; exact stay
      rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      obtain ⟨K', ⟨drew', keys⟩, this⟩ := (obeys_desk (W := W) (e.drawn i u.1) x).keyed (W := W) g (fun m => u.1 ((e.fallen i).1 m)) b
      have ring : K'.ring = K.ring := by rw [keys]; rfl
      have fell : K'.fallen = K.fallen := by rw [keys]
      have more : K.sources ⊆ K'.sources := by rw [keys]; exact List.subset_append_right ..
      have here : st i = ((K.ring i, b i), d i) := e.state i u.1
      show avg (fixed g (Prog.serve _ (onOracles (_ <$> running W i (st i) x)) C >>= _)) F ≤
        avg (fixed g (_ <$> ((_ <$> Prog.serve (withKeys W) (_ <$> _) (K, b)) >>= _))) F'
      rw [serve_map', serve_link]
      simp only [Sessions.mean_map, Sessions.mean_bind, here]
      rw [this, fixed_eval g (noDraw_running ..), avg_pure, avg_pure]
      have now (j y) : (w.add (.step i run x y [])).Corrupt j ↔ w.Corrupt j := List.mem_cons.trans (or_iff_right nofun)
      refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      have kept := use_keeps (W := W) g i (((d i).step W i x).via (Wish.real W i (K.ring i).1 (K.ring i).2)) (b i)
      have ran := eval_map g (fun y : (Said G × Desk G) × Purse G => (y.1.1, (K.ring i, y.2), y.1.2))
        ((((d i).step W i x).via (Wish.real W i (K.ring i).1 (K.ring i).2)).serve (Purse.use W i) (b i))
      rw [show running W i ((K.ring i, b i), d i) x = _ <$> _ from rfl, ran]
      refine h _ _ _ ⟨rfl, fun j => ?_, fun j => ?_, fun j v => ?_, fun j v => ?_, fun j v => ?_⟩
      · by_cases c : j = i
        · subst c; simp only [update_self]; exact (e.shared j).trans (congrFun (congrArg Purse.pk kept).symm j)
        · simp only [update_of_ne c]; exact e.shared j
      · rw [now, ← e.fallen, fell]
      · rw [ring]
        by_cases c : j = i
        · subst c; simp only [update_self]
        · simp only [update_of_ne c]; exact (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c _ _).trans (e.state j fun m => v ((now ..).2 m))
      · by_cases c : j = i
        · subst c; simp only [update_self]; exact drew'
        · simp only [update_of_ne c]; exact (e.drawn j fun m => v ((now ..).2 m)).mono more
      · rw [ring]
        by_cases c : j = i
        · subst c
          simp only [update_self, Option.isSome_some, if_true, List.filter_cons, decide_true, List.map_cons, redone]
          rw [kept, ← e.redo j u.1]; exact (congrArg Prod.snd ran).symm
        · simp only [update_of_ne c, Option.isSome_some, if_true, List.filter_cons, decide_eq_true_eq, if_neg (Ne.symm c)]
          exact e.redo j fun m => v ((now ..).2 m)
  · rw [serve_aside, bind_map_left]
    exact (same g f c _ _ _ e).trans_eq (congrArg (fun p => fixed g p true) (bind_pure _).symm)

/-! ## The two goals -/
variable {g : Table G} {c : Config (layered W)} {n : Inputs G} {s : Seats W} {K : Purses G}
theorem Mirrors.judged (e : Mirrors g c n s K) (f) : fixed g ((fun b => decide b) <$> forged f c) true ≤ fixed g (lifted (judged f s)) true := by
  show fixed g (_ <$> (lifted _ >>= _)) true ≤ _
  simp only [Keys.judged, lifted, Hop.via_bind, _root_.map_bind, LawfulMonad.bind_assoc, map_pure, Hop.via_pure, fixed_bind, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun A => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun u => e.log ▸ u))
theorem Mirrors.keeps (e : Mirrors g c n s K) {i k P} (h : Keeps c i k P) : ¬ s.log.Corrupt i ∧ ∃ y ∈ (s.desk i).records, y.1 = k ∧ P y.2.1 :=
  have u := e.log ▸ h.1; ⟨u, by have := h.2; rwa [e.state i u] at this⟩
theorem Mirrors.sighted (e : Mirrors g c n s K) (a : Guess G) : fixed g ((fun b => decide b) <$> exposed a c) true ≤ fixed g (lifted (sighted a s)) true := by
  cases a with
  | key k x => exact pure_le fun u => e.log ▸ u
  | modP i k x => exact pure_le fun u => ⟨e.keeps u.1, e.log ▸ u.2⟩
  | modQ i k x => exact pure_le fun u => ⟨e.keeps u.1, e.log ▸ u.2⟩
theorem opens : Opens := fun _ _ =>
  ⟨fun A => opens_by _ (fun _ f _ _ _ _ e => e.judged f) A, fun A => opens_by _ (fun _ a _ _ _ _ e => e.sighted a) A⟩
end MoulinMajority.Adaptive.Sealed.Keys
