import MoulinMajority.Sessions.Proof.Sys
import MoulinMajority.Threshold.Proof.Top
open Common Common.Hop Common.Threshold MoulinMajority.Threshold
noncomputable section
namespace MoulinMajority.Sessions
open Classical Function Moulin.Proof
open Common (Layer Game Gains Sends Nothing onBelow onSide)
open Common.Hop (Caller tools)
open Shared.Games
open Common hiding put put_self put_ne
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {V Y α β : Type} {D : Form G V Y}

abbrev Caller' (G : Setup) := Prog (Sys G) Sys.Ans
def Need.sys (i : Party G) (n : ℕ) : (x : Need G) → Caller' G x.Ans
  | .ora z => .ask (.ora z) .ret
  | .stream t j out => .ask (.eval (.stream (if out then ⟨n, t, i, j⟩ else ⟨n, t, j, i⟩))) .ret
  | .tag t j late past e => .ask (.eval (.tag ⟨n, t, i, j⟩ late past e)) .ret
  | .check t j late past e y => .ask (.check ⟨n, t, j, i⟩ late past e y) .ret
def toSys : (z : Oracle G) → Caller' G (Oracle.Ans G z)
  | .inl z => .ask (.ora z) .ret
  | .inr x => .ask (.ask x.1 x.2) .ret
structure Seats (D : Form G V Y) where
  (log : Log (plain D)) (recs : Shares G) (mem : Party G → ℕ → Memory G) (first : Party G → ℕ → Option ℕ)
abbrev Input (D : Form G V Y) := (types G V).Pub × (Party G → Option (plain D).State)
def opening (D : Form G V Y) : Caller' G (Input D × Seats D) := do
  let ((v, keep), z) ← (D.driver.serve core .init).via fun z => .ask (.ora z) .ret
  let shown ← (corruptPairs G).mapM fun p => .ask (.key p) fun k => .ret (p, k)
  let l := z.2.stored.filter (keep ·.2.1); let pub := (l.map (·.2.1), v)
  pure ((pub, fun i => if i ∈ G.corrupt then some ((mine l i, fun j => (shown.lookup (pairOf i j)).getD 0), fun _ => (none, {})) else none),
    ⟨⟨pub, G.corrupt.toList.map .corrupt⟩, l, fun _ _ => {}, fun _ _ => none⟩)
def stepped (s : Seats D) (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ In G) (y : Out G × Memory G) :
    Option (Y × List (Note (types G V))) × Seats D :=
  (some (D.code y.1, []), ⟨s.log.add (.step i run x (D.code y.1) []), s.recs, update s.mem i (update (s.mem i) run.unpair.1 y.2),
    update s.first i (update (s.first i) run.unpair.1 (some ((s.first i run.unpair.1).getD run.unpair.2)))⟩)
def moving : (x : Threshold.Move (plain D)) → Seats D → Caller' G (x.Reply × Seats D)
  | .oracle z, s => (·, s) <$> toSys z
  | .step i run x, s => if ¬ s.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.log.Started i run t) then .draw (coinLaw G) fun c =>
      stepped s i run x <$> (step D.level i (mine s.recs i) c (s.mem i run.unpair.1) (slot (s.first i run.unpair.1) run.unpair.2) x).via (Need.sys i run.unpair.1)
    else pure (none, s)
  | .corrupt _, s => pure (none, s)
  | .ideal _ x, _ => x.elim
def judged (w : Log (plain D)) (f : Forgery (types G V)) : X Bool := do
  let ok ← KeyOnly.accepts hash 55 ⟨f.origin.key.1, ← call (Ora.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig
  pure (decide ((ok ∧ (model D).Protects w true f.origin) ∧ (model D).New w w.Approved false 4 f))
def closing (fin : Log (plain D) → α → X Bool) (f : α) (s : Seats D) : Caller' G Bool := (fin s.log f).via fun z => .ask (.ora z) .ret
def left (p : Caller' G α) : Prog (Sys G ⊕ Empty) (Two Sys.Ans Nothing) α := p.via fun x => call (Sum.inl x)
def world (D : Form G V Y) (fin : Log (plain D) → α → X Bool) : Layer (Input D) (Threshold.Move.Reply (S := plain D)) α Unit (Sys.Ans (G := G)) Bool where
  σ := Seats D
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := left (opening D)
  host x s := left (moving x s)
  last f s := left (closing fin f s)
theorem aside_left (ν) (p : Caller' G α) : aside ν (left p) = p := by
  have : ∀ t, Prod.fst <$> (left p).serve (Common.keeps ν) t = p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _
variable {fin : Log (plain D) → α → X Bool}
theorem world_run (A) : (world D fin).run A () = Hop.play (opening D) moving (closing fin) A := by
  rw [← aside_left (world D fin).ν (Hop.play ..), left, via_play]; rfl
theorem serve_bind' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := Law.serve_bind ..
theorem serve_nest {Q Q' Q'' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (p : Prog Q R α) (s : σ) (t : τ) :
    (p.serve h s).serve h' t = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (Law.nest h h') (s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    refine (Law.serve_bind ..).trans (Eq.trans (congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)) ?_)
    show _ = _ <$> ((_ <$> (h x s).serve h' t) >>= _)
    rw [bind_map_left, _root_.map_bind]; rfl
theorem world_on {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Unit × τ)) (h : (x : Sys G) → τ → Prog Z W (x.Ans × τ)) (A) :
    (Game.on ν f h fun b _ => pure b).chance ((world D fin).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening D).serve h y.2) (Law.nest moving h)
        fun a s => Prod.fst <$> (closing fin a s.1).serve h s.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [world_run, Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
  rfl

def start (D : Form G V Y) : Prog (Oracle G) (Oracle.Ans G) (Input D × Config (plain D)) := (fun r =>
  ((r.1, fun i => if i ∈ G.corrupt then some (r.2 i, fun _ => (none, {})) else none), ⟨⟨r.1, G.corrupt.toList.map .corrupt⟩, fun i => (r.2 i, fun _ => (none, {})), ()⟩)) <$> setup D.driver
theorem adv_eq (win : Goal (plain D) α) (A) : (model D).adv (.random (Oracle.law G)) G.corrupt win A = (Game.on (Oracle.law G) (start D) (model D).answer
    fun f c => (fun b => decide b) <$> win f c).chance A := by
  rw [Model.adv, pr_lazy, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Model.game, Model.play, Hop.play, start, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem serve_eager (K) (r : (x : Need G) → Caller' G x.Ans) (r' : (x : Need G) → Prog (Oracle G) (Oracle.Ans G) x.Ans)
    (e : ∀ x, (r x).serve eager K = (·, K) <$> r' x) (p : Code G α) : (p.via r).serve eager K = (·, K) <$> p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    refine (Law.serve_bind ..).trans ?_
    show (r x).serve eager K >>= _ = _ <$> (r' x >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem serve_lift (K) (p : X α) : (p.via fun z => (.ask (.ora z) .ret : Caller' G _)).serve eager K = (·, K) <$> lift p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem serve_keys (K : Pair' G → PairKey) (l : List (Pair' G)) (h : ∀ p ∈ l, Open p) :
    Prog.serve eager (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Caller' G (Pair' G × PairKey))) K =
      pure (l.map fun p => (p, K p), K) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    show Prog.serve eager (List.mapM _ l >>= _) K = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun q m => h q (.tail _ m), if_pos (h p (.head _))]; rfl
theorem mem_opened {p : Pair' G} : p ∈ corruptPairs G ↔ p.1 ≤ p.2 ∧ Open p := by simp [corruptPairs, Open]
theorem pair_opened {i : Party G} (h : i ∈ G.corrupt) (j) : pairOf i j ∈ corruptPairs G :=
  mem_opened.2 ⟨min_le_max, by rcases le_total i j with u | u <;> simp [Open, pairOf, u, h]⟩
theorem lookup_keys (K : Pair' G → PairKey) {l : List (Pair' G)} {p} (h : p ∈ l) : (l.map fun p => (p, K p)).lookup p = some (K p) := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    by_cases c : p = q
    · simp [c]
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne c]; exact ih ((List.mem_cons.1 h).resolve_left c)
theorem via_call' {Z : Type} {W : Z → Type} (p : Prog Z W α) : (p.via fun x => call x) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem plain_le (win : Goal (plain D) α) (same : ∀ f c, (fun b => decide b) <$> win f c = lift (fin c.log f)) (A) :
    (model D).adv (.random (Oracle.law G)) G.corrupt win A ≤ (real' G).chance ((world D fin).run A) := by
  have : ∀ z, Countable (Oracle.Ans G z) := fun z => by
    rcases z with z | ⟨_, z⟩ <;> cases z <;> infer_instance
  rw [adv_eq, real', world_on]
  refine on_le _ (fun _ c s => c.log = s.1.log ∧ c.state = fun i => ((mine s.1.recs i, fun j => s.2 (pairOf i j)),
      fun n => (s.1.first i n, s.1.mem i n)))
    (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => le_of_eq ?_) A
  · have (K : Pair' G → PairKey) : (opening D).serve eager K = lift (D.driver.serve core .init) >>= fun y => pure (let l := y.2.2.stored.filter (y.1.2 ·.2.1)
        (((l.map (·.2.1), y.1.1), fun i => if i ∈ G.corrupt then some ((mine l i, fun j => K (pairOf i j)), fun _ => (none, {})) else none),
        ⟨⟨(l.map (·.2.1), y.1.1), G.corrupt.toList.map .corrupt⟩, l, fun _ _ => {}, fun _ _ => none⟩), K) := by
      rw [opening, serve_bind', serve_lift, bind_map_left]
      refine congrArg _ (funext fun y => (Law.serve_bind ..).trans ?_)
      rw [serve_keys K _ fun p m => (mem_opened.1 m).2]
      refine congrArg (fun u => Prog.ret (((_, u), _), K)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K (pair_opened c _), Option.getD_some]
      · rfl
    simp only [this, start, setup, mean_map, mean_bind, mean_ret, mean_sample]
    rw [avg_swap]
    exact avg_le_avg fun K _ => avg_le_avg fun y _ => h _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨w, st, ⟨⟩⟩ := c
    obtain ⟨⟨w', l, m, fs⟩, K⟩ := s
    obtain ⟨rfl, rfl⟩ : w = w' ∧ st = _ := e
    cases x with
    | oracle z => rcases z with z | z <;> exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | ideal _ x => exact x.elim
    | step i run x =>
      rw [Model.answer, Law.nest, moving]
      by_cases u : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
      refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun c _ => ?_) (avg_bind ..).symm)
      have := serve_eager K (Need.sys i run.unpair.1) (Need.keyed i (fun j => K (pairOf i j)) run.unpair.1) (fun x => by
        cases x with
        | stream t j out => cases out; exacts [by simp only [Need.keyed]; rw [pair_swap i j]; rfl, rfl]
        | check t j => simp only [Need.keyed]; rw [pair_swap i j]; rfl
        | _ => rfl) (step D.level i (mine l i) c (m i run.unpair.1) (slot (fs i run.unpair.1) run.unpair.2) x)
      show avg (fixed g (Prog.serve _ (onOracles (_ <$> _ <$> Prog.via _ _)) () >>= _)) F ≤ avg (fixed g (_ <$> Prog.serve eager (_ <$> _) K)) F'
      rw [serve_map', this, onOracles, via_serve']
      erw [serve_plain (fun x => call x)]
      simp only [mean_map, mean_bind, via_call']
      refine avg_le_avg fun y _ => (avg_pure ..).trans_le (h _ _ _ ⟨rfl, funext fun j => ?_⟩)
      by_cases e : j = i
      · subst e; simp only [stepped, update_self]
        congr 1; funext n
        by_cases c : n = run.unpair.1
        · subst c; simp
        · simp [update_of_ne c]
      · simp only [stepped, update_of_ne e]; exact @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
  · obtain ⟨e, -⟩ := e
    rw [closing, serve_lift, ← e, same, Functor.map_map]
    exact congrArg (fun p => fixed g p true) (LawfulFunctor.id_map _).symm
theorem judged_eq (f c) : (fun b => decide b) <$> (model D).unapproved 4 f c = lift (judged c.log f) := by
  show _ <$> ((lift _ >>= _) >>= _) = _
  simp only [judged, lift, Hop.via_bind, Hop.via_map, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, pure_bind, map_pure,
    show strictAt 4 = true by decide]
  congr!
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
end MoulinMajority.Sessions
