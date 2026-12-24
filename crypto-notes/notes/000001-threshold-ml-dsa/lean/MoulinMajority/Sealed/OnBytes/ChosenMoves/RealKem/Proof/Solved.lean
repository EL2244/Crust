import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SolvedWish
/-! # The solver is the service under the machines -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Solve
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {K : MoulinMajority.Kem} {named : Bool} {W : Wire G}

def undressed (K : MoulinMajority.Kem) (W : Wire G) (y : View G) : (z : Threshold.Move (real K W)) → Prog (Threshold.Move (layered W)) Threshold.Move.Reply z.Reply
  | .oracle z => .ask (.oracle z) .ret
  | .step i run x => .ask (.step i run x) .ret
  | .corrupt _ => pure none
  | .ideal c j => pure (if ∀ i ∈ c, i ∈ G.corrupt then some (y.1 j) else none)
theorem undress_run (y : View G) (A : Threshold.Adversary (real K W) α) (i) : (undress K W α y).run A i = (A (dressed K y.1 y.2 i)).via (undressed K W y) := by
  rw [← aside_alone (undress K W α y).ν (Prog.via ..)]
  refine congrArg (aside _) ?_
  show (A _).serve (undress K W α y).host () >>= (fun r => pure r.1) = _
  generalize A _ = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => cases z <;> first | exact ih _ | exact congrArg (Prog.ask _) (funext ih)
theorem over_on {I Q I' Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (L : Common.Layer I R α I' R' Bool) (ν : (z : Z) → PMF (V z))
    (f : Prog Z V (I' × τ)) (h : (x : Q') → τ → Prog Z V (R' x × τ)) (A) : (Game.on ν f h fun b _ => pure b).chance (L.run A) =
    (lazy (laws L.ν ν) (second f >>= fun y => Prod.fst <$> (Hop.play (L.first y.1) L.host L.last A).serve (Hop.under L.V h) y.2) (fun _ => none) true).toReal := by
  rw [comp_on, chance_on]
  refine congrArg (fun p => (lazy (laws L.ν ν) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [Sessions.serve_bind', _root_.map_bind, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [Sessions.serve_bind', _root_.map_bind, serve_nest, bind_map_left]; rfl
def shownBy (k : Keys G) (i : Party G) : Option (layered W).State := if i ∈ G.corrupt then some ((fun j => k.1 (pairOf i j), k.2 i), {}) else none
theorem thin_opening (k : Thin G) : (opening' W).serve thinning k =
    pure (((([], ()), shownBy k.1), ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩), k) := by
  have a (l : List (Party G × Party G)) (h : ∀ p ∈ l, Open p) : Prog.serve thinning (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Served G ((Party G × Party G) × Dig))) k =
      pure (l.map fun p => (p, k.1.1 p), k) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.mapM_cons]
      show Prog.serve thinning (List.mapM _ l >>= _) k = _
      refine (Law.serve_bind ..).trans ?_
      rw [ih fun q m => h q (.tail _ m), if_neg fun u => shut_iff.1 u (h p (.head _))]; rfl
  have b {n : ℕ} (e : Fin n → Party G) : Prog.serve thinning (each n fun i => (.ask (.hedge (e i)) .ret : Served G Dig)) k =
      pure (fun i => if e i ∈ G.corrupt then k.1.2 (e i) else 0, k) := by
    induction n with
    | zero => exact congrArg (fun u => Prog.ret (u, k)) (funext fun i => i.elim0)
    | succ n ih =>
      show Prog.serve thinning (each n _ >>= _) k = _
      refine (Law.serve_bind ..).trans ?_
      rw [ih fun i => e i.succ]
      exact congrArg (fun u => Prog.ret (u, k)) (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i)
  rw [opening']
  refine (Law.serve_bind ..).trans ?_
  rw [a _ fun p m => (mem_opened.1 m).2]
  refine (Law.serve_bind ..).trans ?_
  rw [b fun i => i]
  refine congrArg (fun u => Prog.ret (((_, u), _), k)) (funext fun i => ?_)
  unfold shownBy
  split_ifs with c
  · simp only [lookup_keys k.1.1 (pair_opened c _), Option.getD_some, if_pos c]
  · rfl

variable (e : At G τ)
def es (K : MoulinMajority.Kem) (named : Bool) (p : Served G α) (k : Thin G) (s : Held G) (t : τ) : PMF (α × Thin G × Held G × τ) :=
  fixed e.g (p.serve (Law.nest thinning (Law.nest (servingHost K named) e.U)) (k, s, t))
theorem es_bind (p : Served G α) (f : α → Served G β) (k s t) :
    es e K named (p >>= f) k s t = (es e K named p k s t).bind fun r => es e K named (f r.1) r.2.1 r.2.2.1 r.2.2.2 := by
  rw [es, Sessions.serve_bind', fixed_bind]; rfl
theorem es_thin (p : Served G α) (k s t) : es e K named p k s t = (ep e K named (p.serve thinning k) s t).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [ep, serve_nest, fixed_map, PMF.map_comp]; exact (PMF.map_id _).symm
theorem es_wish (i x k s t) : es e K named (.ask (.wish i x) .ret) k s t = (ep e K named (x.prim i k.1) s t).map fun r => (r.1, k, r.2) := by
  rw [es_thin, show (Prog.ask (Svc.wish i x) .ret : Served G _).serve thinning k = thinning (.wish i x) k from bind_pure (thinning (.wish i x) k), thinning, ep_map, PMF.map_comp]; rfl
theorem acts_eq (i) (hi : i ∉ G.corrupt) (k : Thin G) (p : Acts G α) : ∀ s t, ∃ q : PMF (α × Held G × τ),
    ev e (p.serve (Held.serve named i) (spared k.1 s)) t = q.map (fun r => ((r.1, spared k.1 r.2.1), r.2.2)) ∧
    es e K named (p.via fun w => .ask (.wish i w) .ret) k s t = q.map fun r => (r.1, k, r.2) := by
  induction p with
  | ret a => exact fun s t => ⟨.pure (a, s, t), mapped _ rfl rfl, mapped _ rfl rfl⟩
  | draw q f ih =>
    intro s t
    choose u a b using fun c => ih c s t
    exact ⟨q.bind u, (congrArg q.bind (funext a)).trans (PMF.map_bind ..).symm, (congrArg q.bind (funext b)).trans (PMF.map_bind ..).symm⟩
  | ask x f ih =>
    intro s t
    choose u a b using ih
    refine ⟨(ep e K named (x.prim i k.1) s t).bind fun r => u r.1 r.2.1 r.2.2, ?_, ?_⟩
    · show ev e (Held.serve named i x _ >>= _) t = _
      rw [ev_bind, wish_eq (hi := hi), PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => a ..)
    · show es e K named ((Prog.ask (Svc.wish i x) .ret : Served G _) >>= _) k s t = _
      rw [es_bind, es_wish, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => b ..)
def Static (w : Log (layered W)) : Prop := ∀ i, w.Corrupt i ↔ i ∈ G.corrupt
variable {win : Goal (layered W) α} {fin : α → Seats W → X Bool}
theorem move_eq (y : View G) (k : Thin G) (z : Threshold.Move (real K W)) (S : Seats W) (st : Static S.log) (s t) : ∃ q : PMF (z.Reply × Seats W × Held G × τ),
    ev e ((solver K named W win).host z (y.1, S.log, S.desk, spared k.1 s)) t = q.map (fun r => ((r.1, y.1, r.2.1.log, r.2.1.desk, spared k.1 r.2.2.1), r.2.2.2)) ∧
    es e K named ((undressed K W y z).serve moving' S) k s t = q.map (fun r => ((r.1, r.2.1), k, r.2.2)) ∧ ∀ r ∈ q.support, Static r.2.1.log := by
  have same (v : z.Reply) (a : ev e ((solver K named W win).host z (y.1, S.log, S.desk, spared k.1 s)) t = .pure ((v, y.1, S.log, S.desk, spared k.1 s), t))
      (b : es e K named ((undressed K W y z).serve moving' S) k s t = .pure ((v, S), k, s, t)) : ∃ q : PMF (z.Reply × Seats W × Held G × τ),
      ev e ((solver K named W win).host z (y.1, S.log, S.desk, spared k.1 s)) t = q.map (fun r => ((r.1, y.1, r.2.1.log, r.2.1.desk, spared k.1 r.2.2.1), r.2.2.2)) ∧
      es e K named ((undressed K W y z).serve moving' S) k s t = q.map (fun r => ((r.1, r.2.1), k, r.2.2)) ∧ ∀ r ∈ q.support, Static r.2.1.log :=
    ⟨.pure (v, S, s, t), mapped _ rfl a, mapped _ rfl b, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact st⟩
  cases z with
  | oracle z => rcases z with (z | z) | z <;> exact same _ rfl rfl
  | corrupt | ideal => exact same _ rfl rfl
  | step i run x =>
    have one : (undressed K W y (.step i run x)).serve moving' S = moving' (.step i run x) S := bind_pure (moving' (.step i run x) S)
    by_cases c : i ∉ G.corrupt ∧ (x.isLeft → ∀ t, ¬ S.log.Started i run t)
    swap
    · refine same none ?_ ?_
      · dsimp only [solver]; rw [if_neg c]; rfl
      · rw [one, moving', if_neg fun u => c ⟨fun v => u.1 ((st i).2 v), u.2⟩]; rfl
    obtain ⟨q, a, b⟩ := acts_eq (K := K) (named := named) e i c.1 k ((S.desk i).step i W x) s t
    refine ⟨q.map fun r => (some (r.1.1, []), ⟨S.log.add (.step i run x r.1.1 []), update S.desk i r.1.2⟩, r.2), ?_, ?_, fun r m j => ?_⟩
    · dsimp only [solver]; rw [if_pos c, ev_map, a, PMF.map_comp, PMF.map_comp]; rfl
    · rw [one, moving', if_pos ⟨fun v => c.1 ((st i).1 v), c.2⟩]
      refine (es_bind e _ _ k s t).trans ?_
      rw [b, PMF.bind_map, PMF.map_comp]; rfl
    · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact ⟨fun u => (st j).1 ((List.mem_cons.1 u).resolve_left nofun), fun u => .tail _ ((st j).2 u)⟩
theorem es_aside (p : X α) (k s t) : es e K named (aside' p) k s t = (fixed e.o (lifted p)).map (·, k, s, t) := by
  induction p with
  | ret a => exact mapped _ rfl rfl
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih => exact ih _
theorem run_eq (J : Judges win fin) (y : View G) (k : Thin G) (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) : ∀ (S : Seats W) s t, Static S.log →
    (ev e (p.serve (solver K named W win).host (y.1, S.log, S.desk, spared k.1 s) >>= fun r => (solver K named W win).last r.1 r.2) t).map Prod.fst true =
    (es e K named ((p.via (undressed K W y)).serve moving' S >>= fun r => aside' (fin r.1 r.2)) k s t).map Prod.fst true := by
  induction p with
  | ret a =>
    intro S s t _
    show (ev e (_ <$> Prog.via _ (win a _)) t).map Prod.fst true = (es e K named (aside' (fin a S)) k s t).map Prod.fst true
    rw [← Hop.via_map, ev_via, es_aside, J e.o a _ S rfl fun _ => rfl, PMF.map_comp, PMF.map_comp]; rfl
  | draw q f ih =>
    intro S s t st
    show (PMF.bind q _).map Prod.fst true = (PMF.bind q _).map Prod.fst true
    rw [PMF.map_bind, PMF.map_bind, bind_true, bind_true]; exact congrArg _ (funext fun b => ih b S s t st)
  | ask z f ih =>
    intro S s t st
    obtain ⟨q, a, b, c⟩ := move_eq (named := named) (win := win) e y k z S st s t
    show (ev e (((solver K named W win).host z _ >>= _) >>= _) t).map Prod.fst true = (es e K named (Prog.serve moving' (undressed K W y z >>= _) S >>= _) k s t).map Prod.fst true
    refine (congrArg (fun u : PMF (Bool × τ) => u.map Prod.fst true) (((congrArg (ev e · t) (LawfulMonad.bind_assoc ..)).trans (ev_bind e _ _ t)).trans ((congrArg (PMF.bind · _) a).trans (PMF.bind_map ..)))).trans ?_
    rw [Sessions.serve_bind', LawfulMonad.bind_assoc, es_bind, b, PMF.bind_map, PMF.map_bind, PMF.map_bind, bind_true, bind_true]
    exact le_antisymm (avg_le_avg fun r m => (ih r.1 r.2.1 r.2.2.1 r.2.2.2 (c r m)).le) (avg_le_avg fun r m => (ih r.1 r.2.1 r.2.2.1 r.2.2.2 (c r m)).ge)
theorem dressed_masked (pk) (x : Party G → Dig) (k : Keys G) (u) : dressed K pk (masked x) (u, shownBy (W := W) k) = dressed K pk x (u, shownBy k) := by
  refine congrArg (u, ·) (funext fun i => ?_)
  simp only [shownBy, masked]; split_ifs <;> rfl
theorem whole_eq (J : Judges win fin) (A) (pk t) :
    fixed e.g (Prod.fst <$> (Hop.play ((solver K named W win).first pk) (solver K named W win).host (solver K named W win).last A).serve e.U t) true =
    fixed e.g (Prod.fst <$> (Hop.play ((serving K G named).first pk) (serving K G named).host (serving K G named).last (thinned (served K fin A))).serve e.U t) true := by
  let y (x : Party G → Dig) : View G := (fun j => if j ∈ G.corrupt then publicKeys K x j else pk j, masked x)
  let S : Seats W := ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩
  let Φ (k : Keys G) (x : Party G → Dig) := (es e K named (((A (dressed K (y x).1 (y x).2 (([], ()), shownBy k))).via (undressed K W (y x))).serve moving' S >>=
    fun r => aside' (fin r.1 r.2)) (k, []) { spare := 0, seed := x } t).map Prod.fst true
  have st : Static S.log := fun i => by simp [S, Log.Corrupt]
  trans avg (unif (Party G → Dig)) fun x => avg (unif (Keys G)) fun k => Φ k x
  · rw [avg_swap, avg_pair]
    refine (bind_true ..).trans (congrArg _ (funext fun k => (bind_true ..).trans (congrArg _ (funext fun h => (bind_true ..).trans (congrArg _ (funext fun x => ?_))))))
    refine Eq.trans ?_ (run_eq e J (y x) ((k, h), []) _ S { spare := 0, seed := x } t st)
    rw [show (y x).2 = masked x from rfl, dressed_masked, ev, ← fixed_map]; rfl
  · refine Eq.symm ((bind_true ..).trans (congrArg _ (funext fun x => ?_)))
    show fixed e.g (Prod.fst <$> Prog.serve e.U ((thinned (served K fin A) (y x)).serve (servingHost K named) { spare := 0, seed := x } >>= fun r => pure r.1) t) true = _
    rw [thinned, thin_run]
    refine (bind_true ..).trans (congrArg _ (funext fun k => ?_))
    show fixed e.g (Prod.fst <$> Prog.serve e.U (((served K fin A (y x)).serve thinning (k, []) >>= fun r => pure r.1).serve (servingHost K named) _ >>= fun r => pure r.1) t) true = _
    have : (served K fin A (y x)).serve thinning (k, []) = (((A (dressed K (y x).1 (y x).2 (([], ()), shownBy k))).via (undressed K W (y x))).serve moving' S >>=
        fun r => aside' (fin r.1 r.2)).serve thinning (k, []) := by
      rw [served, world_run', Hop.play, Sessions.serve_bind', thin_opening, pure_bind, undress_run]
    rw [this]
    dsimp only [Φ]
    generalize (Prog.serve moving' _ S >>= _ : Served G Bool) = p
    rw [es_thin, ep, PMF.map_comp, ← fixed_map]
    refine congrArg (fun p => fixed e.g p true) ?_
    show Prod.fst <$> Prog.serve e.U (Prod.fst <$> Prog.serve (servingHost K named) (Prod.fst <$> Prog.serve thinning p (k, [])) _) t = _
    rw [serve_map', serve_map', serve_map', serve_nest]
    simp only [Functor.map_map]; rfl
theorem lazy_same {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
    lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have two {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    have := lazy_le ν p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero, h]; exact le_self_add
    rw [lazy_pure, one_mul] at this
    exact this.trans_eq (by simp)
  exact le_antisymm (two h) (two fun g => (h g).symm)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Solve
