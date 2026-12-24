import Sylvanite.Proof.Math.Final.SlimCost
import Sylvanite.Proof.Math.Final.PoprfReal
import Sylvanite.Proof.Math.Final.IdealFn
/-! The slim adversary against the real servers, as one honest program per call. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α β : Type}
namespace Scheme
variable (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim) (E : S.Echo X)

theorem onKey_elim (s : S.Servers) (i) (d : β) (c) : S.onKey s i d c =
    (s.keys.getD i none).elim (pure (d, s)) fun k => (·, s) <$> c k.1 k.2 := by
  unfold onKey; rw [List.getD_eq_getElem?_getD]
  rcases s.keys[i]? with _ | _ | k <;> rfl

abbrev KeyList := List (Option (S.SK × Bytes))

def onAll (ks : S.KeyList) (i : ℕ) (d : β) (c : S.SK → Comp Q R β) : Comp Q R β :=
  (ks.getD i none).elim (pure d) fun k => c k.1

def valueOf (ks : S.KeyList) (i : ℕ) (t x : Bytes) : Comp Q R (List Leak × Option Bytes) :=
  S.onAll ks i ([], none) fun sk => (fun r => ([r.1], r.2)) <$> S.evaluate sk t x

def valuesOf (ks : S.KeyList) (i : ℕ) (t : Bytes) : List Bytes → Comp Q R (List (Option Bytes))
  | [] => pure []
  | x :: xs => do let y ← S.valueOf ks i t x; (y.2 :: ·) <$> valuesOf ks i t xs

def direct (ks : S.KeyList) (made : List (Given Leak)) : ∀ q : Srv, S.Slim X →
    Comp Q R (q.Ans Leak × S.Slim X)
  | .key src, s => pure (s.give made src)
  | .corrupt i, s => if i < s.live.length then (fun r => ((s.key i).bind fun _ => r, s)) <$>
      S.onAll ks i none fun sk => pure (some (S.secret sk)) else pure (none, s)
  | .upkeep i, s => (s.key i).elim (pure (([], none), s)) fun _ => (·, s) <$>
      S.onAll ks i ([], none) fun sk => (fun r => ([r.1], r.2)) <$> S.upkeep sk
  | .eval i t req, s => (s.key i).elim (pure (([], none), s)) fun k =>
    (s.replies.lookup (i, t, S.reqId req)).elim ((·, s) <$>
      S.onAll ks i ([], none) fun sk => (fun r => ([r.1], r.2)) <$> S.blindEval sk t req)
      fun resp => (fun r => (([r.1], r.2), s)) <$> E.again k.1 t req resp
  | .value i t x, s => (s.key i).elim (pure (([], none), s)) fun _ => (·, s) <$> S.valueOf ks i t x
  | .check i t x y, s => (s.key i).elim (pure (([], false), s)) fun k => do
    let v := decide ((← S.valueOf ks i t x).2 = some y)
    (fun l => (([l], v), s)) <$> L.verdict k.2 t x.length y.length v
  | .session i t xs shown, s => (s.key i).elim (pure (([], none, none, none), s)) fun k => do
    let ((l, req, resp, ok), s) ← S.slimSession X E i t (xs.map List.length) k s
    if !ok then pure ((l, req, resp, none), s) else
    (fun ys => ((l, req, resp, if ys.all Option.isSome && shown then some (ys.map (·.getD []))
      else none), s)) <$> S.valuesOf ks i t xs
  | .start i t xs, s => S.slimStart X E i t (xs.map List.length) s
  | .finish j resp, s => S.slimFinish X j resp s

theorem serve_onKey (s : S.fresh.Servers) (i) (d : β) (c : S.SK → Comp Q R β) :
    (hon (S.fresh.onKey s i d fun sk _ => c sk) : M.Prog _) = (·, s) <$> hon (S.onAll s.keys i d c) := by
  have : ∀ o : Option (S.SK × Bytes), (hon (o.elim (pure (d, s)) fun k => (·, s) <$> c k.1) :
      M.Prog _) = (·, s) <$> hon (o.elim (pure d) fun k => c k.1) := by
    rintro (_ | k); exacts [rfl, hon_map ..]
  rw [onKey_elim]; exact this _

theorem serve_srv (q) (s : S.fresh.Servers) :
    serve S.fresh.servers (srv q : M.Adv Srv (Srv.Ans Leak) _) s = hon (S.fresh.servers q s) :=
  sim_ask ..

theorem srv_value (s : S.fresh.Servers) (i t x) :
    serve S.fresh.servers (srv (.value i t x) : M.Adv Srv (Srv.Ans Leak) _) s =
      (·, s) <$> hon (S.valueOf s.keys i t x) :=
  (S.serve_srv _ s).trans (S.serve_onKey s i ([], none) fun sk =>
    (fun r : Leak × Option Bytes => ([r.1], r.2)) <$> S.evaluate sk t x)
theorem srv_corrupt (s : S.fresh.Servers) (i) :
    serve S.fresh.servers (srv (.corrupt i) : M.Adv Srv (Srv.Ans Leak) _) s =
      (·, s) <$> hon (S.onAll s.keys i none fun sk => pure (some (S.secret sk))) :=
  (S.serve_srv _ s).trans (S.serve_onKey s i none fun sk => pure (some (S.secret sk)))
theorem srv_upkeep (s : S.fresh.Servers) (i) :
    serve S.fresh.servers (srv (.upkeep i) : M.Adv Srv (Srv.Ans Leak) _) s = (·, s) <$>
      hon (S.onAll s.keys i ([], none) fun sk => (fun r => ([r.1], r.2)) <$> S.upkeep sk) :=
  (S.serve_srv _ s).trans (S.serve_onKey s i ([], none) fun sk =>
    (fun r : Leak × Option Bytes => ([r.1], r.2)) <$> S.upkeep sk)
theorem srv_eval (s : S.fresh.Servers) (i t r) :
    serve S.fresh.servers (srv (.eval i t r) : M.Adv Srv (Srv.Ans Leak) _) s = (·, s) <$>
      hon (S.onAll s.keys i ([], none) fun sk => (fun r => ([r.1], r.2)) <$> S.blindEval sk t r) :=
  (S.serve_srv _ s).trans (S.serve_onKey s i ([], none) fun sk =>
    (fun r : Leak × Option Bytes => ([r.1], r.2)) <$> S.blindEval sk t r)

theorem serve_values (s : S.fresh.Servers) (i t xs) :
    serve S.fresh.servers (values i t xs : M.Adv Srv (Srv.Ans Leak) _) s =
      (·, s) <$> hon (S.valuesOf s.keys i t xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [values, serve_bind, srv_value]
    simp only [valuesOf, serve_map, hon_bind, hon_map, bind_map_left, ih, map_bind,
      Functor.map_map]

theorem serve_slimCall (made) (q) (s : S.Slim X × S.fresh.Servers) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> serve S.fresh.servers (S.slimCall (M := M) L X E made q s.1) s.2 =
      hon ((fun o => (o.1, o.2, s.2)) <$> S.direct L X E s.2.keys made q s.1) := by
  obtain ⟨s, r⟩ := s
  cases q <;> simp only [slimCall, direct]
  case key => rfl
  case corrupt i =>
    split
    · rw [serve_map, srv_corrupt]
      simp only [hon_map, Functor.map_map]
    · rfl
  case start => simp only [serve_alone, hon_map, Functor.map_map]
  case finish => simp only [serve_alone, hon_map, Functor.map_map]
  all_goals rcases s.key _ with _ | k <;> try rfl
  all_goals simp only [Option.elim_some]
  case upkeep.some i =>
    rw [serve_map, srv_upkeep]
    simp only [hon_map, Functor.map_map]
  case value.some => rw [serve_map, srv_value]; simp only [hon_map, Functor.map_map]
  case eval.some i t req =>
    rcases s.replies.lookup _ with _ | y <;> simp only [Option.elim_some, Option.elim_none]
    · rw [serve_map, srv_eval]
      simp only [hon_map, Functor.map_map]
    · simp only [serve_map, serve_alone, hon_map, Functor.map_map]
  case check.some =>
    rw [serve_bind, srv_value]
    simp only [serve_map, serve_alone, hon_map, hon_bind, bind_map_left, map_bind, Functor.map_map]
  case session.some =>
    simp only [serve_bind, serve_alone, hon_bind, bind_map_left, map_bind]
    congr 1; funext ⟨⟨l, req, resp, ok⟩, s'⟩
    cases ok
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, serve_map, serve_values, hon_map,
        Functor.map_map]

def given (k : S.Minted) : Given Leak := ([k.1], k.2.map fun k => (k.2, S.ref k.1))

theorem serve_newKeys (u) : serve S.fresh.servers (newKeys u : M.Adv Srv (Srv.Ans Leak) _) {} =
    (fun ks => (ks.map S.given, { keys := ks.map Prod.snd })) <$> hon (S.keys u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [newKeys, serve_bind, ih]
    simp only [keys, make, serve_map, hon_bind, bind_map_left, map_bind, bind_assoc]
    congr 1; funext a
    rw [serve_srv]
    simp only [servers, newSeed, hon_bind, hon_map, bind_map_left, map_bind]
    congr 1; funext seed; congr 1; funext k
    simp only [map_def, hon_pure, pure_def, pure_bind']
    exact congrArg Comp.pure (Prod.ext (List.map_append (l₂ := [k])).symm
      (congrArg (fun l => ({ keys := l } : S.fresh.Servers)) (List.map_append (l₂ := [k])).symm))

theorem serve_slim (u) (A : M.Adv Srv (Srv.Ans Leak) α) :
    Prod.fst <$> serve S.fresh.servers (S.slim L X E u A) {} = hon (S.keys u) >>= fun ks =>
      Prod.fst <$> serve (S.direct L X E (ks.map Prod.snd) (ks.map S.given)) A {} := by
  rw [slim, serve_bind, serve_newKeys, bind_map_left, map_bind]
  congr 1; funext ks
  rw [slimRest, serve_map, serve_wrap_of _ _ _ (S.serve_slimCall L X E _)]
  have := sim_map_state (fun s : S.Slim X => (s, ({ keys := ks.map Prod.snd } : S.fresh.Servers)))
    (h := driveH (M := M) fun q s => hon ((fun o => (o.1, o.2, s.2)) <$>
      S.direct L X E s.2.keys (ks.map S.given) q s.1))
    (h' := driveH fun q s => hon (S.direct L X E (ks.map Prod.snd) (ks.map S.given) q s))
    (by rintro (q | q) s <;> simp only [driveH, hon_map, Functor.map_map] <;> rfl) A {}
  rw [serve_eq_drive, serve_eq_drive, drive, drive, this]
  simp only [Functor.map_map]

end Scheme
end Sylvanite.Final
