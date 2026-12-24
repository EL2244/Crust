import Sylvanite.Witness.Uc.Suites
import Sylvanite.Spec.Uc.JkxClaims
/-!
The real side of the claim on Fig. 3 of JKX18. Each step of the protocol is evaluated on a scheme whose messages show
where they come from, and in the suites a relayed sub-session gives its user the value of an offline evaluation.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx.Witness
open Model Privacy Uc.Witness
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} {free : Q → Prop} {len : ℕ}

/-- A scheme in which every call succeeds, and its result shows the call and its arguments. -/
noncomputable def marked (Q : Type) (R : Q → Type) : Scheme Q R Unit :=
  { toy Q R with
    keyGen := fun _ => pure ((), some ((), [1]))
    ref := fun _ => [2]
    cref := fun _ => [3]
    secret := fun _ => [4]
    blind := fun _ t xs => pure ((), some (5 :: t ++ xs.flatten, ()))
    blindEval := fun _ t r => pure ((), some (6 :: t ++ r))
    finalize := fun _ r => pure (((), some [7 :: r]), ())
    evaluate := fun _ t x => pure ((), some (8 :: t ++ x)) }

/-- The answers to a list of calls. -/
def answers : List (In len ⊕ Net) → Env M free len Leak (List (List Out × Msg Leak))
  | [] => pure []
  | .inl m :: l => do let r ← call (RG := Call.Ans R Leak) (.party m); (r :: ·) <$> answers l
  | .inr m :: l => do let r ← call (RG := Call.Ans R Leak) (.adv m); (r :: ·) <$> answers l

/-- The answers of the protocol under the tag 9, where the prefix of a request is its first byte. -/
noncomputable def played (shown : Bool) (l : List (In len ⊕ Net)) : M.Prog (List (List Out × Msg Unit)) :=
  (·.1.1) <$> serve (parties (marked Q R) ⊤)
    (under (free := free) (·.take 1) [9] shown (answers (.inl .init :: l))) ({}, {})

/-- The answers `l`, after that to Init, which hands out the public key and its reference. -/
noncomputable def after (l : List (List Out × Msg Unit)) : M.Prog (List (List Out × Msg Unit)) :=
  .sample (PMF.pure ([] : Bytes)) fun _ => pure (([], [()], [[1], [2]]) :: l)

variable (shown : Bool) (x : Input len)

/-- Compromise hands out the secret key. -/
theorem gives_key : played (M := M) (free := free) (len := len) shown [.inr .compromise] = after [([], [], [[4]])] := rfl
/-- An offline evaluation outputs the value, and its leakage goes to the adversary if it is shown. -/
theorem gives_value : played (M := M) (free := free) shown [.inl (.offline x)] =
    after [([.offline (8 :: 9 :: x.1)], if shown then [()] else [], [])] := rfl
/-- A user who gets a key outputs its prefix and sends its request; on a response it outputs the value. -/
theorem user_runs : played (M := M) (free := free) shown [.inl (.eval 0 [] x), .inr (.key 0 []), .inr (.resp 0 [0])] =
    after [([], [], []), ([.prefixU 0 (.inl ([3], [5]))], [(), ()], [5 :: 9 :: [x.1].flatten]), ([.eval 0 [7, 0]], [()], [])] := rfl
/-- After SndrComplete the server outputs its prefix and answers the request. -/
theorem server_runs : played (M := M) (free := free) (len := len) shown [.inl (.sndr 0), .inr (.req 0 [0, 0])] =
    after [([], [], []), ([.prefixS 0 (.inl ([2], [0]))], [()], [[6, 9, 0, 0]])] := rfl
/-- A call in sub-session 1 leaves sub-session 0 as it is, and each user has a key and a session of its own. -/
theorem apart (pre tag m) : let P := protocol (M := M) (R := R) (Leak := Leak) (free := free) (len := len) pre tag shown
    (·.2.user 0) <$> P (.party (.eval 1 m x)) {} = pure .idle ∧
    (·.2.sender 0) <$> P (.party (.sndr 1)) { inited := true } = pure .idle ∧
    (fun o => (o.2.user 0, o.2.user 1, o.2.count)) <$> P (.adv (.key 1 m)) { user := fun _ => .waiting x.1, count := 2 } =
      (ask (.cli (.load (.full m none))) >>= fun _ => (fun _ => (.waiting x.1, .running 2, 3)) <$> ask (.cli (.start 2 tag [x.1]))) ∧
    (·.2.sender 0) <$> P (.adv (.req 1 m)) { sender := fun _ => .waiting } = (fun _ => .waiting) <$> ask (.eval 0 tag m) ∧
    (·.2.count) <$> P (.adv (.resp 1 m)) { user := fun n => .running (n + 2) } = (fun _ => 0) <$> ask (.cli (.finish 3 m)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Relayed sub-sessions -/

/-- A sub-session whose messages are delivered outputs the value of an offline evaluation. -/
def relayed (x : Input len) : Env M free len Leak Bool := do
  let k ← call (RG := Call.Ans R Leak) (.party .init)
  let _ ← call (RG := Call.Ans R Leak) (.party (.eval 0 [] x))
  let r ← call (RG := Call.Ans R Leak) (.adv (.key 0 (k.2.2.headD [])))
  let _ ← call (RG := Call.Ans R Leak) (.party (.sndr 0))
  let a ← call (RG := Call.Ans R Leak) (.adv (.req 0 (r.2.2.headD [])))
  let y ← call (RG := Call.Ans R Leak) (.adv (.resp 0 (a.2.2.headD [])))
  let z ← call (RG := Call.Ans R Leak) (.party (.offline x))
  pure (match y.1.head?, z.1 with | some (.eval _ u), [.offline v] => u == v | _, _ => false)

theorem relayed_bounded : Bounded (relayed (M := M) (free := free) (Leak := Leak) x) ⟨0, 0, 1, 1, 1, 1⟩ := by
  have pays : ∀ {G RG α w q n} {k : RG q → Comp G RG α}, w q ≤ n → (∀ r, (k r).Cost w (n - w q)) →
      (Comp.ask q >>= k).Cost w n := fun h hk => .query' hk (by omega)
  constructor <;> (iterate 7 refine pays (Nat.le_of_ble_eq_true rfl) fun _ => ?_) <;> exact .pure ..

theorem relayed_real (S : Scheme Q R Leak) (hv : ∀ pk r, ∃ p : S.CK → Bool,
    S.validate pk (some r) = (fun o => (o.1, o.2.filter p)) <$> S.validate pk none) (pre t) :
    M.run (hon (agrees S t x.1 [])) true ≤
      real S ⊤ (Prod.fst <$> under pre t shown (relayed (M := M) (free := free) x)) true := by
  rw [← pr_true_eq, ← pr_true_eq]
  refine Lift.pr_le (ε := 0) (Φ := fun a b => a = true → b = true) (run_lift_of fun u => ?_)
    (fun _ _ h e => h e) |>.trans_eq (add_zero _)
  simp only [under, relayed, protocol, ask, agrees, Sylvanite.Witness.Live.keyed, wrap_bind, wrap_call, serve_bind, serve_map, serve_call, parties,
    Scheme.servers, Scheme.newSeed, hon_map, hon_bind, hon_coin, map_bind, bind_map_left, bind_assoc, run_bind, Bool.false_eq_true, if_false]
  refine Lift.bind_same _ fun ⟨s, u⟩ _ => Lift.bind_same _ fun ⟨⟨l, k⟩, u⟩ _ => ?_
  rcases k with _ | ⟨sk, pk⟩
  · exact lift_of_false (by simp)
  obtain ⟨p, hp⟩ := hv pk (S.ref sk)
  simp only [pure_def, hon_pure, run_pure, PMF.pure_bind, Option.map_some, wrap_bind, wrap_call, serve_bind,
    serve_map, serve_call, parties, Scheme.clients, Scheme.session, Scheme.request, hon_map, hon_bind, map_bind,
    bind_map_left, bind_assoc, run_bind, PMF.bind_bind, hp]
  simp only [ne_eq, not_true, if_false, serve_pure, run_pure, PMF.pure_bind, Function.update_self, serve_bind, serve_call,
    parties, Scheme.clients, Option.toList_some, List.flatMap_cons, List.cons_append, List.headD_cons, hon_map, hon_bind,
    run_bind, run_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l, k⟩, u⟩ _ => ?_
  rcases k with _ | ck
  · exact lift_of_false (by simp)
  by_cases c : p ck = true; swap
  · exact lift_of_false (by simp [Option.filter, c])
  simp only [Option.filter, c, if_true, hon_pure, run_pure, PMF.pure_bind, List.nil_append, List.getElem?_cons_zero, hon_map,
    hon_bind, run_bind, run_map, PMF.bind_map, PMF.bind_bind, Function.comp_def, pure_def]
  refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => ?_
  rcases o with _ | ⟨req, st⟩
  · exact lift_of_false (by simp)
  simp only [hon_pure, run_pure, PMF.pure_bind, Option.map_some, serve_pure, Bool.not_true, Bool.false_eq_true, not_true,
    or_self, if_false, Function.update_self, serve_map, serve_call, parties, Scheme.servers, Scheme.onKey,
    List.getElem?_cons_zero, Option.toList_some, List.headD_cons, hon_map, hon_bind, run_bind, run_map, PMF.bind_map,
    PMF.bind_bind, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => ?_
  rcases o with _ | resp
  · exact lift_of_false (by simp)
  simp only [hon_pure, run_pure, PMF.pure_bind, serve_map, serve_call, parties, Scheme.servers, Scheme.clients, Scheme.onKey,
    List.getElem?_cons_zero, Option.toList_some, List.headD_cons, Function.update_self, top_le_iff, ENat.natCast_ne_top, if_false,
    hon_map, hon_bind, run_bind, run_map, PMF.bind_map, PMF.bind_bind, Function.comp_def, pure_def]
  refine Lift.bind_same _ fun ⟨⟨⟨l, o⟩, st⟩, u⟩ _ => ?_
  refine Lift.bind_same (k := fun a => PMF.pure _) _ fun ⟨⟨l, y⟩, u⟩ _ => ?_
  simp only [wrap_pure, serve_pure, run_pure, PMF.pure_map]
  refine Lift.pure fun h => ?_
  rcases o with _ | _ | ⟨y', ys⟩ <;> simp at h
  subst h; simp

/-- The protocol does not realise Fig. 3 by refusing: the user of a relayed sub-session gets its value. -/
theorem relayed_suite (s : SuiteId) {free : Bytes → Prop} {t} (a : Allowed s.P.nMain s.tagged t [x.1]) : 1 - s.err ≤
    real s.D.spec ⊤ (Prod.fst <$> under s.D.spec.reqId t shown (relayed (M := Rom) (free := free) x)) true := by
  refine (agrees_ge s a).trans (relayed_real shown x _ (fun pk r => ⟨fun k => r = s.D.spec.cref k, ?_⟩) _ t)
  refine (subst_map ..).trans (.trans ?_ (congrArg (_ <$> ·) (subst_map ..)).symm)
  erw [Functor.map_map]
  exact congrArg (· <$> _) (funext fun ⟨_, o⟩ => by cases o <;> rfl)

/-! ### The form of the claim -/

/-- If the leakage of offline evaluations is not shown, the simulator is not told of them. -/
theorem offline_silent {O} {W : World Q R O} (b srv) (X : Simulator W M Leak) (t) :
    (·.1) <$> receive ⟨b, false⟩ srv X (.inl (.offline x)) (t, { inited := true }) =
      (fun _ => ([], [])) <$> read (srv.1, srv.2, x.1) := rfl

/-- The claim then holds with the amendment of Appendix A alone. -/
theorem one_amendment {Z : Suite} [Nonempty (Fin Z.P.m)] {free : Bytes → Prop} {real S X C red k ok live}
    (h : Fig3 (Leak := Leak) (Z := Z) (free := free) real S X C red k ok live) {tag len n T} {E : Env Rom free len Leak Bool}
    (a : ∀ x : Input len, ok tag [x.1]) (b : Bounded E n) (w : ucWork n.count n.free n.resp ≤ T) :
    gap (real ⊤ (Prod.fst <$> under S.reqId tag false E))
      (ideal ⟨true, false⟩ (.own 0, tag) (simulator S X false ⊤ tag len) E true) ≤
      (⨆ b, bound C k (red ⊤ 1 (n.hash + n.free) n.resp (side b <$> under S.reqId tag false E)) n.count T) + live n.calls :=
  (h false tag len E n T a b w).1

end Sylvanite.Final.Uc.Jkx.Witness
