import Graupel.KeySeed.Quantum
import Graupel.Turns.Request.Carried.Statement
import Graupel.Turns.Request.Refused.Proof
/-! # What the relay carries: the proofs -/
noncomputable section
namespace Graupel.OnRequest.Carried
open Classical Finset Function Common Common.Threshold

/-! ## Standard problems -/
theorem classical {x y} (a : UnforgeableWith x y) (b : OneMore.UnforgeableWith x y) (c : Marked.UnforgeableWith x y) : With false x y :=
  ⟨fun m E F T N C ε A qH M t n f e r u => ((transfers E F T N C).1 m A).trans_le (a m E F T N C ε _ qH M t n f e r u.relay),
    fun E F T N C ε A qH M t n f e r u k l => ((transfers E F T N C).2.1 A).trans_le
      (b E F T N C ε _ qH M k t n f e r fun z => ⟨(u.relay z).1, (u.relay z).2, leaves_relay l z⟩),
    fun E F T N C ε A qH M t n f e r u => ((transfers E F T N C).2.2.1 A).trans_le (c E F T N C ε _ qH M t n f e r u.relay)⟩
theorem quantum {x y} (a : QuantumUnforgeableWith x y) (b : OneMore.QuantumUnforgeableWith x y)
    (c : Marked.QuantumUnforgeableWith x y) : QuantumWith false x y :=
  ⟨fun m E F T N C ε _ q d h M t n f e r u s => (((transfers E F T N C).1 m _).trans (adv_alike u ..)).trans_le
      (a m E F T N C ε _ q d h M t n f e r (caps_relay u) (sends_relay u s)),
    fun E F T N C ε _ q d h M t n f e r u s k l => (((transfers E F T N C).2.1 _).trans (adv_alike u ..)).trans_le
      (b E F T N C ε _ q d h M k t n f e r (caps_relay u) fun z =>
        ⟨sends_relay u s z, ((relays _ _ _ _ _ (rule F T N)).2.2.1 _ 1 q d h u).2.2 _ l z⟩),
    fun E F T N C ε _ q d h M t n f e r u s => (((transfers E F T N C).2.2.1 _).trans (adv_alike u ..)).trans_le
      (c E F T N C ε _ q d h M t n f e r (caps_relay u) (sends_relay u s))⟩
open Refused (transfer quantum_transfer bounded caps_behind sends_behind leaves_behind) in
theorem With.both {x y} (h : With false x y) : ∀ strict, With strict x y
  | false => h
  | true => ⟨fun m E F T N C ε A qH M t n f e r u => (transfer _ A).trans_le (h.1 m E F T N C ε _ qH M t n f e r (bounded u)),
    fun E F T N C ε A qH M t n f e r u k l => (transfer _ A).trans_le
      (h.2.1 E F T N C ε _ qH M t n f e r (bounded u) k fun z => Threshold.Refused.Proof.run_leaves (l z)),
    fun E F T N C ε A qH M t n f e r u => (transfer _ A).trans_le (h.2.2 E F T N C ε _ qH M t n f e r (bounded u))⟩
open Refused (transfer quantum_transfer bounded caps_behind sends_behind leaves_behind) in
theorem QuantumWith.both {x y} (h : QuantumWith false x y) : ∀ strict, QuantumWith strict x y
  | false => h
  | true => ⟨fun m E F T N C ε _ q d k M t n f e r u s => (quantum_transfer u _).trans_le
      (h.1 m E F T N C ε _ q d k M t n f e r (caps_behind u) fun z => sends_behind u (s z)),
    fun E F T N C ε _ q d k M t n f e r u s j l => (quantum_transfer u _).trans_le
      (h.2.1 E F T N C ε _ q d k M t n f e r (caps_behind u) (fun z => sends_behind u (s z)) j (leaves_behind u l)),
    fun E F T N C ε _ q d k M t n f e r u s => (quantum_transfer u _).trans_le
      (h.2.2 E F T N C ε _ q d k M t n f e r (caps_behind u) fun z => sends_behind u (s z))⟩
theorem fromStandard : FromStandard := fun b x hx =>
  have m := one_more_from_standard x hx
  have s := strong_from_standard x hx
  ⟨fun y hy => ⟨(classical (Top.unforgeableWith (Top.generator_term hx) (Top.key_term hy)) (m.1 y hy).1 (s.1 y hy).1).both b,
      (quantum (Top.quantumUnforgeableWith (Top.generator_term hx) (Top.key_term hy)) (m.1 y hy).2 (s.1 y hy).2).both b⟩,
    fun n pre S u v => (classical (Top.unforgeableWith (Top.generator_term hx) fun B => Ending.toStock B n pre S u v)
      (m.2 n pre S u v) (s.2 n pre S u v)).both b⟩

/-! ## Costs and named solvers -/
theorem meets_hold : Meets := fun _ _ _ _ _ _ => ⟨fun _ _ u => u.relay, fun _ _ _ _ u s => ⟨caps_relay u, sends_relay u s⟩⟩
section
variable {E : Evaluator} {F : Primitives E} {T N qH M q d h n : ℕ} {C : Finset Party}
/-- The claims on costs, at the relay of a classical adversary. -/
example {A : Player F T N _} {A' : Player F T N _} {A'' : Player F T N _} (u : Bounded F T N A qH M) (u' : Bounded F T N A' qH M)
    (u'' : Bounded F T N A'' qH M) :=
  have v := (meets_hold E F T N _ M).1 A qH u
  have v' := (meets_hold E F T N _ M).1 A' qH u'
  have v'' := (meets_hold E F T N _ M).1 A'' qH u''
  And.intro (costs E F T N C _ qH M v) <| And.intro (costs_at_last_message E F T N C _ qH M v) <|
  And.intro (costs_at_release E F T N C _ qH M v) <| And.intro (fun m => standard_solvers.2.2.1 m E F T N C _ qH M v) <|
  And.intro ((standard_solvers_at_release E F T N C M).1 _ qH v) <| And.intro (costs_one_more E F T N C _ qH M n v') <|
  And.intro ((standard_solvers_one_more E F T N C M n).1 _ qH v') <| And.intro (costs_strong E F T N C _ qH M v'')
    ((standard_solvers_strong E F T N C M).1 _ qH v'')
/-- The claims on named solvers, at the relay of a quantum adversary. -/
example {B : QuantumPlayer F T N _} {B' : QuantumPlayer F T N _} {B'' : QuantumPlayer F T N _}
    (u : B.Caps Move.isOracle 1 q d h) (s : ∀ z, Law.Calls (rule F T N).isMessage (B.shadow z) M)
    (u' : B'.Caps Move.isOracle 1 q d h) (s' : ∀ z, Law.Calls (rule F T N).isMessage (B'.shadow z) M)
    (u'' : B''.Caps Move.isOracle 1 q d h) (s'' : ∀ z, Law.Calls (rule F T N).isMessage (B''.shadow z) M) :=
  have v := (meets_hold E F T N _ M).2 B q d h u s
  have v' := (meets_hold E F T N _ M).2 B' q d h u' s'
  have v'' := (meets_hold E F T N _ M).2 B'' q d h u'' s''
  And.intro (solvers_lifted E F T N C _ q d h M v.1 v.2) <| And.intro (solvers_lifted_at_last_message E F T N C _ q d h M v.1 v.2) <|
  And.intro (solvers_lifted_at_release E F T N C _ q d h M v.1 v.2) <|
  And.intro (fun m => standard_solvers.2.2.2 m E F T N C _ q d h M v.1 v.2) <|
  And.intro ((standard_solvers_at_release E F T N C M).2 _ q d h v.1 v.2) <|
  And.intro (solvers_lifted_one_more E F T N C _ q d h M n v'.1 v'.2) <|
  And.intro ((standard_solvers_one_more E F T N C M n).2 _ q d h v'.1 v'.2) <|
  And.intro (solvers_lifted_strong E F T N C _ q d h M v''.1 v''.2) ((standard_solvers_strong E F T N C M).2 _ q d h v''.1 v''.2)
end

/-! ## The goals on the new log -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}
section Lists
variable {l' : List (Event (scheme F T N))} {l : List (Event (Graupel.scheme F T N))} (h : (rule F T N).Matches l' l) {β : Type}
include h
theorem found {f' : Event (scheme F T N) → Option β} {f : Event (Graupel.scheme F T N) → Option β}
    (c : ∀ i, f' (.corrupt i) = f (.corrupt i)) (s : ∀ i run x y n, f' (.step i run (Sum.map id .inl x) (sent y) n) = f (.step i run x y n))
    (a : ∀ i run a o, f' (.step i run (.inr (.inr a)) o []) = none) : l'.findSome? f' = l.findSome? f := by
  induction h with
  | nil => rfl
  | corrupt i _ ih => simp only [List.findSome?_cons, c, ih]
  | step i run x y n _ ih => exact (List.findSome?_cons ..).trans (by erw [s, ih, List.findSome?_cons])
  | ask i run x o _ ih => exact (List.findSome?_cons ..).trans (by rw [a, ih])
theorem gathered {f' : Event (scheme F T N) → Code E (List β)} {f : Event (Graupel.scheme F T N) → Code E (List β)}
    (c : ∀ i, f' (.corrupt i) = f (.corrupt i)) (s : ∀ i run x y n, f' (.step i run (Sum.map id .inl x) (sent y) n) = f (.step i run x y n))
    (a : ∀ i run a o, f' (.step i run (.inr (.inr a)) o []) = pure []) : List.flatten <$> l'.mapM f' = List.flatten <$> l.mapM f := by
  have one (p : Code E (List β)) (r : Code E (List (List β))) :
      (List.flatten <$> (p >>= fun u => r >>= fun v => pure (u :: v))) = p >>= fun u => (u ++ ·) <$> (List.flatten <$> r) := by
    simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind, List.flatten_cons]
  induction h with
  | nil => rfl
  | corrupt i _ ih => rw [List.mapM_cons, List.mapM_cons, one, one, c, ih]
  | step i run x y n _ ih => rw [List.mapM_cons, List.mapM_cons, one, one, ih]; exact congrArg (· >>= _) (s i run x y n)
  | ask i run x o _ ih =>
    rw [List.mapM_cons, one, a, pure_bind, ih]
    exact id_map _
end Lists
variable {g' : Config (scheme F T N)} {k : Party → Option Store} {g : Config (Graupel.scheme F T N)} (h : (rule F T N).Tied g' (k, g))
include h
theorem locked_count : locked F T N g'.log = answered F T N g.log := by
  have a : Agree (model F T N) g'.log _ _ := h.agree (M := Graupel.model F T N)
  unfold locked answered
  rw [a.enough, a.honest, locked_eq h]
theorem request_eq : requestOf F T N g'.log = Graupel.requestOf F T N g.log := funext₂ fun c run =>
  found h.events (fun _ => rfl) (fun _ _ x _ _ => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl) fun _ _ _ _ => rfl
theorem bodies_eq : bodiesOf F T N g'.log = Graupel.bodiesOf F T N g.log := funext₂ fun c rid =>
  congrArg₂ Option.bind (found h.events (fun _ => rfl) (fun _ _ x y _ => by cases x <;> cases y <;> rfl) fun _ _ _ _ => rfl)
    (funext fun run => found h.events (fun _ => rfl) (fun _ _ x y _ => by
      rcases x with _ | x
      · rfl
      · cases x <;> cases y <;> rfl) fun _ _ _ _ => rfl)
theorem marks_eq (o msg) : marks F T N g'.log o msg = Graupel.marks F T N g.log o msg := by
  have a : Agree (model F T N) g'.log _ _ := h.agree (M := Graupel.model F T N)
  have same : LockedOn F T N g'.log = AnsweredOn F T N g.log := by
    unfold LockedOn AnsweredOn; rw [a.enough, a.honest, locked_eq h]
  have pub : g'.log.pub = g.log.pub := h.pub
  unfold marks Graupel.marks
  rw [request_eq h, bodies_eq h, same, pub]
  refine congrArg (digest shake g.log.pub.pk msg >>= ·) (funext fun μ => gathered h.events (fun _ => rfl) (fun _ _ x y _ => ?_) fun _ _ _ _ => rfl)
  rcases x with _ | x
  · rfl
  · cases x <;> cases y <;> rfl
omit h
theorem writtenOut : WrittenOut := fun _ F T N C => by
  refine ⟨fun A => (success_relay blind_more C A).trans (adv_relay (fun ⟨o, m, l⟩ g' k g h => ?_) C A).symm,
    fun A => (success_relay blind_strong C A).trans (adv_relay (fun ⟨f, s⟩ g' k g h => ?_) C A).symm⟩
  · have a : Agree (model F T N) g'.log _ _ := h.agree (M := Graupel.model F T N)
    simp only [Model.oneMore, locked_count h, a.protects]
    rfl
  · simp only [unmarked, twice, Graupel.unmarked, Graupel.twice, valid_eq h, marks_eq h]
    rfl

/-! ## The dealer on seeds -/
section Beside
variable {Q Q' Z σ α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem keeps_left (p : Prog Q R α) (U) :
    (p.via fun z => call (R := Two R V) (Sum.inl z)).serve (Common.keeps ν) U = (·, U) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- Private oracles may stand above or below a host that passes their calls on. -/
theorem keeps_serve (g : (x : Q) → σ → Prog Q' R' (R x × σ)) {g' : (x : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V x × σ)}
    (left : ∀ x s, g' (.inl x) s = (g x s).via fun z => call (Sum.inl z)) (right : ∀ z s, g' (.inr z) s = (·, s) <$> call (Sum.inr z))
    (p : Prog (Q ⊕ Z) (Two R V) α) (s U) :
    (p.serve g' s).serve (Common.keeps ν) U = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (Common.keeps ν) U).serve g s := by
  induction p using Prog.induction_do generalizing s U with
  | hp a => rfl
  | hs γ l k ih => exact congrArg _ (funext fun b => ih b s U)
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases x with x | z
    · simp only [left, keeps_left, Common.keeps, serve_map, serve_call, bind_map_left, ih]
    · rw [right, serve_map, serve_call]
      rcases e : U z with _ | v <;> simp only [Common.keeps, e, serve_map, serve_sample, serve_pure, bind_map_left, pure_bind, map_pure, ih]
end Beside
open KeySeed (Expand unseeded raised)
variable {q d n M : ℕ} {B : QuantumSearcher F T N} (u : B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d n)
theorem pointwise : Law.Pointwise (Sum.elim Move.isOracle fun _ => true) (Sum.elim Move.isOracle fun _ => true) 1
    (seededRelay F T N).host := by
  rintro ((z | _ | _ | _) | z) s hx <;> first | cases hx | skip
  exacts [⟨call (Sum.inl (Move.oracle z)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
theorem lifted {c : Move (Graupel.scheme F T N) → Bool} {b : Bool} {β : Type} {p : Prog _ Move.Reply β} {m} (v : Law.Calls c p m) :
    Law.Calls (Sum.elim c fun _ : Expand => b) (p.via fun z => call (R := Two Move.Reply Expand.Ans) (Sum.inl z)) m :=
  one_mul m ▸ Hop.calls_via (k := 1) v fun x => ⟨(one_mul (c x).toNat).ge, fun _ => trivial⟩
theorem one_message (x) (k) : Law.Calls (!Move.isOracle ·) ((rule F T N).host x k) ((rule F T N).isMessage x).toNat := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases e' : (rule F T N).sort x
    · rw [Rule.sort_left e', Rule.isMessage, Rule.sort_map]; exact Rule.few (α := Unit) _ k rfl
    · cases e : k i
      · rw [Rule.host_bad e]; trivial
      · rw [Rule.sort_right e', Rule.host_ask e]; trivial
  · exact Rule.few (α := Unit) _ k rfl
  · exact Rule.few (α := Unit) _ k rfl
include u
theorem seeded_caps : (B.inside (seededRelay F T N)).Caps (Sum.elim Move.isOracle fun _ => true) 1 q d n :=
  ⟨u.1, fun _ => caps_serve (fun
      | .inl x, s => lifted ((Rule.passes (W := rule F T N) (α := Unit)).calls x s)
      | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ s v => mul_one 1 ▸ Quantum.plain_served pointwise v s) (u.2 _) _⟩
theorem seeded_alike (y) : Alike ((seededRelay F T N).run B.shadow y) ((B.inside (seededRelay F T N)).shadow y) :=
  Quantum.shadow_serve _ (u.2 _) (fun _ w => Quantum.stays_plain pointwise w) _ _
theorem seeded_sends (s : ∀ z, Law.Calls (Sum.elim (rule F T N).isMessage fun _ => false) (B.shadow z) M) (y) :
    Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) ((B.inside (seededRelay F T N)).shadow y) M :=
  ((seeded_alike u y).calls_iff M).1 (Law.calls_map.2 (one_mul M ▸ calls_serve (k := 1) (fun
    | .inl x, k => Law.calls_mono (lifted (one_message x k)) (Nat.one_mul _).ge
    | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩) (s _) _))
theorem seeded_same (y) : (relay F T N (unseeded B.shadow) y).Same (unseeded (B.inside (seededRelay F T N)).shadow y) := by
  refine .trans (.of_eq ?_) (.map (.serve (.of_alike (seeded_alike u y)) _ _) _)
  show Prod.fst <$> (Prod.fst <$> Prog.serve _ _ _).serve _ _ = Prod.fst <$> (Prod.fst <$> Prog.serve _ _ _).serve _ _
  erw [serve_map, serve_map, keeps_serve _ (rule F T N).host (g' := (seededRelay F T N).host) (fun _ _ => rfl) fun _ _ => rfl]
  erw [Functor.map_map, Functor.map_map, Functor.map_map]
  rfl
omit u
theorem quantumSeeded : QuantumSeeded := fun E F T N C ε B q d h M D t n f e r u s => by
  intro B' A Holds
  have main := KeySeed.quantumUnforgeable E F T N C ε B' q d h M D t n f e r (seeded_caps u) (seeded_sends u s)
  have pass : (keyed F T N C).chance (unseeded B.shadow) = Release.forge F T N C A := by
    refine Eq.trans ?_ ((pass_relay C _).trans (Prog.Same.pr (.left (.right _ fun _ => .serve (seeded_same u _) _ _) _) _))
    rw [pass_with]
    simp only [KeySeed.Keyed.chance, keyed, via_self, forgeWith, LawfulMonad.bind_assoc]
    rfl
  have clear : (keyedClear F T N C).chance (unseeded B.shadow) = Release.forgeClear F T N C A := by
    refine Eq.trans ?_ ((clear_relay C _).trans (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ =>
      .left (.serve (seeded_same u _) _ _) _) _))
    simp only [KeySeed.Keyed.chance, keyedClear, via_self, forgeClear, forgeWith, LawfulMonad.bind_assoc, bind_map_left,
      KeySeed.serve_const fun κ => noting F T N (clearEntries F T N κ)]
    rfl
  have all {m c} (v : KeySeed.Raised C ε B' q d h M D m c) : Holds m c := by
    refine ⟨(KeySeed.quantumTransfer _ _ _ _ _ _ (keyed F T N C) Move.isOracle B q d h D (fun x s u => ?_) u).trans
      (KeySeed.raised_mono (pass.trans_le v.1)), (KeySeed.quantumTransfer _ _ _ _ _ _ (keyedClear F T N C) Move.isOracle B q d h D
        (fun x s u => ?_) u).trans (KeySeed.raised_mono (clear.trans_le v.2.1))⟩
    all_goals
      rcases x with z | _ | _ | _ <;> first | cases u | skip
      exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  exact ⟨seeded_caps u, seeded_sends u s, all main.1, fun x a y b => all (main.2 x a y b)⟩
end Graupel.OnRequest.Carried
