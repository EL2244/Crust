import MoulinUnaided.Statement.KeysFirst
import MoulinUnaided.Proof.Active.Written
/-! # The joint program runs the program of the keys that were drawn -/
noncomputable section
namespace MoulinUnaided.KeysFirst
open Classical Function Common Common.Channels Suite
open KeyChain (Plan Context Inner InnerAns siding)
open Crossed (Reader Cutter Side Use Holds Free Sides Outer OuterAns gate gated judge judged marking apart toClash held keyed net network_eq Asking faults terms)
open InUse (Uses)
variable {O K₀ K X Y Z Z' : Type} {RO : O → Type} {κ : Capsule K₀} {σ : Slots} {P : Plans (Publics κ σ)} (tag : Publics κ σ → Z → Z') (e : Publics κ σ)

def side (s : Side (P.at e)) : Side P.all := ((e, s.1), s.2)
theorem side_inj : Injective (side (P := P) e) := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
def lift (T : Holds (P.at e) κ σ) : Holds P.all κ σ := fun s => if s.1.1 = e then T (s.1.2, s.2) else none
theorem lift_side (T : Holds (P.at e) κ σ) (s) : lift e T (side e s) = T s := if_pos rfl
theorem lift_none : lift (P := P) (κ := κ) e (fun _ => none) = fun _ => none := funext fun _ => ite_self _
theorem lift_update (T : Holds (P.at e) κ σ) (s p) : lift e (update T s p) = update (lift e T) (side e s) p := funext fun t => by
  by_cases h : t = side e s
  · rw [h, update_self, lift_side, update_self]
  · rw [update_of_ne h, lift, lift]
    split_ifs with c
    · exact update_of_ne (fun q => h (by rw [← q, ← c]; rfl)) ..
    · rfl
theorem free_lift {party : Fin σ.U → P.Id} (T : Holds (P.at e) κ σ) (s a u) :
    Free (π := P.all) party (lift e T) (side e s) a u ↔ Free (π := P.at e) party T s a u := by
  refine and_congr (by rw [lift_side]) (and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h t p q => h (side e t) p (by rwa [lift_side]), fun h t p q => ?_⟩)))
  unfold lift at q
  split_ifs at q
  exacts [h _ p q, nomatch q]
def up : (y : Outer (P.at e) κ σ O Z) → Prog (Outer P.all κ σ O Z') (OuterAns P.all κ σ RO Z' K Y) (OuterAns (P.at e) κ σ RO Z K Y y)
  | .inl (.inl y) => .ask (.inl (.inl y)) .ret
  | .inl (.inr (.inl .keys)) => pure e
  | .inl (.inr (.inl (.send a))) => .ask (.inl (.inr (.inl (.send a)))) .ret
  | .inl (.inr (.inl (.half j c z))) => .ask (.inl (.inr (.inl (.half j c (tag e z))))) .ret
  | .inl (.inr (.inr (s, y))) => .ask (.inl (.inr (.inr (side e s, y)))) .ret
  | .inr (b, x) => .ask (.inr (b, ⟨e, x⟩)) .ret
theorem joint_eq (D : ∀ e, Reader (P.at e) κ σ O RO Z K Y) : joint tag D = .ask (.inl (.inr (.inl .keys))) fun e => (D e).via (up tag e) :=
  congrArg _ (funext fun e => congrArg (D e).via (funext fun y => by rcases y with (_ | (_ | _ | _) | ⟨_, _⟩) | ⟨_, _⟩ <;> rfl))
/-- The same calls below a gate or a judge, where `f` carries the last kind. -/
def below {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (y : Q) → Prog ((O ⊕ Public κ σ Z') ⊕ Q') (Two (Two RO (Public.Ans κ σ K)) R') (R y)) :
    (y : (O ⊕ Public κ σ Z) ⊕ Q) → Prog ((O ⊕ Public κ σ Z') ⊕ Q') (Two (Two RO (Public.Ans κ σ K)) R') (Two (Two RO (Public.Ans κ σ K)) R y)
  | .inl (.inl y) => .ask (.inl (.inl y)) .ret
  | .inl (.inr .keys) => pure e
  | .inl (.inr (.send a)) => .ask (.inl (.inr (.send a))) .ret
  | .inl (.inr (.half j c z)) => .ask (.inl (.inr (.half j c (tag e z)))) .ret
  | .inr y => f y
def useUp (y : Use (P.at e) κ σ) : Prog ((O ⊕ Public κ σ Z') ⊕ Use P.all κ σ) (Two (Two RO (Public.Ans κ σ K)) fun _ => Y) Y :=
  .ask (.inr (side e y.1, y.2.1, y.2.2.1, ⟨e, y.2.2.2⟩)) .ret
def cutUp {O' : Type} {RO' : O' → Type} : (y : Side (P.at e) ⊕ Bool × P.H e) →
    Prog (O' ⊕ Side P.all ⊕ Bool × P.all.H) (Two RO' (Two (fun _ => Unit) fun _ => Y)) (Two (fun _ => Unit) (fun _ => Y) y)
  | .inl s => .ask (.inr (.inl (side e s))) .ret
  | .inr y => .ask (.inr (.inr (y.1, ⟨e, y.2⟩))) .ret
def across : (y : O ⊕ Side (P.at e) ⊕ Bool × P.H e) → Cutter P.all O RO Y (Two RO (Two (fun _ => Unit) fun _ => Y) y)
  | .inl y => .ask (.inl y) .ret | .inr y => cutUp e y
variable [Inhabited Y] (party : Fin σ.U → P.Id)
theorem gate_up (D : Reader (P.at e) κ σ O RO Z K Y) (T : Holds (P.at e) κ σ × Prop) :
    (D.via (up tag e)).serve (gate (π := P.all) party) (lift e T.1, T.2) =
      (fun r => (r.1, lift e r.2.1, r.2.2)) <$> (D.serve (gate (π := P.at e) party) T).via (below tag e (useUp e)) := by
  rw [serve_via, via_serve]
  refine (serve_abs (fun T : Holds (P.at e) κ σ × Prop => (lift e T.1, T.2)) (fun y T => ?_) D T).symm
  rcases y with (_ | (_ | _ | _) | ⟨s, a, u, c⟩) | ⟨b, x⟩
  iterate 4 rfl
  · simp only [up, Prog.serve, gate, free_lift]
    split_ifs
    · simp only [Prog.via, below, Prog.bind, Prog.map_eq, lift_update, show held (π := P.all) (side e s) a u = held (π := P.at e) s a u from rfl]; congr!
    · rfl
  · simp only [up, Prog.serve, gate]
    rcases P.root e x with _ | k
    · rfl
    simp only [Option.map_some, Option.bind_some, show lift e T.1 ((e, k.1), b) = T.1 (k.1, b) from if_pos rfl]
    cases T.1 (k.1, b) <;> rfl
theorem gated_joint (D : ∀ e, Reader (P.at e) κ σ O RO Z K Y) : gated (π := P.all) party (joint tag D) =
    .ask (.inl (.inr .keys)) fun e => (gated (π := P.at e) party (D e)).via (below tag e (useUp e)) := by
  rw [joint_eq]
  refine congrArg (Prog.ask _) (funext fun e => ?_)
  have := gate_up tag e party (D e) (fun _ => none, False)
  rw [lift_none] at this
  show _ <$> Prog.serve _ _ _ = _
  rw [this, gated, via_map, Functor.map_map]
omit [Inhabited Y] in
theorem judge_up (D : Reader (P.at e) κ σ O RO Z K Y) (T : Holds (P.at e) κ σ) :
    (D.via (up tag e)).serve (judge (π := P.all) party) (lift e T) =
      (fun r => (r.1, lift e r.2)) <$> (D.serve (judge (π := P.at e) party) T).via (below tag e (cutUp e)) := by
  rw [serve_via, via_serve]
  refine (serve_abs (lift e) (fun y T => ?_) D T).symm
  rcases y with (_ | (_ | _ | _) | ⟨s, a, u, c⟩) | ⟨b, x⟩
  iterate 4 rfl
  · simp only [up, Prog.serve, judge, free_lift, show lift e T (side e s).peer = T s.peer from if_pos rfl]
    split_ifs
    · simp only [Prog.via, below, Prog.bind, Prog.map_eq, Prog.bind_assoc]
      refine congrArg _ (funext fun sent => ?_)
      have : held (π := P.all) (side e s) a u sent c = held (π := P.at e) s a u sent c := rfl
      simp only [this]
      split_ifs <;> simp only [Prog.via, below, cutUp, Prog.bind, Prog.pure_eq, lift_update] <;> congr!
    · rfl
  · rfl
variable [AddCommGroup K] [Fintype K] (F₀ : K₀ → Half κ σ (Context P.all κ σ Z') → K)
omit [Inhabited Y] in
theorem siding_up (inj : Injective (tag e)) (w : Drawn κ σ) (he : w.keys = e) {α : Type}
    (p : Prog ((O ⊕ Public κ σ Z) ⊕ Side (P.at e) ⊕ Bool × P.H e) (Two (Two RO (Public.Ans κ σ K)) (Two (fun _ => Unit) fun _ => Y)) α) :
    Prod.fst <$> (p.via (below tag e (cutUp e))).serve (siding F₀ w) (fun _ => none) =
      (Prod.fst <$> p.serve (siding (π := P.at e) (fun k x => F₀ k (carry tag e x)) w) fun _ => none).via (across e) := by
  let f : (Fin σ.n × κ.CT × κ.CT) ⊕ (Fin σ.n × Context (P.at e) κ σ Z) → (Fin σ.n × κ.CT × κ.CT) ⊕ (Fin σ.n × Context P.all κ σ Z') :=
    Sum.map id (Prod.map id (Sum.map (fun y => (tag e y.1, y.2)) fun y => ((e, y.1), y.2)))
  have hf : Injective f := Sum.map_injective.2 ⟨injective_id, injective_id.prodMap (Sum.map_injective.2
    ⟨inj.prodMap injective_id, fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩)⟩
  rw [serve_via, via_map, via_serve, show (fun _ => none : Origins κ σ (Context (P.at e) κ σ Z) K) =
    (fun U : Origins κ σ (Context P.all κ σ Z') K => U ∘ f) (fun _ => none) from rfl, ← serve_abs (fun U => U ∘ f)
      (h := fun x s => (below tag e (cutUp e) x).serve (siding F₀ w) s), Functor.map_map]
  rintro ((_ | _ | _ | ⟨j, c, z⟩) | _ | _) U
  · rfl
  · subst he; rfl
  · rfl
  · simp only [below, Prog.serve, siding, KeyChain.publicSide, byOrigin]
    cases Channels.slotOf (fun s => (w.2 s).1) j c none with
    | none => rfl
    | some s =>
      simp only [Option.elim, Suite.lookup, show (U ∘ f) (.inr (s, .inl (z, j, c))) = U (.inr (s, .inl (tag e z, j, c))) from rfl]
      cases U (.inr (s, .inl (tag e z, j, c))) with
      | some v => rfl
      | none =>
        refine congrArg (Prog.draw _) (funext fun v => congrArg (fun U => Prog.ret (v, U)) ?_)
        convert update_comp_eq_of_injective U hf (.inr (s, .inl (z, j, c))) (some v)
        rfl
  · rfl
  · rfl
omit [Inhabited Y] [AddCommGroup K] [Fintype K] in
theorem apart_up (p : Cutter (P.at e) O RO Y Prop) : apart (π := P.all) (p.via (across e)) =
    (apart p).via (Channels.through fun y : Option Bool × P.H e => (y.1, (⟨e, y.2⟩ : P.all.H))) := by
  let g (T : Sides P.all) : Sides (P.at e) := ⟨T.cut ∘ side e, T.read ∘ side e, T.late⟩
  rw [apart, apart, serve_via, via_map, via_serve, show (⟨fun _ => False, fun _ => False, False⟩ : Sides (P.at e)) =
    g ⟨fun _ => False, fun _ => False, False⟩ from rfl, ← serve_abs g, Functor.map_map]
  rintro (_ | s | ⟨b, x⟩) T
  · rfl
  · refine congrArg (fun c => Prog.ret ((), (⟨c, _, _⟩ : Sides (P.at e)))) (funext fun t => ?_)
    exact congrArg (T.cut (side e t) ∨ ·) (propext (side_inj e).eq_iff)
  · have one (φ : Side P.all → Prop) : (∃ k ∈ P.all.root ⟨e, x⟩, φ (k.1, b)) ↔ ∃ k ∈ P.root e x, φ (side e (k.1, b)) := by
      show (∃ k ∈ (P.root e x).map _, _) ↔ _
      cases P.root e x <;> simp [side]
    have key (c c' : Option Bool) (R R' : Side (P.at e) → Prop) (hc : c = c') (hR : R = R') :
        (.ask (.inr (c, ⟨e, x⟩)) fun r => .ret (r, ⟨T.cut ∘ side e, R, T.late⟩) : Prog (O ⊕ Option Bool × P.all.H) (Two RO fun _ => Y) (Y × Sides (P.at e))) =
        .ask (.inr (c', ⟨e, x⟩)) fun r => .ret (r, ⟨T.cut ∘ side e, R', T.late⟩) := by rw [hc, hR]
    refine key _ _ _ _ (if_congr (one _) rfl rfl) (funext fun t => congrArg (T.read (side e t) ∨ ·) (propext ((one (side e t = ·)).trans ?_)))
    simp only [(side_inj e).eq_iff]
omit e [Inhabited Y] in
theorem apart_joint (inj : ∀ e, Injective (tag e)) (D : ∀ e, Reader (P.at e) κ σ O RO Z K Y) :
    apart (judged (π := P.all) party F₀ (joint tag D)) = sample drawAll >>= fun w : Drawn κ σ =>
      (apart (judgedAt (π := P.at w.keys) party (fun k x => F₀ k (carry tag w.keys x)) (D w.keys) w)).via
        (Channels.through fun y : Option Bool × P.H w.keys => (y.1, (⟨w.keys, y.2⟩ : P.all.H))) := by
  rw [apart, judged, KeyChain.sided, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun w => ?_)
  dsimp only
  rw [← apart_up, apart, judgedAt, ← siding_up tag _ F₀ (inj _) w rfl, via_map, joint_eq]
  have := judge_up (RO := RO) (K := K) (Y := Y) tag (Drawn.keys w) party (D (Drawn.keys w)) fun _ => none
  rw [lift_none] at this
  refine congrArg (fun p => _ <$> Prog.serve marking (Prod.fst <$> p) _) ?_
  show Prog.serve _ (Prod.fst <$> Prog.serve _ (Prog.via (up tag (Drawn.keys w)) (D (Drawn.keys w))) fun _ => none) (fun _ => none) = _
  rw [this, Functor.map_map]
omit e [Inhabited Y] [AddCommGroup K] [Fintype K]
theorem joint_real : Joint := by
  intro O K₀ K X Y Z Z' RO κ σ P tag _ _ _ _ _ _ party F₀ F hashed D E
  rw [Crossed.real_eq, gated_joint]
  refine congrArg (sample drawAll >>= ·) (funext fun w => ?_)
  show _ = Prog.via _ (Prog.via _ _)
  rw [via_via]
  exact congrArg (Prog.via · _) (funext fun y => by rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl)
theorem claim (hK : Crossed.Claim) : Claim := by
  intro O K₀ K X Y Z Z' RO κ σ P tag _ _ _ _ _ _ party F₀ F hashed D E ip inj x₀
  have a := hK _ _ _ _ _ _ _ P.all κ σ party F₀ F (fun x => hashed x.1 x.2) (joint tag D) E ip x₀
  have b : E.Pr (aside (fun _ => unif Y) (apart (judged (π := P.all) party F₀ (joint tag D)))) ≤ E.Pr (ideal tag party F₀ D) := by
    rw [apart_joint tag party F₀ inj, aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ideal]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [law_sample, law_sample]
    refine mean_mono _ fun w _ => ?_
    rw [Env.law_true, Env.law_true]
    refine mean_mono _ fun s _ => (through_le E _ _ s).trans ?_
    rw [aside, mean_lawWith_map]
    refine mean_mono _ fun r _ => ind_mono fun q => q.resolve_right ?_
    rintro ⟨⟨_, _⟩, ⟨_, _⟩, -, -, ne, c⟩
    cases c; exact ne rfl
  have c : collision E (fun x => pure (hashed x.1 x.2)) (toTwo tag party F₀ hashed D x₀) ≤
      collision E (fun x => pure (x.1, hashed x.1 x.2)) (toTwo tag party F₀ hashed D x₀) := by
    have tw : Leaves (fun y => y.1.1 = y.2.1) (toTwo tag party F₀ hashed D x₀) := by
      rw [toTwo, toClash, apart_joint tag party F₀ inj, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
      refine fun w => (Written.kept_only (P := fun y : Option Bool × P.all.H => y.2.1 = Drawn.keys w) (Prog.Calls.via (o := fun _ => false) (k := 0)
        (fun y => by cases y <;> exact ⟨by simp, fun _ => trivial⟩) (.none _ 0)) fun _ q => absurd rfl q).bind fun r i => ?_
      show _ = _
      split_ifs with q
      · obtain ⟨⟨_, p⟩, ⟨_, p'⟩, -⟩ := q.choose_spec; exact (i _ p).trans (i _ p').symm
      · rfl
    exact Prog.Le.pr E (.bind_leaves tw fun y h => .ret fun q => ⟨q.1, Prod.ext h q.2⟩)
  rw [chance, joint_real O K₀ K X Y Z Z' RO κ σ P tag party F₀ F hashed D E]
  exact a.trans (by unfold toTwo at c ⊢; linarith)
theorem counts : Counts := by
  intro O K₀ K X Y Z Z' RO κ σ P tag _ _ _ _ _ _ party F₀ F hashed D E
  have pass {o : ∀ e, Outer (P.at e) κ σ O Z → Bool} {o' : Outer P.all κ σ O Z' → Bool} {m} (h₀ : o' (.inl (.inr (.inl .keys))) = false)
      (h : ∀ e y, (up (RO := RO) (K := K) (Y := Y) tag e y).Calls o' (1 * (o e y).toNat)) (c : ∀ e, (D e).Calls (o e) m) : (joint tag D).Calls o' m := by
    rw [joint_eq]
    exact ⟨by simp [h₀], fun e => by simpa [h₀] using Prog.Calls.via (h e) (c e)⟩
  refine ⟨fun k r d h => ⟨pass rfl (fun e y => ?_) fun e => (h e).oracles, pass rfl (fun e y => ?_) fun e => (h e).streams,
    fun j => pass rfl (fun e y => ?_) fun e => (h e).opens j⟩, fun t h => ⟨pass rfl (fun e y => ?_) fun e => (h e).1, pass rfl (fun e y => ?_) fun e => (h e).2⟩,
    fun h => pass rfl (fun e y => ?_) h⟩
  rotate_right
  · rcases y with (_ | (_ | _ | _) | ⟨_, _⟩) | ⟨b, x⟩ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | refine ⟨?_, fun _ => trivial⟩
    refine le_of_eq ((congrArg Bool.toNat (decide_eq_decide.2 ?_)).trans (one_mul _).symm)
    show (∃ k ∈ (P.root e x).map _, _) ↔ ∃ k ∈ P.root e x, _
    cases P.root e x <;> simp
  all_goals rcases y with (_ | (_ | _ | _) | ⟨_, _, _, _⟩) | ⟨_, _⟩ <;> first | trivial | exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem tasks (hJ : Counts) (hW : Written.Counted) : Tasks := by
  intro O K₀ K X Y Tk Dg RO κ σ P _ _ _ _ _ _ hash task number corrupt t₀ party G φ tag
  refine ⟨fun e k x => by rcases x with ⟨⟨_, _, _⟩, _, _⟩ | ⟨_, _ | _, _, _⟩ <;> rfl, fun F hashed D E x₀ => ⟨?_, fun k r d h => ((hW _ _ _ _ _ _ _ P.all κ σ party _ F hashed _ E _ G _ k r d
    ((hJ _ _ _ _ _ _ _ _ κ σ P tag party (Written.onInput φ party G) F (fun e x => hashed ⟨e, x⟩) D E).1 k r d h)).1 x₀).map⟩⟩
  have tw : Leaves (fun t => t.1.1 = t.2.1) (Written.toTasks φ party G F hashed (joint tag D) x₀) := by
    refine Leaves.map _ (Leaves.bind (P := fun r => ∃ e, ∀ y, r.2 y ≠ none → (Written.taskOf φ y.2).1 = e) (fun w => ?_) fun r ⟨e, i⟩ => ?_)
    swap
    · show _ = _
      split_ifs with q
      · obtain ⟨⟨a, p, p'⟩, -⟩ := q.choose_spec; exact (i _ p).trans (i _ p').symm
      · rfl
    obtain ⟨Pk, hP⟩ : ∃ Pk : Fin σ.n × Half κ σ (Context P.all κ σ _) → Prop, ∀ y, Pk y ↔ (Written.taskOf φ y.2).1 = Drawn.keys w := ⟨_, fun _ => .rfl⟩
    refine (Written.kept_only (P := Pk) ?_ fun _ q => absurd rfl q).mono fun r i => ⟨_, fun y q => (hP y).1 (i y q)⟩
    show Prog.Calls _ (Prog.via _ _) _
    rw [network_eq, gated_joint]
    show Prog.Calls _ (Prog.via _ (Prog.via _ (Prog.via _ _))) _
    rw [via_via, via_via]
    have l {β : Type} (j c x) (h : (Written.taskOf φ x).1 = Drawn.keys w) {k : K → Prog _ _ β}
        (hk : ∀ r, (k r).Calls (Sum.elim (fun _ => false) fun y => decide ¬ Pk y) 0) :
        ((spared (R := Two RO fun _ : Fin σ.n × Half κ σ (Context P.all κ σ _) => K) (Written.onInput φ party G) (fun s => (w.2 s).1)
        (fun s x => .ask (.inr (s, x)) .ret) (fun j c => .ret (κ.decaps (w.1 j).2 c)) j c none x).bind k).Calls
        (Sum.elim (fun _ => false) fun y => decide ¬ Pk y) 0 := by
      unfold spared; cases Channels.slotOf (fun s => (w.2 s).1) j c none; exacts [hk _, ⟨by simp [hP, h], fun _ => (hk _).mono (Nat.zero_le _)⟩]
    refine Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)
    rcases y with (y | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> simp only [below, useUp, side, Prog.via, net, exchange, Prog.bind, Prog.pure_eq, Prog.bind_assoc]
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
    · trivial
    · refine l _ _ _ ?_ fun _ => ?_; exacts [rfl, trivial]
    · refine l _ _ _ ?_ fun _ => l _ _ _ ?_ fun _ => ?_; exacts [rfl, rfl, trivial]
  exact Prog.Le.pr E (.bind_leaves tw fun y h => .ret fun q => ⟨q.1, Prod.ext h q.2⟩)
end MoulinUnaided.KeysFirst
