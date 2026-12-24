import Glaze.Finer.Game.Statement.PinnedKeys
import Glaze.Finer.Game.Witness.Pinned
-- A copy of `Glaze.Game.Witness.PinnedKeys` for cells of 11 bits and more signers.
/-! # Glaze with key generation: the games are pinned -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical Generated
open Finset hiding image
open OnEngine (setup rules)
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop}

theorem Room.mono {Qa Qs Qr} {s s' : (In₂ Γ → ℕ) → ℕ} {x} (le : ∀ f, s' f ≤ s f) (h : Room Qa Qs Qr s x) : Room Qa Qs Qr s' x := by
  cases x
  case pool1 => exact ⟨(Nat.mul_le_mul_right _ (add_le_add_right (le _) _)).trans h.1, (le _).trans_lt h.2⟩
  case answer => exact (le _).trans_lt h
  all_goals trivial
theorem unasked_iff {O : Type} {RO : O → Type} {𝒮 : Scheme (types₅ Γ) O RO} {w : Log 𝒮} {x : Ident Γ.ρ} {m} :
    (∀ i run r, w.Started i run (.sign r) → (plainRequest r).share = holding x.k → r.msg ≠ m) ↔ Unasked w (held x) m := by
  refine forall₄_congr fun _ _ ⟨⟨_, _, _, _⟩, _, _, _⟩ _ => ?_
  simp [plainRequest, holding, held]
theorem numbered_le {R} {w : Log (scheme₅ Γ test)} (h : FewViews id R w) : #(numbered w) ≤ R := by
  obtain ⟨V, few, h⟩ := h
  refine (card_le_card fun a m => ?_).trans few
  obtain ⟨p, m', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_filter.1 m).1)
  obtain ⟨e, me, c⟩ := List.mem_filterMap.1 m'
  split at c
  · split at c <;> cases c
    exact h _ _ _ _ _ _ _ me rfl ‹_›
  · cases c
theorem lets₅ {R₀ Qa Qs Qr} : Lets (model₅ Γ test True R₀ Qa Qs Qr) (fun | .session x y => some (x, y.1) | _ => none) (fun _ => R₀) Qa Qs Qr := by
  refine fun w i run => ⟨fun t h => ?_, fun x h => ?_⟩
  · cases t
    case keygen =>
      refine lt_of_eq_of_lt (congrArg (List.countP · _) (funext fun e => ?_)) (h rfl)
      rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> first | rfl | exact decide_eq_decide.2 .rfl
    all_goals trivial
  cases x
  case session x y =>
    refine (serves₃ (under x w) i run).2 y ((h _ rfl).mono fun f => sum_filter_le ?_)
    rintro (⟨_, _, _ | x, o, _⟩ | _) a e <;> try cases x <;> cases o
    all_goals first | cases e | skip
    dsimp only at e
    split_ifs at e with c
    cases e
    simp [c]
  all_goals trivial
theorem keys : Keys := fun Γ test n Qr R R₀ => by
  refine ⟨fun _ _ => rfl, fun g x m s all few => bind_congr fun ok => congrArg pure (propext ?_), lets₅, fun f l => ?_⟩
  · exact and_congr_right fun _ => ⟨fun w => unasked_iff.1 w.2.2, fun w => ⟨all, numbered_le few, unasked_iff.2 w⟩⟩
  · exact counts (fun x _ => Pins.replies (fun z => laws₆ (.inl z)) x) fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _ | _ | _⟩ <;> exact ⟨rfl, rfl⟩

theorem tabled₆ : Tabled (ro laws₆) (hash₆ (Γ := Γ)) fun T b => T (.inl (.inl (.inl b))) := fun b T =>
  (tabled_ro _ (Sum.inl (.inl (.inl b))) T).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩
theorem win_eq₆ {R x sigs m s} {g : Config (scheme₆ π test)} (valid : ∀ l, π.checks (g.shared.keys l).1 (π.text (l, .inr x)) (sigs l)) (few : #(numbered (unsigned g.log)) ≤ R) :
    win₆ R (x, sigs, m, s) g = (· ∧ Unasked g.log (held x) m) <$> accepts hash₆ 55 x.k.pk m s := by
  simp only [win₆, forgedOn, each_pure, pure_bind]
  exact bind_congr fun ok => congrArg pure (propext (and_congr_right fun _ => ⟨fun w => unasked_iff.1 w.2.2, fun w => ⟨valid, few, unasked_iff.2 w⟩⟩))
theorem sure_win₆ {R x sigs m t} {g : Config (scheme₆ π test)} (z : x.k.2 = 0) (valid : ∀ l, π.checks (g.shared.keys l).1 (π.text (l, .inr x)) (sigs l)) (few : #(numbered (unsigned g.log)) ≤ R) :
    Sure (ro laws₆) (zeroSigned hash₆ x.k.pk m >>= fun σ => win₆ R (x, sigs, m, σ) g) t fun a _ => a ↔ Unasked g.log (held x) m :=
  (sure_signed tabled₆).bind fun _ _ e => win_eq₆ valid few ▸ sure_map.2 ((sure_accepts tabled₆ ((congrArg high z).trans high_zero) e).mono fun _ _ ok => and_iff_right ok)
theorem few₆ {R} {w : Log (scheme₆ π test)} (h : FewViews (𝒮 := scheme₆ π test) (·.1) R w) : #(numbered (unsigned w)) ≤ R := by
  obtain ⟨V, few, h⟩ := h
  refine numbered_le ⟨V, few, fun i run x y notes t b m e => ?_⟩
  obtain ⟨⟨_, _, _, _, _⟩ | _, m, c⟩ := List.mem_map.1 m <;> cases c
  exact h _ _ _ _ _ _ _ m e
theorem lets₆ {R₀ Qa Qs Qr} : Lets (modelOn (π := π) test call byKeys (fun _ k => k) R₀ Qa Qs Qr) (fun | .session x y => some (x, y.1) | _ => none) (fun _ => R₀) Qa Qs Qr := by
  refine fun w i run => ⟨fun t h => (lets₅ (unsigned w) i run).1 t fun c => lt_of_eq_of_lt ?_ (h c), fun x h => (lets₅ (unsigned w) i run).2 _ fun y m => ?_⟩
  · rw [unsigned, List.countP_map]
    exact congrArg (List.countP · _) (funext fun e => by rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl)
  · refine (h y (by cases x <;> exact m)).mono fun f => le_of_eq ?_
    simp only [asked, unsigned, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ => by rcases e with ⟨_, _, _ | _ | _ | _, _, _⟩ | _ <;> rfl)
theorem first₆ {R₀ Qr i run x} {n : Numbers} {w : Log (scheme₆ π test)} (q : Quiet w) : (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).allows w i run (.inr x) ↔ First n Qr x := by
  cases x
  case session x y =>
    refine first₃ (i := i) (run := run) (w := under x (unsigned w)) fun e m => ?_
    have q : Quiet (unsigned w) := q.map fun j => ⟨j, rfl⟩
    rw [Generated.under, q.none _ fun _ => rfl] at m
    cases m
  all_goals exact .rfl
theorem sure_probe₆ [Inhabited π.sig.Sig] {C i x tag m' m R₀ Qr t} {n : Numbers} {R : Log (scheme₆ π test) → ℕ} (all : ∀ k m s, π.checks k m s) (hi : i ∉ C)
    (few : ∀ w, w.events.countP (· matches .step ..) ≤ 2 → #(numbered (unsigned w)) ≤ R w) : Sure (ro laws₆) ((modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game C (fun a g => win₆ (R g.log) a g) (probe₆ i x tag m' m)) t
      fun a _ => a ↔ First n Qr x ∧ m' ≠ m := by
  refine sure_bind.2 (sure_true.bind fun y t _ => ?_)
  obtain ⟨pub, state, shared⟩ := y
  unfold probe₆
  refine sure_probing (S := scheme₆ π test) (b := First n Qr x) hi (fun _ _ => trivial) (first₆ quiet_start) fun g u _ p => sure_map.2 ?_
  refine (sure_bind.1 (sure_win₆ (g := g) (x := ⟨fun _ => {}, 0, 0, 0⟩) (sigs := default) rfl (fun _ => all ..) (few _ ?_))).mono fun _ _ w => w.mono fun _ _ w => w.trans ?_
  · obtain ⟨_, _, _, _, e⟩ := p
    rw [e, List.countP_cons, List.countP_append, List.countP_map, (List.countP_eq_zero (l := C.toList)).2 fun _ _ => by exact Bool.false_ne_true]
    split_ifs <;> simp
  · exact p.unasked rfl ⟨fun u => u _ _ _ ((p.started ..).2 ⟨rfl, rfl, rfl⟩) rfl, fun u _ _ _ d _ => by cases ((p.started ..).1 d).2.2; exact u⟩
theorem wired : Wired := fun Γ π _ test n Qr R R₀ => by
  refine ⟨fun _ _ => rfl, fun g x sigs m s valid few => win_eq₆ valid (few₆ few), lets₆,
    fun C i x tag m' m all two hi => pr_sure _ fun t => sure_probe₆ (R := fun _ => R) all hi fun w c => le_trans ?_ (c.trans two), fun f l => ?_⟩
  · refine (card_filter_le ..).trans ((List.toFinset_card_le _).trans ((List.length_map _).le.trans ?_))
    rw [unsigned, List.filterMap_map, List.countP_eq_length_filter, List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
    refine List.countP_mono_left ?_
    rintro (_ | _) - e
    exacts [rfl, nomatch e]
  · exact counts (fun x _ => Pins.replies laws₆ x) fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact ⟨rfl, rfl⟩
theorem lifts₆ {C cap Qr R R₀ r A} {n : Numbers} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (only : ∀ x, Within (! · matches .ideal _ (.coins ..)) (A x)) :
    Engined.forgeryW (π := π) (test := test) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) (Φ := Φ) r (Engined.lifted A) =
      (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).adv (.random laws₆) C (fun a g => win₆ (R g.log) a g) A := by
  let K := Engined.rest π test C cap n Qr R R₀
  let d : (y : K.Q) → K.R y := fun
    | .oracle z => (laws₆ z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
  have e : Engined.lifted (Φ := Φ) A = fun x => (A x.1).via fun y => (·.getD (d y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := K.face) (Γ := Φ) (.inl y)) :=
    funext fun x => congrArg (A x.1).via (funext fun y => by cases y <;> rfl)
  rw [e]
  refine (OnWire.Lifted.embedsW K (rules r) Φ A d).trans ?_
  refine congrArg (Env.random laws₆).Pr (play_eq (modelOn test _ _ _ R₀ n.Qa n.Qs Qr) C (fun a g => win₆ (R g.log) a g) A only fun y _ e => ?_)
  rcases y with _ | _ | _ | ⟨_, _ | _ | _ | _⟩
  case corrupt => exact congrArg pure (if_neg fun c => c.1).symm
  all_goals first | rfl | cases e
theorem messages : Messages := fun Γ π _ test C cap n Qr R₀ Φ r => by
  intro R wins
  refine ⟨fun A only => ?_, fun g x sigs m s valid => ?_, fun i x tag m' m all hi => ?_, fun f l some => ?_⟩
  · exact lifts₆ (R := R) only
  · exact win_eq₆ valid le_rfl
  · refine (lifts₆ (R := R) (A := probe₆ i x tag m' m) fun _ => ?_).trans ?_
    · unfold probe₆
      exact probing_within (fun _ => rfl) fun _ _ _ => rfl
    exact pr_sure _ fun t => sure_probe₆ (R := R) all hi fun _ _ => le_rfl
  · have : Nonempty ((Engined.rest π test C cap n Qr R R₀).I × Moulin.Engine.Crs (setup Γ C cap)) := ⟨((), fun _ => none), 0, 0, 0, 0, 0, 0, 0⟩
    exact counts some fun x => by rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, rfl⟩
theorem stores : Stores := fun _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun w e g i live new head =>
  ⟨_, { set := e.t.old, blocks := OnEngine.blocks e.t, last := i, named := 0, shares := some fun k j => OnEngine.coinAt (e.shares j) k }, rfl, by simp [Engined.store, live, new, head]⟩⟩

end Glaze.Game.Pinned
