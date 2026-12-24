import Cost.Proof.StepPick
import MoulinHelped.Counted.Proof.Forgery.KeyNext
import MoulinHelped.Counted.Proof.Programs.KeyHost
open Cost Shared.Gauss Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Forgery.Lattice
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinHelped.Counted.Programs MoulinHelped.Counted.Programs.Box MoulinHelped.Counted.Programs.Key
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps)
open MoulinMajority.IdealSigner (Use)
variable {j : At}

abbrev state (r : Cost.Rep Cover) : Cost.Rep Chain.State :=
  via' stateParts (Cost.both r (Cost.both mat (Cost.both vecQ (Cost.both (maybe (Cost.both (sized 2) bytes32)) keyTries))))
variable (C : Box.Caps)
theorem use_key : Made (2 ^ 20) fun c => ∀ [Capped C] (E : Library) [Dice E] [Flips E] δ b π [Gauss E δ π] f j (y : Scene × MoulinMajority.IdealSigner.Use) w,
    Cost.both (scene j) (useCall b) y w → Cost.Ex E δ (hashPort (b + 2 ^ 14) f) w
      (MoulinMajority.Reduction.simulate C y.1.1 y.1.2.1 y.1.2.2.1 y.2 (y.1.2.2.2.1, y.1.2.2.2.2)) (result j (useValue y.2)) c (most b π f + 100) := by
  refine ⟨Cost.pick (.comp .fst .snd) [.comp (block_key C).code (.pair .fst (.pair (arg 1) (arg 2))),
    .comp (next1_key C).code (.pair .fst (.pair (arg 1) (.pair (arg 2) (.pair (arg 3) (arg 4))))),
    .comp (next2_key C).code (.pair .fst (.pair (arg 1) (.pair (arg 2) (arg 3)))),
    .comp (next3_key C).code (.pair .fst (.pair (arg 1) (arg 2)))] 0, fun E _ _ δ b π g f j y w h => ?_, ?_⟩
  · have : Gap δ := ⟨g.slack⟩
    obtain ⟨s, u⟩ := y
    obtain ⟨hs, hu⟩ := h
    have tag (k : ℕ) (e : w.snd.fst = Cost.Val.num k) : run E (.comp .fst .snd) w = pure (Cost.Val.num k, 3) := e ▸ rfl
    cases u with
    | block no x =>
      obtain ⟨p, p', e, h1, h2⟩ := hu
      refine (Ex.pick (tag 0 (by rw [e]; rfl)) rfl (((block_key C).spec E δ b π f j (s, no, x) (pair w.fst (pair p p')) ⟨hs, h1, h2.1⟩).after
        (k := 15) (by simp only [run, nth, e]; rfl))).mono (fun _ _ => id) (by simp only [most, Nat.size_zero]; omega)
    | commit no i x W =>
      obtain ⟨p, p', p'', e, h1, h2, h3⟩ := hu
      refine (Ex.pick (tag 1 (by rw [e]; rfl)) rfl (((next1_key C).spec E δ b π f j (s, no, i, x, W)
        (pair w.fst (pair p (pair (code i) (pair p' p'')))) ⟨hs, h1, ⟨rfl, size_four i⟩, h2, h3⟩).after
        (k := 37) (by simp only [run, nth, e]; rfl))).mono (fun _ _ => id) (by simp only [most, Nat.size_one]; omega)
    | test no i x =>
      obtain ⟨p, p', e, h1, h2⟩ := hu
      refine (Ex.pick (tag 2 (by rw [e]; rfl)) rfl (((next2_key C).spec E δ b π f j (s, no, i, x)
        (pair w.fst (pair p (pair (code i) p'))) ⟨hs, h1, ⟨rfl, size_four i⟩, h2⟩).after
        (k := 25) (by simp only [run, nth, e]; rfl))).mono (fun _ _ => id) (by simp only [most, sz]; omega)
    | release no i =>
      obtain ⟨p, e, h1⟩ := hu
      refine (Ex.pick (tag 3 (by rw [e]; rfl)) rfl (((next3_key C).spec E δ b π f j (s, no, i)
        (pair w.fst (pair p (code i))) ⟨hs, h1, rfl, size_four i⟩).after
        (k := 15) (by simp only [run, nth, e]; rfl))).mono (fun _ _ => id)
        (by simp only [most, show Nat.size 3 = 2 by decide +kernel]; omega)
  · have : ∀ i, Sized (nth i) (2 * i + 1) := fun i => ⟨by induction i with | zero => decide | succ i ih => simp only [nth, Code.size]; omega⟩
    exact Sized.out.trans (by decide +kernel)

theorem back_key : Made 100 fun c => ∀ E j (α : Type) (r : Cost.Rep α) (s : Chain.State) o t w, state (pre j) s t → result j r o w →
    Ev E (pair t w) (back s o) (Cost.both (maybe r) (state (post j))) c 100 := by
  apply Exists.intro; refine ⟨fun E j α r s o t w ht hw => ?_, ?_⟩
  · have : Has _ s t := ⟨ht⟩
    exact (Ev.caseOption (back s) (ev_snd hw) (Ev.into' (inferInstance : Ev E _ (none, s) (Cost.both (maybe never) _) _ _)) fun x =>
      Ev.into' (inferInstance : Ev E _ (some x.a.1, (⟨s.A, s.T, s.named, x.a.2.1, x.a.2.2⟩ : Chain.State)) _ _ _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem used_key : Made (2 ^ 20 + 2 ^ 12) fun c => ∀ [Capped C] (E : Library) [Dice E] [Flips E] δ b π [Gauss E δ π] f j (u : MoulinMajority.IdealSigner.Use) (s : Chain.State) p t,
    useCall b u p → state (pre j) s t → Cost.Ex E δ (hashPort (b + 2 ^ 14) f) (pair p t) (MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) (.use u) s)
      (Cost.both (maybe (useValue u)) (state (post j))) c (most b π f + 2 ^ 24) := by
  apply Exists.intro; refine ⟨fun E _ _ δ b π _ f j u s p t hp ht => ?_, ?_⟩
  · have : Has _ u p := ⟨hp⟩; have : Has _ s t := ⟨ht⟩
    rw [reply_use]
    exact (Ex.caseOption (fun o : Option (Moulin.Proof.Class × Shared.Gauss.Key) => o.elim (pure (none, s)) fun n =>
        back s <$> MoulinMajority.Reduction.simulate C n.1.row (s.pk n.2) s.T u (s.tries, s.set)) inferInstance
      (Ex.pure (h := Ev.into' (inferInstance : Ev E _ (none, s) (Cost.both (maybe never) _) _ _))) fun z =>
      Ex.map (f := back s) (s := fun _ => Cost.both (maybe (useValue u)) (state (post j))) (e := ⟨rfl⟩)
        (h := Ex.from (x := ((z.a.1.row, s.pk z.a.2, s.T, s.tries, s.set), u)) (Ev.into' inferInstance) (use_key C |>.spec E δ b π f j _))
        (h' := fun y => Ev.via (inferInstance : Ev E _ s _ _ _) (ev_snd y.ok) (back_key.spec E j _ _ s y.a))).mono
      (fun _ _ => id) (by norm_num [wd_eq, size_log', most]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem opens_key : Made (2 ^ 8) fun c => ∀ (E : Library) j (x : Moulin.Proof.Class × Shared.Gauss.Key) (s : Chain.State) p t, Cost.both (sized 2) bytes32 x p →
    state (pre j) s t → Ev E (pair p t) (if s.named = none then (some s.T, { s with named := some x }) else (none, s))
      (Cost.both (maybe vecQ) (state (post j))) c (2 ^ 8) := by
  apply Exists.intro; refine ⟨fun E j x s p t hp ht => ?_, ?_⟩
  · have : Has _ x p := ⟨hp⟩; have : Has _ s t := ⟨ht⟩
    exact (Ev.into' inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem host_key : Made (2 ^ 21) fun c => ∀ [Capped C] (E : Library) [Dice E] [Flips E] δ b π [Gauss E δ π] f j φ (x : MoulinMajority.Reduction.Ask)
    (s : Chain.State) p t, ¬ x.isOra → (askPort b φ).call x (.inl p) → state (pre j) s t → Cost.Ex E δ (hashPort (b + 2 ^ 14) f) (pair p t)
      (MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) x s) (Cost.both ((askPort b φ).reply x) (state (post j))) c (most b π f + 2 ^ 25) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.id, .comp opens_key.code (.pair (.comp .snd .fst) .snd),
    .comp (used_key C).code (.pair (.comp .snd .fst) .snd)] 0, fun E _ _ δ b π _ f j φ x s p t hx hc ht => ?_,
    Sized.out.trans (by decide +kernel)⟩
  obtain ⟨_, ⟨⟩, hc, -⟩ := hc
  have tag (k : ℕ) (e : p.fst = Cost.Val.num k) : run E (.comp .fst .fst) (pair p t) = pure (Cost.Val.num k, 3) := e ▸ rfl
  cases x with
  | hashCall y => exact absurd rfl hx
  | publish k rho =>
    obtain rfl : p = code (1, k, rho) := hc
    exact (Ex.pick (tag 1 rfl) rfl ((Ex.pure (h := opens_key.spec E j (k, rho) s (code (k, rho)) t
      ⟨⟨rfl, (by cases k <;> decide : (code k).size ≤ 2)⟩, rfl, Small.out (α := Shared.Gauss.Key) rho⟩ ht)).after (k := 5) rfl)).mono (fun _ _ => id)
      (by simp only [most, Nat.size_one]; omega)
  | use u =>
    exact (Ex.pick (tag 2 hc.1) rfl (((used_key C).spec E δ b π f j u s _ t hc.2 ht).after (k := 5) (by rfl))).mono (fun _ _ => id)
      (by simp only [most, sz]; omega)
end MoulinHelped.Counted.Forgery.Lattice
