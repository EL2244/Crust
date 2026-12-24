import Ml87.Glaze.Game.Proof.Generated.EngineLazy
import Ml87.Glaze.Game.Proof.Engine.WireTop
import Ml87.Glaze.Game.Rate.Main
-- A copy of `Glaze.Game.Proof.Generated.EngineTop` at the constants of ML-DSA-87.
/-! # From the engine to the ideal coins of many keys -/
noncomputable section
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open MoulinUnaided.Joined (Comm same_leaves lazyT_eq ideal_eq real_eq serve_calls via_calls Cnt cnt_crs cnt_trapdoor cnt_answer)
open Moulin.Engine (Account prior Top Mid crs trapdoor nth)
open MoulinUnaided.Engine (Consistent honestPart)
open OnEngine (setup blocks layout coinAt named rules put clear onShared isIdeal answer_corrupt comm_answer comm_still make_named Gives Room map_sample setup_ok)
attribute [local irreducible] Prog.Same
variable {Γ : Setting} {π : Suite Γ.ρ} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {cap : ℕ} {n : Numbers} {Qr : ℕ}
  {R : Log (scheme₆ π test) → ℕ} {R₀ : ℕ}

abbrev Mod (π : Suite Γ.ρ) (test : ℕ → Pair → Prop) (n : Numbers) (Qr R₀ : ℕ) : Model (scheme₆ π test) := modelOn test _ _ _ R₀ n.Qa n.Qs Qr
def Blocked : Move (scheme₆ π test) → Prop | .ideal _ (.coins ..) | .corrupt _ => True | _ => False
theorem keeps_corrupt {x : Move (scheme₆ π test)} (h : ¬ Blocked x) (g : Config (scheme₆ π test)) :
    Leaves (fun r => r.2.log.Corrupt = g.log.Corrupt) ((Mod π test n Qr R₀).answer x g) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨c, x⟩
  · exact answer_corrupt (x := .oracle z) (fun h => h) g
  · exact answer_corrupt (x := .step i r x) (fun h => h) g
  · exact absurd trivial h
  · simp only [Model.answer]
    split_ifs
    · exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl
    · exact rfl
theorem comm_move (L) {x : Move (scheme₆ π test)} (h : ¬ Blocked x) (g : Config (scheme₆ π test)) (hc : g.log.Corrupt = (· ∈ C)) :
    Comm (onShared (onCoins (allAt C L))) ((Mod π test n Qr R₀).answer x) g := by
  have link (i y z) (hi : ¬ g.log.Corrupt i) : Comm (onCoins (allAt C L)) ((scheme₆ π test).link g.log.Corrupt i y) z := by
    rcases y with y | y
    · exact comm_still _ (call y) z
    · exact comm_register L _ _ y z (.inl ⟨i, by rwa [hc] at hi, rfl⟩)
  rcases x with z | ⟨i, r, x⟩ | i | ⟨c, x⟩
  · exact comm_answer (x := .oracle z) (fun h => h) g link
  · exact comm_answer (x := .step i r x) (fun h => h) g link
  · exact absurd trivial h
  refine .trans ?_ (Prog.Same.sample_map ..).symm
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) ?_
  simp only [Functor.map_map, Model.answer]
  split_ifs with e
  · simpa only [bind_pure_comp, bind_map_left, Functor.map_map, _root_.map_bind, onCoins] using (comm_register (RO := Hashes₆ Γ) L g.log.Corrupt c x g.shared (.inr (by cases x <;> simp_all [Blocked]))).then fun r =>
      pure (some r.1, ({ g with shared := r.2 } : Config (scheme₆ π test)))
  · simp only [pure_bind, bind_pure_comp]; exact .refl _
theorem store_new {x id} {t : Moulin.Engine.Task (setup Γ C cap)} {i₀} (u) {g : Config (scheme₆ π test)} (l : x ∈ g.shared.live)
    (h : (g.shared.coins x).coins id = none) (h' : (Moulin.Engine.honest t.old).head? = some i₀) : store (x, id) t u g =
    { g with shared.coins := update g.shared.coins x (put (g.shared.coins x) id ⟨t.old, blocks t, i₀, 0, ∅, some u⟩) } := by
  simp only [store, h, h', if_pos l]; rfl
theorem store_old {x id} {t : Moulin.Engine.Task (setup Γ C cap)} (u) {g : Config (scheme₆ π test)}
    (h : ¬ (x ∈ g.shared.live ∧ (g.shared.coins x).coins id = none)) : store (x, id) t u g = g := by
  unfold store; dsimp only; split
  · next e _ => exact if_neg fun l => h ⟨l, e⟩
  · rfl
variable (π test C cap n Qr R R₀) in
def both (x : (rest π test C cap n Qr R R₀).Call) (s : OnEngine.Tossed (setup Γ C cap) × Config (scheme₆ π test)) :
    Prog _ (Hashes₆ Γ) ((rest π test C cap n Qr R R₀).Reply x × OnEngine.Tossed (setup Γ C cap) × Config (scheme₆ π test)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translator x s.1).serve (Mod π test n Qr R₀).answer s.2

theorem simulate (hG : Gives) (hR : Room) (hρ : Γ.Δ.OnRows) {α β : Type}
    (k : α → Config (scheme₆ π test) → Prog _ (Hashes₆ Γ) β) (hk : ∀ a g c, k a { g with shared.coins := c } = k a g)
    (p : Prog (rest π test C cap n Qr R R₀).Call (rest π test C cap n Qr R R₀).Reply α) (w) (g : Config (scheme₆ π test)) (L)
    (hc : g.log.Corrupt = (· ∈ C)) :
    (p.serve (both π test C cap n Qr R R₀) (w, g) >>= fun r => k r.1 r.2.2).Same
      (sample (onShared (onCoins (allAt C L)) g) >>= fun g' =>
      p.serve ((rest π test C cap n Qr R R₀).functionality layout) (g', w) >>= fun r => k r.1 r.2.1) := by
  induction p generalizing w g L with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a g)).symm.trans (Prog.Same.right _ fun c => .of_eq (hk a g c).symm)
  | draw d f ih => exact (Prog.Same.right (sample d) fun b => ih b w g L hc).trans (Prog.Same.sample_comm d _ fun b g' =>
      (f b).serve ((rest π test C cap n Qr R R₀).functionality layout) (g', w) >>= fun r => k r.1 r.2.1)
  | ask x f ih =>
    have e {σ : Type} (h) (s : σ) (k : α × σ → Prog _ (Hashes₆ Γ) β) : ((Prog.ask x f).serve h s >>= k) =
        h x s >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x s) _ _
    simp only [e]
    rcases x with x | ⟨_ | ⟨y, id⟩, ⟨ρ, pts⟩ | ⟨a, u, out⟩⟩
    · by_cases hx : Blocked x
      · rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact hx.elim | exact ih none w g L hc
      have e₁ : both π test C cap n Qr R R₀ (.inl x) (w, g) = (fun r => (r.1, w, r.2)) <$> (Mod π test n Qr R₀).answer x g := by
        rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first
          | exact absurd trivial hx | simp only [both, translator, serve_map, serve_call, Functor.map_map]
      have e₂ (g') : (rest π test C cap n Qr R R₀).functionality layout (.inl x) (g', w) =
          (fun r => (r.1, r.2, w)) <$> (Mod π test n Qr R₀).answer x g' := by
        rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact absurd trivial hx | rfl
      simp only [e₁, e₂, bind_map_left]
      exact (same_leaves (keeps_corrupt hx g) fun r hr => ih r.1 w r.2 L (hr.trans hc)).trans
        ((comm_move L hx g hc).then fun r =>
          (f r.1).serve ((rest π test C cap n Qr R R₀).functionality layout) (r.2, w) >>= fun r => k r.1 r.2.1)
    · simp only [MoulinUnaided.Engine.Rest.functionality, both, translator]
      by_cases h : w.length < cap
      · simp only [if_pos h, serve_map, serve_sample, bind_map_left]
        exact (Prog.Same.right _ fun c => ih (some c) _ g L hc).trans (Prog.Same.sample_comm ..)
      · simp only [if_neg h]
        exact ih none w g L hc
    · exact ih none w g L hc
    · exact ih none w g L hc
    by_cases ha : Consistent layout w a u out
    swap
    · simp only [MoulinUnaided.Engine.Rest.functionality, both, translator, if_neg ha, if_neg (fun h : True ∧ _ => ha h.2)]
      exact ih none w g L hc
    let F (g' : Config (scheme₆ π test)) :=
      (f (some ())).serve ((rest π test C cap n Qr R R₀).functionality layout) (g', w) >>= fun r => k r.1 r.2.1
    let new := y ∈ g.shared.live ∧ (g.shared.coins y).coins id = none
    have e₁ : (both π test C cap n Qr R R₀ (.inr (some (y, id), .final a u out)) (w, g)).Same (pure (some (), w, if new then
        { g with shared.coins := update g.shared.coins y (put (g.shared.coins y) id (named a u out)) } else g)) := by
      simp only [both, translator, if_pos ha, serve_map, serve_call, Model.answer, register]
      rw [if_pos nofun, hc]
      by_cases l : y ∈ g.shared.live
      · rw [if_pos l, make_named hR hρ ha]
        simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
        refine (Prog.Same.sample_pure ..).trans (.of_eq ?_)
        by_cases h : (g.shared.coins y).coins id = none
        · rw [if_pos h, if_pos ⟨l, h⟩]
        · rw [if_neg h, if_neg fun c : new => h c.2, update_eq_self]
      · rw [if_neg l, if_neg fun c : new => l c.1]
        simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
        exact Prog.Same.sample_const ..
    have e₂ (g') : ((rest π test C cap n Qr R R₀).functionality layout (.inr (some (y, id), .final a u out)) (g', w) >>= fun r =>
        (f r.1).serve ((rest π test C cap n Qr R R₀).functionality layout) r.2 >>= fun r => k r.1 r.2.1).Same
        (sample (named a u out).deal >>= fun x => F (store (y, id) a.t (OnEngine.kept (C := C) a.t.old x) g')) := by
      refine .trans ?_ (Prog.Same.sample_map _ (OnEngine.kept (C := C) a.t.old) fun x => F (store (y, id) a.t x g'))
      rw [← hG Γ C cap w a u out ha]
      refine .trans (.of_eq ?_) (Prog.Same.sample_map ..).symm
      simp only [MoulinUnaided.Engine.Rest.functionality, MoulinUnaided.Engine.Rest.handOver, ha, and_self, if_true, LawfulMonad.bind_assoc]
      rfl
    refine .trans (Prog.Same.left e₁ _) (.trans ?_ (Prog.Same.right _ e₂).symm)
    rw [pure_bind]
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    by_cases h : new
    · rw [if_pos h]
      refine (ih (some ()) w { g with shared.coins := update g.shared.coins y (put (g.shared.coins y) id (named a u out)) } ((y, id) :: L) hc).trans
        (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) ?_))
      show (sample (allAt C ((y, id) :: L) (update g.shared.coins y (put (g.shared.coins y) id (named a u out)))) >>= _).Same _
      rw [allAt_new rfl L h.2]
      refine .trans (Prog.Same.sample_bind ..) (Prog.Same.sample_right _ fun z hz => .trans (Prog.Same.sample_map ..) (.of_eq ?_))
      simp only [store_new (g := { g with shared.coins := z }) _ h.1 ((allAt_none hz).2 h.2) ha.2.2.1]
      rfl
    · rw [if_neg h]
      refine (ih (some ()) w g L hc).trans (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (Prog.Same.sample_right _ fun z hz => ?_)))
      simp only [store_old (g := { g with shared.coins := z }) _ fun c => h ⟨c.1, (allAt_none hz).1 c.2⟩]
      exact (Prog.Same.sample_const ..).symm
theorem translates (hG : Gives) (hR : Room) (hρ : Γ.Δ.OnRows) (B) :
    ((rest π test C cap n Qr R R₀).after layout).ideal.chance B ≤ won C n Qr R R₀ (translate B) := by
  let K := (rest π test C cap n Qr R R₀).after layout
  let goal : Goal (scheme₆ π test) (Claimed π) := fun a g => forgedOn (fun _ vk m s => pure (π.checks vk m s)) (R g.log) a g
  let M := Mod π test n Qr R₀
  have h : ((decide ·) <$> M.game C goal (translate B)).Same (Hop.play K.init K.answer K.last B) := by
    refine .trans (.of_eq ?_) (.trans (Prog.Same.right (scheme₆ π test).setup fun x => (simulate hG hR hρ (fun f g => (decide ·) <$> goal f g)
      (fun _ _ _ => rfl) (B (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)) [] ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩ []
        (funext fun i => by simp [Log.Corrupt])).trans ((Prog.Same.sample_map ..).trans ((Prog.Same.sample_map ..).trans
          (Prog.Same.sample_pure ..)))) (.of_eq ?_))
    · rw [Model.game, Model.play, LawfulMonad.bind_assoc, _root_.map_bind]
      refine congrArg _ (funext fun x => ?_)
      simp only [translate, serve_map, serve_serve_pair, bind_map_left, _root_.map_bind]
      congr!
    · let F (y : _ × K.σ) := (B y.1).serve K.answer y.2 >>= fun r => K.last r.1 r.2
      exact ((bind_map_left (fun r => (r.1, r.2, [])) (rest π test C cap n Qr R R₀).init F).trans (bind_map_left _ (scheme₆ π test).setup _)).symm
  rw [Moulin.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1,
    show won C n Qr R R₀ (translate B) = ((Env.random laws₆).law (M.game C goal (translate B)) True).toReal from rfl]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe (h.lazy_eq laws₆ fun _ => none)) true).symm.trans ?_))
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  exact if_pos (by simp)

attribute [local irreducible] layout crs trapdoor Moulin.Engine.answer
theorem draw_same (hG : Gives) {v a u out coins} (hc : Consistent layout coins a u out) (w) :
    (draw (π := π) (test := test) (C := C) (cap := cap) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) v a u out w).Same
      (sample (given prior (a.Agrees u)) >>= fun u' => (rest π test C cap n Qr R R₀).enter v (honestPart (a.entry u' out)) w) := by
  let f (x : ℕ → Party Γ.ρ → Coin) : Prog (Hash₆ Γ) (Hashes₆ Γ) (Unit × Config (scheme₆ π test)) := pure ((), store v a.t x w)
  exact (Prog.Same.sample_map _ _ f).symm.trans (hG Γ C cap coins a u out hc ▸ Prog.Same.sample_map _ _ f)
theorem draw_right (hG : Gives) : (draw (π := π) (test := test) (C := C) (cap := cap) (n := n) (Qr := Qr) (R := R) (R₀ := R₀)).Right layout :=
  fun v a u out coins w T _ hc => by
  have := draw_same (π := π) (test := test) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) (v := v) hG hc w
  unfold Prog.Same at this
  simp only [lazyT_eq]
  exact this _ _ T
theorem drawn_same (hG : Gives) (x w) :
    (((draw (π := π) (test := test) (C := C) (cap := cap) (n := n) (Qr := Qr) (R := R) (R₀ := R₀)).after layout).answer x w).Same
      (((rest π test C cap n Qr R R₀).after layout).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same (draw.functionality layout (.inr (some v, .final a u out)) w)
    ((rest π test C cap n Qr R R₀).functionality layout (.inr (some v, .final a u out)) w)
  simp only [MoulinUnaided.Engine.Draw.functionality, MoulinUnaided.Engine.Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
/-- The marks of `Counted₆`. -/
def costly : Move (scheme₆ π test) → Bool := (· matches .step .. | .ideal _ (.coins ..))
theorem calls_translate {c : Move (scheme₆ π test) → Bool} {t : Bool} (h : ∀ x y, (c (.ideal none (.coins x y))).toNat ≤ t.toNat)
    {d : (rest π test C cap n Qr R R₀).Call → Bool} (h1 : ∀ x, (c x).toNat ≤ (d (.inl x)).toNat) (h2 : ∀ y, t.toNat ≤ (d (.inr y)).toNat) (x w) :
    Law.Calls c (translator x w) (d x).toNat := by
  rcases x with x | ⟨_ | v, _ | _⟩
  · rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact ⟨h1 _, fun _ => trivial⟩ | trivial
  · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translator]; split_ifs; exacts [⟨(h ..).trans (h2 _), fun _ => trivial⟩, trivial]

/-! ## Over ideal channels -/
theorem reduce_calls {c : Move (scheme₆ π test) → Bool} {d : (rest π test C cap n Qr R R₀).Call → Bool}
    {o : Moulin.Engine.Move (rest π test C cap n Qr R R₀).face → Bool} (h0 : ∀ x w, Law.Calls c (translator x w) (d x).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : (rest π test C cap n Qr R R₀).I × _ → _} {k} (hA : ∀ i, Law.Calls o (A i) k) (r i) : Law.Calls c (reduce r A i) k := by
  let e : Top (rest π test C cap n Qr R R₀).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest π test C cap n Qr R R₀).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Moulin.Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) h0 (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x t => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    by_cases hx : ∃ z, x = .base (.inl z)
    · obtain ⟨z, rfl⟩ := hx
      simp only [Moulin.Engine.answer]
      exact .ite (.map _ (.call (h3 z ▸ le_rfl))) trivial
    · have := fun y => h4 x y fun z e => hx ⟨z, e⟩
      refine cnt_answer (F := (rest π test C cap n Qr R R₀).face) (e := e) (fun _ _ => rfl) (fun v y => ?_) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
      · exact ⟨this (v, y), fun _ => trivial⟩
      rcases y with z | y
      exacts [absurd ⟨z, e⟩ hx, this y]
theorem few {U : PieceSet Γ.ρ} (hρ : Γ.ρ ∈ rows) (h : C ⊆ U.1) : #C < Γ.ρ.T := by
  have := card_le_card h
  have := (by decide : ∀ ρ ∈ rows, 0 < ρ.T) _ hρ
  have := U.2; omega
attribute [local irreducible] reduce Law.Calls in
theorem toCoins_of (hF : OnEngine.Fits) (hG : Gives) (hR : Room) : ToCoins := by
  intro Γ π test C cap n Qr R R₀ r A row sized hC cnt
  have c : Counted₆ n (reduce r A) := fun i =>
    ⟨reduce_calls (d := Sum.elim Move.isOracle fun _ => false) (calls_translate (t := false) (fun _ _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) (fun x => (cnt x).1) r i,
    reduce_calls (c := costly) (d := Sum.elim (!Move.isOracle ·) fun _ => true) (calls_translate (t := true) (fun _ _ => le_rfl)
      (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact le_rfl | exact Nat.zero_le _) fun _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun x _ h => by
        rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) (fun x => (cnt x).2) r i⟩
  have e := drawn_same (π := π) (test := test) (C := C) (cap := cap) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) hG
  have := MoulinUnaided.engine_realizes_drawn _ _ _ draw (rules r) A (setup_ok row hC) (hF Γ C cap) (draw_right hG)
  refine ⟨((real_eq ((rest π test C cap n Qr R R₀).after layout) _ e ..).symm.trans_le this).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_pos _).le) _), c⟩
  unfold reduce
  exact (ideal_eq ((rest π test C cap n Qr R R₀).after layout) _ e _).trans_le (translates hG hR sized _)

/-! ## On real messages -/
section
open MoulinUnaided.EngineWire (naming Bounded)
open MoulinUnaided.EngineWire.Join (netMark)
open MoulinUnaided.JoinedReal (cnt_trapdoors cnt_shared)
open OnWire (limits desk compile cost calls_compile)
variable {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} {r : ℕ}
theorem compiles (hρ : Γ.ρ ∈ rows) (hC : #C < Γ.ρ.T) (hF : OnEngine.Fits)
    {A : MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr R R₀).face Φ (Claimed π)} {m q} (hA : Bounded A m q) :
    forgeryW r A ≤ (MoulinUnaided.Engine.Shared.game (naming limits _) (rules r) ((rest π test C cap n Qr R R₀).after layout)).chance (compile A) +
      cost (rules r) ((rest π test C cap n Qr R R₀).after layout) A m q := by
  have hG := setup_ok (R := cap) hρ hC
  have h₁ := MoulinUnaided.EngineWire.From.reals (rules r) ((rest π test C cap n Qr R R₀).after layout) (OnWire.wired A)
    fun w x => MoulinUnaided.EngineWire.From.calls_from limits w hA x _
  have h₂ := MoulinUnaided.EngineWire.From.middle (rules r) limits (rest π test C cap n Qr R R₀) A hG (hF Γ C cap) (fun _ _ _ _ => rfl) hA
    (fun s => (desk s).seeded) fun s h a u e => by
      simp only [desk] at e
      split_ifs at e with c
      cases c; cases e
      refine ⟨rfl, rfl, fun j _ => ?_⟩
      have : j.val < 128 := (hG.1 j).2
      simp [nth, this]
  have h₃ := MoulinUnaided.EngineWire.From.ideals (rules r) limits ((rest π test C cap n Qr R R₀).after layout) (OnWire.wired A) hG (hF Γ C cap)
  exact h₁.trans (add_le_add_left (h₂.trans h₃) _)
attribute [local irreducible] MoulinUnaided.Engine.Shared.trapdoors MoulinUnaided.Engine.Shared.answer named compile in
theorem reduceW_calls {c d : Move (scheme₆ π test) → Bool} {t : Bool}
    (h0 : ∀ x w, Law.Calls c (translator (C := C) (cap := cap) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) x w) (Sum.elim d (fun _ => t) x).toNat)
    {A : MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr R R₀).face Φ (Claimed π)} {k}
    (hA : ∀ i, Law.Calls (netMark (F := (rest π test C cap n Qr R R₀).face) (Sum.elim d fun _ => t) t) (compile A i) k) (i) :
    Law.Calls c (reduceW r A i) k := by
  let b : (rest π test C cap n Qr R R₀).Call → Bool := Sum.elim d fun _ => t
  let e : Top (rest π test C cap n Qr R R₀).face → Bool | .base y => b y | _ => false
  have ideal {β : Type} {p : Mid (rest π test C cap n Qr R R₀).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow b) (Moulin.Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduceW translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := b) h0 (Law.calls_map.2 (serve_calls (c := onBelow b) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact cnt_shared (F := (rest π test C cap n Qr R R₀).face) (e := e) (b := b) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
attribute [local irreducible] reduceW Law.Calls compile in
theorem toCoinsW_of (hF : OnEngine.Fits) (hG : Gives) (hR : Room) : ToCoinsW := by
  intro Γ π test C cap n Qr R R₀ Φ r A m q row sized hC hA cnt
  have c : Counted₆ n (reduceW r A) := fun i =>
    ⟨reduceW_calls (d := Move.isOracle) (t := false) (calls_translate (t := false) (fun _ _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl)
      (fun i => one_mul n.q ▸ calls_compile (k := 1) (fun x => by
        rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) (fun x => (cnt x).1) i) i,
    Law.calls_mono (reduceW_calls (c := costly) (d := (!Move.isOracle ·)) (t := true) (calls_translate (t := true) (fun _ _ => le_rfl)
      (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact le_rfl | exact Nat.zero_le _) fun _ => le_rfl)
      (fun i => calls_compile (k := 2) (fun x => by
        rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
        (fun x => (cnt x).2) i) i) (Nat.mul_div_le _ _)⟩
  have ok := setup_ok (R := cap) row hC
  have := MoulinUnaided.Engine.claimSharedDrawn _ _ _ draw (rules r) (naming limits _) (compile A) ok
    (MoulinUnaided.matrix_names _ _ ok) (hF Γ C cap) (draw_right hG)
  refine ⟨(compiles row hC hF hA).trans ((add_le_add_left this _).trans
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_pos _).le) _) _)), c⟩
  unfold reduceW
  exact (ideal_eq ((rest π test C cap n Qr R R₀).after layout) _ (drawn_same hG) _).trans_le (translates hG hR sized _)
theorem totalW_mono {A : MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr R R₀).face Φ (Claimed π)} {m q} {x y : ℝ} (h : x ≤ y) :
    totalW r A m q x ≤ totalW r A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
attribute [local irreducible] reduceW totalW forgeryW Law.Calls in
theorem onRealMessages_of (h : ToCoinsW) (hU : UnforgedWired) : OnRealMessages := by
  intro Γ π _ test C cap n Qr R _ R₀ Φ r U j A m q n' B ready sub hA cnt
  obtain ⟨a, c⟩ := h Γ π test C cap n Qr _ R₀ Φ r A m q ready.row.1 ready.sized (few ready.row.1 sub) hA cnt
  exact a.trans (totalW_mono (hU Γ π test C n Qr R R₀ U j _ ready sub c))
attribute [local irreducible] reduceW totalW forgeryW Law.Calls in
theorem closedEngine_of (h : ToCoinsW) (hU : ClosedWired) : ClosedEngine := by
  intro ρ row lt L Qa Qs k qM Γ n n' a s t π _ C cap Qr R₀ _ Φ r U j A m q sub hA cnt A' B bound
  obtain ⟨e, c⟩ := h Γ π _ C cap n Qr _ R₀ Φ r A m q row (familySizes.2.1 ρ row L) (few (Γ := Γ) row sub) hA cnt
  obtain ⟨u₁, u₂⟩ := hU ρ row lt L Qa Qs k qM a s t π C Qr R₀ U j A' sub c
  exact ⟨e.trans (totalW_mono u₁), u₂⟩
end

end Glaze.Game.Generated.Engined
