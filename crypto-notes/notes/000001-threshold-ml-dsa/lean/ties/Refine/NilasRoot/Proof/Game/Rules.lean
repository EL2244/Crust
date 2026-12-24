import Refine.NilasRoot.Proof.Game.Top
import Refine.Nilas.Proof.Game.Rows
/-! # The rules on oracles pass through the reduction -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas.Code
open _root_.NilasRoot (Root Vouched sharedH)
variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {n : ℕ} {C : Calls Y}
  (F : Face Y root) (W : Tester C.toOutside)

/-- The relay, on notes that also keep the input. -/
def noting' (x : Move Y root) (s : Notes × Input root) : Under F n (x.Reply × Notes × Input root) :=
  (fun v => (v.1, v.2, s.2)) <$> relay F W s.2 x s.1
theorem serve_noting' {α : Type} (p : Prog (Move Y root) Move.Reply α) (t : Notes) (i : Input root) :
    (p.serve fun x s => up (noting' (n := n) F W x s)) (t, i) = up ((fun r => (r.1, r.2, i)) <$> p.serve (relay F W i) t) := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask x k ih =>
    show Prog.bind (Prog.via _ (Prog.bind _ _)) _ = Prog.via _ (Prog.bind (Prog.bind _ _) _)
    rw [Nilas.Code.via_bind, bind_bind, bind_bind, Nilas.Code.via_bind]
    exact congrArg _ (funext fun v => ih v.1 v.2)
def layer' : Layer (Input root) (Move.Reply (Y := Y) (root := root)) (Output F.Aux) (Input root)
    (Two (join F n).all.V (join F n).game.R) (_root_.NilasRoot.Output (join F n) × Vouched Y.I) :=
  ⟨Notes × Input root, Empty, Nothing, fun _ => .pure (), fun i => pure (i, ⟨[], fun _ => none, 0, []⟩, i),
    fun x s => up (noting' F W x s), fun o s => pure (o.read F W (C.mat s.2.2.1) s.2.2.1)⟩
theorem run_layer' (A : Adversary F) : (layer' (n := n) F W).run A = toJoin F W C.mat A := by
  funext i
  have e : (layer' (n := n) F W).run A i = aside (fun _ => .pure ()) (up (toJoin F W C.mat A i)) := by
    show aside _ (Prog.bind (Prog.serve (fun x s => up (noting' F W x s)) (A i) _) _) = aside _ (Prog.via _ (Prog.bind _ _))
    rw [serve_noting', Nilas.Code.via_bind]
    show aside _ (Prog.bind (Prog.via _ (Prog.bind _ _)) _) = _
    rw [Nilas.Code.via_bind]; exact congrArg _ (bind_bind ..)
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _

theorem bounds_toJoin {A : Adversary F} {N qI} (v : Rules) (hN : ∀ i, (A i).Calls (fun x => !x.isOracle) N)
    (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) (h : v.Bounds Move.isOracle A) :
    (v.under id ((1 + 128 * qI) * (N + 2))).Bounds Sum.isLeft (toJoin (n := n) F W C.mat A) := by
  obtain ⟨j, -⟩ := root.start
  rw [← run_layer']
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layer' F W) Move.isOracle Sum.isLeft id (fun x s hx => ?_)
    ⟨(⟨[], fun _ => none, 0, []⟩, j, (0, 0), [])⟩ A v _ ((Hop.owns _ _ _ _ _ _ _ _ (layer' F W) _ _ A N fun i => (hN i).law).1
      (fun _ => True) _ ⟨fun _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩) h
  · rcases x with z | x | _ | _ <;> try cases hx
    · exact ⟨.ask (.inl (.inl (.inr (.inl z)))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · cases x <;> cases hx
      next z =>
        refine ⟨up (oracles F (call z)), ?_, fun k => ?_⟩ <;> cases z <;> first | rfl | exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · have c := (relay_oracle (n := n) F W hV s.2 x s.1).map (f := fun v => (v.1, v.2, s.2))
    rw [if_neg hx] at c
    exact Law.spends_of_calls (calls_up c.law) le_rfl fun _ _ _ => trivial

theorem secureRules_of (hc : Carried) (hb : Nilas.BoundRules) (hr : ShortLived.RowsFit) : SecureRules := by
  intro Y Z₀ _ root F C W n N U w w₀ qI A v ok nd hA hv hI hV hw
  obtain ⟨c1, c2, -⟩ := hc Y Z₀ root F C W n A ok nd
  have b := bounds_toJoin (n := n) F W v (fun i => (hA i).1) hV hv
  obtain ⟨m, -, r⟩ := ((under n F nd).2 (toJoin F W C.mat A)).2 N U w w₀ qI hI hw fun i => moves_toJoin F W (hA i) hV
  exact ⟨b, c1.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (c2.trans (add_le_add_right (hb Y.P Y.I _ _ _ n N U w qI _ _
    (hr Y.row (List.mem_of_find?_eq_some ok) Y.row.cap).1 hI m (r _ b)) _))) _)⟩
theorem joinCosts : JoinCosts := by
  intro Y Z₀ root F C W n nd
  refine ⟨join_ok n F nd, (under n F nd).1, fun A N qI hV hN i => ?_⟩
  have := Prog.Calls.serve (k := 1) (h := relay (n := n) F W i) (o' := Sum.isRight) (fun x u =>
    (calls_relay F W hV _ (!·.isOracle) (!·.isOracle) (j := 0) (k := 1) (fun _ => rfl) (fun _ _ => rfl)
      (fun x h => by simpa using h) (relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => le_rfl)
      (fun _ _ => le_rfl) i x u).mono (by cases x <;> simp [Move.isOracle])) (hN i) ⟨[], fun _ => none, 0, []⟩
  rw [one_mul] at this
  have e : (fun x : (join F n).all.Z ⊕ (join F n).game.Q => !x.isLeft) = Sum.isRight := funext fun x => by cases x <;> rfl
  rw [e]
  exact this.map.law
theorem secureAtRows_of (hs : Secure) : SecureAtRows := by
  intro Y Z₀ _ root F C W n q N U w w₀ qI A ok nd hA hI hV hw J D test B hN hU
  refine (hs Y Z₀ root F C W n q N U w w₀ qI A ok nd hA hI hV hw).trans (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _)
  have := classical_le ok n U B hN hU
  show J.rootTerm D + Nilas.classicalSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n (q + test * N + (w₀ + test) * (N + 1))
    N U w qI B ≤ _
  linarith
end Refine.NilasRoot.Code
