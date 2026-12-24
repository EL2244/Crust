import Refine.GraupelReshare.Witness.GameStatement
import Refine.Graupel.Witness.Won
/-! # The forger with unbounded time wins the game on the crates' calls -/
noncomputable section
namespace Refine.GraupelReshare.Witness
open Classical Common Common.Threshold _root_.Graupel _root_.Graupel.Control Graupel.Reshare Finset Function
open Refine.Graupel.Witness (fixed_one)

/-- The model's forger, on the moves of this game: it finds a short vector by search, and signs with the nonce 0. -/
def breakerOn (D : Deployment) : D.Attacker := fun v =>
  let pk := v.1.1.pk
  .ask (.oracle (.inl (.H pk.encode))) fun tr => .ask (.oracle (.inl (.H (take 64 tr ++ [])))) fun mu =>
  .ask (.oracle (.inl (.H (take 64 mu ++ w1Encode 0)))) fun ct => .ask (.oracle (.inl (.H (take 48 ct)))) fun c =>
  .ret ⟨⟨pk, Reshare.committee 0⟩, [], ⟨take 48 ct, scale (sampleInBall c) (epsilon (Opens pk)), fun _ => false⟩⟩
theorem sure_dealt (L : Line) (g : (z : Oracle) → z.Ans) : Sure g (dealt L) fun d => ∃ s, Opens d.1.pk s :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
/-- Sure, in a form that the elaborator does not unfold. -/
structure Surely {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (P : α → Prop) : Prop where
  out : Sure g p P
theorem Surely.map {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {f : α → β} {P : β → Prop}
    (h : Surely g p fun a => P (f a)) : Surely g (f <$> p) P := ⟨sure_map.2 h.out⟩
theorem sure_setup (D : Deployment) (W : Tables) : Surely W D.model.setup fun d => ∃ s, Opens d.1.1.pk s := by
  unfold Deployment.model Reshare.scheme
  dsimp only
  generalize (rings D.L D.M.kem).via _ = p
  refine ⟨sure_bind.2 (sure_all p fun k => ?_)⟩
  exact Sure.bind (Sure.via (g := W.signing) (g' := W) (r := fun z => call (Sum.inl z : Oracles)) (fun _ => rfl)
    (sure_dealt D.L _)) fun d h => sure_pure.2 h
theorem sure_game {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C : Finset τ.Id) (win : Goal S α)
    (A : Threshold.Adversary S α) (g : (z : O) → RO z) (Q : τ.Pub → Prop) (h : Surely g S.setup fun d => Q d.1)
    (k : ∀ pub st u, Q pub → Sure g ((A (pub, fun i => if i ∈ C then some (st i) else none)).serve M.answer
      ⟨⟨pub, C.toList.map .corrupt⟩, st, u⟩ >>= fun r => win r.1 r.2) id) : (Env.fixed g).Pr (M.game C win A) = 1 :=
  fixed_one g (sure_bind.2 (sure_bind.2 (h.out.mono fun d q => sure_bind.1 (k d.1 d.2.1 d.2.2 q))))
theorem winnable : Winnable := fun D moment => by
  refine ⟨breakerOn D, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ =>
    ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, fun W => ?_⟩
  refine sure_game _ _ _ _ W (fun pub => ∃ s, Opens pub.1.pk s) (Surely.map (sure_setup D W)) fun pub st u opens => ?_
  set M := D.modelWith (D.step W)
  set w : Log (D.schemeWith (D.step W)) := ⟨pub, (∅ : Finset (Seat D.L)).toList.map .corrupt⟩
  let f : Forgery D.τ := ⟨⟨pub.1.pk, Reshare.committee 0⟩, [], (forged 0 0 W.signing pub.1.pk []).sig⟩
  show Sure W (D.goal _ moment f ⟨w, st, u⟩) id
  have he : w.events = [] := by simp [w]
  have two := (D.sizes 0).1
  have honest (h : Holding D.τ) (c : Seat D.L) : M.Honest w h c :=
    ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, hc, _⟩ => by simp [Log.Corrupt, he] at hc⟩
  have few (h : Holding D.τ) (h0 : h.com.T = D.L.t 0) (P : Seat D.L → Prop) (hP : ∀ c, ¬ P c) : ¬ M.Enough w h P := fun e => by
    simp only [Model.Enough, hP, honest, not_true, or_self, filter_false, card_empty, h0] at e
    exact absurd (two.trans e) (by decide)
  have idle (i run c) : ¬ w.Started i run c := by simp [Log.Started, he]
  have still {h new : _} (h0 : h.com.T = D.L.t 0) : ¬ M.Agreed w (strictAt 4) h new := fun ⟨aux, a⟩ =>
    few h h0 _ (fun c ⟨i, _, run, s⟩ => idle i run _ s) a
  have accepted : Sure W (accepts (fun x => call (Sum.inl (Oracle.H x) : Oracles)) 55 pub.1.pk [] f.sig) id := by
    have := Sure.via (g := W.signing) (g' := W) (r := fun z => call (Sum.inl z : Oracles)) (fun _ => rfl)
      (forged_accepted (T := 0) (N := 0) (msg := []) opens)
    rwa [via_accepts'] at this
  refine sure_map.2 (sure_map.2 (accepted.mono fun _ v => ⟨⟨v, .inl rfl, fun h reach => ?_⟩, ?_⟩))
  · have : h.com.T = D.L.t 0 := by
      induction reach with
      | first => rfl
      | next _ a ih => exact (still ih a).elim
    show #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T
    simp only [honest, not_true, filter_false, card_empty, this]
    exact lt_of_lt_of_le (by decide) two
  · have new (P : Seat D.L → Threshold.Request D.τ → Prop) (hP : ∀ c r, ¬ P c r) : M.New w P true 4 f := fun h line => by
      have : h.com.T = D.L.t 0 := by
        induction line with
        | first => rfl
        | next _ a _ _ ih => exact (still ih a).elim
      exact fun ⟨r, _, enough, _⟩ => few h this _ (fun c => hP c r) enough
    cases moment
    · exact fun y => new _ fun c r ⟨i, _, run, s, _⟩ => idle i run _ s
    · exact fun y => new _ fun c r ⟨_, run, _, _, s, _⟩ => idle c run _ s
end Refine.GraupelReshare.Witness
