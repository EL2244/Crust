import Refine.MoulinBlock.Proof.ShorterEngineRounds
/-! # Shadows of the parties -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function Finset Common _root_.Moulin _root_.MoulinBlock.Engine
open Refine.MoulinBlock.Engine (upon keyValues keyMessage ownValues productValues OwnTerms commitMessage response square noiseTerm
  frontBy backBy)
open Refine.MoulinUnaided.Engine (keyMasks errorMasks)
variable {G : Setup} {D : Scene G} {L' : Moulin.Engine.Layout G} {End : Results → Moulin.Engine.Results → Prop} {j : Party G}

/-! ## Messages -/
theorem sent_ring {m : Field G → O} {m'} (h : m' = m ∘ fieldUp) : sentDown { body.ring := m } = { body.ring := m' } := h ▸ rfl
theorem sent_ext {m : Sent G} {m' : Moulin.Engine.Sent G} (h : ∀ f, m.body.ring (fieldUp f) = m'.body.ring f) (h1 : m.body.pr = m'.body.pr)
    (h2 : cellsDown m.body.cells = m'.body.cells) (h3 : m.body.vals = m'.body.vals) (h4 : m.body.y = m'.body.y)
    (h5 : m.echo.map echoDown = m'.echo) (h6 : m.dealing = m'.dealing) (h7 : m.coin.map coinsDown = m'.coin) : sentDown m = m' := by
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := m'
  dsimp only at h h1 h2 h3 h4 h5 h6 h7
  obtain rfl := funext h
  subst h1 h2 h3 h4 h5 h6 h7
  rfl
theorem third_out (A : Alike D.L L') (j y) {p} (hp : p ∉ Set.range upPair) : D.third j y p = 0 := by
  unfold Scene.third; exact if_neg fun h => let ⟨p', _, e⟩ := (pairs_down A p).1 h; hp ⟨p', e⟩
theorem first_out (A : Alike D.L L') (x) {k} (hk : k ∉ Set.range upCt) : D.first x 0 (.ct k) = 0 := by
  unfold Scene.first; exact if_neg fun h => let ⟨k', _, e⟩ := (cts_down A k).1 h; hk ⟨k', e⟩
theorem first_silent (A : Alike D.L L') (x) : Silent { body.ring := D.first x } :=
  silent_of rfl (fun _ hk => by dsimp only; exact first_out A x hk) fun _ _ => by dsimp only; unfold Scene.first; rfl
theorem elim_up (f : O → Cell → Fp) (ph : Fin 656 → O) {g : Fin 728 × Cell → Fp} {g'} (e : ∀ y, g' y = g (upPair y.1, y.2)) :
    (Sum.elim (fun y => f (ph y.1) y.2) g : Var → Fp) ∘ upVar = Sum.elim (fun y => f ((ph ∘ upCt) y.1) y.2) g' :=
  funext fun v => by cases v; exacts [rfl, (e _).symm]
theorem values_key (x : FirstDraws G) : MoulinUnaided.Engine.keyValues (drawsDown x) = keyValues x := funext₂ fun _ y => by cases y <;> rfl
theorem key_down (x w g z) : MoulinUnaided.Engine.keyMessage (sceneDown D L') (drawsDown x) w g z = keyMessage D x w g z ∘ fieldUp := by
  funext f
  rw [comp_apply]
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rw [fieldUp] <;>
    simp only [keyMessage, MoulinUnaided.Engine.keyMessage, plain_down]
  rfl
theorem own_down (x : FirstDraws G) (w) (ph : Fin 656 → O) (s) :
    MoulinUnaided.Engine.ownValues (drawsDown x) w (ph ∘ upCt) s = ownValues x w ph (slotUp s) := by cases s <;> rfl
theorem hidden_down (A : Alike D.L L') (u p) : MoulinUnaided.Engine.hidden (sceneDown D L') (cellsDown u) p = Engine.hidden D u (upPair p) := by
  simp only [Engine.hidden, MoulinUnaided.Engine.hidden, shown_up A]; rfl
theorem values_down (A : Alike D.L L') (w) (ph : Fin 656 → O) (pm : Fin 728 → O) (u p) :
    MoulinUnaided.Engine.productValues (sceneDown D L') w (ph ∘ upCt) (pm ∘ upPair) (MoulinUnaided.Engine.hidden (sceneDown D L') (cellsDown u)) p =
      productValues D w ph pm (Engine.hidden D u) (upPair p) := by
  rw [productValues, MoulinUnaided.Engine.productValues, J_down A, dot_down A, hidden_down A, comp_apply]
theorem commit_down (A : Alike D.L L') (x) {v' v} (e : ∀ s, v' s = v (slotUp s)) (w mw me) :
    MoulinUnaided.Engine.commitMessage (sceneDown D L') (drawsDown x) v' w mw me = commitMessage D x v w mw me ∘ fieldUp := by
  funext f
  rw [comp_apply]
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rw [fieldUp] <;>
    simp only [commitMessage, MoulinUnaided.Engine.commitMessage, map_down A, Ξ_down A _ _ e]
  rfl
theorem response_down (z : Part G → O) : MoulinUnaided.Engine.response z = response z ∘ fieldUp := by
  funext f
  rw [comp_apply]
  rcases f with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl
theorem shadows_products (A : Alike D.L L') {y' y} (e : ∀ p, y' p = y (upPair p)) (pr) :
    Shadows (fun a b => b = (gotDown a.1, sceneDown a.2 L') ∧ a.2 = upon D 3 a.1.body.ring) (D.products j y pr)
      ((sceneDown D L').products j y' pr) := by
  unfold Scene.products Moulin.Engine.Scene.products
  rw [A.short, T_down, show (sceneDown D L').t.to = D.t.to from to_down _]
  refine .guard .rfl fun _ => (shadows_exchange 3 ?_ (silent_of rfl (fun _ _ => rfl) fun p hp => ?_)).bind ?_
  · refine sent_ext (fun f => ?_) rfl rfl rfl rfl (by cases D.t.to.isSome <;> rfl) rfl rfl
    cases f <;> dsimp only [fieldUp]
    rw [third_down A j e]
  · dsimp only; exact third_out A j y hp
  · rintro a _ ⟨rfl, h⟩
    exact .guard .rfl fun _ => .pure ⟨rfl, h⟩

/-! ## Before and after toss 2 -/
/-- What the final check reads, at both sizes. -/
def FrontAs (End : Results → Moulin.Engine.Results → Prop) (L' : Moulin.Engine.Layout G) (F : Front G) (F' : Moulin.Engine.Front G) : Prop :=
  Alike F.D.L L' ∧ F'.D = sceneDown F.D L' ∧ KeptAs End F.kept F'.kept ∧ F'.w = F.w ∧ (∀ s, F'.v s = F.v (slotUp s)) ∧ F'.os = F.os ∧
    F'.on = F.on ∧ (∀ p, F'.ow p = F.ow (upPair p)) ∧ F'.pr = F.pr
theorem shadows_front (W : Within End D.L L') (x) {m : Field G → O} (q : Silent { body.ring := m }) :
    Shadows (FrontAs End L') (frontBy D j x m) (MoulinUnaided.Engine.frontBy (sceneDown D L') j (drawsDown x) (m ∘ fieldUp)) := by
  have A := W.1.toAlike
  unfold frontBy MoulinUnaided.Engine.frontBy
  rw [show (sceneDown D L').phase (drawsDown x) = D.phase x ∘ upCt from rfl]
  generalize D.phase x = ph
  refine (shadows_exchange 1 (sent_ring rfl) q).bind ?_
  rintro ⟨r1, D1⟩ _ ⟨rfl, e1⟩
  have W1 : Within End D1.L L' := by rw [show D1 = _ from e1]; exact W
  clear e1 W A q
  refine (draws_family fun _ => draws_family fun _ => draws_elt 1 (draws_draw _)).lift.bind fun ga _ e => ?_
  subst e
  dsimp only
  rw [values_key, show Moulin.Engine.padOf (gotDown r1).held = padOf r1.held from pad_down _]
  refine shadows_toss.bind fun c _ e => ?_
  subst e
  refine (shadows_exchange 2 ?_ (silent_of rfl (fun _ _ => rfl) fun _ _ => rfl)).bind ?_
  · rw [← dealing_down W1.1.toAlike, key_down, elim_up cell ph (g := 0) (g' := 0) fun _ => rfl]
    rfl
  rintro ⟨r2, D2⟩ _ ⟨rfl, e2⟩
  have W2 : Within End ({ D2 with c1 := r2.coin.1 } : Scene G).L L' := by rw [show D2 = _ from e2]; exact W1
  refine .guard E1_down fun _ => ?_
  rw [show ({ sceneDown D2 L' with c1 := (gotDown r2).coin.1 } : Moulin.Engine.Scene G) = sceneDown { D2 with c1 := r2.coin.1 } L' from rfl]
  have short : D2.L.block = false := W2.1.short
  generalize hE : ({ D2 with c1 := r2.coin.1 } : Scene G) = E at W2 ⊢
  have A := W2.1.toAlike
  refine (draws_unif (f := cellsDown) (upPair_inj.surjective_comp_right (γ := Cell → Fp)) Engine.cells_many).lift.bind fun u _ e => ?_
  subst e
  rw [show productMask (r2, D2).2.L.block = .wide 45 0 from congrArg productMask short]
  refine (draws_more upPair_inj _).lift.bind fun pm _ e => ?_
  subst e
  dsimp only
  rw [proj_down A (own_down x _ ph)]
  refine (shadows_products A (values_down A _ ph pm u) _).bind ?_
  rintro ⟨r3, D3⟩ _ ⟨rfl, e3⟩
  have W3 : Within End D3.L L' := by rw [show D3 = _ from e3]; exact W2
  have := shadows_middle (j := j) W3 (Sum.elim (fun y => cell (ph y.1) y.2) fun y => D3.back j r3 y - cell (Engine.hidden E u y.1) y.2) r2.given x.loose r3
  rw [elim_up cell ph (g' := fun y => (sceneDown D3 L').back j (gotDown r3) y -
    cell (MoulinUnaided.Engine.hidden (sceneDown E L') (cellsDown u) y.1) y.2) fun y => by rw [back_down W3.1.toAlike, hidden_down A]] at this
  dsimp only
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl]
  refine this.bind ?_
  rintro ⟨k, D4⟩ ⟨k', _⟩ ⟨hk, rfl, e4⟩
  dsimp only at e4 hk ⊢
  refine .pure ⟨?_, rfl, hk, rfl, own_down x _ ph, rfl, rfl, fun p => ?_, rfl⟩
  · dsimp only; rw [e4]; exact W3.1.toAlike
  · dsimp only; exact dot_down A p ph ph
theorem shadows_back {F : Front G} {F'} (h : FrontAs End L' F F') (x) (m : Field G → O) (mw me) :
    Shadows (KeptAs End) (backBy j x F m mw me toss) (MoulinUnaided.Engine.backBy j (drawsDown x) F' (m ∘ fieldUp) mw me Moulin.Engine.toss) := by
  obtain ⟨A, eD, hk, ew, ev, es, en, eo, ep⟩ := h
  unfold backBy MoulinUnaided.Engine.backBy
  rw [eD, ew, es, en, ep]
  refine .guard (forall₂_congr fun l d => ?_) fun _ => ?_
  · rw [A.short, ← weigh_down A l d eo (ph' := 0) fun _ => rfl]; rfl
  refine (draws_family fun _ => draws_family fun _ => draws_elt 1 (draws_interval _)).lift.bind fun cu _ e => ?_
  subst e
  refine (draws_family fun _ => draws_family fun _ => draws_elt 1 (draws_draw _)).lift.bind fun ga _ e => ?_
  subst e
  dsimp only
  rw [commit_down A x ev, show ∀ a b : Field G → O, a ∘ fieldUp + b ∘ fieldUp = (a + b) ∘ fieldUp from fun _ _ => rfl]
  refine (shadows_exchange 6 (sent_ring rfl) (silent_of rfl (fun _ _ => rfl) fun _ _ => rfl)).bind ?_
  rintro ⟨r6, D6⟩ _ ⟨rfl, e6⟩
  have A6 : Alike D6.L L' := by rw [show D6 = _ from e6]; exact A
  refine shadows_toss.bind fun c _ e => ?_
  subst e
  refine (shadows_opening .three c).bind fun c _ e => ?_
  subst e
  refine .guard .rfl fun _ => .guard (binds_down A6 _ _ _ _ _) fun _ => ?_
  refine (shadows_exchange 8 (sent_ring (response_down _)) (silent_of rfl (fun _ _ => rfl) fun _ _ => rfl)).bind ?_
  rintro ⟨r8, D8⟩ _ ⟨rfl, e8⟩
  have A8 : Alike D8.L L' := by rw [show D8 = _ from e8]; exact A6
  exact .guard (and_congr (E5_down A8 _) (and_congr (E6_down _) (E7_down A8))) fun _ => .pure hk

/-! ## The parties -/
theorem shadows_party (W : Within End D.L L') (x) : Shadows (KeptAs End) (D.party j x) ((sceneDown D L').party j (drawsDown x)) := by
  unfold Scene.party Moulin.Engine.Scene.party
  rw [((Engine.on_draws G j).2 x _).1, ((MoulinUnaided.Engine.on_draws G j).2 _ _).1, first_down W.1.toAlike]
  refine (shadows_front W x (first_silent W.1.toAlike x)).bind fun F F' h => ?_
  refine (draws_secrets j _).lift.bind ?_
  rintro ⟨mw, me⟩ _ rfl
  dsimp only
  rw [((Engine.on_draws G j).2 x _).2, ((MoulinUnaided.Engine.on_draws G j).2 _ _).2]
  exact shadows_back h x _ mw me
theorem lift_bind {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (p : m α) (f : α → m β) :
    OptionT.lift (p >>= f) = (OptionT.lift p >>= fun a => OptionT.lift (f a) : OptionT m β) := by
  refine Eq.trans ?_ (bind_assoc p (fun a => pure (some a)) _).symm
  refine (bind_assoc p f _).trans (bind_congr fun a => ?_)
  rw [pure_bind]; rfl
/-- Empty messages in a row. -/
theorem shadows_empty : ∀ n, Shadows (G := G) (fun _ _ => True) (.lift (each n fun _ => Coin.call (Port.send {})))
    (.lift (each n fun _ => Coin.call (Moulin.Engine.Port.send {})))
  | 0 => .pure trivial
  | n + 1 => by
    unfold each
    simp only [lift_bind]
    exact .call rfl ⟨fun _ _ => rfl, rfl⟩ fun _ => (shadows_empty n).bind fun _ _ _ => .pure trivial
theorem shadows_newcomer (ρ) : Shadows (KeptAs End) (newcomer j ρ) (Moulin.Engine.newcomer j ρ) := by
  unfold newcomer Moulin.Engine.newcomer
  refine .call rfl ⟨fun _ _ => rfl, rfl⟩ fun _ => .call rfl ⟨fun _ _ => rfl, rfl⟩ fun r2 => .call rfl ⟨fun _ _ => rfl, rfl⟩ fun r3 => ?_
  refine .call rfl ⟨fun _ _ => rfl, rfl⟩ fun r4 => .guard .rfl fun _ => (shadows_empty 5).bind fun _ _ _ => ?_
  exact .pure ⟨rfl, rfl, .none, rfl, rfl, rfl, rfl⟩
theorem parties : Parties := ⟨⟨rfl, rfl, rfl⟩, fun _ _ j => ⟨(draws_first j).lift, fun _ _ x W => shadows_party W x, shadows_newcomer⟩⟩
end Refine.MoulinBlock.Shorter
