import Moulin.Proof.Engine.BaseSame
import MoulinUnaided.Proof.EngineWitness.CtlPlot
import MoulinUnaided.Proof.EngineWitness.OwnSent
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Moulin.Engine.Setup} {α β σ : Type} {h : Moulin.Engine.Network G σ} {s s' : σ} {r : Moulin.Engine.Got G}

theorem test_step {p : Prop} {_ : Decidable p} (hp : p) (k : Unit → Moulin.Engine.Steps G α) :
    Moulin.Engine.flows false h (guard p >>= k).run s = Moulin.Engine.flows false h (k ()).run s := by
  rw [Moulin.Engine.flows_run_bind, Moulin.Engine.flows_run_guard, if_pos hp, PMF.pure_bind]; rfl
theorem call_step {m : Moulin.Engine.Sent G} (hr : h m s = .pure (r, s')) (k : Moulin.Engine.Got G → Moulin.Engine.Steps G α) :
    Moulin.Engine.flows false h ((liftM (Common.Coin.call (Moulin.Engine.Port.send m) : Moulin.Engine.PartyProg G _) : Moulin.Engine.Steps G _) >>= k).run s = Moulin.Engine.flows false h (k r).run s' := by
  rw [Moulin.Engine.liftM_eq, Moulin.Engine.run_lift_bind, Moulin.Engine.flows_fly_bind, hr, PMF.pure_bind]
theorem fly_step {D : Moulin.Engine.Scene G} {j : Moulin.Engine.Party G} {n : ℕ} {m : Moulin.Engine.Sent G} (hr : h m s = .pure (r, s'))
    (ok : ∀ f : Moulin.Engine.Field G, f.step = n → Moulin.Engine.In f.stride (r.body.ring f) ∧ (f.Of j → r.body.ring f = m.body.ring f))
    (k : Moulin.Engine.Got G × Moulin.Engine.Scene G → Moulin.Engine.Steps G α) :
    Moulin.Engine.flows false h (D.exchange j n m >>= k).run s = Moulin.Engine.flows false h (k (r, took D n r.body.ring)).run s' := by
  unfold Moulin.Engine.Scene.exchange
  rw [bind_assoc, call_step hr, bind_assoc, test_step ok, pure_bind]; rfl
theorem opening_step {e : Moulin.Engine.Echo} {c : Moulin.Engine.Coins G} (hr : h { echo := e, coin := c } s = .pure (r, s'))
    (k : Moulin.Engine.Coins G → Moulin.Engine.Steps G α) : Moulin.Engine.flows false h (Moulin.Engine.opening e c >>= k).run s = Moulin.Engine.flows false h (k r.coin).run s' := by
  unfold Moulin.Engine.opening
  rw [Moulin.Engine.run_lift_bind, map_eq_pure_bind, bind_assoc, Moulin.Engine.flows_fly_bind, hr, PMF.pure_bind, pure_bind]
def laneAt (D : Moulin.Engine.Scene G) (c : Moulin.Engine.Coin2) (cells : Fin 192 → Moulin.Engine.Cell → Moulin.Engine.Fq) (seen : List (Moulin.Engine.Form × Moulin.Engine.Fq)) (l : Fin 3) : Moulin.Engine.Form × Moulin.Engine.Fq :=
  ∑ x : Fin 192 × Moulin.Engine.Cell with D.L.Shown D.t x.1 x.2, c.2 l (.inl x) • (Moulin.Engine.one (.inr x), cells x.1 x.2) +
    ∑ i : Fin 2097152, c.2 l (.inr i) • seen.getD i 0
theorem replay_path {τ : Tape G} {D D1 D2 D3 D4 D6 D8 : Moulin.Engine.Scene G} {j : Moulin.Engine.Party G} {skip : Set Test}
    {c : Fin 3 → Moulin.Engine.Coins G} {s1 s2 s3 s4 s5 s6 s7 s8 : σ} {r1 r2 r3 r5 r6 r7 r8 : Moulin.Engine.Got G} {σ0 σ3 : Moulin.Engine.Var → Moulin.Engine.Fq} {γ : Moulin.Engine.O}
    {out : Moulin.Engine.Results} {hd : Moulin.Engine.Heard G} {seen : List (Moulin.Engine.Form × Moulin.Engine.Fq)}
    (hp : τ.pad = 0) (g1 : h { body.ring := mine j τ D 0 1 } s = .pure (r1, s1)) (h1 : r1.held = 0)
    (k1 : ∀ f : Moulin.Engine.Field G, f.step = 1 → Moulin.Engine.In f.stride (r1.body.ring f) ∧ (f.Of j → r1.body.ring f = mine j τ D 0 1 f))
    (e1 : D1 = took D 1 r1.body.ring) (eσ : σ0 = Sum.elim (fun y => Moulin.Engine.cell (D1.phase τ.x y.1) y.2) 0)
    (g2 : h { body.ring := mine j τ D1 0 2, echo := some .one, dealing := D1.dealing j σ0 τ.x.loose, coin := c 0 } s1 =
      .pure (r2, s2))
    (k2 : ∀ f : Moulin.Engine.Field G, f.step = 2 → Moulin.Engine.In f.stride (r2.body.ring f) ∧ (f.Of j → r2.body.ring f = mine j τ D1 0 2 f))
    (t14 : .e1 ∈ skip ∨ (took D1 2 r2.body.ring).E1) (e2 : D2 = { took D1 2 r2.body.ring with c1 := r2.coin.1 })
    (o16 : Moulin.Engine.E2 1 (τ.pr D2))
    (g3 : h { body := { ring := mine j τ D2 0 3, pr := τ.pr D2 }
              echo := if D2.t.to.isSome then some .four else none } s2 = .pure (r3, s3))
    (k3 : ∀ f : Moulin.Engine.Field G, f.step = 3 → Moulin.Engine.In f.stride (r3.body.ring f) ∧ (f.Of j → r3.body.ring f = mine j τ D2 0 3 f))
    (e3 : D3 = took D2 3 r3.body.ring) (t16 : .e2 ∈ skip ∨ Moulin.Engine.E2 D3.T r3.body.pr)
    (eσ3 : σ3 = Sum.elim (σ0 ∘ .inl) fun y => D3.back j r3 y - Moulin.Engine.cell (τ.hm D3 y.1) y.2)
    (g4 : ∀ k : _ → Moulin.Engine.Steps G (Moulin.Engine.Kept G), Moulin.Engine.flows false h (D3.shows j σ3 r2.given (Moulin.Engine.program D3.L r3.body.cells r3.g) ⟨r3.g, 0, []⟩ [] >>= k).run s3 =
      Moulin.Engine.flows false h (k (some out, hd, seen)).run s4)
    (g5 : h { echo := some .two, coin := c 1 } s4 = .pure (r5, s5))
    (e4 : D4 = { D3 with c2 := r5.coin.2.1, lane := laneAt D3 r5.coin.2.1 r3.body.cells seen }) (t15 : τ.E3 D4)
    (g6 : h { body.ring := mine j τ D4 0 6 } s5 = .pure (r6, s6))
    (k6 : ∀ f : Moulin.Engine.Field G, f.step = 6 → Moulin.Engine.In f.stride (r6.body.ring f) ∧ (f.Of j → r6.body.ring f = mine j τ D4 0 6 f))
    (e6 : D6 = took D4 6 r6.body.ring) (g7 : h { echo := some .three, coin := c 2 } s6 = .pure (r7, s7))
    (eγ : γ = Moulin.Engine.challenge r7.coin.2.2) (t17 : τ.E4 γ) (o18 : D6.Binds {j} 1 γ (τ.sent D6 j γ) (τ.z γ))
    (g8 : h { body.ring := mine j τ D6 γ 8 } s7 = .pure (r8, s8))
    (k8 : ∀ f : Moulin.Engine.Field G, f.step = 8 → Moulin.Engine.In f.stride (r8.body.ring f) ∧ (f.Of j → r8.body.ring f = mine j τ D6 γ 8 f))
    (e8 : D8 = took D6 8 r8.body.ring) (binds : .binds ∈ skip ∨ D8.Binds D8.t.old D8.T γ D8.V (D8.answer γ))
    (claims : .claims ∈ skip ∨ ∀ c, D8.err γ D8.V (D8.answer γ) (.cl c) = 0)
    (ko : .ko ∈ skip ∨ ∀ r, Moulin.Engine.size (D8.answer γ (.lk r)) ≤ 27 * 2 ^ 45 * D8.T ∧
      Moulin.Engine.size (D8.err γ D8.V (D8.answer γ) (.ko r)) ≤ 27 * 2 ^ 45 * D8.T)
    (t19 : .e6 ∈ skip ∨ D8.E6 r3.body.pr) (t20 : .e7 ∈ skip ∨ D8.E7) :
    Moulin.Engine.flows false h (τ.replay D j skip c).run s = .pure (some ⟨σ3, r2.given, out, hd, r3.body.cells, seen, τ.x.loose⟩, s8) := by
  have e0 : mine j τ D1 0 2 = τ.key D1 (Moulin.Engine.padOf r1.held) := by rw [h1]; exact (key_zero τ j D1 0 hp).symm
  rw [e0] at g2 k2
  subst e1 eσ e2 e3 eσ3 e4 e6 eγ e8
  unfold Tape.replay
  refine (fly_step g1 k1 _).trans ((fly_step g2 k2 _).trans ((test_step t14 _).trans ?_))
  refine (test_step (.inr o16) _).trans ((fly_step g3 k3 _).trans ((test_step t16 _).trans ((g4 _).trans ?_)))
  refine (opening_step g5 _).trans ((test_step (.inr t15) _).trans ((fly_step g6 k6 _).trans ?_))
  refine (opening_step g7 _).trans ((test_step (.inr t17) _).trans ((test_step (.inr o18) _).trans ?_))
  refine (fly_step g8 k8 _).trans ((test_step binds _).trans ((test_step claims _).trans ((test_step ko _).trans ?_)))
  exact (test_step t19 _).trans ((test_step t20 _).trans (Moulin.Engine.flows_run_pure _ _ _))
theorem length_bump (ε : Moulin.Engine.Fq) (l : List Moulin.Engine.Fq) : (bump ε l).length = l.length := by cases l <;> rfl
variable (X : Plot G) (j : Moulin.Engine.Party G)
def coined (m : Moulin.Engine.Sent G) (r : Moulin.Engine.Got G) : Moulin.Engine.Got G :=
  { r with coin := if m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three then m.coin.getD r.coin else r.coin }
theorem logged_turn {m : Moulin.Engine.Sent G} (w : Option (Moulin.Engine.Log G)) {u u' : Mind G} (ht : X.turn j m u = (r, u')) :
    (X.hub j).logged m (w, u) = .pure (coined m r, w <|> some (r.body.ring, m.body.ring, r.rest), u') := by
  unfold Moulin.Engine.Network.logged Plot.hub; rw [PMF.pure_map, ht]; rfl
theorem shows_step (D : Moulin.Engine.Scene G) (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new) (σ : Moulin.Engine.Var → Moulin.Engine.Fq) (given : Moulin.Engine.Dealt)
    (w : Moulin.Engine.Log G) :
    ∀ (p : Moulin.Engine.Rounds G (Option Moulin.Engine.Results)) (u : Mind G), u.n = 3 → u.p = p →
      let r := forged (fun f => f.on (σ + u.σ) + f.2) u.ε p u.h
      ∃ u' : Mind G, u'.n = 3 ∧ u'.D = u.D ∧ u'.γ = u.γ ∧ u'.p = .done r.1 ∧ u'.seen = u.seen ++ r.2.2 ∧
        ∀ k : Option Moulin.Engine.Results × Moulin.Engine.Heard G × List (Moulin.Engine.Form × Moulin.Engine.Fq) → Moulin.Engine.Steps G α, Moulin.Engine.flows false (X.hub j).logged (D.shows j σ given p u.h u.seen >>= k).run (some w, u) =
          Moulin.Engine.flows false (X.hub j).logged (k (r.1, r.2.1, u.seen ++ r.2.2)).run (some w, u')
  | .done b, u, hn, hp => ⟨u, hn, rfl, rfl, hp, by simp [forged], fun k => by simp [Moulin.Engine.Scene.shows, forged]⟩
  | .step toss say v f, u, hn, hp => by
    intro r
    let y := if say ∧ j ∈ D.t.new then Moulin.Engine.said u.h.g given else 0
    let m : Moulin.Engine.Sent G := { body := { vals := v.map (D.share j σ), y := Pi.single j y }
                                      echo := if toss then some .four else none }
    have hv : List.zipWith (· + ·) (v.map (D.share j σ)) (v.map (·.on u.σ)) = v.map fun f => f.on (σ + u.σ) + f.2 := by
      rw [List.zipWith_map, List.zipWith_self]
      refine List.map_congr_left fun f _ => ?_
      simp only [Moulin.Engine.Scene.share, if_pos hl, Moulin.Engine.Form.on, Pi.add_apply, mul_add, sum_add_distrib]; ring
    let vals := bump u.ε (v.map fun f => f.on (σ + u.σ) + f.2)
    let h' : Moulin.Engine.Heard G := ⟨if toss then 0 else u.h.g, if say then fun _ => Moulin.Engine.vec vals else u.h.y, vals⟩
    let u1 : Mind G := { u with p := f h', h := h', seen := u.seen ++ v.zip vals, ε := 0 }
    have ht : X.turn j m u = (reply { vals := vals, y := fun _ => Moulin.Engine.vec vals } 0, u1) := by
      obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u
      obtain rfl : n = 3 := hn
      obtain rfl : p' = _ := hp
      simp only [Plot.turn, m, hv]; rfl
    obtain ⟨u', h1, h2, h3, h4, h5, h6⟩ := shows_step D hl hj σ given w (f h') u1 hn rfl
    refine ⟨u', h1, h2, h3, h4, by rw [h5, List.append_assoc]; rfl, fun k => ?_⟩
    have hr := logged_turn X j (some w) ht
    have hs : ¬ (say = true ∧ j ∈ D.t.new) := fun h => hj h.2
    rw [Moulin.Engine.Scene.shows]
    rw [bind_assoc, call_step hr, bind_assoc, test_step ⟨by simp [coined, reply, vals, length_bump], fun h => absurd h hs⟩]
    refine Eq.trans ?_ ((h6 k).trans ?_)
    · rfl
    · rw [List.append_assoc]; rfl
end MoulinUnaided.Engine.Witness.Ctl
