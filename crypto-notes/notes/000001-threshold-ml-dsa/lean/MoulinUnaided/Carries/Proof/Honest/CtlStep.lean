import MoulinUnaided.Carries.Proof.Honest.CtlPlot
import MoulinUnaided.Carries.Proof.Honest.OwnSent
import MoulinUnaided.Proof.EngineWitness.CtlStep
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Moulin.Engine.Setup} {α β σ : Type} {h : Moulin.Engine.Network G σ} {s s' : σ} {r : Moulin.Engine.Got G}

theorem replay_pathC {τ : Tape G} {D D1 D2 D3 D4 D6 D8 : Moulin.Engine.Scene G} {j : Moulin.Engine.Party G} {skip : Set Test}
    {c : Fin 3 → Moulin.Engine.Coins G} {s1 s2 s3 s4 s5 s6 s7 s8 : σ} {r1 r2 r3 r5 r6 r7 r8 : Moulin.Engine.Got G} {σ0 σ3 : Moulin.Engine.Var → Moulin.Engine.Fq} {γ : Moulin.Engine.O}
    {out : Moulin.Engine.Results} {hd : Moulin.Engine.Heard G} {seen : List (Moulin.Engine.Form × Moulin.Engine.Fq)}
    (hp : τ.pad = 0) (g1 : h { body.ring := mineC j τ D 0 1 } s = .pure (r1, s1)) (h1 : r1.held = 0)
    (k1 : ∀ f : Moulin.Engine.Field G, f.step = 1 → Moulin.Engine.In f.stride (r1.body.ring f) ∧ (f.Of j → r1.body.ring f = mineC j τ D 0 1 f))
    (e1 : D1 = took D 1 r1.body.ring) (eσ : σ0 = Sum.elim (fun y => Moulin.Engine.cell (D1.phase τ.x y.1) y.2) 0)
    (g2 : h { body.ring := mineC j τ D1 0 2, echo := some .one, dealing := D1.dealing j σ0 τ.x.loose, coin := c 0 } s1 =
      .pure (r2, s2))
    (k2 : ∀ f : Moulin.Engine.Field G, f.step = 2 → Moulin.Engine.In f.stride (r2.body.ring f) ∧ (f.Of j → r2.body.ring f = mineC j τ D1 0 2 f))
    (t14 : .e1 ∈ skip ∨ (took D1 2 r2.body.ring).E1) (e2 : D2 = { took D1 2 r2.body.ring with c1 := r2.coin.1 })
    (o16 : Moulin.Engine.E2 1 (τ.pr D2))
    (g3 : h { body := { ring := mineC j τ D2 0 3, pr := τ.pr D2, cells := fun p c => if D2.L.Shown D2.t p c then τ.slots D2 j p c else 0 }
              echo := if D2.t.to.isSome then some .four else none } s2 = .pure (r3, s3))
    (k3 : ∀ f : Moulin.Engine.Field G, f.step = 3 → Moulin.Engine.In f.stride (r3.body.ring f) ∧ (f.Of j → r3.body.ring f = mineC j τ D2 0 3 f))
    (e3 : D3 = took D2 3 r3.body.ring) (t16 : .e2 ∈ skip ∨ Moulin.Engine.E2 D3.T r3.body.pr)
    (eσ3 : σ3 = Sum.elim (σ0 ∘ .inl) (D3.keeps j (τ.slots D2 j) r3))
    (g4 : ∀ k : _ → Moulin.Engine.Steps G (Moulin.Engine.Kept G), Moulin.Engine.flows false h (D3.shows j σ3 r2.given (Moulin.Engine.program D3.L r3.body.cells r3.g) ⟨r3.g, 0, []⟩ [] >>= k).run s3 =
      Moulin.Engine.flows false h (k (some out, hd, seen)).run s4)
    (g5 : h { echo := some .two, coin := c 1 } s4 = .pure (r5, s5))
    (e4 : D4 = { D3 with c2 := r5.coin.2.1, lane := laneAt D3 r5.coin.2.1 r3.body.cells seen }) (t15 : τ.E3 D4)
    (g6 : h { body.ring := mineC j τ D4 0 6 } s5 = .pure (r6, s6))
    (k6 : ∀ f : Moulin.Engine.Field G, f.step = 6 → Moulin.Engine.In f.stride (r6.body.ring f) ∧ (f.Of j → r6.body.ring f = mineC j τ D4 0 6 f))
    (e6 : D6 = took D4 6 r6.body.ring) (g7 : h { echo := some .three, coin := c 2 } s6 = .pure (r7, s7))
    (eγ : γ = Moulin.Engine.challenge r7.coin.2.2) (t17 : τ.E4 γ) (o18 : D6.Binds {j} 1 γ (τ.sentC D6 j γ) (τ.z γ))
    (g8 : h { body.ring := mineC j τ D6 γ 8 } s7 = .pure (r8, s8))
    (k8 : ∀ f : Moulin.Engine.Field G, f.step = 8 → Moulin.Engine.In f.stride (r8.body.ring f) ∧ (f.Of j → r8.body.ring f = mineC j τ D6 γ 8 f))
    (e8 : D8 = took D6 8 r8.body.ring) (binds : .binds ∈ skip ∨ D8.Binds D8.t.old D8.T γ D8.V (D8.answer γ))
    (claims : .claims ∈ skip ∨ ∀ c, D8.err γ D8.V (D8.answer γ) (.cl c) = 0)
    (ko : .ko ∈ skip ∨ ∀ r, Moulin.Engine.size (D8.answer γ (.lk r)) ≤ 27 * 2 ^ 45 * D8.T ∧
      Moulin.Engine.size (D8.err γ D8.V (D8.answer γ) (.ko r)) ≤ 27 * 2 ^ 45 * D8.T)
    (t19 : .e6 ∈ skip ∨ D8.E6 r3.body.pr) (t20 : .e7 ∈ skip ∨ D8.E7) :
    Moulin.Engine.flows false h (τ.replayC D j skip c).run s = .pure (some ⟨σ3, r2.given, out, hd, r3.body.cells, seen, τ.x.loose⟩, s8) := by
  have e0 : mineC j τ D1 0 2 = τ.key D1 (Moulin.Engine.padOf r1.held) := by rw [h1]; exact (key_zeroC τ j D1 0 hp).symm
  rw [e0] at g2 k2
  subst e1 eσ e2 e3 eσ3 e4 e6 eγ e8
  unfold Tape.replayC
  refine (fly_step g1 k1 _).trans ((fly_step g2 k2 _).trans ((test_step t14 _).trans ?_))
  refine (test_step (.inr o16) _).trans ((fly_step g3 k3 _).trans ((test_step t16 _).trans ((g4 _).trans ?_)))
  refine (opening_step g5 _).trans ((test_step (.inr t15) _).trans ((fly_step g6 k6 _).trans ?_))
  refine (opening_step g7 _).trans ((test_step (.inr t17) _).trans ((test_step (.inr o18) _).trans ?_))
  refine (fly_step g8 k8 _).trans ((test_step binds _).trans ((test_step claims _).trans ((test_step ko _).trans ?_)))
  exact (test_step t19 _).trans ((test_step t20 _).trans (Moulin.Engine.flows_run_pure _ _ _))
variable (X : Plot G) (j : Moulin.Engine.Party G)
theorem logged_turnC {m : Moulin.Engine.Sent G} (w : Option (Moulin.Engine.Log G)) {u u' : Mind G} (ht : X.turnC j m u = (r, u')) :
    (X.hubC j).logged m (w, u) = .pure (coined m r, w <|> some (r.body.ring, m.body.ring, r.rest), u') := by
  unfold Moulin.Engine.Network.logged Plot.hubC; rw [PMF.pure_map, ht]; rfl
theorem shows_stepC (D : Moulin.Engine.Scene G) (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new) (σ : Moulin.Engine.Var → Moulin.Engine.Fq) (given : Moulin.Engine.Dealt)
    (w : Moulin.Engine.Log G) :
    ∀ (p : Moulin.Engine.Rounds G (Option Moulin.Engine.Results)) (u : Mind G), u.n = 3 → u.p = p →
      let r := forged (fun f => f.on (σ + u.σ) + f.2) u.ε p u.h
      ∃ u' : Mind G, u'.n = 3 ∧ u'.D = u.D ∧ u'.γ = u.γ ∧ u'.p = .done r.1 ∧ u'.seen = u.seen ++ r.2.2 ∧
        ∀ k : Option Moulin.Engine.Results × Moulin.Engine.Heard G × List (Moulin.Engine.Form × Moulin.Engine.Fq) → Moulin.Engine.Steps G α, Moulin.Engine.flows false (X.hubC j).logged (D.shows j σ given p u.h u.seen >>= k).run (some w, u) =
          Moulin.Engine.flows false (X.hubC j).logged (k (r.1, r.2.1, u.seen ++ r.2.2)).run (some w, u')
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
    have ht : X.turnC j m u = (reply { vals := vals, y := fun _ => Moulin.Engine.vec vals } 0, u1) := by
      obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u
      obtain rfl : n = 3 := hn
      obtain rfl : p' = _ := hp
      simp only [Plot.turnC, m, hv]; rfl
    obtain ⟨u', h1, h2, h3, h4, h5, h6⟩ := shows_stepC D hl hj σ given w (f h') u1 hn rfl
    refine ⟨u', h1, h2, h3, h4, by rw [h5, List.append_assoc]; rfl, fun k => ?_⟩
    have hr := logged_turnC X j (some w) ht
    have hs : ¬ (say = true ∧ j ∈ D.t.new) := fun h => hj h.2
    rw [Moulin.Engine.Scene.shows]
    rw [bind_assoc, call_step hr, bind_assoc, test_step ⟨by simp [coined, reply, vals, length_bump], fun h => absurd h hs⟩]
    refine Eq.trans ?_ ((h6 k).trans ?_)
    · rfl
    · rw [List.append_assoc]; rfl
end MoulinUnaided.Engine.Witness.Ctl
