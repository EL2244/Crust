import MoulinUnaided.Carries.Proof.Honest.Carry
import MoulinUnaided.Carries.Proof.Honest.CtlStep
import MoulinUnaided.Proof.EngineWitness.CtlRun
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) (D : Scene G)

def Plot.keptC : Kept G := let D3 := X.s3C j τ k D; let r := X.ranC j τ k D
  ⟨Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) (D3.keeps j (τ.slots (X.s2C j τ k D) j) (reply {} 0)),
    0, r.1, r.2.1, 0, r.2.2, τ.x.loose⟩
def Plot.logC : Log G := (X.backC j τ D 0 1, mineC j τ D 0 1, some (0, 0))
section
variable {X j} {m : Sent G} {u : Mind G}
theorem turn0C (h : u.n = 0) : X.turnC j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0,
    { u with n := 1, D := took u.D 1 (m.body.ring + X.ring u.D u.γ m.body.ring) }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 0 := h; rfl
theorem turn1C (h : u.n = 1) : X.turnC j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0, { u with
    n := 2, D := { took u.D 2 (m.body.ring + X.ring u.D u.γ m.body.ring) with c1 := (m.coin.getD (0, 0, 1, 0)).1 } }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 1 := h; rfl
theorem turn2C (h : u.n = 2) {D' : Scene G} (hD : D' = took u.D 3 (m.body.ring + X.ring u.D u.γ m.body.ring)) {r : Got G}
    (hr : r = reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring, pr := m.body.pr + X.pr u.D } 0) :
    X.turnC j m u = (r, { u with
      n := 3, D := D', σ := Sum.elim (fun _ => 0) (fun y => m.body.cells y.1 y.2) + X.move, p := prog D' }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 2 := h; subst hD hr; rfl
theorem turn3C (h : u.n = 3) {b} (hp : u.p = .done b) : X.turnC j m u = (reply {} 0, { u with
    n := 4, D := { u.D with c2 := (m.coin.getD (0, 0, 1, 0)).2.1, lane := laneOf u.D (m.coin.getD (0, 0, 1, 0)).2.1 u.seen } }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 3 := h; obtain rfl : p' = _ := hp; rfl
theorem turn4C (h : u.n = 4) : X.turnC j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0,
    { u with n := 5, D := took u.D 6 (m.body.ring + X.ring u.D u.γ m.body.ring) }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 4 := h; rfl
theorem turn5C (h : u.n = 5) : X.turnC j m u =
    (reply {} 0, { u with n := 6, γ := challenge (m.coin.getD (0, 0, 1, 0)).2.2 }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 5 := h; rfl
theorem turn6C (h : u.n = 6) : X.turnC j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0,
    { u with n := 7, D := took u.D 8 (m.body.ring + X.ring u.D u.γ m.body.ring) }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 6 := h; rfl
end
theorem logged_openC {m : Sent G} {u u' : Mind G} {r : Got G} {c : Coins G} (w : Log G) (ht : X.turnC j m u = (r, u'))
    (he : m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) (hc : m.coin = some c) :
    (X.hubC j).logged m (some w, u) = .pure ({ r with coin := c }, some w, u') := by
  rw [logged_turnC X j (some w) ht, coined, if_pos he, hc]; rfl
theorem Plot.V8C {f : Moulin.Engine.Field G} (h : f.step ≠ 8) : (X.s8C j τ k D).V f = (X.s6C j τ k D).V f := took_ne _ _ h
theorem Plot.V6C {f : Moulin.Engine.Field G} (h : f.step ≠ 6) : (X.s6C j τ k D).V f = (X.s3C j τ k D).V f := took_ne _ _ h
theorem Plot.V3C {f : Moulin.Engine.Field G} (h : f.step ≠ 3) : (X.s3C j τ k D).V f = (X.s2C j τ k D).V f := took_ne _ _ h
theorem Plot.V2C {f : Moulin.Engine.Field G} (h : f.step ≠ 2) : (X.s2C j τ k D).V f = (X.s1C j τ D).V f := took_ne _ _ h
theorem Plot.s4_eqC : X.s4C j τ k D =
    { X.s3C j τ k D with c2 := k.2.1, lane := laneAt (X.s3C j τ k D) k.2.1 0 (X.ranC j τ k D).2.2 } := by
  rw [← laneOf_eq, laneOf_congr (D := X.s3C j τ k D) (D' := D) rfl rfl]; rfl
theorem Plot.playsC (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new) (skip : Set Test) (c : Fin 3 → Coins G)
    (h0 : τ.pad = 0) (fine : X.FineC j τ (picked c) D skip) :
    ∃ u, flows false (X.hubC j).logged (τ.replayC D j skip c).run (none, X.start D) =
      .pure (some (X.keptC j τ (picked c) D), some (X.logC j τ D), u) := by
  let k := picked c; let γ := challenge k.2.2; let w := X.logC j τ D
  let D1 := X.s1C j τ D; let D2 := X.s2C j τ k D; let D3 := X.s3C j τ k D; let D4 := X.s4C j τ k D
  let D6 := X.s6C j τ k D; let D8 := X.s8C j τ k D
  let u1 : Mind G := { X.start D with n := 1, D := D1 }
  let u2 : Mind G := { u1 with n := 2, D := D2 }
  let r3 : Got G := reply { ring := X.backC j τ D2 0 3, pr := τ.pr D2 + X.pr D2 } 0
  let σh : Var → Fq := (X.keptC j τ k D).σ
  let u3 : Mind G := { u2 with
    n := 3, D := D3, σ := Sum.elim (fun _ => 0) (fun y => if D2.L.Shown D2.t y.1 y.2 then τ.slots D2 j y.1 y.2 else 0) + X.move, p := prog D3 }
  have hσ : σh = Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) (D3.keeps j (τ.slots D2 j) r3) := rfl
  have htot : σh + u3.σ = X.totalC j τ k D := by
    rw [hσ, ← add_assoc]
    refine congrArg (· + X.move) (funext fun v => ?_)
    rcases v with y | y
    · rw [Pi.add_apply, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, add_zero]
    · rw [Pi.add_apply, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, Scene.keeps, carried_zero rfl, sub_zero]
      exact (ite_add_ite ..).trans (by rw [zero_add, add_zero, ite_self])
  have a6 : Alike 6 D4 D6 := ⟨rfl, rfl, rfl, fun f hf => (if_neg (by omega)).symm, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1 fine.out
  have hr : forged (fun f => f.on (σh + u3.σ) + f.2) u3.ε (prog D3) u3.h = X.ranC j τ k D := by
    rw [htot, prog_congr (D := D3) (D' := D) rfl]; rfl
  have c3 (m : Sent G) (hm : m.coin = none) (r : Got G) : coined m r = r := by
    unfold coined; rw [hm]; simp
  obtain ⟨u4, hn, hD, hγ, hp, hs, hsh⟩ := shows_stepC (α := Kept G) X j D3 hl hj σh 0 w (prog D3) u3 rfl rfl
  rw [hr] at hp hs hsh
  rw [hout, show u3.seen ++ (X.ranC j τ k D).2.2 = (X.ranC j τ k D).2.2 from List.nil_append _] at hsh
  have hs' : u4.seen = (X.ranC j τ k D).2.2 := hs.trans (List.nil_append _)
  have hD' : u4.D = D3 := hD
  have hγ' : u4.γ = 0 := hγ
  let u5 : Mind G := { u4 with n := 4, D := D4, seen := (X.ranC j τ k D).2.2, γ := 0 }
  let u6 : Mind G := { u5 with n := 5, D := D6 }
  let u7 : Mind G := { u6 with n := 6, γ := γ }
  have h5 : X.turnC j { echo := some .two, coin := c 1 } u4 = (reply {} 0, u5) := by
    rw [turn3C hn hp, hD', hs', hγ', laneOf_congr (D := D3) (D' := D) rfl rfl]; rfl
  have h6 : X.turnC j { body.ring := mineC j τ D4 0 6 } u5 = (reply { ring := X.backC j τ D4 0 6 } 0, u6) :=
    turn4C rfl
  have key := replay_pathC (c := c) (skip := skip) (σ3 := σh) (out := out) (D8 := D8)
    h0 (logged_turnC X j none (turn0C (u := X.start D) rfl)) rfl fine.k1 (D1 := D1) rfl rfl
    (logged_openC X j w (turn1C (u := u1) rfl) (.inl rfl) rfl) fine.k2
    (fine.t14.imp_right (T14_congr (D := D8) (D' := X.nextC j τ D1 0 2) rfl fun _ =>
      (X.V8C j τ k D (by simp [Field.step])).trans ((X.V6C j τ k D (by simp [Field.step])).trans
        (X.V3C j τ k D (by simp [Field.step])))).1) (D2 := D2) rfl
    (pr_congr τ (D := D6) (D' := D2) rfl rfl rfl rfl ▸ fine.goes.1)
    (r3 := r3) (s3 := (some w, u3)) (by
      have := logged_turnC X j (some w) (turn2C (u := u2) (m := ⟨{
          ring := mineC j τ D2 0 3, pr := τ.pr D2, cells := fun p c => if D2.L.Shown D2.t p c then τ.slots D2 j p c else 0 },
        if D2.t.to.isSome then some .four else none, 0, none⟩) rfl (D' := D3) rfl (r := r3) rfl)
      rwa [c3 _ rfl] at this) fine.k3 (D3 := D3) rfl fine.t16
    (hσ.trans (elim_eq (by rw [phase_congr (D := D1) (D' := D) rfl]) rfl)) hsh
    (logged_openC X j w h5 (.inr (.inl rfl)) rfl) (D4 := D4) (X.s4_eqC j τ k D) ((T15_congr τ a6).2 fine.goes.2.1)
    (logged_turnC X j (some w) h6) fine.k6 (D6 := D6) rfl
    (logged_openC X j w (turn5C (u := u6) rfl) (.inr (.inr rfl)) rfl)
    (γ := γ) (congrArg challenge rfl) fine.goes.2.2.1 fine.goes.2.2.2 (logged_turnC X j (some w) (turn6C (u := u7) rfl)) fine.k8 rfl
    fine.binds fine.claims fine.ko fine.t19 fine.t20
  rw [← hout] at key
  exact ⟨_, key⟩
end MoulinUnaided.Engine.Witness.Ctl
