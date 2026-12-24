import MoulinUnaided.Proof.EngineWitness.CtlStep
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) (D : Scene G)

def Plot.kept : Kept G := let D3 := X.s3 j τ k D; let r := X.ran j τ k D
  ⟨Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) (fun y => D3.back j (reply {} (cellsOf D3)) y - cell (τ.hm D y.1) y.2),
    0, r.1, r.2.1, 0, r.2.2, τ.x.loose⟩
def Plot.log : Log G := (X.back j τ D 0 1, mine j τ D 0 1, some (0, 0))
theorem elim_add {A B : Type} (a : A → Fq) (b c d : B → Fq) (mv : A ⊕ B → Fq) :
    Sum.elim a (fun y => b y - d y) + (Sum.elim (fun _ => 0) (fun y => c y - b y) + mv) =
      Sum.elim a (fun y => c y - d y) + mv := by
  funext v; rcases v with y | y <;> simp <;> ring
theorem elim_eq {A B : Type} {a a' : A → Fq} {z b b' : B → Fq} (ha : a = a') (hb : b = b') :
    Sum.elim a b = Sum.elim (Sum.elim a' z ∘ .inl) b' := by subst ha hb; rfl
theorem phase_congr {D D' : Scene G} (h : D.s = D'.s) : D.phase = D'.phase := by unfold Scene.phase; rw [h]
theorem back_congr (D : Scene G) {r r' : Got G} (h : r.held = r'.held) : D.back j r = D.back j r' := by
  unfold Scene.back; rw [h]
theorem T14_congr {D D' : Scene G} (ht : D.t = D'.t) (hV : ∀ r, D.V (.line (.ko r)) = D'.V (.line (.ko r))) :
    D.E1 ↔ D'.E1 := by
  unfold Scene.E1 Scene.Ω Scene.T; simp only [ht, hV]
section
variable {X j} {m : Sent G} {u : Mind G}
theorem turn0 (h : u.n = 0) : X.turn j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0,
    { u with n := 1, D := took u.D 1 (m.body.ring + X.ring u.D u.γ m.body.ring) }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 0 := h; rfl
theorem turn1 (h : u.n = 1) : X.turn j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0, { u with
    n := 2, D := { took u.D 2 (m.body.ring + X.ring u.D u.γ m.body.ring) with c1 := (m.coin.getD (0, 0, 1, 0)).1 } }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 1 := h; rfl
theorem turn2 (h : u.n = 2) {D' : Scene G} (hD : D' = took u.D 3 (m.body.ring + X.ring u.D u.γ m.body.ring)) {r : Got G}
    (hr : r = reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring, pr := m.body.pr + X.pr u.D } (cellsOf D')) :
    X.turn j m u = (r, { u with
      n := 3, D := D', σ := Sum.elim (fun _ => 0) (fun y => cellsOf D' y.1 y.2 - D'.back j r y) + X.move, p := prog D' }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 2 := h; subst hD hr; rfl
theorem turn3 (h : u.n = 3) {b} (hp : u.p = .done b) : X.turn j m u = (reply {} 0, { u with
    n := 4, D := { u.D with c2 := (m.coin.getD (0, 0, 1, 0)).2.1, lane := laneOf u.D (m.coin.getD (0, 0, 1, 0)).2.1 u.seen } }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 3 := h; obtain rfl : p' = _ := hp; rfl
theorem turn4 (h : u.n = 4) : X.turn j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0,
    { u with n := 5, D := took u.D 6 (m.body.ring + X.ring u.D u.γ m.body.ring) }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 4 := h; rfl
theorem turn5 (h : u.n = 5) : X.turn j m u =
    (reply {} 0, { u with n := 6, γ := challenge (m.coin.getD (0, 0, 1, 0)).2.2 }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 5 := h; rfl
theorem turn6 (h : u.n = 6) : X.turn j m u = (reply { ring := m.body.ring + X.ring u.D u.γ m.body.ring } 0,
    { u with n := 7, D := took u.D 8 (m.body.ring + X.ring u.D u.γ m.body.ring) }) := by
  obtain ⟨n, D', σ', p', h0, seen, ε, γ⟩ := u; obtain rfl : n = 6 := h; rfl
end
theorem logged_open {m : Sent G} {u u' : Mind G} {r : Got G} {c : Coins G} (w : Log G) (ht : X.turn j m u = (r, u'))
    (he : m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) (hc : m.coin = some c) :
    (X.hub j).logged m (some w, u) = .pure ({ r with coin := c }, some w, u') := by
  rw [logged_turn X j (some w) ht, coined, if_pos he, hc]; rfl
theorem prog_congr {D D' : Scene G} (hL : D.L = D'.L) : prog D = prog D' := by
  unfold prog; rw [hL]
theorem laneOf_congr {D D' : Scene G} (ht : D.t = D'.t) (hL : D.L = D'.L) : laneOf D = laneOf D' := by
  unfold laneOf; rw [ht, hL]
theorem took_ne {n : ℕ} (r : Moulin.Engine.Field G → O) {f : Moulin.Engine.Field G} (h : f.step ≠ n) : (took D n r).V f = D.V f := if_neg h
theorem took_eq {n : ℕ} (r : Moulin.Engine.Field G → O) {f : Moulin.Engine.Field G} (h : f.step = n) : (took D n r).V f = r f := if_pos h
theorem Plot.V8 {f : Moulin.Engine.Field G} (h : f.step ≠ 8) : (X.s8 j τ k D).V f = (X.s6 j τ k D).V f := took_ne _ _ h
theorem Plot.V6 {f : Moulin.Engine.Field G} (h : f.step ≠ 6) : (X.s6 j τ k D).V f = (X.s3 j τ k D).V f := took_ne _ _ h
theorem Plot.V3 {f : Moulin.Engine.Field G} (h : f.step ≠ 3) : (X.s3 j τ k D).V f = (X.s2 j τ k D).V f := took_ne _ _ h
theorem Plot.V2 {f : Moulin.Engine.Field G} (h : f.step ≠ 2) : (X.s2 j τ k D).V f = (X.s1 j τ D).V f := took_ne _ _ h
theorem laneOf_eq (c : Coin2) (seen : List (Form × Fq)) : laneOf D c seen = laneAt D c 0 seen := rfl
theorem Plot.s4_eq : X.s4 j τ k D =
    { X.s3 j τ k D with c2 := k.2.1, lane := laneAt (X.s3 j τ k D) k.2.1 0 (X.ran j τ k D).2.2 } := by
  rw [← laneOf_eq, laneOf_congr (D := X.s3 j τ k D) (D' := D) rfl rfl]; rfl
theorem Plot.plays (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new) (skip : Set Test) (c : Fin 3 → Coins G)
    (h0 : τ.pad = 0) (fine : X.Fine j τ (picked c) D skip) :
    ∃ u, flows false (X.hub j).logged (τ.replay D j skip c).run (none, X.start D) =
      .pure (some (X.kept j τ (picked c) D), some (X.log j τ D), u) := by
  let k := picked c; let γ := challenge k.2.2; let w := X.log j τ D
  let D1 := X.s1 j τ D; let D2 := X.s2 j τ k D; let D3 := X.s3 j τ k D; let D4 := X.s4 j τ k D
  let D6 := X.s6 j τ k D; let D8 := X.s8 j τ k D
  let u1 : Mind G := { X.start D with n := 1, D := D1 }
  let u2 : Mind G := { u1 with n := 2, D := D2 }
  let r3 : Got G := reply { ring := X.back j τ D2 0 3, pr := τ.pr D2 + X.pr D2 } (cellsOf D3)
  let σh : Var → Fq := (X.kept j τ k D).σ
  let u3 : Mind G := { u2 with
    n := 3, D := D3, σ := Sum.elim (fun _ => 0) (fun y => cellsOf D3 y.1 y.2 - D3.back j r3 y) + X.move, p := prog D3 }
  have hb : D3.back j (reply {} (cellsOf D3)) = D3.back j r3 := back_congr j D3 rfl
  have hσ : σh = Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) fun y => D3.back j r3 y - cell (τ.hm D y.1) y.2 := by
    rw [← hb]; rfl
  have htot : σh + u3.σ = X.total j τ k D := by rw [hσ]; exact elim_add _ _ _ _ _
  have a6 : Alike 6 D4 D6 := ⟨rfl, rfl, rfl, fun f hf => (if_neg (by omega)).symm, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1 fine.out
  have hr : forged (fun f => f.on (σh + u3.σ) + f.2) u3.ε (prog D3) u3.h = X.ran j τ k D := by
    rw [htot, prog_congr (D := D3) (D' := D) rfl]; rfl
  have c3 (m : Sent G) (hm : m.coin = none) (r : Got G) : coined m r = r := by
    unfold coined; rw [hm]; simp
  obtain ⟨u4, hn, hD, hγ, hp, hs, hsh⟩ := shows_step (α := Kept G) X j D3 hl hj σh 0 w (prog D3) u3 rfl rfl
  rw [hr] at hp hs hsh
  rw [hout, show u3.seen ++ (X.ran j τ k D).2.2 = (X.ran j τ k D).2.2 from List.nil_append _] at hsh
  have hs' : u4.seen = (X.ran j τ k D).2.2 := hs.trans (List.nil_append _)
  have hD' : u4.D = D3 := hD
  have hγ' : u4.γ = 0 := hγ
  let u5 : Mind G := { u4 with n := 4, D := D4, seen := (X.ran j τ k D).2.2, γ := 0 }
  let u6 : Mind G := { u5 with n := 5, D := D6 }
  let u7 : Mind G := { u6 with n := 6, γ := γ }
  have h5 : X.turn j { echo := some .two, coin := c 1 } u4 = (reply {} 0, u5) := by
    rw [turn3 hn hp, hD', hs', hγ', laneOf_congr (D := D3) (D' := D) rfl rfl]; rfl
  have h6 : X.turn j { body.ring := mine j τ D4 0 6 } u5 = (reply { ring := X.back j τ D4 0 6 } 0, u6) :=
    turn4 rfl
  have key := replay_path (c := c) (skip := skip) (σ3 := σh) (out := out) (D8 := D8)
    h0 (logged_turn X j none (turn0 (u := X.start D) rfl)) rfl fine.k1 (D1 := D1) rfl rfl
    (logged_open X j w (turn1 (u := u1) rfl) (.inl rfl) rfl) fine.k2
    (fine.t14.imp_right (T14_congr (D := D8) (D' := X.next j τ D1 0 2) rfl fun _ =>
      (X.V8 j τ k D (by simp [Field.step])).trans ((X.V6 j τ k D (by simp [Field.step])).trans
        (X.V3 j τ k D (by simp [Field.step])))).1) (D2 := D2) rfl
    (pr_congr τ (D := D6) (D' := D2) rfl rfl rfl rfl ▸ fine.goes.1)
    (r3 := r3) (s3 := (some w, u3)) (by
      have := logged_turn X j (some w) (turn2 (u := u2) (m := ⟨{ ring := mine j τ D2 0 3, pr := τ.pr D2 },
        if D2.t.to.isSome then some .four else none, 0, none⟩) rfl (D' := D3) rfl (r := r3) rfl)
      rwa [c3 _ rfl] at this) fine.k3 (D3 := D3) rfl fine.t16
    (hσ.trans (elim_eq (by rw [phase_congr (D := D1) (D' := D) rfl]) (funext fun y => by
      rw [hm_congr τ (D := D3) (D' := D) rfl rfl]))) hsh
    (logged_open X j w h5 (.inr (.inl rfl)) rfl) (D4 := D4) (X.s4_eq j τ k D) ((T15_congr τ a6).2 fine.goes.2.1)
    (logged_turn X j (some w) h6) fine.k6 (D6 := D6) rfl
    (logged_open X j w (turn5 (u := u6) rfl) (.inr (.inr rfl)) rfl)
    (γ := γ) (congrArg challenge rfl) fine.goes.2.2.1 fine.goes.2.2.2 (logged_turn X j (some w) (turn6 (u := u7) rfl)) fine.k8 rfl
    fine.binds fine.claims fine.ko fine.t19 fine.t20
  rw [← hout] at key
  exact ⟨_, key⟩
end MoulinUnaided.Engine.Witness.Ctl
