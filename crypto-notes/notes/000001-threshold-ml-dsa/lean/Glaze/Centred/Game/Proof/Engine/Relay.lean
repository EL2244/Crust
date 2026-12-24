import Glaze.Finer.Game.Proof.Engine.RelayLoop
import Glaze.Centred.Game.Proof.Engine.Wire
-- A copy of `Glaze.Game.Proof.Engine.Relay` for lists of rows, files and three widths.
/-! # A relayed batch passes on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness.Batch
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed sentOf crew echoAt Ahead together_round obeys_crew quiet_six)
variable {G : Setup} {δ : Type} {X : Later G δ} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {α β : Type} {y₀ : Finset (Party G) × ℕ × ℕ × ℕ}
attribute [local irreducible] ZMod

theorem bare_lift {n} {q : PartyProg G β} (hq : Moulin.Engine.Quiet q) {f : β → Steps G α} (hf : ∀ x, Bare n (f x).run) :
    Bare n (OptionT.lift q >>= f).run := by
  rw [run_lift_bind]
  induction q with
  | ret a => exact hf a
  | coin m k ih => cases n <;> exact fun i => ih i (hq i)
  | ask x k ih =>
    cases x with
    | draw l => cases n <;> exact fun z => ih z (hq.2 z)
    | send m => exact absurd hq.1 (by simp)
theorem bare_fly {n} {D : Scene G} {j i} {m : Sent G} {f : Got G × Scene G → Steps G α} (hm : m.dealing = 0)
    (hf : ∀ r V, Bare n (f (r, { D with V := V })).run) : Bare (n + 1) (D.exchange j i m >>= f).run := by
  rw [Calm.run_fly]
  refine ⟨hm, fun r => ?_⟩
  show Bare n (guard _ >>= _ : Steps G α).run
  unfold guard
  split
  exacts [hf .., by cases n <;> trivial]
attribute [local irreducible] Bare family elt Moulin.Engine.Quiet in
theorem bare_crew {D : Scene G} (ht : D.t.to = none) {j} (hj : j ∈ D.t.old) : Bare 2 (crew D j) := by
  rw [crew, if_pos hj, liftM_eq]
  refine bare_lift (Moulin.Engine.Quiet.drawn j) fun x => ?_
  unfold Scene.party Scene.front
  simp only [LawfulMonad.bind_assoc]
  refine bare_fly rfl fun r1 V => ?_
  dsimp only [liftM_eq]
  refine bare_lift (quiet_six (Moulin.Engine.Quiet.draw _)) fun ga => bare_lift (Moulin.Engine.Quiet.unif _) fun c => bare_fly ?_ fun _ _ => .zero _
  funext i
  simp [Scene.dealing, ht]
theorem play_open {n h} {r : Party G → Stop G (Option (Kept G))} (ht : (batch y₀).Ok) (hC : Disjoint (batch y₀).old G.C)
    {sd} (hD : ∀ D : Desk G, D.seeded = sd → D.matrices L s.W (batch y₀) = some s.W) (hn : G.n ≤ ρ.nb)
    (hr : ∀ j ∈ (batch y₀).old, Hops (crew (scene ρ s (batch y₀)) j) (r j) ∧ r j ≠ .inl none ∧ echoOf (r j) = none) :
    ∃ a st₁ y st, Mv X ρ s L (turn (order y₀) false fun _ j => call (Move.start j (batch y₀)))
      (⟨fun _ => none, fun _ => {}, fun _ => [], sd⟩, ⟨[], [], 0⟩, .init _) a st₁ ∧
      Mv X ρ s L (turn (order y₀) none fun c _ => call (Move.begin c (nonces (batch y₀)))) st₁ y st ∧
      Board (Γ := Γ) y₀ n h [] (fun _ => 0) r y st := by
  have nd : (order y₀).Nodup := sort_nodup ..
  have mem {c j} (hc : (order y₀)[c]? = some j) : j ∈ (batch y₀).old := (mem_sort _).1 (List.mem_of_getElem? hc)
  let Q (c : ℕ) (st : Spot Γ) := ∀ j, (order y₀)[c]? = some j → (∃ a, st.2.1.runs[c]? = some (landed a (r j)) ∧ a.party = j ∧
    a.dg = (batch y₀, []) ∧ a.given = 0) ∧ st.1.first c = (sentOf (r j)).body
  refine Exists.elim (play_turn (X := X) (ρ := ρ) (s := s) (L := L) nd false (fun _ j => call (Move.start j (batch y₀)))
    (fun c st => st.2.1.runs.length = c ∧ st.2.1.passed = [] ∧ st.2.2 = .init _ ∧ st.1.nonces = (fun _ => none) ∧ st.1.seeded = sd) (fun c _ => Q c)
    (st := (⟨fun _ => none, fun _ => {}, fun _ => [], sd⟩, ⟨[], [], 0⟩, .init _)) ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
  · rintro c j ⟨D, p, z⟩ hc ⟨i1, i2, i3, i4, i5⟩
    dsimp only at i1
    have lt := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨x, own, g⟩ := play_start (Γ := Γ) (X := X) (ρ := ρ) (s := s) (h := p) (z := z) (D := D) ht (mem_sdiff.2 ⟨mem hc, disjoint_left.1 hC (mem hc)⟩)
      (i1 ▸ (lt.trans_le (nd.length_le_card.trans_eq (Fintype.card_fin _))).trans_le hn) (hD D i5) (hr j (mem hc)).1 (hr j (mem hc)).2.1
    refine ⟨_, (_, _, z), mv_call g, ⟨by simp [i1], i2, i3, i4, i5⟩, fun j' hj' => ?_, fun c' hc' _ hq j' hj' => ?_⟩
    · obtain rfl := Option.some.inj (hc.symm.trans hj')
      exact ⟨⟨_, by simp [← i1]; rfl, rfl, rfl, rfl⟩, by simp [← i1]⟩
    · dsimp only
      rw [List.getElem?_append_left (i1 ▸ hc'), update_of_ne (by omega)]
      exact hq j' hj'
  rintro a ⟨st₁, g1, ⟨i1, i2, i3, i4, -⟩, q1⟩
  refine Exists.elim (play_turn (X := X) (ρ := ρ) (s := s) (L := L) nd none (fun c _ => call (Move.begin c (nonces (batch y₀))))
    (fun c st => st.2.1 = st₁.2.1 ∧ Flat st.2.2 (fun _ _ => False) ∧ st.1.first = st₁.1.first ∧ ∀ c' ≥ c, st.1.nonces c' = none)
    (fun c y st => ∀ j, (order y₀)[c]? = some j → Placed y₀ [] 0 (r j) y st c j) (st := st₁) ?_
    ⟨rfl, i3 ▸ ⟨nofun, nofun, fun _ => rfl, nofun⟩, rfl, fun _ _ => by rw [i4]⟩) ?_
  · rintro c j ⟨D, p, z⟩ hc ⟨rfl, j2, j3, j4⟩
    obtain ⟨⟨b, hb, pb, db, gb⟩, fb⟩ := q1 c j hc j hc
    have land : (landed b (r j)).party = j ∧ (landed b (r j)).dg = (batch y₀, []) := by rcases r j with _ | _ <;> exact ⟨pb, db⟩
    obtain ⟨z', hz', g⟩ := play_begin (Γ := Γ) (X := X) (ρ := ρ) (s := s) (D := D) (ns := nonces (batch y₀)) j2 hb land.2 ⟨j4 c le_rfl, by
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hc
      rw [land.1, nonces, if_pos (mem hc), ← e, nd.idxOf_getElem], fun i k e => by
        unfold nonces at e; split_ifs at e with o; cases e
        exact i1 ▸ List.idxOf_lt_length_iff.2 ((mem_sort _).2 o)⟩
    refine ⟨_, (_, _, z'), mv_call g, ⟨rfl, hz', j3, fun c' hc' => (update_of_ne (by omega) ..).trans (j4 c' (by omega))⟩,
      fun j' hj' => ?_, fun c' hc' y hq j' hj' => (hq j' hj').keep rfl (update_of_ne (by omega) ..) rfl (update_of_ne (by omega) ..)⟩
    obtain rfl := Option.some.inj (hc.symm.trans hj')
    have e0 := (hr j (mem hc)).2.2
    refine ⟨⟨b, hb, pb, db, gb⟩, update_self .., by simp [e0], _, ?_, update_self .., by simp [e0], fun _ k => ?_⟩
    · simp only [expected, e0]; rw [show D.first = _ from j3, fb]
    · rw [List.getD, List.getElem?_replicate]; split_ifs <;> rfl
  rintro y ⟨st, g2, ⟨j1, j2, -⟩, q2⟩
  exact ⟨a, st₁, y, st, g1, g2, j1 ▸ i2, ⟨j2.com, j2.vowed, j2.done, fun s m v e => (j2.toss s m v e).elim⟩, fun _ _ _ => rfl,
    fun c j hc => q2 c j hc j hc⟩
attribute [local irreducible] crs matrix Common.each in
theorem relay_at {n} (hG : G.Ok) (ht : (batch y₀).Ok) (hn : G.n ≤ ρ.nb) (hC : Disjoint (batch y₀).old G.C)
    (hF : (ρ.lay (batch y₀)).Fits (batch y₀)) (hP : Plain (batch y₀) (ρ.lay (batch y₀)) n) (z)
    (hz : ∀ (D : Scene G) x, D.t = batch y₀ → D.L = ρ.lay (batch y₀) → Engine.Witness.fresh D x = z → ¬ Halts D 0 x) (sd : Crs G → ℕ × ℕ → Option Matrices)
    (hsd : ∀ (s : Crs G) (D : Desk G), s.W = 0 → D.seeded = sd s → D.matrices L s.W (batch y₀) = some s.W) :
    ∃ s, Path (oracle Γ X ρ.lay) constants s ∧ ∃ e : Outputs G, (∃ (D : Scene G) (x : _) (out : _) (σ : Party G → Var → Moulin.Fp),
      e.t = batch y₀ ∧ D.t = batch y₀ ∧ D.L = ρ.lay (batch y₀) ∧ Engine.Witness.fresh D x = z ∧ (ran D 0 x).1 = some out ∧
      (∀ j ∈ (batch y₀).old, e.shares j = out.held.map (D.share j (σ j))) ∧
      ∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown (batch y₀) p c) → ∑ j ∈ (batch y₀).old, σ j v = D.L.exact z v) ∧
    ∀ v k y k' i N, Path (R := X.K.V) X.g (X.K.handOver v e k) (some y, k') → ∃ D p z', Path (oracle Γ X ρ.lay)
      (((relay (Γ := Γ) (batch y₀) (ρ.lay (batch y₀)) (n + 7) v (i, s)).serve (wire L s.W) ⟨fun _ => none, fun _ => {}, fun _ => [], sd s⟩).serve
        (below ρ s (X.K.after ρ.lay)) ((⟨[], [], 0⟩, k), N, .init _)) ((true, D), (p, k'), N, z') := by
  obtain ⟨s, hs, hW, τ', c, hD, hτ, hf, hg⟩ := Small.reaches_flat G _ (ρ.lay (batch y₀)) n 0 z hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz ⟨s, batch y₀, ρ.lay (batch y₀), 0, 0, 0, 0⟩ (fun j => (τ' j).x) rfl rfl hf)
  obtain ⟨a, hk, -, sums, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  let k (j : Party G) := if j ∈ (batch y₀).old ∪ (batch y₀).new then some (a j) else none
  have hk' : k ∈ (honestRun (scene ρ s (batch y₀)) 0 fun j => do (scene ρ s (batch y₀)).party j (← drawn j)).support := by
    rw [lifts, PMF.mem_support_bind_iff]
    refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
    rw [PMF.mem_support_bind_iff]
    exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  have up {j} (hj : j ∈ (batch y₀).old) : j ∈ (batch y₀).old ∪ (batch y₀).new := mem_union_left _ hj
  have hs' : ∀ j ∈ (batch y₀).old ∪ (batch y₀).new, (k j).isSome := fun j hj => by simp only [k, if_pos hj]; rfl
  obtain ⟨h, hh⟩ : ∃ h, (order y₀).head? = some h := by
    obtain ⟨j, hj⟩ := Small.old_nonempty hG ht
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have hm : h ∈ (batch y₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hS : #(batch y₀).old ≤ 256 := by
    have := card_le_card_of_injOn (s := y₀.1) (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j)
      ((hG.2 _).1.injOn.mono (coe_subset.2 ht.2.1))
    exact this.trans (by simp)
  obtain ⟨r, h1, h2⟩ := together_round (p := crew (scene ρ s (batch y₀))) ⟨h, up hm⟩ hk' hs'
  have h3 := fun j hj => (obeys_crew (D := scene ρ s (batch y₀)) hF hP hj).hops (h1 j hj)
  obtain ⟨b, st₁, y, st, p1, p2, B⟩ := play_open (Γ := Γ) (X := X) (ρ := ρ) (s := s) (n := n) (r := r) (h := h) (L := L) ht hC (hsd s · hW) hn fun j hj =>
    ⟨h1 j (up hj), Ahead.ne h2 hs' (up hj), by
      have := h3 j (up hj)
      have ne := Ahead.ne h2 hs' (up hj)
      rcases e : r j with (_ | o) | ⟨m, f⟩ <;> rw [e] at this ne
      · exact absurd rfl ne
      · simpa [List.range'] using (this o rfl).1
      · obtain ⟨_, e', -⟩ := this
        exact (List.cons.inj e').1.symm.trans (by simp [echoAt])⟩
  obtain ⟨y', ⟨D, p, z'⟩, cs, giv, r', p3, B', q⟩ := play_loop (X := X) (ρ := ρ) (s := s) (L := L) (n := n) hC hS hh hs' (List.range (n + 7)) [] (fun _ => [])
    r y st B h2 (fun j hj => ⟨rfl, by rw [List.length_range]; exact h3 j (up hj)⟩) fun j hj m k' e =>
      (bare_crew (D := scene ρ s (batch y₀)) rfl hj).hops (e ▸ h1 j (up hj))
  obtain ⟨⟨b', hb, e1, e2, -⟩, -⟩ := B'.seat 0 h (by rwa [← List.head?_eq_getElem?])
  have fin (j) (hj : j ∈ (batch y₀).old) : r' j = .inl (some (a j)) := by rw [q j hj]; simp only [k, if_pos (up hj)]
  rw [fin h hm] at hb
  have found (j) (hj : j ∈ (batch y₀).old) :
      (World.run ⟨p.runs, [], [], []⟩ (landed b' (.inl (some (a h)))).dg j).bind (·.kept) = some (a j) := by
    obtain ⟨c, hc⟩ := seat_of hj
    obtain ⟨⟨b, hb, f1, f2, -⟩, -⟩ := B'.seat c j hc
    rw [fin j hj] at hb
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.1 hb
    rw [World.run, List.find?_eq_some_iff_getElem.2 ⟨by simp [landed, f1, f2, e2], c, lt, eq, fun c' hc' => ?_⟩]
    · rfl
    obtain ⟨lo, eo⟩ := List.getElem?_eq_some_iff.1 hc
    obtain ⟨⟨b₂, hb₂, g1, -⟩, -⟩ := B'.seat c' _ (List.getElem?_eq_getElem (hc'.trans lo))
    have : (p.runs[c']'(hc'.trans lt)).party = (order y₀)[c']'(hc'.trans lo) := by
      rw [(List.getElem?_eq_some_iff.1 hb₂).2, ← g1]
      rcases r' _ with _ | _ <;> rfl
    have ne : (order y₀)[c']'(hc'.trans lo) ≠ j := fun e => hc'.ne ((sort_nodup ..).getElem_inj_iff.1 (e.trans eo.symm))
    simp [this, ne]
  obtain ⟨e, he⟩ : ∃ e, World.entry ρ s ⟨p.runs, [], [], []⟩ (landed b' (.inl (some (a h)))) = some e := by
    simp only [World.entry, landed, (ha h hm).1, Option.bind_eq_bind, Option.bind_some]; exact ⟨_, rfl⟩
  refine ⟨s, Path.bind (path_draws _ s (by rwa [lawM_string])) (Path.bind (a := 0) (.sample matrices_zero) ?_), e,
    ⟨scene ρ s (batch y₀), fun j => (τ' j).x, out, fun j => (a j).σ, ?_, rfl, rfl, hf, ho, fun j hj => ?_, fun v h1 h2 => hf ▸ sums v h1 h2⟩,
    fun v k y k' i N enter => ⟨D, { p with passed := 0 :: p.passed }, z', ?_⟩⟩
  · have : (fun j => nth (0 : Matrices) (G.point j - 1)) = s.W := by rw [hW]; funext j; unfold nth; split_ifs <;> rfl
    rw [this]; exact .ret _
  · simp only [World.entry, landed, (ha h hm).1, Option.bind_eq_bind, Option.bind_some] at he
    cases he; exact congrArg Prod.fst e2
  · have f := found j hj
    simp only [World.entry, landed, (ha h hm).1, Option.bind_eq_bind, Option.bind_some] at he f
    cases he
    simp only [e2] at f ⊢
    rw [f]; rfl
  have p4 := play_pass (X := X) (Γ := Γ) (ρ := ρ) (s := s) (L := L) (D := D) (h := p) (z := z') (tags := tagsFor (batch y₀) y' h) hC hS hb
    (congrArg Prod.fst e2) (by simpa [Run.Leads, landed, e1, e2, Moulin.Engine.honest, hC.sdiff_eq_left] using hh) rfl he
    (by rw [show p.passed = [] from B'.passed]; simp) (fun j hj => by
      rw [show (landed b' (.inl (some (a h)))).party = h from e1] at hj ⊢
      rw [show (landed b' (.inl (some (a h)))).dg = _ from e2]
      have f : echoOf (r' j) = some .final := by rw [fin j (mem_of_mem_erase hj)]; rfl
      obtain ⟨c, hc⟩ := seat_of (mem_of_mem_erase hj)
      obtain ⟨-, -, -, x, e, -, e0, -⟩ := B'.seat c j hc
      rw [B'.tags hm hj f, e, Option.elim_some, (expected_body ..).2, e0 f]) enter N
  unfold relay
  dsimp only
  rw [serve_seq, serve_seq]
  refine (p1 k N).bind ?_
  rw [serve_seq, serve_seq]
  refine (p2 k N).bind ?_
  rw [serve_seq, serve_seq]
  refine (p3 k N).bind ?_
  rw [hh, Option.elim_some, Common.serve_map, Common.serve_map, serve_call]
  exact p4.map _
end MoulinUnaided.EngineWire.Witness.Batch
