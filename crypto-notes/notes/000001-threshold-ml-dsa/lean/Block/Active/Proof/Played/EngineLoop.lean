import Block.Active.Proof.Played.EngineRound
/-! # The start and the rounds of a session -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinUnaided.Played
open MoulinBlock.Engine.Witness.Enter (Hops landed tagged sentOf crew echoAt Deaf Ahead Keeps together_round held_congr common_congr quiet_six)
open Witness (echoOf view' bodies bodies_cons)
variable {G : Setup} {F : Face G} {Γ : Suite G} {W : Way F Γ} {w₀ : Spot Γ} {ts : Set (Task G)} {t : Task G} {α β : Type}
attribute [local irreducible] ZMod

/-! ## The first two messages of a party -/
theorem hops_naming {v} {p : PartyProg G α} {r} (h : Hops (Engine.Witness.naming v p) r) (hr : r.isRight) :
    ∃ m k, r = .inr (m, fun x => k { x with held := v x.body }) ∧ Hops p (.inr (m, k)) := by
  induction p with
  | ret a => cases h; cases hr
  | coin n k ih => cases h with | coin i h => obtain ⟨m, q, e, h⟩ := ih i h; exact ⟨m, q, e, .coin i h⟩
  | ask x k ih =>
    cases x with
    | draw l => cases h with | draw z hz h => obtain ⟨m, q, e, h⟩ := ih z h; exact ⟨m, q, e, .draw z hz h⟩
    | send m => cases h; exact ⟨m, k, rfl, .fly m k⟩
theorem hops_named {v} {p : PartyProg G α} {a} (h : Hops (Engine.Witness.naming v p) (.inl a)) : Hops p (.inl a) := by
  induction p with
  | ret a => exact h
  | coin n k ih => cases h with | coin i h => exact .coin i (ih i h)
  | ask x k ih =>
    cases x with
    | draw l => cases h with | draw z hz h => exact .draw z hz (ih z h)
    | send m => cases h
/-- The first message of the program, with the steps after it, meets `P`. -/
def Opens (P : Sent G → (Got G → PartyProg G α) → Prop) (p : PartyProg G α) : Prop := ∀ m k, Hops p (.inr (m, k)) → P m k
theorem opens_lift {P} {q : PartyProg G β} (hq : Quiet q) {f : β → Steps G α} (h : ∀ x, Opens P (f x).run) : Opens P (OptionT.lift q >>= f).run :=
  fun m k e => by rw [run_lift_bind] at e; obtain ⟨x, -, e⟩ := e.quiet_bind hq; exact h x m k e
theorem opens_guard {P} {c : Prop} [Decidable c] {f : Unit → Steps G α} (h : Opens P (f ()).run) : Opens P (guard c >>= f).run := by
  by_cases e : c
  · rwa [Engine.Witness.Calm.run_guard_pos e]
  · rw [Engine.Witness.Calm.run_guard_neg e]; exact fun _ _ e => nomatch e
/-- The same stop, where `f` changes what the party holds at the end. -/
def turned (f : Kept G → Kept G) : Stop G → Stop G
  | .inl o => .inl (o.map f)
  | .inr (m, k) => .inr (m, fun x => Option.map f <$> k x)
theorem hops_map (f : Kept G → Kept G) {p : PartyProg G (Option (Kept G))} {r} (h : Hops p r) : Hops (Option.map f <$> p) (turned f r) := by
  induction h with
  | ret a => exact .ret _
  | coin i _ ih => exact .coin i ih
  | draw z hz _ ih => exact .draw z hz ih
  | fly m k => exact .fly m _
theorem sent_turned (f) (r : Stop G) : sentOf (turned f r) = sentOf r := by rcases r with _ | _ <;> rfl
theorem shows_deaf {D : Scene G} {j} (hj : j ∉ D.t.new) (σ x x') (P : Rounds G β) : ∀ h seen, D.shows j σ x P h seen = D.shows j σ x' P h seen := by
  induction P with
  | done b => exact fun _ _ => rfl
  | step toss say v k ih => 
    intro h seen
    simp only [Scene.shows, ih]
    rw [if_neg fun c : _ ∧ _ => hj c.2, if_neg fun c : _ ∧ _ => hj c.2]
theorem middle_deaf {D : Scene G} {j} (hj : j ∉ D.t.new) (σ x x' lo r) :
    D.middle j σ x lo r = (fun y => ({ y.1 with given := x }, y.2)) <$> D.middle j σ x' lo r := by
  simp only [Scene.middle, shows_deaf hj σ x x', _root_.map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨_ | _, _, _⟩ := y
  exacts [rfl, by simp only [_root_.map_bind, LawfulApplicative.map_pure]]
theorem back_kept (Fr : Front G) (f : Kept G → Kept G) (j x m mw me c) :
    Front.back j { Fr with kept := f Fr.kept } x m mw me c = f <$> Front.back j Fr x m mw me c := by
  simp only [Front.back, _root_.map_bind, LawfulApplicative.map_pure]
theorem run_mapped {A B : Steps G α} {f : α → α} (h : A = f <$> B) : A.run = Option.map f <$> B.run := h ▸ OptionT.run_map ..
attribute [local irreducible] family elt Quiet Scene.middle Front.back in
/-- A party that receives no dealing only keeps what it is given. -/
theorem ungiven {D : Scene G} {j} (hj : j ∈ D.t.old) (hn : j ∉ D.t.new) : Opens (fun _ k => ∀ r, Opens (fun _ k' => ∀ y,
    k' { y with given := 0 } = Option.map (fun a => { a with given := 0 }) <$> k' y) (k r)) (crew D j) := by
  rw [crew, if_pos hj, liftM_eq]
  refine opens_lift (Quiet.drawn j) fun x => ?_
  unfold Scene.party Scene.front
  simp only [LawfulMonad.bind_assoc]
  rw [Engine.Witness.Calm.run_fly]
  intro m k e
  cases e
  refine fun r => opens_guard ?_
  dsimp only [liftM_eq]
  refine opens_lift (quiet_six (Quiet.draw _)) fun ga => opens_lift (Quiet.unif _) fun c => ?_
  rw [Engine.Witness.Calm.run_fly]
  intro m k e
  cases e
  intro y
  show OptionT.run (m := PartyProg G) (guard _ >>= _) = _ <$> OptionT.run (m := PartyProg G) (guard _ >>= _)
  refine run_mapped ?_
  simp only [Scene.products, Scene.exchange, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
  iterate 8 refine bind_congr (m := Steps G) fun _ => ?_
  rw [middle_deaf (x' := y.given) (by exact hn), bind_map_left]
  exact bind_congr fun z => bind_congr fun _ => back_kept ⟨z.2, z.1, _, _, _, _, _, _⟩ (fun a => { a with given := 0 }) ..

/-! ## The rounds after the first -/
/-- The next stops of the run under the honest coordinator. -/
theorem next_stops {Ly n k h i l} {r : Party G → Stop G} {Post : Party G → List (Got G) → Kept G → Prop} (ho : h ∈ t.old ∪ t.new)
    (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) (hA : Ahead t Ly 0 k r) (hO : ∀ j ∈ t.old ∪ t.new, Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r j)
      ((List.range' i (l + 1)).map (echoAt t n j)) (Post j)) : let R := Engine.Witness.relay t Ly 0 fun i => sentOf (r i)
    ∃ r', Ahead t Ly 0 k r' ∧ ∀ j ∈ t.old ∪ t.new, ∃ m q, r j = .inr (m, q) ∧ m.echo = echoAt t n j i ∧ Deaf (j ∈ t.old) m.echo q ∧
      Hops (q (R j)) (r' j) ∧ Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r' j) ((List.range' (i + 1) l).map (echoAt t n j)) fun rs =>
        Post j (R j :: rs) := by
  obtain ⟨hS', n', hn'⟩ := hA.resolve_left fun hA => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h ho)
    have := hO h ho
    rw [hA h ho] at this
    simpa [List.range'] using (this a ha).1
  obtain ⟨r', h1, h2⟩ := together_round ⟨h, ho⟩ hn' hk
  refine ⟨r', h2, fun j hj => ?_⟩
  have g1 := hS' j hj
  have g2 := hO j hj
  have g3 := h1 j hj
  rcases e : r j with o | ⟨m, k'⟩
  · simp [e] at g1
  rw [e] at g2
  simp only [e, Sum.elim_inr] at g3
  obtain ⟨es, e', hd, ho⟩ := g2
  obtain ⟨e1, rfl⟩ := List.cons.inj e'
  exact ⟨m, k', rfl, e1.symm, hd, g3, (ho _).hops g3⟩
theorem turned_ne {f} {r : Stop G} (h : r ≠ .inl none) : turned f r ≠ .inl none := by
  rcases r with (_ | _) | _; exacts [absurd rfl h, nofun, nofun]
/-- One more reply of the honest coordinator, as a party hears it. -/
theorem heeds_next {I : List (Got G) → Kept G → Prop} {bs m q x r} (h : Engine.Witness.Enter.Stop.Heeds I bs (.inr (m, q)))
    (p : Hops (q x) r) : Engine.Witness.Enter.Stop.Heeds I (bs ++ [x]) r := (h x).hops p
theorem play_loop {Ly n k h giv} {f : Party G → Kept G → Kept G} {Post : Party G → Kept G → Prop} {I : List (Got G) → Kept G → Prop} (new : t ∉ ts) (hS : #(t.old ∪ t.new) ≤ 256) (hh : (honest t.old).head? = some h)
    (hok : Keys W t w₀.len) (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) (ls : List ℕ) : ∀ r z st (bs : List (Got G)), 2 ≤ z.cs.length →
    Board W w₀ ts t n h giv (fun j => turned (f j) (r j)) z st → Ahead t Ly 0 k r →
    (∀ j ∈ t.old ∪ t.new, Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r j) ((List.range' z.cs.length ls.length).map (echoAt t n j))
      fun _ => Post j) → bs.map (·.body) = z.cs.reverse.map (·.body) → Engine.Witness.Enter.Stop.Heeds I bs (r h) →
    ∃ z' st' r', Mv W (ls.foldlM (round W.Φ t w₀.len F Ly) z) st z' st' ∧ Board W w₀ ts t n h giv r' z' st' ∧
      z'.cs.length = z.cs.length + ls.length ∧ (z'.signs = z.signs ∧ ∃ l, (bs ++ l).map (·.body) = z'.cs.reverse.map (·.body) ∧ (∀ x ∈ l, x.g = 0) ∧ ∀ a ∈ k h, I (bs ++ l) a) ∧ ∀ j ∈ t.old ∪ t.new, r' j = .inl ((k j).map (f j)) ∧ ∀ a ∈ k j, Post j a := by
  have ho := mem_union_left t.new (head_old hh)
  induction ls with
  | nil =>
    intro r z st bs _ B hA hO hb hI
    rcases hA with hA | hA
    · refine ⟨z, st, _, .pure _ _, B, rfl, ⟨rfl, [], by rwa [List.append_nil], nofun, by rwa [hA h ho, ← List.append_nil bs] at hI⟩, fun j hj => ⟨by rw [hA j hj]; rfl, fun a ha => ?_⟩⟩
      have := hO j hj
      rw [hA j hj] at this
      exact (this a ha).2
    · have h1 := hA.1 h ho
      have h2 := hO h ho
      rcases e : r h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
      · cases h1
      · obtain ⟨_, e, -⟩ := h2; cases e
  | cons i ls ih =>
    intro r z st bs two B hA hO hb hI
    obtain ⟨r', h2, h3⟩ := next_stops ho hk hA hO
    have body (i) (hi : i ∈ t.old ∪ t.new) : (sentOf (r i)).body = bodies z.y i := by
      rw [bodies, (B.said i hi).1]; exact ((expected_body ..).1.trans (by rw [sent_turned])).symm
    obtain ⟨z', st', p1, ez, es, B'⟩ := play_round (H := fun j => (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) j).held)
      (r' := fun j => turned (f j) (r' j)) new hS hh hok B (fun j _ => by
        rw [if_neg fun c => by rw [c.1] at two; cases two]
        exact congrFun (held_congr body) j)
      (fun j hj => by
        obtain ⟨m, q, e, hm, hd, p, -⟩ := h3 j hj
        refine ⟨m, _, by rw [e]; rfl, hm, hd.comp (Option.map (f j) <$> ·), hops_map _ ?_,
          turned_ne (Ahead.ne h2 hk hj)⟩
        simp only [sent_turned]
        rwa [← hd.1 (fun c => by have := Engine.Witness.Enter.echoAt_one.1 (hm ▸ c); omega)] at p) i
    have len : z'.cs.length = z.cs.length + 1 := by rw [ez]; rfl
    simp only [show z.cs.length ≠ 1 by omega, if_false] at B'
    rw [if_neg (by omega)] at es
    obtain ⟨z₂, st₂, r₂, p2, B₂, l₂, ⟨es₂, l, e₁, e₂, e₃⟩, q⟩ := ih r' z' st' (bs ++ [Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) h]) (by omega) B' h2 (fun j hj => by
      obtain ⟨_, _, -, -, -, -, o⟩ := h3 j hj
      rwa [len]) (by
        rw [ez, bodies_cons, show (reply w₀ t Ly z).body = _ from (common_congr body).symm, List.map_append, hb]; rfl) (by
        obtain ⟨m, q, e, -, -, p, -⟩ := h3 h ho
        exact heeds_next (e ▸ hI) p)
    rw [List.append_assoc] at e₁ e₃
    exact ⟨z₂, st₂, r₂, by rw [List.foldlM_cons]; exact p1.bind p2, B₂, by rw [l₂, len, List.length_cons]; omega,
      ⟨es₂.trans es, _, e₁, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ite_self _) (e₂ x), e₃⟩, q⟩

/-! ## The start -/
/-- The state between sessions. -/
structure Calm (w : Spot Γ) (ts : Set (Task G)) (κ : ℕ) : Prop where
  grown : Grown w 0 0 w
  tasks : ∀ a ∈ w.h.runs, a.dg.1 ∈ ts
  passed : ∀ c ∈ w.h.passed, c < w.len
  count : earlier (view' w.h) = κ
  flat : Flat w.u fun s _ => s.1.1 ∈ ts
theorem play_open {n h κ} {r : Party G → Stop G} (I : Calm w₀ ts κ) (ht : t.Ok) (hh : (honest t.old).head? = some h)
    (hR : t.to.isSome → κ < G.R ∧ κ < W.L.tries) (hn : w₀.len + (crowd t).length ≤ W.ρ.nb) (hm : w₀.D.matrices W.L W.s.W t = some W.s.W)
    (hr : ∀ j ∈ t.old ∪ t.new, Hops (crew (scene W.ρ W.s t) j) (r j) ∧ r j ≠ .inl none ∧ echoOf (r j) = none) :
    ∃ a st₁ y st₂ own st, Mv W (turn (crowd t) false fun _ j => move (.start j t)) w₀ a st₁ ∧
      Mv W (turn (crowd t) none fun c _ => move (.begin (w₀.len + c) (nonces t w₀.len))) st₁ y st₂ ∧
      Mv W (turn (bought t) (.inl none, []) fun _ j => do
        pure (← onward (if j ∈ t.old then (do (scene W.ρ W.s t).party j (← drawn j (W.ρ.lay t).block)) else newcomer j (t.to.getD 0) : Steps G _).run, ← vows (t, nonces t w₀.len) j)) st₂ own st ∧
      Board W w₀ ts t n h (fun _ => 0) r ⟨[], fun j => if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j,
        fun j => (own j).1, 0⟩ st := by
  have nd : (crowd t).Nodup := crowd_nodup
  have oe (j) (hj : j ∈ t.old ∪ t.new) : outEcho t j (r j) = none := by
    have := (hr j hj).2.2
    rcases e : r j with _ | ⟨m, _⟩ <;> rw [e] at this
    · cases this
    · rw [outEcho, show m.echo = none from this]; rfl
  have mem {c j} (hc : (crowd t)[c]? = some j) : j ∈ (t.old ∪ t.new) \ G.C := mem_crowd.1 (List.mem_of_getElem? hc)
  let Q (c : ℕ) (st : Spot Γ) := ∀ j, (crowd t)[c]? = some j → (∃ a, st.h.runs[w₀.len + c]? = some (landed a (r j)) ∧ a.party = j ∧
    a.dg = (t, []) ∧ a.given = 0) ∧ st.D.first (w₀.len + c) = (sentOf (r j)).body ∧ st.b.runs[w₀.len + c]? = some (j, t)
  refine Exists.elim (play_turn (W := W) nd false (fun _ j => move (.start j t))
    (fun c st => Grown w₀ c 0 st ∧ st.u = w₀.u ∧ st.D.seeded = w₀.D.seeded) (fun c _ => Q c) (st := w₀) ?_ ⟨I.grown, rfl, rfl⟩) ?_
  · rintro c j ⟨bk, D, p, u⟩ hc ⟨i1, i2, i3⟩
    have len : p.runs.length = w₀.len + c := i1.len
    have bl : bk.runs.length = w₀.len + c := i1.book
    have lt := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨x, own, g⟩ := play_start (W := W) (h := p) (u := u) (D := D) ht (mem hc) (by omega)
      (by rw [← hm]; simp only [Desk.matrices, show D.seeded = _ from i3]) (fun e => by
        obtain rfl := Option.some.inj (hh.symm.trans e.1)
        obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.1 (crowd_head hh)
        obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.1 hc
        obtain rfl : c = 0 := nd.getElem_inj_iff.1 (e2.trans e1.symm)
        rw [view', show p.runs = w₀.h.runs by rw [← i1.take]; exact (List.take_of_length_le len.le).symm, ← view', I.count]
        exact hR e.2) (hr j (mem_sdiff.1 (mem hc)).1).1 (hr j (mem_sdiff.1 (mem hc)).1).2.1
    refine ⟨true, ⟨{ bk with runs := bk.runs ++ [(j, t)] }, { D with first := update D.first p.runs.length (sentOf (r j)).body },
      ⟨p.runs ++ [landed ⟨j, (t, []), x, 0, none, 0, none, none⟩ (r j)], p.passed, own⟩, u⟩, mv_move ((pd_pass (b := ⟨bk, _, _, u⟩) g).map _),
      ⟨⟨by simp [Spot.len, len, add_assoc], fun c' hc' => (List.getElem?_append_left (by omega)).trans (i1.low c' hc'), i1.passed,
        by simp [bl, add_assoc], i1.named, i1.high⟩, i2, i3⟩, fun j' hj' => ?_, fun c' hc' _ hq j' hj' => ?_⟩
    · obtain rfl := Option.some.inj (hc.symm.trans hj')
      exact ⟨⟨_, by simp [← len]; rfl, rfl, rfl, rfl⟩, by simp [← len], by simp [← bl]⟩
    · dsimp only
      rw [List.getElem?_append_left (by omega), update_of_ne (by omega), List.getElem?_append_left (by omega)]
      exact hq j' hj'
  rintro a ⟨st₁, g1, ⟨i1, i2, -⟩, q1, -⟩
  refine Exists.elim (play_turn (W := W) nd none (fun c _ => move (.begin (w₀.len + c) (nonces t w₀.len)))
    (fun c st => Grown w₀ (crowd t).length c st ∧ st.h = st₁.h ∧ st.b.runs = st₁.b.runs ∧ Flat st.u (fun s _ => s.1.1 ∈ ts) ∧
      st.D.first = st₁.D.first) (fun c y st => ∀ j, (crowd t)[c]? = some j → y = some (expected W (t, []) j (r j) (List.replicate 8 0)) ∧
        Placed w₀ t [] 0 (r j) (List.replicate 8 0) st c j) (st := st₁) ?_ ⟨i1, rfl, rfl, i2 ▸ I.flat, rfl⟩) ?_
  · rintro c j ⟨bk, D, p, u⟩ hc ⟨j1, rfl, j2, j3, j4⟩
    obtain ⟨⟨b, hb, pb, db, gb⟩, fb, kb⟩ := q1 c j hc j hc
    have land : (landed b (r j)).party = j ∧ (landed b (r j)).dg = (t, []) := by rcases r j with _ | _ <;> exact ⟨pb, db⟩
    obtain ⟨u', hz', g⟩ := play_begin (W := W) (D := D) (ns := nonces t w₀.len) j3 hb land.2 ⟨(j1.high _ le_rfl).2, by
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hc
      rw [land.1, nonces, if_pos (mem hc), ← e, nd.idxOf_getElem], fun i k e => by
        unfold nonces at e; split_ifs at e with o; cases e
        exact (Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 (mem_crowd.2 o)) _).trans_eq i1.len.symm⟩
    have rd (c') (hc' : c' ≠ w₀.len + c) : List.lookup c' ((w₀.len + c, nonces t w₀.len, List.replicate 8 0) :: bk.ready) = bk.ready.lookup c' := by
      rw [List.lookup_cons, beq_false_of_ne hc']
    refine ⟨some ⟨D.first (w₀.len + c), List.replicate 8 0, [], []⟩, ⟨{ bk with ready := (w₀.len + c, nonces t w₀.len, List.replicate 8 0) :: bk.ready },
      ⟨update D.nonces (w₀.len + c) (some (nonces t w₀.len)), D.first, update D.listed (w₀.len + c) (List.replicate 8 0), D.seeded⟩, st₁.h, u'⟩,
      mv_move ((pd_pass (b := ⟨bk, _, _, u'⟩) g).map _), ⟨⟨j1.len, j1.low, j1.passed, j1.book, j1.named, fun c' hc' =>
        ⟨(rd c' (by omega)).trans (j1.high c' (by omega)).1, (update_of_ne (by omega) ..).trans (j1.high c' (by omega)).2⟩⟩, rfl, j2, hz', j4⟩,
      fun j' hj' => ?_, fun c' hc' y hq j' hj' => ⟨(hq j' hj').1,
        (hq j' hj').2.keep rfl (update_of_ne (by omega) ..) rfl (update_of_ne (by omega) ..) rfl (rd _ (by omega))⟩⟩
    obtain rfl := Option.some.inj (hc.symm.trans hj')
    have e0 := oe j (mem_sdiff.1 (mem hc)).1
    refine ⟨?_, ⟨b, hb, pb, db, gb⟩, update_self .., by simp [e0], update_self .., j2 ▸ kb, by simp⟩
    simp only [expected, e0]; rw [show D.first = _ from j4, fb]
  rintro y ⟨st₂, g2, ⟨j1, -, -, j3, -⟩, q2, q2'⟩
  refine Exists.elim (play_turn (W := W) (l := bought t) (sort_nodup ..) (.inl none, []) (fun _ j => do
      pure (← onward (if j ∈ t.old then (do (scene W.ρ W.s t).party j (← drawn j (W.ρ.lay t).block)) else newcomer j (t.to.getD 0) : Steps G _).run, ← vows (t, nonces t w₀.len) j))
    (fun _ st' => ∃ u, st' = { st₂ with u := u } ∧ Flat u fun s _ => s.1.1 ∈ ts)
    (fun c x _ => ∀ j, (bought t)[c]? = some j → x = (r j, List.replicate 8 0)) (st := st₂) ?_ ⟨_, rfl, j3⟩) ?_
  · rintro c j _ hc ⟨u, rfl, f⟩
    have hj := (mem_inter.1 (mem_bought.1 (List.mem_of_getElem? hc))).1
    obtain ⟨u', g, f'⟩ := mv_vows (W := W) (a := { st₂ with u := u }) f (t, nonces t w₀.len) j
    exact ⟨_, _, (mv_onward (hr j hj).1).bind (g.bind (.pure _ _)), ⟨u', rfl, f'⟩, fun j' hj' => Option.some.inj (hc.symm.trans hj') ▸ rfl, fun _ _ _ => id⟩
  rintro own ⟨_, g3, ⟨u, rfl, f⟩, q3, q3'⟩
  have eo (j) : own j = if j ∈ (t.old ∪ t.new) ∩ G.C then (r j, List.replicate 8 0) else (.inl none, []) := by
    split_ifs with c
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_bought.2 c); exact q3 i j hi j hi
    · exact q3' j fun m => c (mem_bought.1 m)
  have ey (j) (hj : j ∈ t.old ∪ t.new) : (if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j) =
      some (expected W (t, []) j (r j) (List.replicate 8 0)) := by
    split_ifs with c
    · obtain ⟨x, -, e⟩ := speak_eq (W := W) (d := (t, [])) c hj (r j)
      rw [eo j, if_pos (mem_inter.2 ⟨hj, c⟩), e]
      simp only [expected, oe j hj]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_crowd.2 (mem_sdiff.2 ⟨hj, c⟩)); exact (q2 i j hi j hi).1
  refine ⟨a, st₁, y, st₂, own, _, g1, g2, g3, ⟨j1.len, j1.low, j1.passed, j1.book, j1.named, j1.high⟩, f.mono fun _ _ => .inl, fun _ _ => rfl,
    fun c => absurd rfl c, fun _ j => ?_, fun j hj => ?_, fun j => by dsimp only; rw [eo j]; split_ifs <;> rfl, fun c j hc => ?_,
    fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)⟩
  · dsimp only
    by_cases hj : j ∈ t.old ∪ t.new
    · rw [ey j hj, if_pos hj]; exact (expected_body ..).2
    · rw [if_neg hj]; split_ifs with c
      · rw [eo j, if_neg fun q => hj (mem_inter.1 q).1]; rfl
      · rw [q2' j fun m => hj (mem_sdiff.1 (mem_crowd.1 m)).1]; rfl
  · dsimp only
    rw [ey j hj, listedOf, Option.elim_some, (expected_body ..).2, oe j hj]
    exact ⟨rfl, nofun⟩
  · dsimp only
    rw [ey j (mem_sdiff.1 (mem hc)).1, listedOf, Option.elim_some, (expected_body ..).2]
    exact (q2 c j hc j hc).2
end MoulinBlock.EngineWire.Played
