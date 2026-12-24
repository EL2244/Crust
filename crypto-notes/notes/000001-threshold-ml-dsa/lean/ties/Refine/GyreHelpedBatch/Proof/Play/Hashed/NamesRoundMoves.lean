import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesRoundParts
/-! # A round uses each spot once: speaking, hearing and the coin -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

open Polynomial hiding X
variable {n : ℕ} {e : Entry c} {b : Bytes} {t₁ t₂ : Trace c} {B₁ B₂ : Back c} {w : Where c}
theorem round_bought_ok : ∀ x ∈ bought D.zero e, ∃ z, x = (Point.val z, false) ∧ cut z = 0 := by
  intro x h
  simp only [bought, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
  exact ⟨_, rfl, by unfold cut; rw [if_neg (by dsimp only; decide), if_neg (by dsimp only; decide)]⟩
/-- A MAC of an echo between the helper and a peer, whose author has logged it. -/
theorem round_echo_ok {T'} (hj : e.j ∉ c.Ch) {σ out a V} (is : EchoIs D k' T' e.rid e.y.rid V σ e.y.dg)
    (log : a ∉ c.Ch → (if out then e.j else a, e.rid, V) ∈ k'.echoes) : (∃ z, echoAt D.zero e σ out a = (.mac z, false)) ∨
      ∃ z, echoAt D.zero e σ out a = (.mac z, true) ∧ (Shaped c z ∧ z.2.head? = some zeroKey) ∧ Used D k' t' T' e.r (.mac z) := by
  by_cases ha : a ∈ c.Ch
  · exact .inl ⟨_, Prod.ext rfl (by simpa [echoAt] using ha)⟩
  have zk : ofFn (D.zero e.r (.inl e.j) (.inl a)) = zeroKey := zero_key hj ha
  refine .inr ⟨_, Prod.ext rfl (by simpa [echoAt] using ha), ?_⟩
  rw [zk]
  refine ⟨⟨?_, rfl⟩, .inr (.inr (.inl ⟨e.rid, e.y.rid, σ, e.y.dg, if out then e.j else a, if out then a else e.j, is.1, rfl, rfl, .inl ⟨V, is, log ha⟩⟩))⟩
  cases out
  exacts [shaped_echo ha hj, shaped_echo hj ha]
theorem round_speak_once (m' : Mirror D ω k' t' B') (hj : e.j ∉ c.Ch) (run : e.y.stage = .running) {r}
    (fin : ∀ v e₃ made, r = .ok (v, e₃, made) → k'.procs n = some e₃ ∧ (made = true → (e.j, e₃.rid, e₃.y.view) ∈ k'.echoes))
    (h : Upto D k' t' B' t₁) (g : Go D.u false (serveT (serve ω w) (speak D.zero n e) B₁) t₁ (r, B₂) t₂) :
    Upto D k' t' B' t₂ ∧ B₂.T = B₁.T ∧ B₂.C = B₁.C := by
  change Go D.u false (serveT (serve ω w) (fetch e.r (bought D.zero e ++ round_out D e) >>= fun F =>
    moves (Play.speak (oraclesOf F) D.zero n e)) B₁) t₁ (r, B₂) t₂ at g
  obtain ⟨F, B₃, t₃, h1, h2⟩ := serves_bind.1 g
  rw [serve_moves] at h2
  have sp := serves_leaves round_spoke h2
  obtain ⟨e1, e2, rfl⟩ := round_silent (round_speak_calls _ _) h2
  obtain ⟨-, rfl, -⟩ := go_fetch h1
  refine ⟨(Upto.fetch m' (fun x hx => ?_) h h1).1, e1, e2⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact .inl (round_bought_ok x hx)
  refine .inr ?_
  unfold round_out at hx
  split at hx
  · rename_i a₁ a₂ y node
    split_ifs at hx with big
    · cases hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rcases r with _ | ⟨v, e₃, made⟩
    · exact absurd (sp.2 _ _ _ node) big
    obtain ⟨y₃, own, rfl, q1, q2, -, q3⟩ := sp
    obtain ⟨rfl, q4, q5⟩ := q3 _ _ _ node
    obtain ⟨p1, p2⟩ := fin _ _ _ rfl
    have sk := (blank_skel (O := blank) (key := D.zero) e).symm
    rw [node] at sk
    obtain ⟨z, hz⟩ := dealtTakes_skel c e.t _ _ _ _ sk
    have sk' := blank_skel (O := blank) (key := D.zero) { e with y := y₃, own := own }
    rw [show (skel c e.t).run y₃.view = .echo (.take z) by rw [q5, run_snoc (g := c.g), sk, ← hz]; rfl] at sk'
    obtain ⟨f, node', e3⟩ := Plan.map_eq_echo sk'
    obtain ⟨f', rfl, -⟩ := Plan.map_eq_take e3.symm
    have is := m'.echoIs p1 (q4.trans run) node'
    rw [show ({ e with y := y₃, own := own } : Entry c).y.rid = e.y.rid from q1, show ({ e with y := y₃, own := own } : Entry c).y.dg = e.y.dg from q2] at is
    exact round_echo_ok hj is fun _ => p2 rfl
  · rename_i f node
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rcases r with _ | ⟨v, e₃, made⟩
    · exact absurd node (sp.1 f)
    obtain ⟨y₃, own, rfl, -, -, q3, -⟩ := sp
    obtain ⟨rfl, rfl⟩ := q3 _ node
    obtain ⟨p1, p2⟩ := fin _ _ _ rfl
    exact round_echo_ok hj (m'.echoIs (e := { e with own := own }) p1 run node) fun _ => p2 rfl
  · cases hx
/-- What the book and the record hold of a helper. -/
theorem Mirror.entry (m : Mirror D ω k t B) (he : k.procs n = some e) : e.j ∉ c.Ch ∧ e.t = c.size e.given.2 ∧
    (e.y.stage = .nonces → ∃ pk, B.s.batches[n]? = some (.start (.inl e.j) e.r e.t pk)) ∧
    (e.y.stage = .running → Joined D k B.T B.C e ∧ (e.ns e.j).val = n ∧ ∃ pk, Up (D.cor e) D.zero (tableOf ω B.C) n pk B.s e ∧
      (∀ v f, nodeOf (D.cor e) D.zero (tableOf ω B.C) pk e = .list v f → e.own = v.map (·.1)) ∧
      ((∃ f, nodeOf (D.cor e) D.zero (tableOf ω B.C) pk e = .echo f) → (e.j, Said.echo e.rid e.y.view) ∈ B.s.said)) := by
  have G := m.good _ (.refl _)
  obtain ⟨x, o, h1, -, h3, h4, h5, h6, h7, -⟩ := G.procs.ok n e he
  obtain ⟨j, p1, p2, -, p3, -⟩ := (Reached.basic G.reach).batches n x h1
  obtain rfl : e.j = j := Sum.inl.inj (h3.1.symm.trans p1)
  refine ⟨p2, h4.2.1, fun s => ⟨_, (h5 (.inr s)).1 ▸ h1⟩, fun s => ?_⟩
  obtain ⟨lv, jn⟩ := h6 (.inl s)
  obtain rfl := lv.eq h3
  exact ⟨jn, p3 _ rfl, _, ⟨G.reach, h1, lv.deals⟩, lv.own, h7.2 s⟩
/-- A message to a running helper. -/
theorem round_hear_once (m : Mirror D ω k t B) (m' : Mirror D ω k' t' B') (st : Stable k k') (le : B.T.Le B'.T) (ec : k.echoes ⊆ k'.echoes)
    (he : k.procs n = some e) (run : e.y.stage = .running) {r k₁ t₀}
    (g : Go D.u false (serveT (serve ω w) (hear D.zero n e k b) B) t₀ ((r, k₁), B₁) t₁) :
    (Upto D k' t' B' t₀ → Upto D k' t' B' t₁ ∧ t₁.fresh = t₀.fresh) ∧ (k₁ = k ∨ ∃ y, k₁ = { k with seen := y :: k.seen }) ∧
    ∃ O : Oracles, O.values = (D.cor e).values ∧ Go D.u false (serveT (back ω w) (Play.hear O D.zero n e k.toBook b) B) t₁ (r, B₁) t₁ ∧
      ((e.blank blank D.zero matches .show .. | .list ..) = true → O.digest (label "common") [e.y.dg, b] = D.u (.dig (label "common", [e.y.dg, b])) ∧
        (label "common", [e.y.dg, b]) ∈ k₁.seen.map (·.1)) := by
  have hj := (m.entry he).1
  have rest {d k₂ t₂} (g : Go D.u false (serveT (serve ω w) (fetch e.r (bought D.zero e ++ if e.blank blank D.zero matches .echo _ then
        ((List.finRange c.M).filter fun a => a ≠ e.j ∧ (a ∈ c.Ch ∨ (a, e.rid, e.y.view) ∈ k.echoes)).map
          (echoAt D.zero e (e.y.echoStage (e.blank blank D.zero)) false) else []) >>= fun F => (·, k₂) <$>
        moves (Play.hear (oraclesOf (update F (.dig (label "common", [e.y.dg, b])) d)) D.zero n e k.toBook b)) B) t₂ ((r, k₁), B₁) t₁) :
      (Upto D k' t' B' t₂ → Upto D k' t' B' t₁ ∧ t₁.fresh = t₂.fresh) ∧ k₁ = k₂ ∧ ∃ O : Oracles, O.values = (D.cor e).values ∧
        Go D.u false (serveT (back ω w) (Play.hear O D.zero n e k.toBook b) B) t₁ (r, B₁) t₁ ∧ O.digest (label "common") [e.y.dg, b] = d := by
    obtain ⟨F, B₃, t₃, h1, h2⟩ := serves_bind.1 g
    obtain ⟨r', h3, e1⟩ := serves_map.1 h2
    clear h2
    cases e1
    rename' h3 => h2
    rw [serve_moves] at h2
    obtain ⟨-, -, rfl⟩ := round_silent (round_hear_calls _ _ _ _) h2
    obtain ⟨rfl, rfl, -⟩ := go_fetch h1
    refine ⟨fun h => ?_, rfl, _, (round_values (fun z hz => ?_) _ d).1, h2, by simp only [oraclesOf, update_self]⟩
    · refine (fun x => ⟨x.1, x.2.2⟩) (Upto.fetch m' (fun x hx => ?_) h h1)
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl (round_bought_ok x hx)
      refine .inr ?_
      cases node : e.blank blank D.zero <;> rw [node] at hx <;> try (cases hx; done)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact round_echo_ok hj ((m.echoIs he run node).mono st le) fun good =>
        ec ((of_decide_eq_true (List.mem_filter.1 ha).2).2.resolve_left good)
    · split_ifs at hz
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; exact ⟨_, rfl⟩
      · cases hz
  unfold hear at g
  dsimp only at g
  by_cases loud : (e.blank blank D.zero matches .show .. | .list ..) = true
  · erw [if_pos loud] at g
    obtain ⟨⟨d, k₂⟩, B₃, t₃, h1, h2⟩ := serves_bind.1 g
    obtain ⟨d', B₄, t₄, h3, h4⟩ := serves_bind.1 h1
    obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 h4
    cases e1
    obtain ⟨rfl, h5⟩ := serves_own.1 h3
    obtain ⟨rfl, rfl⟩ := go_use.1 h5
    obtain ⟨a1, rfl, O, a2, a3, a4⟩ := rest h2
    exact ⟨fun h => a1 (h.usedPub nofun nofun), .inr ⟨_, rfl⟩, O, a2, a3, fun _ => ⟨a4, List.mem_cons_self⟩⟩
  · erw [if_neg loud] at g
    obtain ⟨⟨d, k₂⟩, B₃, t₃, h1, h2⟩ := serves_bind.1 g
    obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 h1
    cases e1
    obtain ⟨a1, rfl, O, a2, a3, -⟩ := rest h2
    exact ⟨a1, .inl rfl, O, a2, a3, fun h => absurd h loud⟩
/-- Before a coin, the helper's input is the point of that coin. -/
theorem round_point (m : Mirror D ω k t B) (st : Stable k k') (le : B.T.Le T') (he : k.procs n = some e) (run : e.y.stage = .running)
    {O y₁ tag f} (heard : RoundHeard O e b (.ok { e with y := y₁ })) (node : (skel c e.t).run y₁.view = .coin tag f)
    (loud : (e.blank blank D.zero matches .show .. | .list ..) = true → O.digest (label "common") [e.y.dg, b] = D.u (.dig (label "common", [e.y.dg, b])) ∧
      (label "common", [e.y.dg, b]) ∈ k'.seen.map (·.1)) :
    CoinIs D k' T' e.rid (Input.hashed y₁.view) tag (coinInput y₁ tag) ∧ y₁.view = e.y.view ++ (Input.hashed y₁.view).getLast?.toList ∧
      y₁.dg = if e.blank blank D.zero matches .show .. | .list .. then ofFn (D.u (.dig (label "common", [e.y.dg, b])) : Dig) else e.y.dg := by
  obtain ⟨y, e1, rid, -, cs⟩ := heard
  obtain rfl : y₁ = y := congrArg (·.y) e1
  have J := ((m.entry he).2.2.2 run).1.frame st le (.refl _)
  obtain ⟨cf, walk⟩ := m.walks he (.inl run) (by rcases cs tag f node with ⟨_, s, -⟩ | ⟨_, _, _, s, -⟩ <;> rw [s] <;> nofun)
  have sk := blank_skel (O := blank) (key := D.zero) e
  have fin {i} (v : y₁.view = e.y.view ++ [i]) (nc : ∀ r, i ≠ .coin r) (w : Walks c e.t y₁.view) (dg : y₁.dg = dgOf D e.y.rid y₁.view)
      (ln : ∀ x ∈ broadcast i, (label "common", [e.y.dg, x]) ∈ k'.seen.map (·.1)) :
      CoinIs D k' T' e.rid (Input.hashed y₁.view) tag (coinInput y₁ tag) ∧ y₁.view = e.y.view ++ (Input.hashed y₁.view).getLast?.toList := by
    have pre {U j} (p : U ++ [j] <+: y₁.view) : U ++ [j] <+: e.y.view ∨ (U = e.y.view ∧ j = i) := by
      rw [v] at p
      rcases List.prefix_concat_iff.1 p with p | p
      · exact .inr (by simpa using List.append_inj' p rfl)
      · exact .inl p
    obtain ⟨q1, q2⟩ := query_point (D := D) (T := T') (ρ := e.rid) (rid := e.y.rid) (query_skel c e.t) node dg fun U r tg f' p k => by
      rcases pre (U := U) (j := .coin r) ⟨[.echoed], by simpa using p⟩ with p | ⟨-, p⟩
      · obtain ⟨tg', _, a1, a2⟩ := J.coins U r p
        obtain ⟨rfl, -⟩ := Plan.coin.inj (k.symm.trans a1); exact a2
      · exact absurd p.symm (nc r)
    refine ⟨⟨e.y.rid, y₁.view, f, J.rid, w, fun U j p x hx => ?_, node, rfl, q1, q2⟩, ?_⟩
    · rcases pre p with p | ⟨rfl, rfl⟩
      exacts [J.links U j p x hx, J.dg ▸ ln x hx]
    · rw [v, hashed_append, show Input.hashed [i] = [i] by cases i <;> first | rfl | exact absurd rfl (nc _)]; simp
  rcases cs tag f node with ⟨x, s, v, d⟩ | ⟨vs, f', L, s, rd, v, d⟩
  · obtain ⟨x', nd, -⟩ := Plan.map_eq_echo (sk.trans s)
    have := fin v nofun ⟨cf, by rw [v, List.filterMap_append, List.filterMap_cons_none rfl, List.filterMap_nil, List.append_nil]; exact walk.silent (pace_echo s)⟩
      (by rw [d, J.dg, v, dgOf, dgOf, List.filterMap_append, List.filterMap_cons_none rfl, List.filterMap_nil, List.append_nil]) nofun
    exact ⟨this.1, this.2, by rw [nd, d]; rfl⟩
  · obtain ⟨v', x', nd, -⟩ := Plan.map_eq_list (sk.trans s)
    obtain ⟨l1, l2⟩ := loud (by rw [nd])
    have bc := query_lists rd
    have := fin v nofun ⟨cf, by rw [v, List.filterMap_append, List.filterMap_cons_some bc]; exact walk.snoc (pace_listed s rd)⟩
      (by rw [d, l1, J.dg, v, dgOf, dgOf, List.filterMap_append, List.filterMap_cons_some bc, List.foldl_append]; rfl)
      (fun x hx => by rw [bc] at hx; cases hx; exact l2)
    exact ⟨this.1, this.2, by rw [nd, d, l1]; rfl⟩
/-- The model's coin of a process that stands where the entry does. -/
theorem round_toss_asks {O key ω₁ pk s tag f} (u : Up O key ω₁ n pk s e) (node : e.blank blank key = .coin tag f) :
    AsksOnly (· = .coin (.inl (e.rid, Input.hashed e.y.view), tag)) (answer H GyreHelped.expand slots ω₁ (.toss (.inl n)) s : Host c _) := by
  have lk := (node_skel' (O := O) (key := key) (ω := ω₁) (pk := pk) e).trans (blank_skel (O := blank) (key := key) e).symm
  rw [node] at lk
  obtain ⟨f', hn, -⟩ := Plan.map_eq_coin lk
  show AsksOnly _ (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω₁ (.toss (.inl n)) (.inl n) s)
  rw [proc_step u.proc]
  refine AsksOnly.map _ ?_
  unfold stepOf stepPlan
  rw [hn]
  dsimp only
  rw [if_neg (by simp [procOf])]
  exact AsksOnly.map _ ⟨rfl, fun _ => trivial⟩
/-- A coin is taken once. -/
theorem round_toss_once (o : Once D k t B) (m' : Mirror D ω k' t' B') (st : Stable k k') (l : Later D.u t t') (nb : ¬ t'.bad) (le : B.T.Le B'.T)
    (ask : k'.asked = k.asked) {O pk x} (u : Up O D.zero (tableOf ω B₁.C) n pk B₁.s e) (eT : B₁.T = B.T) (fr : t₁.fresh = t.fresh)
    (place : ∀ tag f, e.blank blank D.zero = .coin tag f → CoinIs D k' B'.T e.rid (Input.hashed e.y.view) tag (coinInput e.y tag) ∧
      ∀ a z a', Go D.u false (w.coinIn (Input.hashed e.y.view) tag) a z a' → z = coinInput e.y tag ∧ (a' = a ∨ ∃ d, a' = a.used D.u (.dig d)))
    (g : Go D.u false (serveT (serve ω w) (moves (toss blank D.zero n e)) B₁) t₁ (x, B₂) t₂) (fin : B₂.T.Le B'.T) (h : Upto D k' t' B' t₁) :
    Upto D k' t' B' t₂ := by
  rw [serve_moves] at g
  unfold toss at g
  split at g
  swap; · obtain ⟨-, -, rfl⟩ := serves_pure.1 g; exact h
  rename_i tag f node
  obtain ⟨is, at'⟩ := place tag f node
  obtain ⟨_, B₃, t₃, g1, g⟩ := serves_bind.1 g
  obtain ⟨r, B₄, t₄, g2, g⟩ := serves_bind.1 g
  obtain ⟨-, rfl, rfl⟩ := serves_pure.1 g
  obtain ⟨-, g1⟩ := (go_back rfl rfl).1 (serves_call.1 g1)
  obtain ⟨-, g2⟩ := (go_back rfl rfl).1 (serves_call.1 g2)
  have filled : (B'.T (.coin (.inl (e.rid, Input.hashed e.y.view), tag))).isSome := by
    obtain ⟨_, un, -⟩ := under_map.1 (cached_under g2).2
    obtain ⟨v, hv, -⟩ := un
    rw [fin _ _ hv]; rfl
  let I (T₁ : Tab c) (a : Trace c) : Prop := Upto D k' t' B' a ∧
    (T₁ (.coin (.inl (e.rid, Input.hashed e.y.view), tag)) = none → a.fresh = t.fresh ∧ B.T (.coin (.inl (e.rid, Input.hashed e.y.view), tag)) = none)
  have keep (x T₁ a y a') (ok : x = .coin (.inl (e.rid, Input.hashed e.y.view), tag)) (miss : T₁ x = none) (i : I T₁ a)
      (g : Go D.u false (w.raw x) a y a') : I (update T₁ x (some y)) a' := by
    subst ok
    refine ⟨?_, fun e => by rw [update_self] at e; cases e⟩
    obtain ⟨z, a₁, g1, g2⟩ := go_bind.1 g
    obtain ⟨rfl, same⟩ := at' _ _ _ g1
    obtain ⟨up, fr₁⟩ : Upto D k' t' B' a₁ ∧ a₁.fresh = t.fresh := by
      rcases same with rfl | ⟨d, rfl⟩
      exacts [⟨i.1, (i.2 miss).1⟩, ⟨i.1.usedPub nofun nofun, (i.2 miss).1⟩]
    unfold frontAt at g2
    rw [dif_pos is.cut] at g2
    obtain ⟨_, g2, -⟩ := go_map.1 g2
    obtain ⟨-, rfl⟩ := go_fresh.1 g2
    refine up.takenFront (fun old => ?_) (fun old => ?_) (.inl ⟨_, _, _, is, filled⟩)
    · rcases o.fresh _ (fr₁ ▸ old) with ⟨ρ, V, tg, a1, a2⟩ | ⟨_, _, _, -, -, ⟨_, -, -, q⟩, -⟩
      · obtain ⟨rfl, rfl, rfl⟩ := (a1.mono st le).unique m'.numbered m'.seen is
        rw [(i.2 miss).2] at a2; cases a2
      · have := is.cut
        rw [q] at this; revert this
        unfold cut lockInp; rw [if_neg (by dsimp only; decide), if_pos rfl]; decide
    · rcases up.fronts _ old with q | q
      · rw [is.cut] at q; cases q
      · exact (o.asked _ (ask ▸ q)).2 k' t' B'.T st l nb le m'.numbered m'.seen _ _ _ is
  exact (cached_keep I keep (show AsksOnly _ (answer H GyreHelped.expand slots _ (.coin _) _) from AsksOnly.map _ ⟨rfl, fun _ => trivial⟩)
    (cached_keep I keep (round_toss_asks u node) ⟨h, fun q => ⟨fr, eT ▸ q⟩⟩ g1) g2).1
/-- The streams of a join are taken once. -/
theorem round_cells_once (o : Once D k t B) (m' : Mirror D ω k' t' B') (st : Stable k k') {ρ j rid C₁} (is : RidIs D k' ρ rid)
    (fr : t₁.fresh = t.fresh) (g : Go D.u false (takeCells (some ρ.run) ρ j rid B.C) t₁ C₁ t₂) (fin : B'.C = C₁) (h : Upto D k' t' B' t₁) :
    Upto D k' t' B' t₂ := by
  have all := (takeCells_keep (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial) trivial g).2.2
  refine (takeCells_keep (fun C a => Upto D k' t' B' a ∧ B.C.Le C ∧ ∀ s ∈ a.fresh, s ∈ t.fresh ∨
      ∃ x, s = .hid ρ.run (.val (cellInp rid x)) ∧ (C ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome)
    (fun x hx C a v a' miss ⟨up, le, old⟩ g => ?_) ⟨h, .refl _, fun s hs => .inl (fr ▸ hs)⟩ g).1.1
  obtain ⟨-, rfl⟩ := go_fresh.1 g
  have put : C.Le (C.put ρ x v) := fun ρ' a b d e' y hy => by
    unfold Cells.put
    split_ifs with q
    · cases q; rw [miss] at hy; cases hy
    · exact hy
  refine ⟨up.takenHid m' (shaped_cell (mem_cellsOf.1 hx).2) (fun m => ?_) (.inl ⟨ρ, rid, x, is, rfl, rfl, fin ▸ all x hx⟩), le.trans put, fun s hs => ?_⟩
  · rcases old _ m with m | ⟨x', q, f⟩
    · rcases o.fresh _ m with ⟨ρ', rid', x', a1, -, a3, a4⟩ | ⟨_, -, _, -, _, _, -, q, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, _, _, q⟩ |
          ⟨_, _, _, _, _, _, -, -, -, -, q⟩
      · obtain ⟨rfl, rfl⟩ := cellInp_inj a3
        obtain rfl := rid_back m'.numbered m'.seen (a1.mono st) is
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a4
        rw [le _ _ _ _ _ _ hy] at miss; cases miss
      all_goals exact absurd (congrArg Prod.fst q) (by dsimp only [cellInp, maskAt, Point.inp, padInp]; decide)
    · obtain ⟨-, rfl⟩ := cellInp_inj (Point.val.inj (Spot.hid.inj q).2)
      rw [miss] at f; cases f
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨x, rfl, by simp [Cells.put]⟩
    · refine (old s hs).imp_right fun ⟨x', q, f⟩ => ⟨x', q, ?_⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 f
      rw [put _ _ _ _ _ _ hy]; rfl
end Refine.GyreHelpedBatch.Play.Hashed
