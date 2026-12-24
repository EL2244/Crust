import Glaze.Finer.Game.Proof.Engine.RelayMoves
-- A copy of `Glaze.Game.Proof.Engine.RelayWire` for cells of 11 bits and more signers.
/-! # Paths through the moves of a batch on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness.Batch
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew exists_hops)
variable {G : Setup} {δ : Type} {X : Later G δ} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {h : Parties G} {z : Tosses.State Γ.plan} {D : Desk G}
  {P : Echo → Coins G × Coin → Prop} {y₀ : Finset (Party G) × ℕ × ℕ × ℕ}
attribute [local irreducible] ZMod

abbrev batch (y : Finset (Party G) × ℕ × ℕ × ℕ) : Task G := ⟨.batch y.1 y.2.1 y.2.2.1 y.2.2.2⟩
theorem sender {e : Echo} (he : e ≠ .four) {j} (hj : j ∈ (batch y₀).old) : j ∈ e.senders (batch y₀) := by
  cases e <;> first | exact hj | exact mem_union_left _ hj | exact absurd rfl he
theorem senders_sub (e : Echo) : e.senders (batch y₀) ⊆ (batch y₀).old := by
  cases e <;> first | exact subset_rfl | exact (union_empty _).le | exact empty_subset _
theorem tagged_head' {a : Run G} (r) (ha : ∀ e ∈ echoOf r, a.party ∈ e.senders a.dg.1) : (tagged a r).head?.map (·.echo) = echoOf r ∧
    ∀ j, echoOf r = some .one → (tagged a r).head?.elim 0 (·.dealing j) = (sentOf r).dealing j := by
  rcases r with o | ⟨m, k⟩
  · exact ⟨rfl, nofun⟩
  · rcases e : m.echo with _ | e'
    · simp [tagged, echoOf, e]
    · simp [tagged, echoOf, e, Option.filter, ha e' e, sentOf]
theorem go_hear' {d : Digest G} {i : Party G} (hz : Flat z P) (hC : ∀ j ∈ d.1.old ∪ d.1.new, j ∉ G.C) (ho : i ∈ d.1.old) (hn : i ∉ d.1.new)
    {r : Common G} {tags sum e} (v) (ht : ∀ e' ∈ e, ∀ j ∈ (e'.senders d.1).erase i, tags j = (flatStream Γ (.inl (e', j, i, between j i d, r.aux j))).1)
    (hl : ∀ e', ∀ j ∈ d.1.old ∪ d.1.new, (Γ.plan.list (nameOf d, e') (view e' d) j).1 = 0) (hv : ∀ e' ∈ e, (∀ v', P e' v' → v' = v) ∧ P e' v) :
    ∃ v' z', (e ≠ none → v'.1 = v) ∧ Flat z' P ∧ Go X ρ s (hear i d r sum tags e) h z (some (v', 0)) h z' := by
  rcases e with _ | e
  · exact ⟨_, z, fun c => absurd rfl c, hz, .pure _⟩
  obtain ⟨u, z', m1, hz'⟩ := hz.read (nameOf d, e) (view e d) (fun j => (((r.aux j).headD 0 : ℕ) : Piece)) (fun j hj => hl e j (by
    change j ∈ holders _ at hj
    unfold holders at hj; split_ifs at hj
    · cases e <;> first | exact mem_union_left _ hj | exact mem_union_right _ hj
    · cases hj)) v (hv e rfl).1 (hv e rfl).2
  have sub : ∀ j ∈ e.senders d.1, j ∉ G.C := fun j hj => hC j (by cases e <;> simp_all [Echo.senders])
  refine ⟨(v, u), z', fun _ => rfl, hz', Go.bind (go_tested sub (ht e rfl)) ?_⟩
  rw [if_pos trivial]
  refine Go.ite (a := some (v, u)) (by rw [if_pos (.inr ho)]; exact go_toss m1) (Go.ite ?_ (.pure _))
  rw [if_neg fun c => hn c.2]; exact .pure _
theorem play_start {j r} (ht : (batch y₀).Ok) (hj : j ∈ (batch y₀).old \ G.C) (hc : h.runs.length < ρ.nb)
    (hD : D.matrices L s.W (batch y₀) = some s.W)
    (hr : Hops (crew (scene ρ s (batch y₀)) j) r) (hne : r ≠ .inl none) : ∃ x own,
    Go X ρ s (wire (Γ := Γ) L s.W (.start j (batch y₀)) D) h z (true, { D with first := update D.first h.runs.length (sentOf r).body })
      ⟨h.runs ++ [landed ⟨j, (batch y₀, []), x, 0, none, 0, none, none⟩ r], h.passed, own⟩ z := by
  have ho := (mem_sdiff.1 hj).1
  rw [crew, if_pos (show j ∈ (scene ρ s (batch y₀)).t.old from ho), liftM_eq, run_lift_bind] at hr
  obtain ⟨x, hx, hp⟩ := hr.quiet_bind (Quiet.drawn j)
  obtain ⟨y, hy, hm⟩ := mids_settle (X := X) (ρ := ρ) (s := s) (l := h.runs ++ [⟨j, (batch y₀, []), x, 0, none, 0, none, none⟩]) (c := h.runs.length)
    (a := ⟨j, (batch y₀, []), x, 0, none, 0, none, none⟩) hp hne
  refine ⟨x, update h.own h.runs.length ((tagged ⟨j, (batch y₀, []), x, 0, none, 0, none, none⟩ r).head?.elim 0 (·.dealing (some j))),
    Go.bind (p := op .look) go_look ?_⟩
  rw [hD]
  dsimp only
  rw [if_pos fun c => nomatch c.2]
  have : Mids X ρ (answer ρ s (real ρ s) (.start j (batch y₀)) ⟨h.runs, [], [], []⟩) (some y, ⟨h.runs ++
      [landed ⟨j, (batch y₀, []), x, 0, none, 0, none, none⟩ r], tagged ⟨j, (batch y₀, []), x, 0, none, 0, none, none⟩ r, [], []⟩) := by
    rw [answer, if_pos ⟨ht, mem_sdiff.2 ⟨mem_union_left _ ho, (mem_sdiff.1 hj).2⟩, hc, fun c => nomatch c.2⟩]
    refine Mids.bind (a := .inl x) ?_ (by simpa [real, ho] using hm)
    rw [show (real (F := X.K.face) ρ s).exact h.runs.length = false from rfl, Bool.and_false]; exact mids_advance hx
  refine Go.bind (go_op (mids_run this)) ?_
  simp only [view', List.length_map, hy]
  exact .pure _
theorem play_begin {c a ns} (hz : Flat z P) (ha : h.runs[c]? = some a) (dg : a.dg = (batch y₀, []))
    (hn : D.nonces c = none ∧ ns a.party = .inl c ∧ ∀ j k, ns j = .inl k → k < h.runs.length) : ∃ z', Flat z' P ∧
    Go X ρ s (wire (Γ := Γ) L s.W (.begin c ns) D) h z (some ⟨D.first c, List.replicate 8 0, [], []⟩,
      { D with nonces := update D.nonces c (some ns), listed := update D.listed c (List.replicate 8 0) }) h z' := by
  obtain ⟨z', g, hz'⟩ := Go.mapM' (X := X) (ρ := ρ) (s := s) (h := h) (v := fun _ => [0, 0]) (f := fun e : Echo => if a.party ∈ e.pieces (batch y₀) then
      (fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm y.2).val]) <$> prim (.toss (.commit ((batch y₀, ns), e) a.party)) else pure [0, 0])
      [Echo.one, .two, .three, .four] z hz fun e _ z hz => by
    split_ifs
    · obtain ⟨z', m, hz'⟩ := hz.commit ((batch y₀, ns), e) a.party
      exact ⟨z', by simpa using (go_toss (X := X) (ρ := ρ) (s := s) (h := h) m).map fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm y.2).val], hz'⟩
    · exact ⟨z, .pure _, hz⟩
  refine ⟨z', hz', Go.bind (p := op .look) go_look ?_⟩
  simp only [view', List.getElem?_map, ha, Option.map_some, dg, List.length_map]
  rw [if_pos hn]
  exact (g.map List.flatten).bind (.pure _)
theorem play_reply {c a cs e k ns} {r : Common G} {held sum tags} (hz : Flat z P) (hC : Disjoint (batch y₀).old G.C) (hS : #(batch y₀).old ≤ 256)
    (ha : h.runs[c]? = some a) (hw : a.wait = some (e, k)) (dg : a.dg = (batch y₀, cs)) (ho : a.party ∈ (batch y₀).old)
    (hn : D.nonces c = some ns) (h1 : r.nonces = ns) (h2 : r.handle = 0) (h3 : r.aux a.party = D.listed c) (v)
    (ht : ∀ e' ∈ e, ∀ j ∈ (batch y₀).old.erase a.party, tags j = (flatStream Γ (.inl (e', j, a.party, between j a.party a.dg, r.aux j))).1)
    (hl : ∀ e', ∀ j ∈ (batch y₀).old, (Γ.plan.list (nameOf a.dg, e') (view e' a.dg) j).1 = 0) (hv : ∀ e' ∈ e, (∀ v', P e' v' → v' = v) ∧ P e' v) {r'} {giv}
    (hg : giv = if e = some .one then 0 else a.given) (h4 : echoOf r' ≠ some .four)
    (hk : Hops (k ⟨r.body, held, giv, if e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0),
      if e = some .four then v.2 else 0, none⟩).run r') (hne : r' ≠ .inl none) :
    ∃ x D' y z', (echoOf r' = some .final → x = []) ∧ D'.nonces = D.nonces ∧ D'.listed = update D.listed c x ∧ Flat z' P ∧
      (echoOf r' = some .one → y = (sentOf r').dealing a.party) ∧
      Go X ρ s (wire (Γ := Γ) L s.W (.reply c r held sum tags) D) h z (some (expected Γ (batch y₀, r :: cs) a.party r' x), D')
        ⟨h.runs.set c (landed { a with dg := (batch y₀, r :: cs), given := giv } r'), h.passed, update h.own c y⟩ z' := by
  have hC' : ∀ j ∈ (batch y₀).old ∪ (batch y₀).new, j ∉ G.C := fun j hj => disjoint_left.1 hC ((mem_union.1 hj).elim id nofun)
  obtain ⟨i, d, x₀, f₀, rest, g₀, wait, kept⟩ := a
  dsimp only at *
  subst hw dg
  obtain ⟨v', z', hv', hz', g1⟩ := go_hear' (X := X) (ρ := ρ) (s := s) (h := h) (d := (batch y₀, cs)) (r := r) (tags := tags) (sum := sum)
    hz hC' ho (notMem_empty _) v (fun e' he j hj => ht e' he j (erase_subset_erase _ (senders_sub e') hj)) (fun e' j hj => hl e' j ((mem_union.1 hj).elim id nofun)) hv
  let a' : Run G := ⟨i, (batch y₀, r :: cs), x₀, f₀, rest, giv, some (e, k), kept⟩
  obtain ⟨w, hw, hm⟩ := mids_settle (X := X) (ρ := ρ) (s := s) (l := h.runs) (c := c) (a := a') hk hne
  have th := tagged_head' (a := a') r' fun e he => sender (fun q => h4 (q ▸ he)) ho
  obtain ⟨x, hx, g2⟩ := go_emit (X := X) (ρ := ρ) (s := s) (h := ⟨h.runs.set c (landed a' r'), h.passed,
    update h.own c ((tagged a' r').head?.elim 0 (·.dealing (some i)))⟩) (d := (batch y₀, r :: cs)) hz' hC' ho (r := r') fun j => th.2 (some j)
  have ex : (expected Γ (batch y₀, r :: cs) i r' x).listed = x := by unfold expected; split <;> rfl
  let D₁ : Desk G := if e = some .two ∧ (honest (batch y₀).old).head? = some i then (batch y₀).to.elim D fun ρ =>
    { D with seeded := update D.seeded (ρ, earlier ((view' h).take c) + 1) (some v'.2) } else D
  have e1 : D₁.nonces = D.nonces ∧ D₁.listed = D.listed := by simp only [D₁]; split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨x, { D₁ with listed := update D₁.listed c x }, _, z', hx, e1.1, by rw [e1.2], hz', th.2 _, Go.bind (p := op .look) go_look ?_⟩
  have fix : Γ.fill (batch y₀) (bare { r with nonces := if cs = [] then ns else r.nonces }) = r := by
    rw [← h1, ite_self]; obtain ⟨_, _, _, _⟩ := r; cases h2; rfl
  simp only [view', List.getElem?_map, ha, Option.map_some, hn, if_pos ho, fix, Option.bind_some]
  rw [if_pos ⟨h3, by rwa [show (batch y₀).new = ∅ from rfl, union_empty]⟩]
  refine Go.bind g1 (Go.bind (a := some ⟨w.1, (tagged a' r').head?.map (·.echo), fun j => (tagged a' r').head?.elim 0 (·.dealing (some j))⟩)
    (h' := ⟨h.runs.set c (landed a' r'), h.passed, update h.own c ((tagged a' r').head?.elim 0 (·.dealing (some i)))⟩) (go_op ?_) ?_)
  · simp only [parties, ha, fix, if_pos ho]
    have e2 : (if e = some .one then if i ∈ (batch y₀).new then 0 + h.own c else 0 else g₀) = giv := by
      rw [hg, if_neg (show i ∉ (batch y₀).new from notMem_empty _)]
    have e3 : (if i ∈ (batch y₀).old ∧ e ∈ [some .one, some .two, some .three] then v'.1.1 else (0, 0, 1, 0)) =
        if e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0) := by
      simp only [ho, true_and]; split_ifs with q
      exacts [by rw [hv' (by rintro rfl; simp at q)], rfl]
    have e4 : (if e = some .four then v'.1.2 else 0) = if e = some .four then v.2 else 0 := by
      split_ifs with q
      exacts [by rw [hv' (by simp [q])], rfl]
    rw [e2, e3, e4]
    exact mids_run hm
  · rw [hw, th.1]
    exact g2.bind (by rw [ex]; exact .pure _)
theorem play_pass {c a tags kept e v k y k'} (hC : Disjoint (batch y₀).old G.C) (hS : #(batch y₀).old ≤ 256) (ha : h.runs[c]? = some a)
    (dg : a.dg.1 = batch y₀) (hl : a.Leads) (hk : a.kept = some kept) (he : World.entry ρ s ⟨h.runs, [], [], []⟩ a = some e) (hp : c ∉ h.passed)
    (ht : ∀ j ∈ (batch y₀).old.erase a.party, tags j = (flatStream Γ (.inl (.final, j, a.party, between j a.party a.dg, []))).1)
    (enter : Path (R := X.K.V) X.g (X.K.handOver v e k) (some y, k')) (N) : Path (oracle Γ X ρ.lay)
      ((wire (Γ := Γ) L s.W (.pass c v tags) D).serve (below ρ s (X.K.after ρ.lay)) ((h, k), N, z))
      ((some y, D), ({ h with passed := c :: h.passed }, k'), N, z) := by
  have u : a.dg.1.old ∪ a.dg.1.new = (batch y₀).old := by rw [dg]; exact union_empty _
  rw [wire, serve_seq]
  refine (go_look k N).bind ?_
  simp only [view', List.getElem?_map, ha, Option.map_some]
  rw [if_pos (u ▸ hS), serve_seq]
  refine (go_tested (e := .final) (d := a.dg) (fun j hj => disjoint_left.1 hC (u ▸ hj)) (fun j hj => ht j (u ▸ hj)) k N).bind ?_
  rw [if_pos trivial, Common.serve_map]
  refine Path.map (a := (some y, ({ h with passed := c :: h.passed }, k'), N, z)) _ (Path.bind (a := (some y, ({ h with passed := c :: h.passed }, k'), N, z)) ?_ (.ret _))
  refine (Path.via (g := X.g) (g' := oracle Γ X ρ.lay) (h := fun y => .ask (.inl y) .ret) (fun _ => .ask (.ret _))
    (a := ((some y, { h with passed := c :: h.passed }), k')) ?_).map
      fun r : (Option X.K.T × Parties G) × (X.K.after ρ.lay).σ => (r.1.1, (r.1.2, r.2), N, z)
  simp only [parties, ha]
  rw [if_pos ⟨hl, by simp [hk], hp⟩]
  simp only [real, he, Option.elim_some]
  exact Path.bind (a := (some y, k')) enter (.ret _)
end MoulinUnaided.EngineWire.Witness.Batch
