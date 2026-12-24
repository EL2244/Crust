import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundClose
/-! # The end of a round -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω ω₁ : Table c.p lock} {k k' : Notes c} {T T' : Tab c} {C C' : Cells c} {t t' : Trace c} {e : Entry c} {n : ℕ}
  {B B' : Back c} {s s' : Rec c}

/-- What each request keeps of the numbers and the digests seen. -/
structure Counted (D : Lot c) (ω : Table c.p lock) (k k' : Notes c) (t' : Trace c) (B' : Back c) : Prop where
  numbered : Numbered D k' t'
  solid : Solid ω B'
  noted : ∀ z, Spot.dig z ∈ t'.read → (z, D.u (.dig z)) ∈ k'.seen
  counts : k'.helpers = B'.s.batches.length ∧ k'.nonces = B'.s.nonces.length
  seen : ∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read
  stable : Stable k k'
/-- The book after a round of helper `n`. -/
structure Rounded (k k' : Notes c) (n : ℕ) (e' : Entry c) (L : List (Fin c.M × Rid c.p × List (Input c.k))) : Prop where
  procs : k'.procs = update k.procs n (some e')
  echoes : k'.echoes = L ++ k.echoes
  rest : k'.labels = k.labels ∧ k'.spoken = k.spoken ∧ k'.signers = k.signers ∧ k'.stored = k.stored ∧ k'.taken = k.taken
  counts : k'.helpers = k.helpers ∧ k'.nonces = k.nonces
/-- The record after a round, under one table. -/
structure Went (D : Lot c) (ω₁ : Table c.p lock) (k' : Notes c) (T' : Tab c) (C' : Cells c) (n : ℕ) (pk : Rho × Vec 6 Fq) (s s' : Rec c)
    (e e' : Entry c) (L : List (Fin c.M × Rid c.p × List (Input c.k))) : Prop where
  grows : Extends s s'
  moved : Moved n s s' (L.map fun z => (z.1, .echo z.2.1 z.2.2))
  still : e.y.stage = .passed → s' = s ∧ e' = e
  early : e'.y.stage = .start ∨ e'.y.stage = .nonces → s' = s ∧ (e.y.stage = .start ∨ e.y.stage = .nonces) ∧
    e'.y = { Helper.new c.g with stage := e'.y.stage }
  late : e.y.stage ≠ .passed → e'.y.stage = .running ∨ e'.y.stage = .passed → Up (D.cor e') D.zero ω₁ n pk s' e' ∧
    (∀ x f, nodeOf (D.cor e') D.zero ω₁ pk e' = .list x f → e'.own = x.map (·.1)) ∧
    (e'.y.stage = .passed → (nodeOf (D.cor e') D.zero ω₁ pk e').Passed) ∧
    (e'.y.stage = .running → (∃ f, nodeOf (D.cor e') D.zero ω₁ pk e' = .echo f) → (e'.j, Said.echo e'.rid e'.y.view) ∈ s'.said) ∧
    Joined D k' T' C' e'
variable {L : List (Fin c.M × Rid c.p × List (Input c.k))} {ns y' own}
theorem round_good (G : Good D ω₁ k s T C t) (hk : k.procs n = some e) {o} (ho : helperKey GyreHelped.expand slots ω₁ s e.j e.r = some o)
    (rc : Reach ω₁ s') (st : Stable k k') (le : T.Le T') (lc : C.Le C') (gr : Grows t t')
    (no : ∀ lab g a j, T' (.stream lab g a j) = T (.stream lab g a j)) (bk : Rounded k k' n { e with ns := ns, y := y', own := own } L)
    (W : Went D ω₁ k' T' C' n (o.rho, o.t) s s' e { e with ns := ns, y := y', own := own } L) : Good D ω₁ k' s' T' C' t' := by
  obtain ⟨m, o', h1, h2, h3, ⟨n1, n2, n3, n4⟩, h4, h5, h6, h7⟩ := G.procs.ok n e hk
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans h2)
  obtain ⟨m', g1, gw⟩ := W.grows.batches n m h1
  obtain ⟨m₀, es⟩ := W.moved
  obtain ⟨b1, b2, b3, b4, b5⟩ := bk.rest
  have sd (a z) : (a, z) ∈ s'.said ↔ (∃ u ∈ L, u.1 = a ∧ Said.echo u.2.1 u.2.2 = z) ∨ (a, z) ∈ s.said := by
    rw [es]; simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
  refine ⟨rc, ⟨fun i e₁ he => ?_, fun a rid V => ?_⟩, G.labels.frame (fun a lab => by simp [sd]) b1 b2 st le no gr,
    G.signers.frame G.reach W.grows st b3 b4 b5 (by rw [es]) (by rw [es]) (by rw [es]) (by rw [es]; exact ⟨rfl, rfl, rfl⟩)⟩
  · rw [bk.procs] at he
    by_cases hi : i = n
    · subst hi
      obtain rfl : _ = e₁ := by simpa using he
      obtain ⟨z, g5, g6⟩ := Option.map_eq_some_iff.1 n4
      refine ⟨m', o, g1, helperKey_stable _ _ _ W.grows (fun y hy => (G.reach.core.key y hy).counted) h2,
        ⟨gw.same.1.trans h3.1, gw.same.2.1.trans h3.2.1, gw.same.2.2.1.trans h3.2.2.1, gw.same.2.2.2.trans h3.2.2.2⟩,
        ⟨n1, n2, n3, Option.map_eq_some_iff.2 ⟨z, find_prefix st.lists.2.2.2.1 g5, g6⟩⟩, fun a => ?_, fun a => ?_, ⟨fun a => ?_, fun a => ?_⟩,
        fun u => by rw [es]; exact h7 u⟩
      · obtain ⟨rfl, f1, f2⟩ := W.early a
        obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
        exact ⟨(h4 f1).1, f2⟩
      · by_cases ps : e.y.stage = .passed
        · obtain ⟨rfl, q⟩ := W.still ps
          obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
          rw [q] at a ⊢
          exact ⟨(h5 a).1, (h5 a).2.frame st le lc⟩
        · obtain ⟨u, f1, -, -, f2⟩ := W.late ps a
          obtain rfl := Option.some.inj (u.proc.symm.trans g1)
          exact ⟨u.live f1, f2⟩
      · by_cases ps : e.y.stage = .passed
        · obtain ⟨rfl, q⟩ := W.still ps
          obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
          exact h6.1 ps
        · obtain ⟨u, -, f2, -⟩ := W.late ps (.inr a)
          obtain rfl := Option.some.inj (u.proc.symm.trans g1)
          exact f2 a
      · by_cases ps : e.y.stage = .passed
        · obtain ⟨rfl, q⟩ := W.still ps
          rw [q] at a
          cases ps.symm.trans a
        · obtain ⟨u, -, -, f2, -⟩ := W.late ps (.inl a)
          obtain rfl := Option.some.inj (u.proc.symm.trans g1)
          exact f2 a
    · exact (G.procs.ok i e₁ (by simpa [hi] using he)).frame G.reach W.grows (by rw [es]; exact List.getElem?_set_ne (Ne.symm hi))
        (fun u => by rw [es]) st le lc
  · rw [sd, G.procs.echoes, bk.echoes, List.mem_append]
    refine or_congr ⟨fun ⟨u, hu, e1, e2⟩ => ?_, fun hu => ⟨_, hu, rfl, rfl⟩⟩ Iff.rfl
    obtain ⟨rfl, rfl⟩ := Said.echo.inj e2
    exact e1 ▸ hu
/-- **The end of a round**: the invariant holds again, and the crate's call gives the specification's reply. -/
theorem round_finish [Wide] {b : Bytes} {v} {P : Prop} {hq} (M : Mirror D ω k t B) (hk : k.procs n = some e) (hb : GyreHelped.Small b) (N : Counted D ω k k' t' B')
    (gr : Grows t t') (le : B.T.Le B'.T) (no : ∀ x, (∀ y tag, x ≠ .coin (.inl y, tag)) → B'.T x = B.T x) (lc : B.C.Le B'.C)
    (cells : ∀ ρ tk u a b, (B'.C ρ tk u a b).isSome → ∃ rid, RidIs D k' ρ rid)
    (bk : Rounded k k' n { e with ns := ns, y := y', own := own } L)
    (model : ∀ C' o, B'.C.Le C' → helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o →
      Went D (tableOf ω C') k' B'.T B'.C n (o.rho, o.t) B.s B'.s e { e with ns := ns, y := y', own := own } L)
    (code : P → ∀ st, Coded D ω k st B → ∀ o, helperKey GyreHelped.expand slots (tableOf ω B'.C) B.s e.j e.r = some o →
      e.y.round D.O (partOf D.key (o.rho, o.t) e) b = (v, y') ∧ CoinsOk D k' B'.T ∧ CellsOk D k' B'.C) :
    Mirror D ω k' t' B' ∧ (P → ∀ st y, Coded D ω k st B → host D.key D.g ω (.inl ⟨.round n b, hq⟩) st = pure y →
      y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
  have key (C') (h : B'.C.Le C') : ∃ m o, B.s.batches[n]? = some m ∧ helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o :=
    let ⟨m, o, h1, h2, _⟩ := (M.good C' (lc.trans h)).procs.ok n e hk; ⟨m, o, h1, h2⟩
  refine ⟨⟨N.numbered, N.solid, N.noted, N.counts, N.seen, cells, fun C' h => ?_⟩, fun p st y X hy => .inr ?_⟩
  · obtain ⟨_, o, -, ho⟩ := key C' h
    exact round_good (M.good C' (lc.trans h)) hk ho (N.solid.later h) N.stable le lc gr (fun _ _ _ _ => no _ fun _ _ => nofun) bk (model C' o h ho)
  obtain ⟨m, o, h1, ho⟩ := key _ (.refl _)
  obtain ⟨spec, coins, cs⟩ := code p st X o ho
  obtain ⟨z, hz, ok⟩ := (X.parties _ lc).procs n e hk m o h1 ho
  obtain ⟨sl, e1, rfl, e3⟩ := slice?_small hb
  obtain ⟨⟨r, z'⟩, e4, r1, r2⟩ := WP.spec_imp_exists
    (@round_spec _ (calls D.O) D.O (draws_calls D.O) _ _ _ _ _ _ _ _ _ (packs inferInstance).2.1 deals checks ok.geo ok.inv sl e3)
  rw [spec] at r1 r2
  have call : @act c D.key (calls (oraclesOf D.g)) ω st.record .plain (.round n (bytes sl.val)) st.code =
      Result.ok (some v, { st.code with procs := update st.code.procs n (some { z with helper := z' }) }) := by
    simp only [act, hz, e1, need, bind_tc_ok]
    erw [e4]
    rw [bind_tc_ok, ← (show _ = v from sent_eq r1)]
    rfl
  simp only [host, ofParty, hz, hb, not_true, if_false, if_true, perform, some?_ok call] at hy
  obtain rfl := Prog.ret.inj hy
  have W := model _ o (.refl _) ho
  obtain ⟨m₀, es⟩ := W.moved
  refine ⟨rfl, X.live, ⟨by rw [es]; exact X.keys.same, fun a u hu => ?_⟩, ⟨X.counts.1.trans bk.counts.1.symm, X.counts.2.trans bk.counts.2.symm⟩,
    coins, cs, X.masks.frame N.stable fun _ _ _ _ => no _ fun _ _ => nofun,
    X.pads.frame N.stable ⟨fun _ => no _ fun _ _ => nofun, fun _ => no _ fun _ _ => nofun, fun _ => no _ fun _ _ => nofun, fun _ => no _ fun _ _ => nofun⟩,
    X.logs.frame N.stable (by rw [es]) (by rw [es]) (fun _ h => h) fun _ h => h, fun C' h => ?_⟩
  · refine (X.keys.said a u hu).trans ?_
    rw [es, List.mem_append]
    refine ⟨.inr, fun q => q.resolve_left fun q => ?_⟩
    obtain ⟨_, -, q⟩ := List.mem_map.1 q
    cases q; exact hu
  · have G := M.good C' (lc.trans h)
    have same : helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o := (X.keys.helperKey _ _).symm.trans ((X.keys.helperKey _ _).trans ho)
    have W' := model C' o h same
    refine (X.parties C' (lc.trans h)).frame G W.grows N.stable le (some n) none (fun i hi => ?_) (fun i r _ => ⟨by rw [bk.rest.2.2.1], rfl⟩)
      (fun i hi => ?_) nofun
    · have ne : i ≠ n := fun q => hi (congrArg some q)
      exact ⟨by rw [bk.procs, update_of_ne ne], update_of_ne ne _ _, fun _ => by rw [es]; exact List.getElem?_set_ne ne.symm⟩
    · cases hi
      refine ⟨fun e₁ he mm o' q1 q2 => ⟨_, update_self .., ?_⟩, by simp [bk.procs]⟩
      rw [bk.procs, update_self] at he
      cases he
      obtain rfl : o = o' := Option.some.inj ((helperKey_stable _ _ _ W.grows (fun y hy => (G.reach.core.key y hy).counted) same).symm.trans q2)
      obtain ⟨z₁, hz₁, ok₁⟩ := (X.parties C' (lc.trans h)).procs n e hk m o h1 same
      obtain rfl : z = z₁ := Option.some.inj (hz.symm.trans hz₁)
      refine ⟨ok.pub, ok.sk, ok.geo, r2, ok.fresh, fun u hu => ?_⟩
      obtain ⟨ps, rest⟩ := ok₁.sender u hu
      obtain ⟨q3, q4⟩ := W'.still ps
      rw [q3] at q1
      obtain rfl : m = mm := Option.some.inj (h1.symm.trans q1)
      rw [q4]
      exact ⟨ps, rest⟩
end Refine.GyreHelpedBatch.Play.Hashed
