import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeBegin
/-! # The end of a round of a helper -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {B B' : Back c} {t t' : Trace c} {τ : Bool} {n : ℕ} {e : Entry c}
  {b : Common.Bytes}

/-- What `Step` asks after a request. -/
abbrev Closes (D : Lot c) (τ : Bool) (ω : Table c.p lock) (k : Notes c) (B : Back c) (q : Query c) (v : q.Reply) (k' : Notes c) (B' : Back c)
    (t' : Trace c) : Prop := Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B →
      host D.key D.g ω q st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B'))
/-- The crate's call of a round gives the specification's reply and helper. -/
theorem begin_call [Wide] {ω₀ ω : Table c.p lock} {m o y} {st : State c} (hb : Small b) (hy : st.code.procs n = some y) (ok' : NodeOk D ω e m o y) {hq} :
    let r := e.y.round D.O (e.part D.key (GyreHelped.expand o.rho)) b
    ∃ z, Inv D.O (e.part D.key (GyreHelped.expand o.rho)) (@program (calls D.O)) (Left e.r e.t) z r.2 ∧
      host D.key D.g ω₀ (.inl ⟨.round n b, hq⟩) st =
        pure (r.1, { st with code := { st.code with procs := update st.code.procs n (some { y with helper := z }) } }) := by
  intro r
  obtain ⟨sl, e1, rfl, e3⟩ := slice?_small hb
  obtain ⟨⟨u, z⟩, e4, r1, r2⟩ := WP.spec_imp_exists (@round_spec _ (calls D.O) D.O (draws_calls D.O) _ _ _ _ _ _ _ _ _ (packs inferInstance).2.1
    deals checks ok'.geo ok'.inv sl e3)
  refine ⟨z, r2, ?_⟩
  have call : @act c D.key (calls (oraclesOf D.g)) ω₀ st.record .plain (.round n (bytes sl.val)) st.code =
      ok (some r.1, { st.code with procs := update st.code.procs n (some { y with helper := z }) }) := by
    simp only [act, hy, e1, need, bind_tc_ok]
    erw [e4]
    rw [bind_tc_ok, ← (show _ = r.1 from sent_eq r1)]
    rfl
  simp only [host, hy, ofParty]
  rw [if_neg (not_not.2 hb), if_pos trivial, perform, some?_ok call]
  rfl
theorem begin_extends {α : Type} {w : Where c} {p : Steps c α} {a} (S : Solid ω B) (h : Go D.u τ (serveT (serve ω w) p B) t (a, B') t') :
    Extends B.s B'.s := (serves_keep (fun B₁ _ => Solid ω B₁ ∧ Extends B.s B₁.s) (fun x B₁ _ _ _ _ i g => by
  rcases x with mv | x
  · exact ⟨(i.1.back g).1, i.2.trans (i.1.back g).2⟩
  · obtain ⟨_, -, e⟩ := go_map.1 g; cases e; exact i) ⟨S, .refl _⟩ h).2
theorem begin_keys {s₀ s s' : Rec c} {L : List (Fin c.M × Rid c.p × List (Engine.Input c.k))} (h : KeyPart s₀ s)
    (mv : Moved n s s' (L.map fun z => (z.1, .echo z.2.1 z.2.2))) : KeyPart s₀ s' := by
  obtain ⟨_, rfl⟩ := mv
  refine ⟨h.same, fun a z hz => (h.said a z hz).trans ?_⟩
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
  exact ⟨.inr, fun m => m.elim (fun ⟨_, _, _, e⟩ => by subst e; exact hz.elim) id⟩
/-- **The end of a round** of a helper that has not passed. -/
theorem begin_close [Wide] (m : Mirror D ω k t B) (cm : Shared D ω k t B k' t' B') (gr : Grows t t') (hk : k.procs n = some e) (hb : Small b) {hq}
    {ns y' own v} {L : List (Fin c.M × Rid c.p × List (Engine.Input c.k))}
    (ek : k'.toBook = { k.toBook with procs := update k.procs n (some { e with ns := ns, y := y', own := own }), echoes := L ++ k.echoes })
    (e2 : k'.taken = k.taken ∧ k'.helpers = k.helpers ∧ k'.nonces = k.nonces ∧ k'.made = k.made)
    (mv : Moved n B.s B'.s (L.map fun z => (z.1, .echo z.2.1 z.2.2))) (ex : Extends B.s B'.s) (eT : B'.T = B.T) (le : B.C.Le B'.C)
    (cells : ∀ ρ tk u a a', (B'.C ρ tk u a a').isSome → ∃ rid, RidIs D k' ρ rid) (np : e.y.stage ≠ .passed)
    (early : y'.stage = .start ∨ y'.stage = .nonces → B'.s = B.s ∧ (e.y.stage = .start ∨ e.y.stage = .nonces) ∧
      y' = { Helper.new c.g with stage := y'.stage })
    (late : y'.stage = .running ∨ y'.stage = .passed → ∀ C', B'.C.Le C' → ∀ o, helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o →
      let e' : Entry c := { e with ns := ns, y := y', own := own }
      Up (D.cor e') D.zero (tableOf ω C') n (o.rho, o.t) B'.s e' ∧ Joined D k' B'.T B'.C e' ∧
      (∀ x f, nodeOf (D.cor e') D.zero (tableOf ω C') (o.rho, o.t) e' = .list x f → own = x.map (·.1)) ∧
      (y'.stage = .passed → (nodeOf (D.cor e') D.zero (tableOf ω C') (o.rho, o.t) e').Passed) ∧
      ((∃ f, nodeOf (D.cor e') D.zero (tableOf ω C') (o.rho, o.t) e' = .echo f) → (e.j, Said.echo ⟨e.r, e.t, ns⟩ y'.view) ∈ B'.s.said))
    (code : τ = true → D.Sound → Mirror D ω k' t' B' → CellsOk D k B.C → CellsOk D k' B'.C ∧ ∀ o, helperKey GyreHelped.expand slots (tableOf ω B.C) B.s e.j e.r = some o →
      e.y.round D.O (e.part D.key (GyreHelped.expand o.rho)) b = (v, y')) :
    Closes D τ ω k B (.inl ⟨.round n b, hq⟩) v k' B' t' := by
  have kp : k'.procs = update k.procs n (some { e with ns := ns, y := y', own := own }) := congrArg Book.procs ek
  have ke : k'.echoes = L ++ k.echoes := congrArg Book.echoes ek
  have kl : k'.labels = k.labels := (congrArg Book.labels ek :)
  have ks : k'.spoken = k.spoken := (congrArg Book.spoken ek :)
  have kz : k'.signers = k.signers := (congrArg Book.signers ek :)
  have kt : k'.stored = k.stored := (congrArg Book.stored ek :)
  have mv' := mv
  obtain ⟨m₀, es⟩ := mv'
  have sd (a z) : (a, z) ∈ B'.s.said ↔ (∃ u ∈ L, u.1 = a ∧ Said.echo u.2.1 u.2.2 = z) ∨ (a, z) ∈ B.s.said := by
    rw [es]; simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
  have off (i) (hi : i ≠ n) : B'.s.batches[i]? = B.s.batches[i]? := by rw [es]; exact List.getElem?_set_ne (Ne.symm hi)
  have lT : B.T.Le B'.T := eT ▸ .refl _
  have m' : Mirror D ω k' t' B' := by
    refine ⟨cm.numbered, cm.solid, cm.noted, cm.counts, cm.seen, cells, fun C' l' => ?_⟩
    have g := m.good C' (le.trans l')
    obtain ⟨x, o, h1, h2, h3, h4, h5, -, -, h8⟩ := g.procs.ok n e hk
    obtain ⟨x', g1, gw⟩ := ex.batches n x h1
    refine ⟨cm.solid.later l', ⟨fun i e₁ he => ?_, fun a rid V => ?_⟩,
      g.labels.frame (fun a lab => by simp [sd]) kl ks cm.stable lT (fun _ _ _ _ => by rw [eT]) gr,
      g.signers.frame g.reach ex cm.stable kz kt e2.1 (by rw [es]) (by rw [es]) (by rw [es]) (by rw [es]; exact ⟨rfl, rfl, rfl⟩)⟩
    · rw [kp] at he
      by_cases hi : i = n
      · subst hi
        rw [update_self] at he
        obtain rfl := Option.some.inj he
        refine ⟨x', o, g1, helperKey_stable _ _ _ ex (fun y hy => (g.reach.core.key y hy).counted) h2,
          ⟨gw.same.1.trans h3.1, gw.same.2.1.trans h3.2.1, gw.same.2.2.1.trans h3.2.2.1, gw.same.2.2.2.trans h3.2.2.2⟩,
          ⟨h4.1, h4.2.1, h4.2.2.1, e2.2.2.2 ▸ h4.2.2.2⟩, fun st => ?_, fun st => ?_, ⟨fun st => ?_, fun st => ?_⟩, fun u => by rw [es]; exact h8 u⟩
        · obtain ⟨e1, f1, f2⟩ := early st
          obtain rfl : x = x' := Option.some.inj (h1.symm.trans (e1 ▸ g1))
          exact ⟨(h5 f1).1, f2⟩
        · obtain ⟨u, J, f1, -⟩ := late st C' l' o h2
          obtain rfl := Option.some.inj (u.proc.symm.trans g1)
          exact ⟨u.live f1, J⟩
        · obtain ⟨u, -, -, f2, -⟩ := late (.inr st) C' l' o h2
          obtain rfl := Option.some.inj (u.proc.symm.trans g1)
          exact f2 st
        · obtain ⟨u, -, -, -, f2⟩ := late (.inl st) C' l' o h2
          obtain rfl := Option.some.inj (u.proc.symm.trans g1)
          exact f2
      · rw [update_of_ne hi] at he
        exact (g.procs.ok i e₁ he).frame g.reach ex (off i hi) (fun u => by rw [es]) cm.stable lT le
    · rw [sd, g.procs.echoes, ke, List.mem_append]
      refine or_congr ⟨fun ⟨u, hu, e1, e2⟩ => ?_, fun hu => ⟨_, hu, rfl, rfl⟩⟩ Iff.rfl
      obtain ⟨rfl, rfl⟩ := Said.echo.inj e2
      exact e1 ▸ hu
  refine ⟨m', fun tt S _ st y cd hy => .inr ?_⟩
  obtain ⟨ce, spec⟩ := code tt S m' cd.cells
  obtain ⟨x, o, h1, h2, -⟩ := (m.good _ (.refl _)).procs.ok n e hk
  obtain ⟨z₀, hz, nk⟩ := (cd.parties _ (.refl _)).procs n e hk x o h1 h2
  obtain ⟨z, iv, call⟩ := begin_call (ω₀ := ω) hb hz nk (hq := hq)
  rw [call, spec o h2] at hy
  rw [spec o h2] at iv
  obtain rfl := Common.Prog.ret.inj hy
  refine ⟨rfl, cd.live, begin_keys cd.keys mv, ⟨e2.2.1 ▸ cd.counts.1, e2.2.2.1 ▸ cd.counts.2⟩, cd.coins.frame cm.stable lT fun _ _ => by rw [eT], ce,
    cd.masks.frame cm.stable fun _ _ _ _ => by rw [eT], cd.pads.frame cm.stable (by rw [eT]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩),
    cd.logs.frame cm.stable (by rw [es]) (by rw [es]) (List.Subset.refl _) (List.Subset.refl _), fun C' l' => ?_⟩
  have g := m.good C' (le.trans l')
  refine (cd.parties C' (le.trans l')).frame g ex cm.stable lT (some n) none
    (fun i hi => have ne : i ≠ n := fun e => hi (congrArg some e); ⟨by rw [kp, update_of_ne ne], update_of_ne ne _ _, fun _ => off i ne⟩)
    (fun _ _ _ => ⟨by rw [kz], rfl⟩) (fun i hi => ?_) (by simp)
  obtain rfl : n = i := Option.some.inj hi
  refine ⟨fun e₁ he mm o' g1 g2 => ⟨_, update_self .., ?_⟩, by simp [kp]⟩
  rw [kp, update_self] at he
  obtain rfl := Option.some.inj he
  have h2' : helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o :=
    ((keyAgree_tableOf (ω := ω) (C := C') (C' := B.C) e.r).helperKey_eq GyreHelped.expand slots B.s e.j).trans h2
  obtain rfl : o = o' := Option.some.inj ((helperKey_stable _ _ _ ex (fun y hy => (g.reach.core.key y hy).counted) h2').symm.trans g2)
  exact ⟨nk.pub, nk.sk, nk.geo, iv, nk.fresh, fun u hu => absurd (nk.sender u hu).1 np⟩
/-- A helper that has ended refuses, and nothing changes. -/
theorem begin_ended [Wide] (m : Mirror D ω k t B) (cm : Shared D ω k t B k t' B) (gr : Grows t t') (hk : k.procs n = some e) (hb : Small b) {hq}
    (st : e.y.stage = .passed ∨ e.y.stage = .failed) : Closes D τ ω k B (.inl ⟨.round n b, hq⟩) (.error .Step) k B t' := by
  refine ⟨begin_same m cm gr, fun _ _ _ s y cd hy => .inr ?_⟩
  obtain ⟨x, o, h1, h2, -⟩ := (m.good _ (.refl _)).procs.ok n e hk
  obtain ⟨z₀, hz, nk⟩ := (cd.parties _ (.refl _)).procs n e hk x o h1 h2
  obtain ⟨z, iv, call⟩ := begin_call (ω₀ := ω) hb hz nk (hq := hq)
  have spec : e.y.round D.O (e.part D.key (GyreHelped.expand o.rho)) b = (.error .Step, e.y) := by
    unfold Helper.round; rcases st with st | st <;> rw [st]
  rw [call, spec] at hy
  rw [spec] at iv
  obtain rfl := Common.Prog.ret.inj hy
  refine ⟨rfl, cd.live, cd.keys, cd.counts, cd.coins, cd.cells, cd.masks, cd.pads,
    cd.logs.frame (.refl _) rfl rfl (List.Subset.refl _) (List.Subset.refl _), fun C' l' => ?_⟩
  refine (cd.parties C' l').frame (m.good C' l') (.refl _) (.refl _) (.refl _) (some n) none
    (fun i hi => ⟨rfl, update_of_ne (fun e => hi (congrArg some e)) _ _, fun _ => rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun i hi => ?_) (by simp)
  obtain rfl : n = i := Option.some.inj hi
  refine ⟨fun e₁ he mm o' g1 g2 => ⟨_, update_self .., ?_⟩, by simp [hk]⟩
  obtain rfl : e = e₁ := Option.some.inj (hk.symm.trans he)
  obtain ⟨z₁, hz₁, nk'⟩ := (cd.parties C' l').procs n e hk mm o' g1 g2
  obtain rfl : z₀ = z₁ := Option.some.inj (hz.symm.trans hz₁)
  obtain rfl : o = o' := Option.some.inj ((((keyAgree_tableOf (ω := ω) (C := C') (C' := B.C) e.r).helperKey_eq GyreHelped.expand slots B.s e.j).trans
    h2).symm.trans g2)
  exact ⟨nk.pub, nk.sk, nk.geo, iv, nk.fresh, nk'.sender⟩
end Refine.GyreHelpedBatch.Play.Hashed
