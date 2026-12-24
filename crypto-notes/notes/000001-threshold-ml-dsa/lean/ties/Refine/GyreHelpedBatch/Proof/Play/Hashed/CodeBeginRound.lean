import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeBeginClose
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundClose
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Numbers
/-! # The first rounds of a helper -/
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

theorem begin_no {k₁ : Notes c} (e1 : k₁.made = k'.made) (e2 : k₁.strange = k'.strange)
    (e3 : ∀ i, (k₁.procs i).map (fun x => (x.j, x.given)) = (k'.procs i).map fun x => (x.j, x.given)) (tk a s) :
    k₁.helperNo tk a s = k'.helperNo tk a s := by
  have one (i) : (∃ x ∈ k₁.procs i, x.j = a ∧ x.given.2 = tk) ↔ ∃ x ∈ k'.procs i, x.j = a ∧ x.given.2 = tk := by
    have := e3 i
    rcases h1 : k₁.procs i with _ | x <;> rcases h2 : k'.procs i with _ | y <;> rw [h1, h2] at this <;> simp_all
  unfold Notes.helperNo Notes.other
  simp only [one, e1, e2]
theorem begin_own (N : Numbered D k t) {s} (h : (s, n) ∈ k.made) (he : k.procs n = some e) (l sn) :
    (({ k.list l with seen := sn } : Notes c).helperNo e.given.2 e.j s).val = n := by
  rw [← num_own N h he]
  unfold Notes.helperNo
  dsimp only [Notes.list]
  generalize f : List.find? _ k.made = o
  rcases o with _ | x
  · exact absurd (@decide_eq_true _ (_) ⟨rfl, e, he, rfl, rfl⟩) (List.find?_eq_none.1 f _ h)
  · erw [f]; rfl
theorem begin_deal (x y : Fin c.M) (z r s : Common.Bytes) : pairOf c (label "deal", [z, r, s, le 4 x, le 4 y]) = some (.inl x, .inl y) := by
  simp only [pairOf, if_true, List.getD_cons_succ, List.getD_cons_zero, begin_num, Fin.is_lt, dif_pos, Option.bind_some, Option.map_some]
/-- The streams that a join takes. -/
theorem begin_cells {ρ : Rid c.p} {j rid} {C C' : Cells c} (h : Go D.u τ (takeCells (some ρ.run) ρ j rid C) t C' t') :
    C.Le C' ∧ (∀ tk u a, j ∉ c.Ch → a ∉ c.Ch → (C' ρ tk u j a).isSome ∧ (C' ρ tk u a j).isSome) ∧
    ∀ ρ' tk u a a' v, C' ρ' tk u a a' = some v → C ρ' tk u a a' = some v ∨ (ρ' = ρ ∧ (τ = true → D.Sound →
      flat v = D.O.values (label "deal") [ofFn (D.key ρ.run (.inl a) (.inl a')), rid, [.ofNat 256 (tk + 1), .ofNat 256 u], le 4 a, le 4 a'])) := by
  obtain ⟨i, l, f⟩ := takeCells_keep (fun C₁ _ => ∀ ρ' tk u a a' v, C₁ ρ' tk u a a' = some v → C ρ' tk u a a' = some v ∨ (ρ' = ρ ∧ (τ = true → D.Sound →
      flat v = D.O.values (label "deal") [ofFn (D.key ρ.run (.inl a) (.inl a')), rid, [.ofNat 256 (tk + 1), .ofNat 256 u], le 4 a, le 4 a'])))
    (fun x hx C₁ t₁ v t₂ _ i g ρ' tk u a a' v' hv => by
      unfold Cells.put at hv
      split_ifs at hv with q
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
        obtain rfl := Option.some.inj hv
        refine .inr ⟨rfl, fun tt S => ?_⟩
        obtain ⟨-, h1, h2⟩ := mem_cellsOf.1 hx
        rw [(go_fresh.1 g).1 tt, eq_of_heq (S.hid _ (.val (cellInp rid (tk, u, a, a'))) (.inl a) (.inl a') (begin_deal _ _ _ _ _) h1 h2)]
        rfl
      · exact i _ _ _ _ _ _ hv) (fun _ _ _ _ _ _ h => .inl h) h
  exact ⟨l, fun tk u a hj ha => ⟨f (tk, u, j, a) (mem_cellsOf.2 ⟨.inl rfl, hj, ha⟩), f (tk, u, a, j) (mem_cellsOf.2 ⟨.inr rfl, ha, hj⟩)⟩, i⟩

theorem begin_round [Wide] (D : Lot c) (n b hq) {τ ω k B t v k' B' t'} (m : Mirror D ω k t B)
    (go : Go D.u τ (step ω D.zero (.inl ⟨.round n b, hq⟩) (k, B)) t (v, k', B') t') (nb : ¬ t'.bad)
    (hs : ∀ e, k.procs n = some e → Small b → e.y.stage ≠ .running) : Closes D τ ω k B (.inl ⟨.round n b, hq⟩) v k' B' t' := by
  have cm := num_step m go nb
  have gr := begin_grows go
  obtain ⟨t₁, t₂, -, sv, -⟩ := go_step go
  change Go _ _ (serveT _ (shim D.zero (.inl ⟨.round n b, hq⟩) k) B) _ _ _ at sv
  simp only [shim, toParty] at sv
  rcases hk : k.procs n with _ | e <;> rw [hk] at sv
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 sv
    cases e
    refine ⟨begin_same m cm gr, fun _ _ _ st y cd hy => .inr ?_⟩
    simp only [host, (cd.parties _ (.refl _)).noProc n hk, ofParty] at hy
    obtain rfl := Common.Prog.ret.inj hy
    exact ⟨rfl, cd⟩
  obtain ⟨x, o₀, h1, h2, h3, h4, h5, -⟩ := (m.good _ (.refl _)).procs.ok n e hk
  dsimp only at sv
  split_ifs at sv with hb
  swap
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 sv
    cases e
    refine ⟨begin_same m cm gr, fun _ _ _ st y cd hy => .inr ?_⟩
    obtain ⟨z, hz, -⟩ := (cd.parties _ (.refl _)).procs n _ hk x o₀ h1 h2
    simp only [host, hz, ofParty] at hy
    rw [if_pos hb] at hy
    obtain rfl := Common.Prog.ret.inj hy
    exact ⟨rfl, cd⟩
  have hj : e.j ∉ c.Ch := begin_honest m.solid.reach h1 h3.1
  rw [h4.2.2.2, Option.getD_some] at sv
  have same {y' : Helper c.g} {v} (np : e.y.stage ≠ .passed) (cm : Shared D ω k t B { k with procs := update k.procs n (some { e with y := y' }) } t' B)
      (early : y'.stage = .start ∨ y'.stage = .nonces → (e.y.stage = .start ∨ e.y.stage = .nonces) ∧ y' = { Helper.new c.g with stage := y'.stage })
      (late : ¬ (y'.stage = .running ∨ y'.stage = .passed))
      (spec : D.Sound → ∀ A, e.y.round D.O (e.part D.key A) b = (v, y')) :
      Closes D τ ω k B (.inl ⟨.round n b, hq⟩) v { k with procs := update k.procs n (some { e with y := y' }) } B t' :=
    begin_close (L := []) (ns := e.ns) (own := e.own) m cm gr hk hb rfl ⟨rfl, rfl, rfl, rfl⟩ (.refl h1) (.refl _) rfl (.refl _)
      (fun ρ a b d f h => (m.cells ρ a b d f h).imp fun _ h => h.mono cm.stable) np (fun st => ⟨rfl, early st⟩) (fun st => absurd st late)
      fun _ S _ ce => ⟨ce.frame cm.stable, fun o _ => spec S _⟩
  unfold round at sv
  dsimp only at sv
  cases st : e.y.stage <;> rw [st] at sv <;> dsimp only at sv
  · obtain ⟨e1, rfl, -⟩ := serves_pure.1 sv
    split_ifs at e1 with hb' <;> cases e1
    · refine same (by simp [st]) cm (fun _ => ⟨.inl st, by rw [(h5 (.inl st)).2]⟩) (by simp) fun S A => ?_
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_pos (show b = (e.part D.key A).task from hb'), begin_nonce S hj]
    · refine same (by simp [st]) cm (by simp) (by simp) fun S A => ?_
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_neg (show ¬ b = (e.part D.key A).task from hb')]
  · split_ifs at sv with l1 l2
    · obtain ⟨e1, rfl, -⟩ := serves_pure.1 sv
      cases e1
      refine same (by simp [st]) cm (by simp) (by simp) fun S A => ?_
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_pos l1]
    · obtain ⟨e1, rfl, -⟩ := serves_pure.1 sv
      cases e1
      refine same (by simp [st]) cm (by simp) (by simp) fun S A => ?_
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_neg l1, begin_nonce S hj, if_pos (show (b.drop (64 * (e.part D.key A).me)).take 64 ≠ _ from l2)]
    obtain ⟨f1, f2⟩ := h5 (.inr st)
    obtain ⟨p, B₁, t₃, g1, g2⟩ := serves_bind.1 sv
    obtain ⟨rfl, rfl, -⟩ := go_hashed g1
    dsimp only at g2
    obtain ⟨u, B₂, t₄, g3, g4⟩ := serves_bind.1 g2
    obtain ⟨r, B₃, t₅, g5, g6⟩ := serves_bind.1 g4
    replace g3 := serves_play.1 g3
    generalize hz : (label "batch", [ofFn (dig e.r), ofFn e.given.2, b]) = z at g3 g5 g6
    generalize hk₁ : ({ k.list (listing c.M (ofFn e.given.2) b) with
      seen := (z, D.u (.dig z)) :: (k.list (listing c.M (ofFn e.given.2) b)).seen } : Notes c) = k₁ at g3 g5 g6
    generalize hns : (fun a : Fin c.M => k₁.helperNo e.given.2 a (chunks c.M b a)) = ns at g3 g5 g6
    generalize he₁ : ({ e with ns := ns, y := { e.y with stage := .running, rid := ofFn (D.u (.dig z)), dg := ofFn (D.u (.dig z)) } } : Entry c) = e₁
      at g5 g6
    have mem : (nonceOf' D e, n) ∈ k.made := by
      obtain ⟨y, y1, y2⟩ := Option.map_eq_some_iff.1 h4.2.2.2
      have y3 : y.2 = n := by simpa using List.find?_some y1
      rw [← y2, ← y3]; exact List.mem_of_find?_eq_some y1
    have own : (ns e.j).val = n := by rw [← hns, ← hk₁]; beta_reduce; rw [not_not.1 l2]; exact begin_own m.numbered mem hk _ _
    obtain ⟨eT, un, cl⟩ := go_join g3
    have es : B₂.s = { B₁.s with batches := B₁.s.batches.set n { x with nonces := some ns } } := by
      change Under _ (pure _) _ at un
      rw [under_pure, h1] at un
      dsimp only at un
      rw [if_pos ⟨by rw [f1]; rfl, e.j, h3.1, own⟩] at un
      exact (congrArg Prod.snd un).symm
    have top : B₂.s.batches[n]? = some { x with nonces := some ns } := by
      rw [es]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1
    obtain ⟨x', j', ns', q1, q2, q3, rid, t₆, q4, q5⟩ := cl.resolve_right fun q => q.2.2 _ _ _ top h3.1 rfl
    obtain rfl := Option.some.inj (top.symm.trans q1)
    obtain rfl : e.j = j' := Sum.inl.inj (h3.1.symm.trans q2)
    obtain rfl := Option.some.inj q3
    simp only [whereOf, hk] at q4 q5
    obtain ⟨d, q6, rfl⟩ := go_map.1 q4
    obtain rfl := (go_use.1 q6).1
    rw [hz] at q5
    have eρ : (⟨x.run, x.task, ns⟩ : Rid c.p) = e₁.rid := by rw [h3.2.1, h3.2.2.1, ← he₁]; rfl
    rw [eρ, show e.r = e₁.rid.run by rw [← he₁]; rfl] at q5
    obtain ⟨lc, full, new⟩ := begin_cells q5
    obtain ⟨sol, ex₁⟩ := m.solid.back g3
    obtain ⟨sT, sC, -, sol', told⟩ := round_speak sol g5
    have up (C') (l' : B₂.C.Le C') (o) (ho : helperKey GyreHelped.expand slots (tableOf ω C') B₁.s e.j e.r = some o) :
        o = o₀ ∧ Up (D.cor e₁) D.zero (tableOf ω C') n (o.rho, o.t) B₂.s e₁ := by
      obtain rfl : o = o₀ := Option.some.inj (ho.symm.trans
        (((keyAgree_tableOf (ω := ω) (C := C') (C' := B₁.C) e.r).helperKey_eq GyreHelped.expand slots B₁.s e.j).trans h2))
      refine ⟨rfl, sol.later l', ?_, by rw [← he₁, f2]; rfl⟩
      rw [top, ← he₁, f1, f2]; rfl
    have view : e₁.y.view = [] := by rw [← he₁, f2]; rfl
    have named {k₂ : Notes c} (e1 : k₁.made = k₂.made) (e2 : k₁.strange = k₂.strange) (e3 : k₁.seen = k₂.seen)
        (e4 : ∀ i, (k₁.procs i).map (fun x => (x.j, x.given)) = (k₂.procs i).map fun x => (x.j, x.given)) : RidIs D k₂ e₁.rid e₁.y.rid := by
      refine ⟨e.given.2, b, not_not.1 l1, by rw [← he₁]; exact h4.2.1, ?_, fun a => ?_, ?_, ?_⟩
      · rw [← e2, ← hk₁]; exact List.subset_append_right _ _
      · rw [← begin_no e1 e2 e4, ← he₁, ← hns]; rfl
      · rw [← he₁, ← hz]; rfl
      · rw [← e3, ← hk₁, ← he₁, ← hz]; exact List.mem_cons_self
    have joined {k₂ : Notes c} (h : RidIs D k₂ e₁.rid e₁.y.rid) {y' : Helper c.g} {ow} (r1 : y'.rid = e₁.y.rid) (r2 : y'.dg = e₁.y.dg)
        (r3 : y'.view = [] ∨ y'.view = [.dealt]) : Joined D k₂ B₂.T B₂.C { e₁ with y := y', own := ow } := by
      refine ⟨r1 ▸ h, ?_, fun U i hU => ?_, fun U q hU => ?_, fun tk u a ha => ?_⟩
      · show y'.dg = dgOf D y'.rid y'.view
        rw [r1, r2, ← he₁]
        rcases r3 with r3 | r3 <;> rw [r3] <;> rfl
      · replace hU : U ++ [i] <+: y'.view := hU
        rcases r3 with r3 | r3 <;> rw [r3] at hU
        · simp at hU
        · obtain rfl : i = .dealt := List.mem_singleton.1 (hU.subset (by simp))
          exact nofun
      · replace hU : U ++ [.coin q] <+: y'.view := hU
        rcases r3 with r3 | r3 <;> rw [r3] at hU
        · simp at hU
        · have := List.mem_singleton.1 (hU.subset (show Input.coin q ∈ U ++ [.coin q] by simp)); cases this
      · have := full tk u a hj ha
        rwa [show e.j = e₁.j by rw [← he₁]] at this
    have kp : k₁.procs = k.procs := by rw [← hk₁]; rfl
    have maps (e' : Entry c) (q : e'.j = e.j ∧ e'.given = e.given) (i) :
        (k₁.procs i).map (fun x => (x.j, x.given)) = (update k₁.procs n (some e') i).map fun x => (x.j, x.given) := by
      by_cases hi : i = n
      · rw [hi, update_self, kp, hk, Option.map_some, Option.map_some, q.1, q.2]
      · rw [update_of_ne hi]
    have cells {k₂ : Notes c} (sb : Stable k k₂) (h : RidIs D k₂ e₁.rid e₁.y.rid) :
        (∀ ρ tk u a a', (B₃.C ρ tk u a a').isSome → ∃ rid, RidIs D k₂ ρ rid) ∧ (τ = true → D.Sound → CellsOk D k B₁.C → CellsOk D k₂ B₃.C) := by
      rw [sC]
      refine ⟨fun ρ tk u a a' hv => ?_, fun tt S ce ρ tk u a a' w hv => ?_⟩
      · obtain ⟨w, hv⟩ := Option.isSome_iff_exists.1 hv
        rcases new _ _ _ _ _ _ hv with q | ⟨rfl, -⟩
        · exact (m.cells ρ tk u a a' (by rw [q]; rfl)).imp fun _ h => h.mono sb
        · exact ⟨_, h⟩
      · rcases new _ _ _ _ _ _ hv with q | ⟨rfl, q⟩
        · exact ce.frame sb _ _ _ _ _ _ q
        · exact ⟨_, h, by rw [q tt S, ← he₁]⟩
    have spec (S : D.Sound) (A) (w) (hw : e₁.y.speak D.O (e.part D.key A) = w) : e.y.round D.O (e.part D.key A) b =
        cased w (fun a => (.error a, { e.y with stage := .failed })) fun p => (.ok p.1, p.2) := by
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_neg l1, begin_nonce S hj, if_neg (show ¬ (b.drop (64 * (e.part D.key A).me)).take 64 ≠ _ from l2)]
      rw [← he₁, ← hz] at hw
      erw [hw]
      cases w <;> rfl
    have mv₁ : Moved n B₁.s B₂.s [] := ⟨_, es⟩
    have t0 := told _ _ (.refl _) (up _ (.refl _) o₀ (((keyAgree_tableOf (ω := ω) (C := B₂.C) (C' := B₁.C) e.r).helperKey_eq
      GyreHelped.expand slots B₁.s e.j).trans h2)).2
    have fed {k₂ : Notes c} (nm : RidIs D k₂ e₁.rid e₁.y.rid) (sb : Stable k k₂) (tt : τ = true) (S : D.Sound) (m' : Mirror D ω k₂ t' B₃)
        (ce : CellsOk D k B₁.C) : Feeds D (tableOf ω B₂.C) e₁ :=
      round_feeds S m' (sC ▸ (cells sb nm).2 tt S ce) (joined nm (y' := e₁.y) (ow := e₁.own) rfl rfl (.inl view)) (.refl _) (by rw [← he₁]; exact hj)
    subst he₁ hk₁
    rcases r with a | ⟨w, e'', made⟩ <;> obtain ⟨e1, rfl, -⟩ := serves_pure.1 g6
    · obtain ⟨s3, sp⟩ := t0
      have nm := named (k₂ := k') (by cases e1; rfl) (by cases e1; rfl) (by cases e1; rfl) (by cases e1; exact maps _ ⟨rfl, rfl⟩)
      cases e1
      refine begin_close (L := []) (ns := e.ns) (own := e.own) m cm gr hk hb rfl ⟨rfl, rfl, rfl, rfl⟩ (s3 ▸ mv₁) (s3 ▸ ex₁)
        (sT.trans eT) (sC ▸ lc) (cells cm.stable nm).1 (by simp [st]) (by simp) (by simp) fun tt S m' ce => ⟨(cells cm.stable nm).2 tt S ce, fun o ho => ?_⟩
      obtain rfl : o = o₀ := Option.some.inj (ho.symm.trans h2)
      rw [spec S _ _ (sp S (fed nm cm.stable tt S m' ce))]; rfl
    · obtain ⟨y', ow, rfl, r1, r2, r3, r4, u', mv', -, -, sp⟩ := t0
      rw [view] at r3
      have nm := named (k₂ := k') (by cases e1; rfl) (by cases e1; rfl) (by cases e1; rfl) (by cases e1; exact maps _ ⟨rfl, rfl⟩)
      cases e1
      refine begin_close (L := if made then [(e.j, (⟨e.r, e.t, ns⟩ : Rid c.p), y'.view)] else []) (ns := ns) (y' := y') (own := ow) m cm gr hk hb
        (by cases made <;> rfl) ⟨rfl, rfl, rfl, rfl⟩ (by have := mv₁.trans mv'; cases made <;> exact this)
        (ex₁.trans (begin_extends sol g5)) (sT.trans eT) (sC ▸ lc) (cells cm.stable nm).1 (by simp [st]) (fun q => ?_) (fun _ C' l' o ho => ?_)
        fun tt S m' ce => ⟨(cells cm.stable nm).2 tt S ce, fun o ho => ?_⟩
      · rcases r4 with r4 | r4
        · rw [r4] at q; simp at q
        · rw [r4.1] at q; simp at q
      · obtain ⟨rfl, u₂⟩ := up C' (sC ▸ l') o ho
        obtain ⟨y₂, ow₂, e2, -, -, -, a4, a5, a6, a7, a8, -⟩ := told C' _ (sC ▸ l') u₂
        obtain ⟨rfl, rfl⟩ : y' = y₂ ∧ ow = ow₂ := ⟨congrArg Entry.y e2, congrArg Entry.own e2⟩
        intro e'
        rw [round_cor (D := D) (e' := e') (e := { e with ns := ns, y := { e.y with
          stage := .running, rid := ofFn (D.u (.dig z)), dg := ofFn (D.u (.dig z)) } }) ⟨rfl, rfl, r1⟩, sT, sC]
        refine ⟨a5, joined nm r1 r2 r3, a7, fun q => ?_, fun q => ?_⟩
        · rcases a4 with a4 | a4
          · rw [a4] at q; cases q
          · exact a4.2
        · obtain rfl := a8 q
          obtain ⟨_, a9⟩ := a6
          rw [a9]
          exact List.mem_cons_self
      · obtain rfl : o = o₀ := Option.some.inj (ho.symm.trans h2)
        rw [spec S _ _ (sp S (fed nm cm.stable tt S m' ce))]; rfl
  · exact absurd st (hs e hk hb)
  · obtain ⟨e1, rfl, -⟩ := serves_pure.1 sv
    cases e1; exact begin_ended m cm gr hk hb (.inl st)
  · obtain ⟨e1, rfl, -⟩ := serves_pure.1 sv
    cases e1; exact begin_ended m cm gr hk hb (.inr st)
end Refine.GyreHelpedBatch.Play.Hashed
