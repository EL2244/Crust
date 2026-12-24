import Refine.GlazeNamed.Proof.Carried.RoundB
/-! # Pool7 and Retire -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} (K : Calls Y) {i : Party Y.ρ} {a : Seat Y}
variable {pub : Public × Pair}

theorem openings_parse (f : Party Y.ρ → Glaze.Game.Ext × B32) : ∀ l : List (Party Y.ρ),
    (l.map fun j => putF3 (ext (f j).1) ++ str (f j).2).mapM (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) =
      .ok (l.map fun j => (ext (f j).1, str (f j).2))
  | [] => rfl
  | j :: l => by
    have : (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) (putF3 (ext (f j).1) ++ str (f j).2) = .ok (ext (f j).1, str (f j).2) := by
      refine Parse.all_ok.2 (Parse.bind_some.2 ⟨_, _, Honest.elements_app (by simp), Parse.bind_some.2 ⟨str (f j).2, [], ?_, Parse.pure_some.2 ⟨?_, rfl⟩⟩⟩)
      · simpa using Honest.take_app (s := []) (str_length (f j).2)
      · refine Prod.ext ?_ rfl
        show three _ = _
        rw [three, LinearEquiv.symm_apply_eq]
        funext k; fin_cases k <;> simp
    rw [List.map_cons, List.mapM_cons, this, openings_parse f l]
    rfl

theorem noted_pool (t : Notes Y) (id x y) : (noted t i id x y).pool = t.pool := by
  unfold noted; rw [apply_ite Notes.pool, ite_self]

theorem handles_ready (hg : Y.Drawn g) (hi : HasSigner i a) (m : Bytes) : Coupled K g pub dealt (.inr (.send i a (.ready m))) := by
  refine coupled_plain K hi rfl fun s t c sim id B ep seed => ?_
  have R := K.reads g (unsized B) hg
  have P := (sim.signers i a hi).2
  rw [Pooled, ep, (sim.order hi ep).1] at P
  obtain ⟨h, r, mm, a1, a2, a3, a4, a5, rs, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := P
  set O := programsFor (K.X g (unsized B)) (dealt i) i a.1 (unsized B) fun _ => 0
  have text : textStep K g dealt i a.1 (unsized B) (.ready m) seed (s.signers i a) = some ((s.signers i a).ready O m) := rfl
  have refused (w : ∀ p, (s.signers i a).pool = some p → ∀ x, p.opened O m ≠ .ok x) :
      ∃ e, textStep K g dealt i a.1 (unsized B) (.ready m) seed (s.signers i a) = some (.error e, s.signers i a) := by
    rw [text, Signer.ready]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact (w _ ‹_› _ ‹_›).elim
  refine ⟨fun e => refused fun p hp ⟨x, sum⟩ w => ?_, fun y e => ?_⟩
  · rw [hp] at z
    obtain ⟨_, -, x, n, wl, rfl, -⟩ := opened_any w
    obtain ⟨f, hf⟩ := exists_at (G := Y.G) (S := a.1) (fun l (v : Glaze.Game.Ext × B32) => (ext v.1, str v.2) = x[l]!) fun l hl => by
      obtain ⟨a, ha⟩ := exists_ext x[l]!.1
      obtain ⟨b, hb⟩ := exists_str (wl x[l]! (by rw [getElem!_pos x l (n ▸ z.card ▸ hl)]; exact List.getElem_mem _))
      exact ⟨(a, b), Prod.ext ha hb⟩
    obtain rfl : x = across (G := Y.G) a.1 fun j => (ext (f j).1, str (f j).2) := eq_across (n.trans z.card) fun l j a => (hf l j a).symm
    exact carried_none rfl e (.pool7 id f) ⟨⟨rfl, by rw [List.flatMap_def, across_map]⟩, trivial⟩
  obtain ⟨y, os⟩ := y
  obtain ⟨⟨cr, -⟩, rfl⟩ := carried_some rfl e
  cases y <;> try exact cr.elim
  obtain ⟨rfl, rfl⟩ := cr
  rename_i id f
  let made (j : Party Y.ρ) : Dig := g (.inl (.inl (.inr (.inl (.inr (.shareCommit id j (f j).1 (f j).2))))))
  let ok := r.step = 6 ∧ ∀ l ∈ a.1, made l = r.commits l
  let r' : Round Y.G := if ok then { r with step := if ∑ l ∈ a.1, (f l).1 = 0 then 7 else 8 } else r
  have nd (q : Round Y.G) (tr pr) : Common.NoDraw (q.next tr pr i (.pool7 id f)) := by
    rw [Round.next]; exact noDraw_bind (noDraw_members _ _ _ (by exact fun _ _ => trivial)) fun _ => trivial
  have nr : Common.NoDraw (roundProg i (c.state i).1.1.1 id (.pool7 id f)) := by
    rw [roundProg, a2]; exact noDraw_bind (by exact fun _ => trivial) fun _ => noDraw_bind (nd _ _ _) fun _ => trivial
  have game : gameStep g i 0 (.pool7 id f, fun _ => none) seed (c.state i) c.shared = .pure ((((.inner (if h.tag = none ∧ r'.step = 7 then .done else .refused),
      ((c.state i).1.1.1.1.1, if h.tag = none ∧ r'.step = 7 then { (c.state i).1.1.1.1.2.1 with
          pools := update (c.state i).1.1.1.1.2.1.pools id (some { h with tag := some r'.seed }) } else (c.state i).1.1.1.1.2.1, (c.state i).1.1.1.1.2.2),
        update (c.state i).1.1.1.2 id (some r')), (c.state i).1.2), (c.state i).1.1.2, none), c.shared) := by
    have one : ev₂ g i {} (fun _ => none) (roundProg i (c.state i).1.1.1 id (.pool7 id f)) ((c.state i).1.1.2, none) c.shared =
        .pure (((if ok then .inner .done else .inner .refused, (c.state i).1.1.1.1, update (c.state i).1.1.1.2 id (some r')), (c.state i).1.1.2, none), c.shared) := by
      rw [← feed_still (Streams.Supply.secrets (N := Y.N) {}) _ nr 0, ev₂_round i _ _ a2
        (res := if ok then some (.inner .done, { r with step := if ∑ l ∈ a.1, (f l).1 = 0 then 7 else 8 }) else none)]
      · by_cases w : ok <;> simp only [r', w, if_true, if_false, Option.elim, ← a2, update_eq_self]
      · rw [feed_still _ _ (nd _ _ _), Round.next, ev₂_bind, ev₂_members _ _ _ _ _ _ _ made _ _ fun j _ => ev₂_ora₂ .., PMF.pure_bind]
        have : (∀ l ∈ r.set, (if l ∈ r.set then made l else 0) = r.commits l) ↔ ∀ l ∈ a.1, made l = r.commits l := by
          rw [rs]; exact forall₂_congr fun l hl => by rw [if_pos hl]
        simp only [this]
        simp only [rs]
        rfl
    simp only [gameStep, innerStep, Sum.map_inr, Sum.elim_inr]
    rw [step₂_ready _ _ _ _ _ _ _ nr, ev₂_bind]
    show (ev₂ g i {} _ _ _ _).bind _ = _
    rw [one, PMF.pure_bind, ev₂_map, ev₂_inner, Glaze.Game.control]
    simp only [a1]
    rw [ev₀_bind, ev₀_op]
    show PMF.map _ (PMF.map _ ((ev₁ _ _ _ _ _ _ (_ <$> (_ <$> ask _)) _ _ _).bind _)) = _
    rw [ev₁_map, ev₁_map, ev₁_ask]
    simp only [adapt, Ask.pool, update_self]
    show PMF.map _ (PMF.map _ ((PMF.map _ (PMF.map _ (PMF.pure _))).bind _)) = _
    simp only [PMF.pure_map, PMF.pure_bind, ev₀_pure]
    by_cases w : r'.step = 7 <;> by_cases v : h.tag = none <;> simp [w, v]
  have bes (l : Ledger Y.G) (hl : ∀ id' ≠ id, l.pools id' = (c.state i).1.1.1.1.2.1.pools id') : Beside id (c.state i)
      ((((((c.state i).1.1.1.1.1, l, (c.state i).1.1.1.1.2.2), update (c.state i).1.1.1.2 id (some r')), (c.state i).1.1.2), (c.state i).1.2), (c.state i).2) :=
    .inner ⟨rfl, rfl, rfl⟩ fun id' n => ⟨hl id' n, update_of_ne n .., rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have stay (no : ¬ ok) (t7 : ¬ (h.tag = none ∧ r.step = 7)) (w : ∀ p, (s.signers i a).pool = some p → ∀ x,
      p.opened O (across (G := Y.G) a.1 fun j => putF3 (ext (f j).1) ++ str (f j).2).flatten ≠ .ok x) :
      ∃ said o st u kept out sh y σ', gameStep g i 0 (.pool7 id f, fun _ => none) seed (c.state i) c.shared = .pure ((((said, st), u), kept, o), c.shared) ∧
        fixed (publicly g) ((c.state i).2.outward (Γ := Y.G) (.other (.pool7 id f, fun _ => none)) (said, o)) = .pure (out, sh) ∧
        textStep K g dealt i a.1 (unsized B) (.ready (across (G := Y.G) a.1 fun j => putF3 (ext (f j).1) ++ str (f j).2).flatten) seed (s.signers i a) = some (y, σ') ∧
        y.toOption = spoken K.φ B out ∧ Sim K g pub dealt (placed s i a σ') (noted t i id (.ready (across (G := Y.G) a.1 fun j => putF3 (ext (f j).1) ++
          str (f j).2).flatten) y.toOption) (stepped c i 0 (.inr (.other (.pool7 id f, fun _ => none))) (.inner out) (((st, kept), u), sh) c.shared) := by
    obtain ⟨_, ha⟩ := refused w
    have er : r' = r := if_neg no
    rw [er, if_neg t7, if_neg t7, ← a2, update_eq_self] at game
    exact ⟨_, _, _, _, _, _, _, _, _, game, rfl, ha, rfl, sim.onPool hi ep (.inl Bool.false_ne_true) (.refl _ _) (.refl ..) rfl
      (sim.signers i a hi).1 (sim.signers i a hi).2⟩
  rcases hp : (s.signers i a).pool with _ | p <;> rw [hp] at z
  · exact stay (fun w => by have := w.1; omega) (fun w => by have := w.2; omega) fun p e => by rw [hp] at e; cases e
  have st := z.step
  have lk := z.link
  have mk (j : Party Y.ρ) : checkCommit O.H p.id j (ext (f j).1) (str (f j).2) = str (made j) := by
    rw [checkCommit, prog_digest _ _ _ _ _ _ (by decide), z.named.1]; exact (R.gives (.inl (.inr (.inl (.inr (.shareCommit id j _ _)))))).symm
  have opened (x cm) (hl : p.link = .settling x cm) : p.opened O (across (G := Y.G) a.1 fun j => putF3 (ext (f j).1) ++ str (f j).2).flatten =
      (p.opens (across (G := Y.G) a.1 fun j => str (made j)) cm).map fun _ => (x, ext (∑ l ∈ a.1, (f l).1)) := by
    have p1 := Honest.all_many (w := 50) (n := p.set.length) (x := across (G := Y.G) a.1 fun j => putF3 (ext (f j).1) ++ str (f j).2) (by rw [across_length, z.card]) fun b hb => by
      obtain ⟨j, -, rfl⟩ := mem_across.1 hb; simp [putF3, putF, List.length_flatMap, le_length]
    have p2 := openings_parse f (members (G := Y.G) a.1)
    have p3 : (List.range p.set.length).map (fun k => checkCommit O.H p.id p.set[k]! ((members (G := Y.G) a.1).map fun j => (ext (f j).1, str (f j).2))[k]!.1
        ((members (G := Y.G) a.1).map fun j => (ext (f j).1, str (f j).2))[k]!.2) = across (G := Y.G) a.1 fun j => str (made j) := by
      rw [z.card]; exact range_across (G := Y.G) (S := a.1) fun k j a => by rw [z.named.2.1, ← across_eq, a.get, a.get, mk]
    have kb {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
    rw [Pool.opened, hl]
    simp only [p1, kb]
    rw [across_eq, p2]
    simp only [p3, kb]
    rw [← across_eq (G := Y.G) (S := a.1), across_map, across_sum, ext_eq, map_sum]
    cases p.opens _ cm <;> rfl
  by_cases w : ok
  swap
  · refine stay w (fun v => ?_) fun q e ⟨x, sum⟩ v => w ?_
    · have : p.link = .ready := by cases hl : p.link <;> rw [hl] at st <;> dsimp only at st <;> first | rfl | omega
      have t1 := z.tag.1
      rw [v.1] at t1
      have := z.tag.2.1.2 this
      cases hq : p.toss <;> rw [hq] at t1 this <;> cases this <;> cases t1
    · cases hp.symm.trans e
      obtain ⟨cm, hl, -⟩ := opened_any v
      rw [opened x cm hl] at v
      rw [hl] at st lk
      refine ⟨st, fun j hj => ?_⟩
      obtain ⟨k, a⟩ := at_of_mem (G := Y.G) hj
      cases ho : p.opens _ cm <;> rw [ho] at v <;> cases v
      have := opens_all ho k (z.card ▸ a.lt)
      rwa [lk.2.2, rs, a.get, a.get, str_inj] at this
  have w1 := w.1
  cases hl : p.link <;> rw [hl] at st lk <;> dsimp only at st <;> try omega
  rename_i x cm
  obtain ⟨-, opn, rfl⟩ := lk
  have early := z.early' (by simp [hl])
  have tag : h.tag = none := by have := z.tag.1; rw [early] at this; simpa using this
  have op := opened x _ hl
  rw [Honest.opens_ok p fun k hk => by obtain ⟨j, a⟩ := at_of_lt (G := Y.G) (z.card ▸ hk); rw [rs, a.get, a.get, w.2 j a.mem]] at op
  have zero : ext (∑ l ∈ a.1, (f l).1) = 0 ↔ ∑ l ∈ a.1, (f l).1 = 0 := extHom.map_eq_zero_iff
  have fr (b) (hb : b < p.blocks) : h.stage b = .fresh ∧ Stored g i B (Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i)) p id r (c.state i).1.2 mm b := by
    have := z.stages b hb
    rw [z.early early b hb] at this
    revert this; cases h.stage b <;> simp [AtStage]
  by_cases sum : ∑ l ∈ a.1, (f l).1 = 0
  · have er : r' = { r with step := 7 } := by simp only [r', w, if_true, sum]
    rw [er, if_pos ⟨tag, rfl⟩, if_pos ⟨tag, rfl⟩] at game
    refine ⟨_, _, _, _, _, _, _, .ok [], { s.signers i a with pool := some { p with link := .ready, toss := some x } }, game, rfl, ?_, rfl, ?_⟩
    · rw [text, Signer.ready, hp]; simp only [op, Except.map, zero.2 sum, if_true]
    refine sim.onPool hi ep (.inl Bool.false_ne_true) (er ▸ bes _ fun _ n => update_of_ne n ..)
      ⟨fun _ _ _ => rfl, rfl, fun j id' n => by simp [noted, Except.toOption, n], fun _ _ _ _ => .rfl, le_rfl⟩ rfl (sim.signers i a hi).1 ?_
    rw [Pooled, noted_pool, ep, (sim.order hi ep).1]
    refine ⟨_, _, mm, update_self .., update_self .., a3, a4, a5, rs, a7, a8, a9, a10, a11, a12, a13, a14, z.named, z.lengths, z.own, z.paths,
      fun _ => z.lines (by simp [hl]), ⟨rfl, fun t' ht => Option.mem_some_iff.1 ht ▸ opn⟩, nofun,
      ⟨congrArg some opn.1.1, by simp, by simp [noted, Except.toOption]⟩, nofun, z.retired, fun b hb => ?_⟩
    show AtStage g _ i B _ _ id _ _ _ mm _ _ _ b p.state[b]! (h.stage b)
    rw [z.early early b hb, (fr b hb).1]
    exact (fr b hb).2
  · have er : r' = { r with step := 8 } := by simp only [r', w, if_true, sum, if_false]
    rw [er, if_neg (by simp), if_neg (by simp)] at game
    refine ⟨_, _, _, _, _, _, _, .error .nobody, { s.signers i a with pool := none }, game, rfl, ?_, rfl, ?_⟩
    · rw [text, Signer.ready, hp]; simp only [op, Except.map, zero.not.2 sum, if_false]
    refine sim.onPool hi ep (.inl Bool.false_ne_true) (er ▸ bes _ fun _ _ => rfl) (.refl ..) rfl (sim.signers i a hi).1 ?_
    rw [Pooled, noted_pool, ep, (sim.order hi ep).1]
    exact ⟨h, _, mm, a1, update_self .., a3, a4, a5, rs, a7, a8, a9, a10, a11, a12, a13, a14, rfl, tag, fun b hb => (fr b (z.named.2.2.2 ▸ hb)).1, fun v => by
      have := z.tag.2.2.2 v; rw [early] at this; cases this⟩

theorem handles_retire (hi : HasSigner i a) (b : ℕ) : Coupled K g pub dealt (.inr (.send i a (.retire b))) := fun s t c sim => by
  have P := (sim.signers i a hi).2
  have hh (y σ') (e : ∀ O Γ κ, Γ.perBlock = (Y.Δ.row a.row).K → (s.signers i a).step O Γ κ (.retire b) = some (y, σ')) :
      host K g dealt (.inr (.send i a (.retire b))) s = .pure (y.toOption, placed s i a σ') := by
    rw [host, if_neg (not_not.2 hi)]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
    refine (PMF.pure_map _ _).trans (congrArg _ ?_)
    beta_reduce
    rw [Request.call, e _ _ _ rfl]; rfl
  have stay (e : ∀ O Γ κ, Γ.perBlock = (Y.Δ.row a.row).K → (s.signers i a).step O Γ κ (.retire b) = some (.error .coordinator, s.signers i a))
      (f : below g (front K.φ pub.1 (.inr (.send i a (.retire b))) t) c = .pure ((none, t), c)) :
      ∃ p : PMF (Replies Y (.inr (.send i a (.retire b))) × Hosted Y × Notes Y × Config Y.S),
      host K g dealt (.inr (.send i a (.retire b))) s = p.map (fun a => (a.1, a.2.1)) ∧
      below g (front K.φ pub.1 (.inr (.send i a (.retire b))) t) c = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧
      ∀ a ∈ p.support, Sim K g pub dealt a.2.1 a.2.2.1 a.2.2.2 :=
    ⟨.pure (none, placed s i a (s.signers i a), t, c), by rw [hh _ _ e, PMF.pure_map]; rfl, by rw [f, PMF.pure_map], fun a ha => by
      rw [(PMF.mem_support_pure_iff _ _).1 ha]; exact sim.same i _ []⟩
  rcases ep : t.pool i a with _ | ⟨id, B⟩
  · rw [Pooled, ep] at P
    refine stay (fun _ _ _ _ => by simp only [Signer.step, Signer.onPool, P]) ?_
    unfold front; simp only [if_neg (not_not.2 hi), ep]; rfl
  have ff : below g (front K.φ pub.1 (.inr (.send i a (.retire b))) t) c = .pure (if b < B.blocks ∧ (i, id) ∈ t.ready then
      (some [], { t with retired := insert (id, i, b) t.retired }) else (none, t), c) := by
    unfold front; simp only [if_neg (not_not.2 hi), ep]; rfl
  rw [Pooled, ep, (sim.order hi ep).1] at P
  obtain ⟨h, r, mm, a1, a2, a3, a4, a5, rs, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := P
  rcases hp : (s.signers i a).pool with _ | p <;> rw [hp] at z
  · exact stay (fun _ _ _ _ => by simp only [Signer.step, Signer.onPool, hp]) (by rw [ff, if_neg fun w => z.2.2.2 w.2])
  by_cases w : b < B.blocks ∧ (i, id) ∈ t.ready
  swap
  · refine stay (fun _ _ _ _ => ?_) (by rw [ff, if_neg w])
    rw [← z.named.2.2.2, ← z.tag.2.2] at w
    simp only [Signer.step, Signer.onPool, hp, Pool.retire, need, if_neg w]
    exact congrArg (fun q => some (Except.error Abort.coordinator, { s.signers i a with pool := q })) hp.symm
  let Γ := Y.numbers (K.X g (unsized B)) (dealt i).1 (unsized B)
  have w' := w
  rw [← z.named.2.2.2, ← z.tag.2.2] at w'
  refine ⟨.pure (some [], placed s i a { s.signers i a with pool := some ((p.put b .used).wipe Γ b) },
    { t with retired := insert (id, i, b) t.retired }, c), ?_, by rw [ff, if_pos w, PMF.pure_map], fun v ha => ?_⟩
  · rw [hh (.ok []) { s.signers i a with pool := some ((p.put b .used).wipe Γ b) } fun _ Γ' _ e => ?_, PMF.pure_map]
    · rfl
    · simp only [Signer.step, Signer.onPool, hp, Pool.retire, need, if_pos w']
      simp only [Pool.wipe, e, ← show B.row = a.row by rw [a12]; rfl]; rfl
  rw [(PMF.mem_support_pure_iff _ _).1 ha]
  refine sim.frame hi (sim.noted hi ep).1 rfl rfl (fun _ _ _ => rfl) sim.sound sim.public sim.corrupt sim.ideal sim.asked sim.answered sim.started (fun _ _ => rfl)
    (.refl _ _) ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => .rfl, fun j id' k n => ?_, le_rfl⟩ sim.sizes (fun _ _ v => v) (sim.noted hi ep).2 (.inl rfl)
    (sim.signers i a hi).1 ?_
  · exact Set.mem_insert_iff.trans (or_iff_right fun v => n (by cases v; rfl))
  rw [Pooled, show ({ t with retired := insert (id, i, b) t.retired } : Notes Y).pool i a = _ from ep,
    show a.order 0 ((placed s i a _).file i a) = _ from (sim.order hi ep).1]
  have here : (p.state.set b .used)[b]! = .used := by rw [getElem!_pos _ _ (by simp [z.lengths.2.2.2.2, w'.1])]; simp
  have other {k} (n : k ≠ b) : (p.state.set b .used)[k]! = p.state[k]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne n.symm]
  have lk := z.link
  refine ⟨h, r, mm, a1, a2, a3, a4, a5, rs, a7, a8, a9, a10, a11, a12, a13, a14, z.named, by simpa [Pool.wipe, Pool.put] using z.lengths, z.own, z.paths, z.lines,
    by revert lk; show Linked p r p.link → Linked _ r p.link; cases p.link <;> exact fun x => x, z.sent, z.tag,
    fun v => (by rw [show p.toss = none from v] at w'; cases w'.2), fun k v => ?_, fun k hk => ?_⟩
  · show (p.state.set b .used)[k]! = _
    by_cases n : k = b
    · rw [n, here]
    · rw [other n]; exact z.retired k ((Set.mem_insert_iff.1 v).resolve_left fun e => n (by cases e; rfl))
  show AtStage g _ i B _ _ id r _ _ mm _ _ _ k (p.state.set b .used)[k]! _
  by_cases n : k = b
  · rw [n, here]; exact .inl (Set.mem_insert ..)
  have := z.stages k hk
  have st : Stored g i B (Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i)) p id r (c.state i).1.2 mm k →
      Stored g i B (Y.Δ.shape B.row (Y.Δ.rest (c.state i).1.1.1.1.2.2.key a.1 i)) ((p.put b .used).wipe Γ b) id r (c.state i).1.2 mm k := fun v => by
    have out (j) (hj : j < B.K) : ¬ (b * B.K ≤ k * B.K + j ∧ k * B.K + j < (b + 1) * B.K) := fun ⟨x, y⟩ => by
      rcases Nat.lt_or_gt_of_ne n with l | l
      · have := Nat.mul_le_mul_right B.K (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; omega
      · have : (b + 1) * B.K ≤ k * B.K := Nat.mul_le_mul_right _ l
        omega
    have get {α : Type} [Inhabited α] (l : List α) (d : α) (j) (hj : j < B.K) :
        (l.mapIdx fun m x => if b * B.K ≤ m ∧ m < (b + 1) * B.K then d else x)[k * B.K + j]! = l[k * B.K + j]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, if_neg (out j hj)]; cases l[k * B.K + j]? <;> rfl
    refine ⟨?_, fun j hj => ?_⟩
    · have : (p.seeds.set b (.replicate 32 0))[k]! = p.seeds[k]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm n)]
      show ∃ seed f, (p.seeds.set b (.replicate 32 0))[k]! = _ ∧ _
      rw [this]; exact v.1
    · have := v.2 j hj
      dsimp only at this ⊢
      rw [← get p.coins default j hj, ← get p.salts [] j hj, ← get p.fixed default j hj] at this
      exact this
  rw [other n]
  revert this
  cases p.state[k]! <;> cases h.stage k <;> simp only [AtStage, imp_self] <;>
    first | exact st | exact fun v => ⟨st v.1, v.2⟩ | exact fun v => v.imp_left (Set.mem_insert_of_mem _)

theorem handles_rounds : Handles (· matches .retire _ | .echo _ | .toss _ | .link _ | .check _ | .settle _ | .ready _) :=
  fun _ K _ _ _ hg _ i a x hx hi => by
    cases x <;> first | cases hx | skip
    exacts [handles_retire K hi _, coupled_round K hi Bool.false_ne_true rfl (fun _ => round_echo K hi.2.1 _),
      coupled_round K hi Bool.false_ne_true rfl (fun _ => round_toss K hg _), coupled_round K hi Bool.false_ne_true rfl (fun _ => round_link K _),
      coupled_round K hi Bool.false_ne_true rfl (fun _ => round_check K hg hi.2.1 _), coupled_round K hi Bool.false_ne_true rfl (fun _ => round_settle K hi.2.1 _),
      handles_ready K hg hi _]

end Refine.Glaze.Play
