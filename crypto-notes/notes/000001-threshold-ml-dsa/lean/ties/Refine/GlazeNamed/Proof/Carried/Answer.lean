import Refine.GlazeNamed.Proof.Carried.Answer.Both
/-! # Answer -/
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
open Answer
variable {Y : Setup} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}

theorem rows_two : ∀ ρ ∈ rows, 2 ≤ ρ.T' := by decide +kernel
/-- The state of the host after a call of Answer. -/
def replied (s : Hosted Y) (i : Party Y.ρ) (a : Seat Y) (m : Bytes) (y : Except Abort Bytes) (σ : Signer) : Hosted Y :=
  { placed s i a σ with answered := match y with | .ok _ => (m.take 32, blockIn m) :: s.answered | _ => s.answered }

theorem handles_answer : Handles (· matches .answer _) := by
  intro Y K g pub dealt hg keys i q x hx hi s t c h
  obtain ⟨m, rfl⟩ : ∃ m, x = .answer m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  let Cap := (insert (m.take 32, blockIn m) s.answered.toFinset).card ≤ Y.n.Qs
  have hh {y σ'} (cap : Cap) (e : ∀ seed, textStep K g dealt i q.1 (q.order 0 (s.file i q)) (.answer m) seed (s.signers i q) = some (y, σ')) :
      host K g dealt (.inr (.send i q (.answer m))) s = .pure (y.toOption, replied s i q m y σ') := by
    rw [host, if_neg (not_not.2 hi)]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
    refine (if_pos cap).trans ((PMF.pure_map _ _).trans (congrArg _ ?_))
    have := e seed
    unfold textStep at this
    beta_reduce
    rw [this]
    cases y <;> rfl
  have away (cap : ¬ Cap) : host K g dealt (.inr (.send i q (.answer m))) s = .pure (none, s) := by
    rw [host, if_neg (not_not.2 hi)]
    exact (congrArg _ (funext fun seed => if_neg cap)).trans (PMF.bind_const _ _)
  have fin {y s' t' c'} (a : host K g dealt (.inr (.send i q (.answer m))) s = .pure (y, s'))
      (b : below g (front K.φ pub.1 (.inr (.send i q (.answer m))) t) c = .pure ((y, t'), c')) (d : Sim K g pub dealt s' t' c') :
      ∃ p : PMF (Replies Y (.inr (.send i q (.answer m))) × Hosted Y × Notes Y × Config Y.S),
        host K g dealt (.inr (.send i q (.answer m))) s = p.map (fun a => (a.1, a.2.1)) ∧
        below g (front K.φ pub.1 (.inr (.send i q (.answer m))) t) c = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧
        ∀ a ∈ p.support, Sim K g pub dealt a.2.1 a.2.2.1 a.2.2.2 :=
    ⟨.pure (y, s', t', c'), by rw [a, PMF.pure_map], by rw [b, PMF.pure_map], fun a ha => (PMF.mem_support_pure_iff _ _).1 ha ▸ d⟩
  have refuse (e : ∃ e, ∀ seed, textStep K g dealt i q.1 (q.order 0 (s.file i q)) (.answer m) seed (s.signers i q) = some (.error e, s.signers i q))
      (f : below g (front K.φ pub.1 (.inr (.send i q (.answer m))) t) c = .pure ((none, t), c)) := by
    by_cases cap : Cap
    · exact fin (hh cap e.choose_spec) f (h.same i q [])
    · exact fin (away cap) f h
  have po := (h.signers i q hi).2
  have coins := (h.signers i q hi).1
  rcases ep : t.pool i q with _ | ⟨id, B⟩
  · rw [Pooled, ep] at po
    refine refuse ⟨.coordinator, fun seed => by simp only [textStep, Request.call, Signer.step, Signer.onPool, po]⟩ ?_
    unfold front
    simp only [if_neg (not_not.2 hi), ep]; rfl
  have po' := po
  rw [Pooled, ep] at po'
  obtain ⟨hd, r, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := po'
  have eo : q.order 0 (s.file i q) = idle B := (h.order hi ep).1
  have ff : below g (front K.φ pub.1 (.inr (.send i q (.answer m))) t) c = (carried K.φ t i q.1 id B (.answer m)).elim (.pure ((none, t), c)) fun y =>
      (below g (stepAt i 0 (.inr (.other y))) c).map fun r => ((said K.φ B r.1, t), r.2) := by
    unfold front
    simp only [if_neg (not_not.2 hi), ep]
    cases carried K.φ t i q.1 id B _
    · rfl
    · refine (below_bind ..).trans (congrArg _ (funext fun r => ?_))
      simp
  have back {p} (e : (s.signers i q).pool = some p) : { s.signers i q with pool := some p } = s.signers i q := by rw [← e]
  have other (n : ∀ p ∈ (s.signers i q).pool, 34 ≤ m.length → m.take 32 = p.id → blockIn m < p.blocks → ¬ (p.state[blockIn m]! matches .proved ..)) :
      ∃ e, ∀ seed, textStep K g dealt i q.1 (q.order 0 (s.file i q)) (.answer m) seed (s.signers i q) = some (.error e, s.signers i q) := by
    rcases e : (s.signers i q).pool with _ | p
    · exact ⟨.coordinator, fun seed => by simp only [textStep, Request.call, Signer.step, Signer.onPool, e]⟩
    by_cases c1 : m.length < 34
    · exact ⟨.malformed, fun seed => by simp only [textStep, Request.call, Signer.step, Signer.onPool, e, Pool.answer, if_pos c1, Option.map_some, back e]⟩
    refine ⟨.coordinator, fun seed => ?_⟩
    simp only [textStep, Request.call, Signer.step, Signer.onPool, e, Pool.answer, if_neg c1]
    split
    · rename_i c2
      have := n p e (by omega) c2.1 c2.2
      unfold blockIn at this
      revert this
      cases p.state[number ((m.drop 32).take 2)]! <;> intro this <;> first | exact (this rfl).elim | simp only [Option.map_some, back e]
    · simp only [Option.map_some, back e]
  by_cases fw : 34 ≤ m.length ∧ m.take 32 = str id ∧ blockIn m < B.blocks ∧ (id, i, blockIn m) ∉ t.retired
  swap
  · refine refuse (other fun p hp c1 c2 c3 => ?_) (by rw [ff, carried, if_neg fw]; rfl)
    rw [show (s.signers i q).pool = _ from hp] at z
    rw [z.retired _ (not_not.1 fun w => fw ⟨c1, c2.trans z.named.1, by rwa [z.named.2.2.2] at c3, w⟩)]
    exact Bool.false_ne_true
  let y : Y.Input := (.answer id (blockIn m) fun j => (got K.φ i q.1 B (m.drop 34) j).map (·.1), fun j => (got K.φ i q.1 B (m.drop 34) j).map (·.2))
  have ec : carried K.φ t i q.1 id B (.answer m) = some y := by rw [carried, if_pos fw]; rfl
  have al : Y.model.allows c.log i 0 (.inr (.other y)) ↔ Cap := by
    have im : ((answersOf c.log).map fun x => (str x.1, x.2)).toFinset = (answersOf c.log).toFinset.image fun x => (str x.1, x.2) := by
      ext; simp
    rw [allows_answer, show Cap = (_ ≤ _) from rfl, ← h.answered, fw.2.1, im, ← Finset.card_image_of_injective _
      (f := fun x : B32 × ℕ => (str x.1, x.2)) fun a b e => Prod.ext (str_inj.1 (congrArg (·.1) e)) (congrArg (·.2) e), Finset.image_insert]
  by_cases cap : Cap
  swap; · exact fin (away cap) (by rw [ff, ec, Option.elim_some, below_away g c i 0 _ (al.not.2 cap), PMF.pure_map]; rfl) h
  let rep := ((c.state i).2.views (id, blockIn m)).elim (fun j => (got K.φ i q.1 B (m.drop 34) j).map (·.1)) fun v j =>
    ((got K.φ i q.1 B (m.drop 34) j).map (·.1)).bind fun r => if r.1.1 = v.1 then some ((v.2, r.1.2), r.2) else none
  let y' : Y.Input := (.answer id (blockIn m) rep, fun j => (got K.φ i q.1 B (m.drop 34) j).map (·.2))
  have step {sd st u} (e : ∀ seed, gameStep g i 0 y' seed (c.state i) c.shared = .pure ((((sd, st), u), (c.state i).1.1.2, none), c.shared)) :
      below g (front K.φ pub.1 (.inr (.send i q (.answer m))) t) c = .pure ((spoken K.φ B (sd, none), t),
        stepped c i 0 (.inr (.other y)) (.inner (sd, none)) (((st, (c.state i).1.1.2), u), (c.state i).2) c.shared) := by
    rw [ff, ec, Option.elim_some, below_step g c h.corrupt i hi.1 0 (y := y') (al.2 cap) rfl Bool.false_ne_true, PMF.map_bind]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
    have := e seed
    unfold gameStep at this
    rw [this, PMF.pure_bind, outward_plain _ y Bool.false_ne_true, PMF.pure_map, PMF.pure_map]; rfl
  have idle (n : ¬ (hd.stage (blockIn m) matches .proved ..)) (e : ∃ e, ∀ seed,
      textStep K g dealt i q.1 (q.order 0 (s.file i q)) (.answer m) seed (s.signers i q) = some (.error e, s.signers i q)) :=
    fin (hh cap e.choose_spec) (step fun seed => game_other _ _ a1 n seed _)
      (h.onPool hi ep (.inr Bool.false_ne_true) (.refl _ _) (.refl _ _ _ _) rfl coins po)
  rcases e : (s.signers i q).pool with _ | p <;> rw [e] at z
  · exact idle (by rw [z.2.2.1 _ fw.2.2.1]; exact Bool.false_ne_true) (other fun p hp => by rw [e] at hp; cases hp)
  have hb : blockIn m < p.blocks := by rw [z.named.2.2.2]; exact fw.2.2.1
  have sg := z.stages _ hb
  by_cases pv : p.state[blockIn m]! matches .proved ..
  swap
  · refine idle (fun w => ?_) (other fun q hq _ _ _ => by rw [e] at hq; cases hq; exact pv)
    revert sg pv w
    cases p.state[blockIn m]! <;> cases hd.stage (blockIn m) <;> simp [AtStage, fw.2.2.2]
  obtain ⟨ys, links, bd, k, sent, c3⟩ : ∃ ys links bd k sent, p.state[blockIn m]! = .proved ys links bd k sent := by
    revert pv; cases p.state[blockIn m]! <;> simp
  rw [c3] at sg
  obtain ⟨ct, cc, os, hst⟩ : ∃ ct cc os, hd.stage (blockIn m) = .proved ct k cc os := by
    revert sg; cases hd.stage (blockIn m) <;> simp only [AtStage, false_imp_iff]
    exact fun a => ⟨_, _, _, by rw [a.1]⟩
  rw [hst] at sg
  obtain ⟨-, kK, hct, ⟨pick, p1, ce, vw⟩, rfl, rfl, ⟨d, hdr, flat⟩, shelf⟩ := sg
  obtain ⟨head, hh', sh⟩ : ∃ head, Pool.head (programsFor (K.X g (Answer.idle B)) (dealt i) i q.1 (Answer.idle B) fun _ => 0)
      (Y.numbers (K.X g (Answer.idle B)) (dealt i).1 (Answer.idle B)) (str ct) pick = str head ∧ Shelved ct head (got K.φ i q.1 B (m.drop 34)) rep := by
    rcases nm : B.name with _ | dg
    · have : q.2 = none := by rw [a12] at nm; exact Option.map_eq_none_iff.1 nm
      refine ⟨ct, if_pos (by simp [Setup.numbers, Order.sn, nm]), fun j => ?_⟩
      simp only [rep, a14 this, Option.elim_none]
      cases got K.φ i q.1 B (m.drop 34) j
      · exact ⟨nofun, nofun⟩
      · exact ⟨fun w e e' => ⟨_, rfl, by cases e; rw [← e'], by cases e; rfl⟩, fun w e e' => by cases e; rw [← e']; rfl⟩
    · refine ⟨g (.inr (.view ct cc)), (if_neg (by simp [Setup.numbers, Order.sn, nm])).trans ?_, fun j => ?_⟩
      · rw [← vw ct cc ce, eo, digest, digest, stream, stream, own_H (by decide)]; rfl
      simp only [rep, shelf (by rw [nm]; rfl), Option.elim_some]
      cases got K.φ i q.1 B (m.drop 34) j
      · exact ⟨nofun, nofun⟩
      simp only [Option.map_some, Option.bind_some]
      refine ⟨fun w e _ => ?_, fun w e e' => by cases e; exact if_pos e'⟩
      split at e
      · rename_i v; cases e; exact ⟨_, rfl, by rw [← v], rfl⟩
      · cases e
  obtain ⟨tt, ht⟩ : ∃ tt, p.toss = some tt := Option.ne_none_iff_exists'.1 fun w => by rw [z.early w _ hb] at c3; cases c3
  have rd : p.link = .ready := z.tag.2.1.1 (by rw [ht]; rfl)
  have lk := z.link
  rw [rd] at lk
  have two : 2 ≤ q.1.card := by obtain ⟨n, -, e, -⟩ := hi.2.2; exact e ▸ rows_two _ (keys.rows n)
  have rr := release_run (dl := dealt i) (f := fun _ => 0) (os := os) (K.reads g _ hg) kK z.named.1 z.named.2.2.2 fw.2.2.1 a11
    z.named.2.1 hi.2.1 two (by
      have := Honest.at_place (set := p.set) (i := i.val) (by rw [z.named.2.1]; exact mem_across.2 ⟨i, hi.2.1, rfl⟩)
      rw [← z.named.2.2.1, z.named.2.1, across_length] at this
      exact (Late.placeOf_eq this.1 this.2).2.symm)
    (z.lines (by rw [rd]; nofun)).1 ht (lk.2 tt ht) a9 hct p1 ce hh' flat (m.drop 34)
  have gp := game_proved (g := g) (i := i) sh a1 a2 a3 a5 a6 a7 a9
    (by rw [← Finset.card_pos, Finset.card_erase_of_mem hi.2.1]; omega) hst hdr
  have tx {v} (w : (p.release (programsFor (K.X g (Answer.idle B)) (dealt i) i q.1 (Answer.idle B) fun _ => 0)
      (Y.numbers (K.X g (Answer.idle B)) (dealt i).1 (Answer.idle B)) (keyFor (K.X g (Answer.idle B)) (dealt i) i q.1 (Answer.idle B))
      (blockIn m) k ys (four ((r.coins (blockIn m * B.K + k)).link r.lam)) bd (across (G := Y.G) q.1 fun j => field (os j)) (m.drop 34)).run = some v)
      (seed) : textStep K g dealt i q.1 (q.order 0 (s.file i q)) (.answer m) seed (s.signers i q) =
        some (v, { s.signers i q with pool := some (p.put (blockIn m) .used) }) := by
    have c3' := c3
    unfold blockIn at c3' w
    simp only [eo, textStep, Request.call, Signer.step, Signer.onPool, e, Pool.answer, if_neg (not_lt.2 fw.1), c3', a6, w,
      Option.map_some]
    rw [if_pos ⟨fw.2.1.trans z.named.1.symm, hb⟩]; rfl
  let st' : Y.S.State := ((((((c.state i).1.1.1.1.1, (c.state i).1.1.1.1.2.1.staged id hd (blockIn m) .used, (c.state i).1.1.1.1.2.2),
    (c.state i).1.1.1.2), (c.state i).1.1.2), (c.state i).1.2), (c.state i).2)
  have beside : Beside id (c.state i) st' :=
    .inner ⟨rfl, rfl, rfl⟩ fun id' n => ⟨update_of_ne n .., rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have len : blockIn m < p.state.length := z.lengths.2.2.2.2 ▸ hb
  have here : Pooled K g i q (s.file i q) t st' { s.signers i q with pool := some (p.put (blockIn m) .used) } := by
    rw [Pooled, ep]
    refine ⟨{ hd with stage := update hd.stage (blockIn m) .used }, r, md, update_self .., a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      { z with
        lengths := ⟨z.lengths.1, z.lengths.2.1, z.lengths.2.2.1, z.lengths.2.2.2.1, by simpa [Pool.put] using z.lengths.2.2.2.2⟩
        early := fun w => by rw [show p.toss = none from w] at ht; cases ht
        retired := fun b w => ?_, stages := fun b w => ?_ }⟩
    · by_cases v : blockIn m = b
      · exact v ▸ History.put_same p len
      · exact (History.put_other p v).trans (z.retired b w)
    · by_cases v : blockIn m = b
      · subst v; rw [History.put_same p len]; exact .inr (update_self ..)
      · rw [History.put_other p v]
        show AtStage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (update hd.stage _ _ b)
        rw [update_of_ne (Ne.symm v)]
        have := z.stages b w
        revert this
        cases p.state[b]! <;> cases hd.stage b <;> exact fun x => x
  obtain ⟨k1, k2, k3, k4⟩ := h.keys i
  rcases rr with ⟨good, run⟩ | ⟨bad, err, run⟩
  swap
  · exact fin (hh cap (tx run)) (step (sd := .inner .refused) fun seed => (gp seed _).trans (by rw [if_neg bad]))
      (h.onPool (x := y) (y := .inner (.inner .refused, none)) hi ep (.inr Bool.false_ne_true) beside (.refl _ _ _ _) rfl coins here)
  refine fin (hh cap (tx run)) ((step fun seed => (gp seed _).trans (by rw [if_pos good])).trans (by rw [k3, k4]; rfl)) ?_
  obtain ⟨l1, l2, l3, -, l5⟩ := h.logged i 0 (.other y) (.inner (.inner (.response (response g i q.1 (blockIn m * B.K + k) ct cc d.2
    ((dealt i).2.2.key.share q.1 i) (dealt i).2.2.pair)), none)) st' c.shared
  refine h.frame hi (h.noted hi ep).1 rfl rfl (fun _ _ _ => rfl) h.sound l1 l2 h.ideal (l3 Bool.false_ne_true) ?_ (fun j r z w => h.started j r z (l5 j r z w))
    (fun j hj => stepped_other c hj ..) (by rwa [stepped_self]) (.refl _ _ _ _) h.sizes (fun _ _ w => w) (h.noted hi ep).2 (.inl rfl) coins
    (by rwa [stepped_self])
  show (str id, blockIn m) :: _ = (m.take 32, blockIn m) :: s.answered
  rw [fw.2.1, ← h.answered]; rfl

end Refine.Glaze.Play
