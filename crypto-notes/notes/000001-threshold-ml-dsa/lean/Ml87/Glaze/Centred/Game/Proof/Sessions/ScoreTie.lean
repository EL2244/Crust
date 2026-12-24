import Ml87.Glaze.Centred.Game.Proof.Sessions.ScoreSane
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsOps
-- A copy of `Glaze.Centred.Game.Proof.Sessions.ScoreTie` at the constants of ML-DSA-87.
/-! # Sessions: the step Score keeps the two sides tied -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {i : Party Γ.ρ} {id : B32} {b : ℕ} {h : Held Γ} {v : View Γ} {ct : Dig}
  {seeds : Party Γ.ρ → B32} {L : LeftSt Γ} {R : NowSt U Z}

/-! ## The cell of the coin -/
theorem now_coin {n S E u} {tr : Track Γ} {st : Stock Γ} (h1 : tr.law (.coin id n) = some (shareLaw S B (tr.read (id, n))))
    (h2 : ∃ l ∈ S, tr.read (id, n) l = none) (h3 : st (.coin id n) = some (.coin E u)) :
    lawWith now (take (.coin id n S B) tr) st = PMF.pure ((.coin E u, { tr with law := update tr.law (.coin id n) none }), st) := by
  simp only [take, if_pos (And.intro h1 h2), cellOp, lawWith_map, lawWith_call, now, h3, Option.elim, pmf_pure, PMF.pure_map,
    Option.getD_some]
  rw [← h3, update_eq_self]
theorem now_hide {n m S E u} {c : Core U Z} {tr : Track Γ} {st : Stock Γ} (h1 : tr.law (.coin id n) = some (shareLaw S B (tr.read (id, n))))
    (h2 : i ∈ S ∧ tr.read (id, n) i = none ∧ ∃ l ∈ S, l ≠ i ∧ tr.read (id, n) l = none) (h3 : st (.coin id n) = some (.coin E u)) :
    lowHost U Z g N d a (.hide id n m S B i) ((c, tr), st) = PMF.pure (u i + (((c.1.1 m).bind (·.scores i)).elim 0 (·.1) : ℤ),
      (c, ⟨update tr.law (.coin id n) (some (shareLaw S B (update (tr.read (id, n)) i (some (u i))))),
        update tr.read (id, n) (update (tr.read (id, n)) i (some (u i)))⟩), st) := by
  simp only [under, celled, if_pos (And.intro h1 h2), cellOp, lawWith_call_seq, now, h3, Option.elim_some, pmf_pure, PMF.pure_map,
    PMF.pure_bind, lawWith_pure, Option.getD_some]
  rw [← h3, update_eq_self]; rfl
/-- A score changes the sent values, one attempt, and the track of one coin. -/
theorem Tie.scored {s : Sim Γ} {mk c c' tr tr' st n} {f : Party Γ.ρ → Option Score} (H : Tie U Z d a K K' L ((s, mk), (c, tr), st))
    (hc : Grown c c') (law : ∀ y, y ≠ .coin id n → tr'.law y = tr.law y) (read : ∀ y, y ≠ (id, n) → tr'.read y = tr.read y)
    (here : ∀ p ∈ L.1.1.1.pools id, ∀ q ∈ s.pools id, ShareTie U Z { s with sent := update s.sent (id, n) f } c' tr' st id p q n) :
    Tie U Z d a K K' L (({ s with sent := update s.sent (id, n) f }, mk), (c', tr'), st) :=
  { H with
    pools := fun id' => ⟨(H.pools id').1, fun p hp q hq => let P := (H.pools id').2 p hp q hq
      { P with
        shares := fun n' => by
          by_cases e : (id', n') = (id, n)
          · cases e; exact here p hp q hq
          · exact (P.shares n').frame rfl rfl rfl rfl (update_of_ne e ..) rfl hc rfl (law _ fun c => e (by cases c; rfl)) (read _ e)
        draws := fun l hl hu b' hb m hm =>
          (P.draws l hl hu b' hb m hm).frame rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl hc rfl (law _ nofun) }⟩
    pending := fun id' b' l x hx e => let ⟨a1, a2, a3, a4⟩ := H.pending id' b' l x hx e; ⟨a1, a2, (law (.seed (id', b', l)) nofun).trans a3, a4⟩ }
/-- The real score and the simulator's score are one value. -/
theorem tie_rest {picks o ch q} {m : ℕ} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored ct picks o) (hm : picks m = none)
    (hK : m < h.order.K) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (T : Tie U Z d a K K' L R) (hq : R.1.1.pools id = some q)
    (hE : q.shares (h.order.number b m) ≠ none) (fit : Fit ch) :
    Coupled (fun x r => x = r.1.1 ∧ Tie U Z d a K K' L ((r.1.2, R.1.2), r.2)) 1 0
      (realScore i id h.set h.order (h.order.number b m) ch L.1.1.1)
      (lawWith (lowHost U Z g N d a) (scoreRest U Z i id h.set h.order (h.order.number b m) ch R.1.1) R.2) := by
  obtain ⟨⟨s, mk⟩, ⟨c, tr⟩, st⟩ := R
  dsimp only at H hq ⊢
  obtain ⟨hi, q', ω, z, y, hq', a1, a2, a3, -, a5, a6, -, hz, O, hy, a7, a8, a9⟩ := H.ready hh hs hm hK
  obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
  rw [a1.2] at hE hK ⊢
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hq] using (T.pools id).1.1 e
  have P := (T.pools id).2 p hp q' hq
  have set : p.set = q'.set := P.same.1
  have ord : p.order = q'.order := P.same.2.1
  have hiS : i ∈ q'.set \ U.1 := mem_sdiff.2 ⟨(H.pools id q' hq).size.2.2 a2, hi⟩
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 hE
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun e => hE ((P.shares (q'.order.number b m)).1.1 e)
  obtain ⟨b1, b2, b3⟩ := (P.shares (q'.order.number b m)).2 u hu u' hu'
  obtain ⟨E, b7, b4, b5, b6⟩ := b3 ⟨i, set ▸ hiS, a6⟩
  dsimp only at b2 b7 b5 b6
  rw [set] at b1 b4 b5 b6
  rw [ord] at b5
  obtain ⟨e, he, -, -, -, c1⟩ := P.draws i (P.same.2.2.1 ▸ a2) hi b (ord ▸ a3) m (ord ▸ hK)
  rw [ord] at he c1
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 a5
  obtain ⟨-, x, -, hx, -⟩ := H.view id b i w hw
  obtain ⟨ω', -, r, hr, -, c2⟩ := c1 _ hx
  obtain ⟨z₀, hz₀, c2⟩ := c2 a5
  obtain rfl : z₀ = z := Option.some.inj (hz₀.symm.trans hz)
  have team := O.team.1
  have crew : ∀ P : Party Γ.ρ → Prop, z₀.Others i P ↔ ∀ l ∈ q'.set \ U.1, l ≠ i → P l := fun P => by rw [← team]; rfl
  have unread : ∀ l ∈ q'.set \ U.1, s.sent (id, q'.order.number b m) l = none → tr.read (id, q'.order.number b m) l = none := fun l hl e => by
    rw [b6, if_neg]; simp [e, (mem_sdiff.1 hl).2]
  have grown (z' : (Γ.test U Z).Slot) (x) (e1 : z'.drawn = z₀.drawn) (e2 : z'.scores = update z₀.scores i (some x)) :
      Grown c ((update c.1.1 (s.place id (q'.order.number b m)) (some z'), c.1.2), c.2) := Grown.update _ _ fun z₁ h₁ => by
    obtain rfl : z₁ = z₀ := Option.some.inj (h₁.symm.trans hz)
    exact ⟨fun _ _ h => e1 ▸ h, fun l y h => by rwa [e2, update_off fun e => by rw [e, a9] at h; cases h]⟩
  have old (z' : (Γ.test U Z).Slot) (x : ℤ × Bool) (e2 : z'.scores = update z₀.scores i (some x)) (l) (o : Score)
      (e : update (s.sent (id, q'.order.number b m)) i (some (u i + x.1)) l = some o) : ∃ y ∈ z'.scores l, o = u l + (y.1 : ℤ) := by
    rw [e2]
    by_cases c : l = i
    · subst c; rw [update_self] at e; cases e; exact ⟨x, update_on, rfl⟩
    · rw [update_of_ne c] at e
      obtain ⟨z₁, h₁, e⟩ := b2 l o e
      obtain rfl : z₁ = z₀ := Option.some.inj (h₁.symm.trans hz)
      rwa [update_off c]
  have left : realScore i id h.set q'.order (q'.order.number b m) ch L.1.1.1 =
      (scored (Γ.row q'.order.row) (Γ.Δ.rest d q'.set i) e.1.κ r.1.2 ch).bind fun x : ℤ => .pure (u i + x) := by
    simp only [realScore, hp, Option.bind_some, hu, Option.mem_def.1 he, Option.mem_def.1 hr, (T.keys i).1, rest_heldBy, a1.1]; rfl
  rw [left, a1.1, scoreRest, low, lawWith_call_seq, low_score U Z g N d a c tr st hz ⟨a7, a8, fit⟩ c2, PMF.bind_bind]
  simp only [PMF.bind_map, team, O.team.2.2]
  refine coupled_same _ fun x _ => ?_
  simp only [comp_apply]
  generalize decide (¬ e.1.Proves (Γ.row q'.order.row) (ω' i) ch r.1.1 x) = β
  split_ifs with ot
  · rw [now_coin b5 ⟨i, (mem_sdiff.1 hiS).1, unread i hiS a6⟩ b7]
    simp only [PMF.pure_map, PMF.pure_bind, Option.elim_some, pure_bind, lawWith_pure, hq, Option.bind_some, hu', Option.getD_some]
    have key : ((opens (marked z₀ i ch (x, β)) E.1 : ℤ) : Score) - ∑ l ∈ q'.set ∩ U.1, u' l -
        ∑ l ∈ q'.set \ U.1, (s.sent (id, q'.order.number b m) l).getD 0 = u i + x := by
      have k1 : ∑ l ∈ (q'.set \ U.1).erase i, (s.sent (id, q'.order.number b m) l).getD 0 = ∑ l ∈ (q'.set \ U.1).erase i, u l +
          ∑ l ∈ (q'.set \ U.1).erase i, ((((marked z₀ i ch (x, β)).scores l).elim 0 (·.1) : ℤ) : Score) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ((O.scored l).1.1 ((crew _).1 ot l (mem_of_mem_erase hl) (ne_of_mem_erase hl)))
        obtain ⟨y, hy, e⟩ := old (marked z₀ i ch (x, β)) _ rfl l o (by rwa [update_of_ne (ne_of_mem_erase hl)])
        rw [ho, Option.mem_def.1 hy, e]; rfl
      have k2 : ((marked z₀ i ch (x, β)).scores i).elim 0 (·.1) = x := by simp only [update_on]; rfl
      rw [opens, show (marked z₀ i ch (x, β)).team = z₀.team from rfl, team, Int.cast_add, Int.cast_sum, ← b4,
        ← sum_inter_add_sum_sdiff q'.set U.1 u, sum_congr rfl b1, ← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hiS,
        k1, k2, a6]
      simp only [Option.getD_none]; ring
    refine Coupled.pure ⟨key.symm, ?_⟩
    simp only [Cell.toCoin, key]
    refine T.scored (grown _ (x, β) rfl rfl) (fun y e => update_of_ne e ..) (fun _ _ => rfl) fun p' hp' q'' hq'' => ?_
    obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
    obtain rfl : q'' = q' := Option.some.inj (hq''.symm.trans hq)
    refine ⟨(P.shares _).1, fun u₁ h₁ u₂ h₂ => ?_⟩
    obtain rfl : u₁ = u := Option.some.inj (h₁.symm.trans hu)
    obtain rfl : u₂ = u' := Option.some.inj (h₂.symm.trans hu')
    simp only [update_self, set, ord]
    refine ⟨b1, fun l o e => ⟨_, update_on, old _ (x, β) rfl l o e⟩, fun ⟨l, hl, e⟩ => absurd e ?_⟩
    by_cases c : l = i
    · subst c; simp
    · rw [update_of_ne c]; exact (O.scored l).1.1 ((crew _).1 ot l hl c)
  · obtain ⟨l, hl, ne, hs⟩ : ∃ l ∈ q'.set \ U.1, l ≠ i ∧ z₀.scored l = none := by
      by_contra! c; exact ot ((crew _).2 c)
    simp only [PMF.pure_bind, Option.elim_none, low, lawWith_call_seq]
    rw [now_hide b5 ⟨(mem_sdiff.1 hiS).1, unread i hiS a6, l, (mem_sdiff.1 hl).1, ne,
      unread l hl (by_contra fun e => (O.scored l).1.2 e hs)⟩ b7]
    simp only [PMF.pure_bind, lawWith_pure, update_on, Option.bind_some, Option.elim_some]
    refine Coupled.pure ⟨rfl, T.scored (grown _ (x, β) rfl rfl) (fun y e => update_of_ne e ..) (fun y e => update_of_ne e ..)
      fun p' hp' q'' hq'' => ?_⟩
    obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
    obtain rfl : q'' = q' := Option.some.inj (hq''.symm.trans hq)
    refine ⟨(P.shares _).1, fun u₁ h₁ u₂ h₂ => ?_⟩
    obtain rfl : u₁ = u := Option.some.inj (h₁.symm.trans hu)
    obtain rfl : u₂ = u' := Option.some.inj (h₂.symm.trans hu')
    simp only [update_self, set, ord]
    refine ⟨b1, fun l o e => ⟨_, update_on, old _ (x, β) rfl l o e⟩, fun _ => ⟨E, b7, b4, trivial, fun l => ?_⟩⟩
    by_cases c : l = i
    · subst c; simp
    · rw [update_of_ne c, update_of_ne c, b6]

/-! ## The operations -/
theorem left_oracle (z : Ora Γ) : leftMove U j g N d a (.oracle (.inr z)) (t, L) =
    (leftOp U j g d a i (.ora z) L).map fun r => (r.1, t, r.2) := by
  simp only [leftMove, leftOp, leftHost, under, ruling, reading, watched, real, operate, ora, serve_map, serve_call, link, bind_pure_comp,
    lawWith_map, lawWith_call, PMF.map_comp, comp_def, update_eq_self]
  rfl
theorem left_ideal {l} (hl : l ∈ U.1) (x : Ask Γ) : leftMove U j g N d a (.ideal (some l) x) (t, L) =
    (leftHost U g d a j (.ask (some l) x) L).map fun r => (some r.1, t, r.2) := by
  simp only [leftMove, under, ruling, Option.mem_def, Option.some.injEq, forall_eq', hl, if_true, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem left_ask_watch {c x} : ∀ r ∈ (leftHost U g d a j (.ask c x) L).support, r.2.1.1.2 = L.1.1.2 := by
  simp only [leftHost, under, reading, watched, bind_pure_comp, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff]
  rintro _ ⟨x, -, rfl⟩; rfl
theorem Tie.clean (T : Tie U Z d a K K' L R) {P : Prop} (e : Marked R ∨ P) : P := e.resolve_left fun m => m.elim T.stop.2.1 T.stop.2.2
variable (j g N d a K K' i id b v seeds) in
/-- The two sides are tied, and the simulator's state is steady. -/
def Level (S : Finset (Party Γ.ρ)) (t : Top Γ) (L : LeftSt Γ) (R : NowSt U Z) : Prop :=
  Tie U Z d a K K' L R ∧ Steady j g N d a i id b v seeds S t R
theorem level_reads (h0 : SaneAt 0) (k0 : TieAt 0) (hρ : Γ.Δ.OnRows) {α : Type} {p : Code Γ α}
    (hp : Runs (fun y => ∃ z, y = .ora z) (fun _ => True) p) {S} (H : Level j g N d a K K' i id b v seeds S t L R) :
    Coupled (fun r r' => Halted U Z j K' r.2 r'.2 ∨ r.1 = r'.1 ∧ Level j g N d a K K' i id b v seeds S t r.2 r'.2) 1 0
      (lawWith (leftOp U j g d a i) p L) (lawWith (nowOp U Z j g N d a K i) p R) := by
  refine coupled_run (fun x => halted_left U Z j g d a K' (.act i x)) (fun x => halted_right U Z j g N d a K K' (.act i x)) _
    (fun x L R ⟨z, e⟩ H => ?_) p hp.only H
  subst e
  have c := k0 Γ hρ U Z j g N d a K K' (.oracle (.inr z)) rfl t L R H.2.1 H.1
  rw [left_oracle (i := i), now_oracle (i := i)] at c
  exact (coupled_right c.of_map (steady_ora h0 hρ H.2)).mono
    (fun r r' ⟨e, s⟩ => e.imp_right fun ⟨e, _, T⟩ => ⟨e, T, T.clean s⟩) le_rfl le_rfl
theorem level_score (h1 : SaneAt 1) (k1 : TieAt 1) (hρ : Γ.Δ.OnRows) {picks o ch} {m : ℕ} {pads : Party Γ.ρ → Pad 11}
    (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored ct picks o) (hm : picks m = none) (hK : m < h.order.K)
    (H : Level j g N d a K K' i id b v seeds h.set t L R) (hp : ∀ l ∈ h.set, R.1.1.table (.cellPad id l b (seeds l) m) = some (pads l))
    (hc : pickAt g h.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk v.msg) (v.sums m - ∑ l ∈ h.set, trim h.order.rules.ten (pads l)) = some ch) :
    Coupled (fun r r' => Halted U Z j K' r.2 r'.2 ∨ r.1 = r'.1 ∧ Level j g N d a K K' i id b v seeds h.set
      (restage t i id h b (.scored ct (update picks m (some ch)) (update o m r.1))) r.2 r'.2) 1 0
      (leftOp U j g d a i (.score id h.set h.order (h.order.number b m) ch) L)
      (nowOp U Z j g N d a K i (.score id h.set h.order (h.order.number b m) ch) R) := by
  refine (coupled_right (Rel := After U Z j d a K K') ?_ (steady_score h1 hρ hh hs hm hK H.2 hp hc)).mono
    (fun r r' ⟨e, s⟩ => e.imp_right fun ⟨e, T⟩ => ⟨e, T, e ▸ T.clean s⟩) le_rfl le_rfl
  obtain ⟨-, q, -, -, -, hq, a0, a1, a2, a3, -⟩ := H.2.1.ready hh hs hm hK
  have lt : h.order.number b m < q.order.size := by rw [a0.2]; exact number_lt a2 (a0.2 ▸ hK)
  obtain ⟨l, hl, a4⟩ := H.2.1.reader hρ hq a3
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hq] using (H.1.pools id).1.1 e
  have P := ((H.1.pools id).2 p hp q hq).same
  have c := k1 Γ hρ U Z j g N d a K K' (.ideal (some l) (.share id (h.order.number b m))) rfl t L R H.2.1 H.1
  rw [left_ideal hl, now_ideal hl] at c
  have sane := fun r hr => h1 Γ hρ U Z j g N d a K (.ideal (some l) (.share id (h.order.number b m))) rfl t R H.2.1 _
    (by rw [now_ideal hl]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  rw [leftOp, nowOp, now_score U Z j g N d a K hq a1 a4 lt,
    left_score U j g d a hp (P.2.2.1 ▸ a1) (P.2.2.1 ▸ a4) (P.2.1 ▸ lt)]
  refine coupled_bind (coupled_left (coupled_right (coupled_right c.of_map sane) (mem_now_share U Z j g N d a K hq a4 lt))
    left_ask_watch) fun r r' ⟨⟨⟨e, s⟩, sh, e1, e2⟩, w⟩ => ?_
  rcases e with ⟨c, e, -⟩ | ⟨-, -, T⟩
  · rw [w, H.1.stop.1] at e; cases e
  · exact Coupled.map ((tie_rest hh hs hm hK (T.clean (or_assoc.2 s)) T (q := { q with shares := sh }) (by rw [e2]; exact update_self ..) e1
      (pickAt_fit hc)).mono (fun x y e => .inr e) le_rfl le_rfl)
theorem level_pass (h0 : SaneAt 0) (h1 : SaneAt 1) (k0 : TieAt 0) (k1 : TieAt 1) (hρ : Γ.Δ.OnRows) {D m} (hm : D m = none)
    (H : Level j g N d a K K' i id b v seeds h.set (partly t i id b h ct D) L R) :
    Coupled (fun r r' => Halted U Z j K' r.2 r'.2 ∨ r.1 = r'.1 ∧
      Level j g N d a K K' i id b v seeds h.set (partly t i id b h ct (update D m (some r.1))) r.2 r'.2) 1 0
      (lawWith (leftOp U j g d a i) (scorePass id b v seeds (keyOf d a).pub h.set h.order (muOf g (keyOf d a).pub.pk v.msg) m) L)
      (lawWith (nowOp U Z j g N d a K i) (scorePass id b v seeds (keyOf d a).pub h.set h.order (muOf g (keyOf d a).pub.pk v.msg) m) R) := by
  refine coupled_seq (fun x => halted_left U Z j g d a K' (.act i x)) (fun x => halted_right U Z j g N d a K K' (.act i x))
    (I := fun pads L R => Level j g N d a K K' i id b v seeds h.set (partly t i id b h ct D) L R ∧
      ∀ l ∈ h.set, R.1.1.table (.cellPad id l b (seeds l) m) = some (pads l))
    (J := fun x L R => Level j g N d a K K' i id b v seeds h.set (partly t i id b h ct (update D m (some x))) L R)
    ((coupled_right (level_reads h0 k0 hρ (runs_reads fun l => runs_read (.cellPad id l b (seeds l) m)) H) mem_score_pads).mono
      (fun r r' ⟨e, s⟩ => e.imp_right fun ⟨e, T⟩ => ⟨e, T, e ▸ s⟩) le_rfl le_rfl) fun pads L R ⟨H, hp⟩ => ?_
  rw [lawWith_seq, lawWith_seq, lawWith_steer (h := nowOp U Z j g N d a K i) (now_act_hash g U Z j N d a K i · R),
    lawWith_steer (left_act_hash g U j d a i · L),
    PMF.pure_bind, PMF.pure_bind, lawWith_map, lawWith_map]
  refine Coupled.map ?_
  rcases hc : pickAt g h.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk v.msg) (v.sums m - ∑ l ∈ h.set, trim h.order.rules.ten (pads l)) with _ | ch <;>
    simp only [Option.elim]
  · exact Coupled.pure (.inr ⟨rfl, by rwa [partly_void hm]⟩)
  · simp only [op, lawWith_call, ← partly_next]
    exact (level_score h1 k1 hρ restage_at (update_self ..) ((padWith_fin ..).trans (by simp [hm])) m.2 H hp hc).mono
      (fun r r' e => e.imp_right fun e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl

theorem tieAt5_of (h0 : SaneAt 0) (h1 : SaneAt 1) (k0 : TieAt 0) (k1 : TieAt 1) : TieAt 5 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, seeds, rfl⟩ : ∃ i run id b seeds, x = .step i run (.inr (.score id b seeds)) := by
    unfold kind at hx
    split at hx <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi _ H T => ?_
  have keepL := fun x => halted_left U Z j g d a K' (.act i x)
  have keepR := fun x => halted_right U Z j g N d a K K' (.act i x)
  simp only [control]
  split
  · rename_i h hh
    split
    · rename_i v ct hs
      obtain ⟨-, p, -, -, -, -, o⟩ := H.ledgers i id h hh
      have o := (o b).1
      rw [hs] at o
      refine coupled_seq keepL keepR (I := fun cms L R => Level j g N d a K K' i id b v seeds ∅ t L R ∧
        ∀ l ∈ h.set, R.1.1.table (.padCommit id l b (seeds l)) = some (cms l)) (J := fun _ L R => Tie U Z d a K K' L R)
        ((coupled_right (level_reads h0 k0 hρ (runs_reads fun l => runs_read (.padCommit id l b (seeds l))) ⟨T, H, o.1.1, fun _ e => absurd e (notMem_empty _)⟩)
          mem_commits).mono (fun r r' ⟨e, s⟩ => e.imp_right fun ⟨e, T⟩ => ⟨e, T, e ▸ s⟩) le_rfl le_rfl) fun cms L R ⟨H, hc⟩ => ?_
      split_ifs with e
      · rw [lawWith_seq, lawWith_digest (left_act_hash g U j d a i · L), PMF.pure_bind, lawWith_seq (h := nowOp U Z j g N d a K i),
          lawWith_digest (now_act_hash g U Z j N d a K i · R), PMF.pure_bind]
        exact coupled_seq keepL keepR
          (I := fun r L R => Level j g N d a K K' i id b v seeds h.set (partly t i id b h ct fun n => some (r n)) L R)
          (J := fun _ L R => Tie U Z d a K K' L R)
          (coupled_loop keepL keepR (scorePass id b v seeds (keyOf d a).pub h.set h.order (muOf g (keyOf d a).pub.pk v.msg))
            (fun D L R => Level j g N d a K K' i id b v seeds h.set (partly t i id b h ct D) L R)
            (fun m D L R hm H => level_pass h0 h1 k0 k1 hρ hm H) ⟨H.1, partly_none ▸ H.2.1.begun hh hs, H.2.2.1, fun l hl => e l hl ▸ hc l hl⟩)
          fun r L R H => Coupled.pure (.inr ⟨rfl, H.1⟩)
      · exact Coupled.pure (.inr ⟨rfl, H.1⟩)
    · exact Coupled.pure (.inr ⟨rfl, T⟩)
  · exact Coupled.pure (.inr ⟨rfl, T⟩)

end Glaze.Game.Sess
