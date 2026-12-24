import Ml87.Glaze.Groups.Proof.Session.ScoreSane
import Ml87.Glaze.Groups.Proof.Session.TieLight
-- A copy of `Ml87.Glaze.Joined.Proof.Session.ScoreTie` for keys on small groups.
/-! # Sessions: the step Score keeps the two sides tied -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {i : Party Γ.ρ} {id : Sid} {b : ℕ} {h : Held Γ} {v : View} {picks : Block Γ Dig}
  {L : LeftSt Γ} {R : NowSt U Z}

/-! ## The cell of the coin -/
theorem now_coin {n E u} {tr : Track Γ} {st : Stock Γ} (h1 : tr.law (.coin id n) = some (shareLaw (tr.dealt (id, n)) B (tr.read (id, n))))
    (h2 : ∃ l ∈ (tr.dealt (id, n)).1, tr.read (id, n) l = none) (h3 : st (.coin id n) = some (.coin E u)) :
    lawWith now (take (.coin id n B) tr) st = PMF.pure ((.coin E u, { tr with law := update tr.law (.coin id n) none }), st) := by
  simp only [take, if_pos (And.intro h1 h2), cellOp, lawWith_map, lawWith_call, now, h3, Option.elim, pmf_pure, PMF.pure_map,
    Option.getD_some]
  rw [← h3, update_eq_self]
theorem now_hide {n E u} {c : Core U Z} {tr : Track Γ} {st : Stock Γ}
    (h1 : tr.law (.coin id n) = some (shareLaw (tr.dealt (id, n)) B (tr.read (id, n))))
    (h2 : i ∈ (tr.dealt (id, n)).1 ∧ tr.read (id, n) i = none ∧ ∃ l ∈ (tr.dealt (id, n)).1, l ≠ i ∧ tr.read (id, n) l = none)
    (h3 : st (.coin id n) = some (.coin E u)) :
    lowHost U Z g N d a (.hide id n B i) ((c, tr), st) = PMF.pure (u i + (((slotAt c id B n).bind (·.scores i)).elim 0 (·.1) : ℤ),
      (c, ⟨update tr.law (.coin id n) (some (shareLaw (tr.dealt (id, n)) B (update (tr.read (id, n)) i (some (u i))))), tr.dealt,
        update tr.read (id, n) (update (tr.read (id, n)) i (some (u i)))⟩), st) := by
  simp only [under, celled, if_pos (And.intro h1 h2), cellOp, lawWith_call_seq, now, h3, Option.elim_some, pmf_pure, PMF.pure_map,
    PMF.pure_bind, lawWith_pure, Option.getD_some]
  rw [← h3, update_eq_self]; rfl
/-- A score changes the sent values, one attempt, and the track of one coin. -/
theorem Tie.scored {s : Sim Γ} {mk c c' tr tr' st n} {f : Party Γ.ρ → Option Score} (H : Tie U Z d a K K' L ((s, mk), (c, tr), st))
    (hc : Grown c c') (law : ∀ y, y ≠ .coin id n → tr'.law y = tr.law y) (read : ∀ y, y ≠ (id, n) → tr'.read y = tr.read y) (dealt : tr'.dealt = tr.dealt)
    (here : ∀ p ∈ L.1.1.1.pools id, ∀ q ∈ s.pools id, ShareTie U Z { s with sent := update s.sent (id, n) f } c' tr' st id p q n) :
    Tie U Z d a K K' L (({ s with sent := update s.sent (id, n) f }, mk), (c', tr'), st) :=
  { H with
    pools := fun id' => ⟨(H.pools id').1, fun p hp q hq => let P := (H.pools id').2 p hp q hq
      { P with
        shares := fun n' => by
          by_cases e : (id', n') = (id, n)
          · cases e; exact here p hp q hq
          · exact (P.shares n').frame rfl rfl rfl rfl rfl rfl (update_of_ne e ..) hc rfl (law _ fun c => e (by cases c; rfl)) (read _ e) (congrFun dealt _)
        draws := fun l hl hu b' hb m hm =>
          (P.draws l hl hu b' hb m hm).frame rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl hc rfl (law _ nofun) }⟩
    pending := fun id' b' l x hx e => let ⟨a1, a2, a3, a4⟩ := H.pending id' b' l x hx e; ⟨a1, a2, (law (.seed (id', b', l)) nofun).trans a3, a4⟩ }
/-- The real score and the simulator's score are one value. -/
theorem tie_rest {kept o ch p q u} {m : ℕ} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored v kept o) (hm : kept m = none)
    (hK : m < h.order.K) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (T : Tie U Z d a K K' L R) (hp : L.1.1.1.pools id = some p)
    (hq : R.1.1.pools id = some q) (hu : p.shares (h.order.number b m) = some u) (fit : Fit ch) :
    Coupled (fun x r => x = r.1.1 ∧ Tie U Z d a K K' L ((r.1.2, R.1.2), r.2)) 1 0
      (realScore i id h.set h.order (h.order.number b m) ch (u i) (L.1.1.1.vault i))
      (lawWith (lowHost U Z g N d a) (scoreRest U Z i id h.set h.order (h.order.number b m) ch R.1.1) R.2) := by
  obtain ⟨⟨s, mk⟩, ⟨c, tr⟩, st⟩ := R
  dsimp only at H hq ⊢
  obtain ⟨hi, q', ω, hd, zs, y, hq', a1, a2, a3, a4, a5, a6, hz, O₀, hy, a7, a8, a9⟩ := H.ready hh hs hm hK
  obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
  rw [a1.2] at hu hK ⊢
  have P := (T.pools id).2 p hp q' hq
  obtain ⟨set, ord, jn, ts, -⟩ := P.same
  have Q := H.pools id q' hq
  have O : SlotOk _ s id q' b m ω (zs m) := O₀.slots m hK
  have hiS : i ∈ q'.set \ U.1 := mem_sdiff.2 ⟨Q.size.2.2 a2, hi⟩
  have hid : q'.joined \ U.1 = q'.set \ U.1 := by
    ext l; simp only [mem_sdiff]; exact and_congr_left fun hl => ⟨fun e => Q.size.2.2 e, fun e => Q.joinedOf a4 e hl⟩
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 a4
  obtain ⟨u', hu'⟩ : ∃ u', q'.shares (q'.order.number b m) = some u' :=
    Option.ne_none_iff_exists'.1 fun e => by rw [(P.shares _).1.2 e] at hu; cases hu
  obtain ⟨b1, b2, b3⟩ := (P.shares (q'.order.number b m)).2 u hu u' hu' τ (ts.trans hτ)
  obtain ⟨E, b7, b4, b8, b5, b6⟩ := b3 ⟨i, set ▸ hiS, a6⟩
  dsimp only at b2 b7 b5 b6 b8
  rw [jn] at b1 b4 b5 b6 b8
  rw [ord] at b2 b5
  rw [← b8] at b5
  have at₀ : slotAt c id q'.order (q'.order.number b m) = some (zs m) := slotAt_of hz hK
  obtain ⟨e, he, -, -, -, c1⟩ := P.draws i (jn ▸ a2) hi b (ord ▸ a3) m (ord ▸ hK)
  rw [ord] at he c1
  obtain ⟨ω', -, r, hr, -, c2⟩ := c1 (H.view_made a5)
  obtain ⟨z₀, hz₀, c2⟩ := c2 a5
  obtain rfl : z₀ = zs m := Option.some.inj (hz₀.symm.trans at₀)
  have team : hd.team.set = q'.set := O₀.team.1
  have order : hd.team.order = q'.order := O₀.team.2.2
  have crew : ∀ P : Party Γ.ρ → Prop, (Γ.test U Z).Others hd.team i P ↔ ∀ l ∈ q'.set \ U.1, l ≠ i → P l := fun P => by rw [← team]; rfl
  have unread : ∀ l ∈ q'.set \ U.1, s.sent (id, q'.order.number b m) l = none →
      l ∈ (tr.dealt (id, q'.order.number b m)).1 ∧ tr.read (id, q'.order.number b m) l = none := fun l hl e =>
    ⟨by rw [b8]; exact (mem_sdiff.1 (hid ▸ hl)).1, by rw [b6, if_neg]; simp [e, (mem_sdiff.1 hl).2]⟩
  have grown (z' : (Γ.test U Z).Slot) (x) (e1 : z'.drawn = (zs m).drawn) (e2 : z'.scores = update (zs m).scores i (some x)) :
      Grown c (acted c.1 (place id b) m hd zs (.score i ch) z', c.2) :=
    Grown.acted _ hz ⟨fun _ _ h => e1 ▸ h, fun l y h => by rwa [e2, update_off fun e => by rw [e, a9] at h; cases h]⟩
  have old (z' : (Γ.test U Z).Slot) (x : ℤ × Bool) (e2 : z'.scores = update (zs m).scores i (some x)) (l) (o : Score)
      (e : update (s.sent (id, q'.order.number b m)) i (some (u i + x.1)) l = some o) : ∃ y ∈ z'.scores l, o = u l + (y.1 : ℤ) := by
    rw [e2]
    by_cases c : l = i
    · subst c; rw [update_self] at e; cases e; exact ⟨x, update_on, rfl⟩
    · rw [update_of_ne c] at e
      obtain ⟨z₁, h₁, e⟩ := b2 l o e
      obtain rfl : z₁ = zs m := Option.some.inj (h₁.symm.trans at₀)
      rwa [update_off c]
  have left : realScore i id h.set q'.order (q'.order.number b m) ch (u i) (L.1.1.1.vault i) =
      (scored q'.order.line (Γ.Δ.rest d q'.set i) e.1.κ r.1.2 ch).bind fun x : ℤ => .pure (u i + x) := by
    simp only [realScore, Option.mem_def.1 he, Option.mem_def.1 hr, (T.keys i).1, rest_heldBy, a1.1]; rfl
  rw [left, a1.1, scoreRest_number U Z hK, low, lawWith_call_seq, low_score U Z g N d a c tr st hz (order ▸ hK) ⟨a7, a8, fit⟩ c2, PMF.bind_bind]
  simp only [PMF.bind_map, team, order]
  refine coupled_same _ fun x _ => ?_
  simp only [comp_apply]
  generalize decide (¬ e.1.Proves q'.order.line ((ω' i).at m) ch r.1.1 x) = β
  split_ifs with ot
  · rw [now_coin b5 ⟨i, unread i hiS a6⟩ b7]
    simp only [PMF.pure_map, PMF.pure_bind, Option.elim_some, pure_bind, lawWith_pure, hq]
    have key : ((opens hd.team (marked (zs m) i ch (x, β)) E.1 : ℤ) : Score) - knownPart U q' (q'.order.number b m) -
        ∑ l ∈ q'.set \ U.1, (s.sent (id, q'.order.number b m) l).getD 0 = u i + x := by
      have k1 : ∑ l ∈ (q'.set \ U.1).erase i, (s.sent (id, q'.order.number b m) l).getD 0 = ∑ l ∈ (q'.set \ U.1).erase i, u l +
          ∑ l ∈ (q'.set \ U.1).erase i, ((((marked (zs m) i ch (x, β)).scores l).elim 0 (·.1) : ℤ) : Score) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ((O.scored l).1.1 ((crew _).1 ot l (mem_of_mem_erase hl) (ne_of_mem_erase hl)))
        obtain ⟨y, hy, e⟩ := old (marked (zs m) i ch (x, β)) _ rfl l o (by rwa [update_of_ne (ne_of_mem_erase hl)])
        rw [ho, Option.mem_def.1 hy, e]; rfl
      have k2 : ((marked (zs m) i ch (x, β)).scores i).elim 0 (·.1) = x := by simp only [update_on]; rfl
      have k3 : knownPart U q' (q'.order.number b m) = τ.due (q'.order.number b m) + ∑ l ∈ q'.joined ∩ U.1, u l := by
        rw [knownPart, hτ]
        exact congrArg _ (sum_congr rfl fun l hl => by rw [Pool.part, if_pos (mem_inter.1 hl).1, hu']; exact b1 l hl)
      rw [opens, team, Int.cast_add, Int.cast_sum, k3, sub_eq_iff_eq_add.1 b4.symm, ← sum_inter_add_sum_sdiff q'.joined U.1 u, hid,
        ← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hiS, k1, k2, a6]
      simp only [Option.getD_none]; ring
    refine Coupled.pure ⟨key.symm, ?_⟩
    simp only [Cell.toCoin, key]
    refine T.scored (grown _ (x, β) rfl rfl) (fun y e => update_of_ne e ..) (fun _ _ => rfl) rfl fun p' hp' q'' hq'' => ?_
    obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
    obtain rfl : q'' = q' := Option.some.inj (hq''.symm.trans hq)
    refine ⟨(P.shares _).1, fun u₁ h₁ u₂ h₂ τ₁ h₃ => ?_⟩
    obtain rfl : u₁ = u := Option.some.inj (h₁.symm.trans hu)
    obtain rfl : u₂ = u' := Option.some.inj (h₂.symm.trans hu')
    simp only [update_self, set, ord, jn]
    refine ⟨b1, fun l o e => ⟨_, slotAt_at hK, old _ (x, β) rfl l o e⟩, fun ⟨l, hl, e⟩ => absurd e ?_⟩
    by_cases c : l = i
    · subst c; simp
    · rw [update_of_ne c]; exact (O.scored l).1.1 ((crew _).1 ot l hl c)
  · obtain ⟨l, hl, ne, hs⟩ : ∃ l ∈ q'.set \ U.1, l ≠ i ∧ (zs m).scored l = none := by
      by_contra! c; exact ot ((crew _).2 c)
    have un := unread l hl (by_contra fun e => (O.scored l).1.2 e hs)
    simp only [PMF.pure_bind, Option.elim_none, low, lawWith_call_seq]
    rw [now_hide b5 ⟨(unread i hiS a6).1, (unread i hiS a6).2, l, un.1, ne, un.2⟩ b7, slotAt_at hK]
    simp only [PMF.pure_bind, lawWith_pure, update_on, Option.bind_some, Option.elim_some]
    refine Coupled.pure ⟨rfl, T.scored (grown _ (x, β) rfl rfl) (fun y e => update_of_ne e ..) (fun y e => update_of_ne e ..) rfl
      fun p' hp' q'' hq'' => ?_⟩
    obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
    obtain rfl : q'' = q' := Option.some.inj (hq''.symm.trans hq)
    refine ⟨(P.shares _).1, fun u₁ h₁ u₂ h₂ τ₁ h₃ => ?_⟩
    obtain rfl : u₁ = u := Option.some.inj (h₁.symm.trans hu)
    obtain rfl : u₂ = u' := Option.some.inj (h₂.symm.trans hu')
    obtain rfl : τ₁ = τ := Option.some.inj (h₃.symm.trans (ts.trans hτ))
    simp only [update_self, set, ord, jn]
    refine ⟨b1, fun l o e => ⟨_, slotAt_at hK, old _ (x, β) rfl l o e⟩, fun _ => ⟨E, b7, b4, b8, by rw [b8], fun l => ?_⟩⟩
    by_cases c : l = i
    · subst c; simp
    · rw [update_of_ne c, update_of_ne c, b6]

/-! ## The operation and the loop -/
theorem tie_score (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {kept o ch} {m : ℕ} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored v kept o)
    (hm : kept m = none) (hK : m < h.order.K) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (T : Tie U Z d a K K' L R) (fit : Fit ch) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tie U Z d a K K' r.2 r'.2) 1 0 (leftOp U j g d a i (.score id h.set h.order (h.order.number b m) ch) L)
      (nowOp U Z j g N d a K i (.score id h.set h.order (h.order.number b m) ch) R) := by
  obtain ⟨-, q, -, -, -, -, hq, a0, a1, a2, a3, -⟩ := H.ready hh hs hm hK
  have lt : h.order.number b m < q.order.size := by rw [a0.2]; exact q.order.number_lt a2 (a0.2 ▸ hK)
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 a3
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hq] using (T.pools id).1.1 e
  obtain ⟨-, s2, s3, s4, -⟩ := ((T.pools id).2 p hp q hq).same
  rw [now_score U Z j g N d a K hq hτ ⟨a1, lt⟩, left_score U j g d a hp (s4.trans hτ) ⟨s3 ▸ a1, s2 ▸ lt⟩]
  refine coupled_bind (coupled_left (coupled_right (T.shareCell H hT hp hq (s4.trans hτ)) (H.shareCell hT hq a3 lt q τ)) fun _ => mem_cell)
    fun r r' ⟨⟨⟨_, e2, T'⟩, _, e3, H', _⟩, e4⟩ => ?_
  rw [e2]
  exact Coupled.map (tie_rest hh hs hm hK (R := R.put id _ r'.2) (e3 ▸ H') T' left_put_mem put_mem e4 fit)
theorem tie_pass (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {D m} (hm : D m = none) (H : Sane U Z j g N (keyOf d a).pub (partly t i id b h v D) R.1.1 R.2.1.1)
    (T : Tie U Z d a K K' L R) : Coupled (fun r r' => r.1 = r'.1 ∧ Tie U Z d a K K' r.2 r'.2) 1 0
      (lawWith (leftOp U j g d a i) (scorePass id b picks h.set h.order m) L) (lawWith (nowOp U Z j g N d a K i) (scorePass id b picks h.set h.order m) R) := by
  rw [law_pass (now_hash U Z j g N d a K i · R), law_pass (left_hash U j g d a i · L)]
  split_ifs with fit
  · exact Coupled.map ((tie_score hT restage_at (update_self ..) ((padWith_fin ..).trans (by simp [hm])) m.2 H T fit).mono
      (fun r r' e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
  · exact Coupled.pure ⟨rfl, T⟩

theorem tieAt5 : TieAt 5 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, picks, rfl⟩ := kind_five hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi _ H T => ?_
  have keepL := fun x => halted_left U Z j g d a K' (.act i x)
  have keepR := fun x => halted_right U Z j g N d a K K' (.act i x)
  simp only [control]
  split
  · rename_i h hh
    split
    · rename_i v hs
      exact coupled_seq keepL keepR (I := fun _ L R => Tie U Z d a K K' L R) (J := fun _ L R => Tie U Z d a K K' L R)
        ((coupled_loop keepL keepR (scorePass id b picks h.set h.order)
          (fun D L R => Tie U Z d a K K' L R ∧ Sane U Z j g N (keyOf d a).pub (partly t i id b h v D) R.1.1 R.2.1.1)
          (fun m D L R hm H => (coupled_right (tie_pass (rows_T hρ) hm H.2 H.1) (sane_pass (rows_T hρ) hm H.2)).mono
            (fun r r' e => .inr ⟨e.1.1, e.1.2, e.1.1 ▸ e.2⟩) le_rfl le_rfl) ⟨T, partly_none ▸ H.scoring hh hs⟩).mono
          (fun _ _ e => e.imp_right fun e => ⟨e.1, e.2.1⟩) le_rfl le_rfl) fun r L R H => Coupled.pure (.inr ⟨rfl, H⟩)
    · exact Coupled.pure (.inr ⟨rfl, T⟩)
  · exact Coupled.pure (.inr ⟨rfl, T⟩)

end Glaze.Game.Joined.Sess
