import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Groups.Proof.Session.StepsCheck
-- A copy of `Ml87.Glaze.Joined.Proof.Session.StepsTie` for keys on small groups.
/-! # Sessions: typed oracles and changes of one pool keep the tie -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L L' : LeftSt Γ} {R R' : NowSt U Z} {id : Sid}
  {p p' q q' : Pool Γ} {i : Party Γ.ρ}

/-! ## Typed oracles -/
theorem table_stays {T : Table Γ} {z : Ora Γ} {v : z.Ans} (hz : T z = none ∨ T z = some v) {y w} (h : T y = some w) :
    update T z (some v) y = some w := hz.elim (table_keeps v · y w h) fun e => by rwa [← e, update_eq_self]
theorem touched_update {T : Table Γ} {z : Ora Γ} {v : z.Ans} {b sd} : Touched (update T z (some v)) id i b sd ↔
    Touched T id i b sd ∨ .padCommit id i b sd = z ∨ ∃ n, .cellPad id i b sd n = z := by
  have e (y : Ora Γ) : update T z (some v) y ≠ none ↔ T y ≠ none ∨ y = z := by
    by_cases c : y = z
    · subst c; simp
    · simp [c]
  simp only [Touched, e, exists_or]; tauto
theorem Tie.hidden_key (T : Tie U Z d a K K' L R) {l} (hi : i ∉ U.1) (hl : l ∉ U.1) :
    (L.1.1.1.vault i).pair l = K' (min i l) (max i l) := by
  rw [(T.keys i).2]
  exact if_pos ⟨by rcases min_choice i l with e | e <;> rwa [e], by rcases max_choice i l with e | e <;> rwa [e]⟩
theorem Tie.secret_mask (T : Tie U Z d a K K' L R) {l} (lt : i < l) (hi : i ∉ U.1) (hl : l ∉ U.1) (lab) :
    Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view (.mask (K' i l) lab) :=
  ⟨i, l, hi, hl, lt.ne, by rw [T.hidden_key hi hl, min_eq_left lt.le, max_eq_right lt.le]⟩
theorem digest_of_out {z : Ora Γ} {w v} (h : out z w = some v) : Digest z := by cases z <;> first | trivial | cases h
theorem digest_of_holds {z : Ora Γ} {v} (h : Holds z v) : Digest z := by cases z <;> first | trivial | exact h
/-- Both sides know the same strings. -/
theorem Tie.known (T : Tie U Z d a K K' L R) {v} : Known L.1.1.2.seen L.1.1.2.cm v ↔ Known R.1.1.table (commits R.1.1) v := by
  rw [Known, Known, T.ghosts.2.2]
  refine or_congr_left (exists₂_congr fun z w => and_congr_left fun h => ?_)
  rw [T.seen.1 z (h.elim digest_of_out digest_of_holds)]
/-- One call of a typed oracle under the two hosts. -/
theorem Tie.ora (T : Tie U Z d a K K' L R) (z : Ora Γ) : Coupled (After U Z j d a K K') 1 0
    ((tabled g (.inr z) L.2).map fun r => (r.1, ((L.1.1.1, L.1.1.2.asked U L.1.1.1 z r.1), L.1.2), r.2))
    ((tabled g (.inr z) R.1.1.table).map fun r => (r.1, ({ R.1.1 with table := r.2 }, R.1.2.note R.1.1 { R.1.1 with table := r.2 } (.ora z) r.1), R.2)) := by
  refine Coupled.map ?_
  by_cases sec : Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view z
  · refine coupled_of_supports fun r _ r' hr' => .inl ⟨.hit, by simp [Watch.asked, Watch.halt, T.stop.1, sec], .inr ?_⟩
    obtain ⟨_, -, -, -, e⟩ := right_support (tabled_same g (T := R.1.1.table) (y := z) rfl) r' hr'
    have set : r'.2 z ≠ none := by rw [e]; simp
    cases z with
    | content | padsListed | sumLeaf | sumTree | bound | label => exact sec.elim
    | mask key lab =>
      obtain ⟨i, l, hi, hl, ne, rfl⟩ := sec
      rw [T.hidden_key hi hl] at set
      exact .inr ⟨min i l, max i l, lab, min_lt_max.2 ne, by rcases min_choice i l with e | e <;> rwa [e],
        by rcases max_choice i l with e | e <;> rwa [e], set⟩
    | padCommit id i b sd | cellPad id i b sd n =>
      obtain ⟨-, h1, h2, rfl⟩ := sec
      rw [T.ghosts.2.2] at h1; rw [T.ghosts.2.1] at h2
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (show R.1.1.made (id, b, i) ≠ none by simpa using h1)
      obtain ⟨-, h3, h4, -⟩ := T.pending id b i x hx h2
      exact .inl ⟨id, b, i, _, hx ▸ Option.some_ne_none x, h3, h4, by first | exact .inl set | exact .inr ⟨_, set⟩⟩
  have e : R.1.1.table z = L.2 z := (T.table z).trans (if_neg sec)
  refine (tabled_same g e).mono (fun ⟨v, T₁⟩ ⟨v', T₂⟩ ⟨h1, h2, h3, h4⟩ => ?_) le_rfl le_rfl
  dsimp only at h1 h2 h3 h4; subst h1 h3 h4
  by_cases cl : L.1.1.2.seen z = none ∧ Clash L.1.1.2.seen L.1.1.2.cm z v
  · exact .inl ⟨.coll, by simp [Watch.asked, Watch.halt, T.stop.1, sec, cl], trivial⟩
  have up (y : Ora Γ) (h : L.1.1.2.seen y = R.1.1.table y) : update L.1.1.2.seen z (some v) y = update R.1.1.table z (some v) y := by
    by_cases c : y = z
    · subst c; simp
    · simpa [c] using h
  have e' : R.1.1.table z = none ∨ R.1.1.table z = some v := e ▸ h2
  refine .inr ⟨rfl, ⟨by simp [Watch.asked, Watch.halt, T.stop.1, sec, cl], fun c => c.elim (·.elim (T.stop.2 ∘ .inl) fun c => cl ?_) (T.stop.2 ∘ .inr)⟩, T.lone,
    T.ghosts, fun y => ?_, ⟨fun y hy => up _ (T.seen.1 y hy), fun id i b sd => ?_⟩, T.keys,
    fun id => ⟨(T.pools id).1, fun p hp q hq => let h := (T.pools id).2 p hp q hq; ⟨h.same, h.entries, h.proved, h.shares, h.draws⟩⟩,
    fun id b i x hx hv => ?_, fun i l lab lt hi hl h => T.masks i l lab lt hi hl ?_, fun lab l y hy => ?_⟩
  · obtain ⟨c1, x, hx, c2⟩ := c
    exact ⟨(T.seen.1 z (digest_of_out hx)).trans c1, x, hx, T.known.2 c2⟩
  · show update R.1.1.table z (some v) y = if Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view y then none else update L.2 z (some v) y
    by_cases c : y = z
    · subst c; rw [if_neg sec, update_on, update_on]
    · rw [update_off c, update_off c]; exact T.table y
  · exact touched_update.trans ((or_congr_left (T.seen.2 ..)).trans touched_update.symm)
  · obtain ⟨h3, h4, h5, h6⟩ := T.pending id b i x hx hv
    obtain ⟨q, hq, h6, h7, h8⟩ := h6
    refine ⟨table_stays h2 h3, h4, h5, q, hq, fun n hn => let ⟨r, hr, e⟩ := h6 n hn; ⟨r, hr, table_stays h2 e⟩,
      fun n hn => (update_off fun c => sec ?_).trans (h7 n hn), h8⟩
    subst c
    exact ⟨h8, by rw [T.ghosts.2.2]; simp [show R.1.1.made (id, b, i) = some x from hx], T.ghosts.2.1 ▸ hv, rfl⟩
  · have ne : .mask (K' i l) lab ≠ z := fun c => sec (c ▸ T.secret_mask lt hi hl lab)
    exact fun e => h ((update_off ne).trans e)
  · obtain ⟨id, n, ct, x, o, ℓ, os, ls, q, hq, h1, h3, r, hr, m, h4, h5⟩ := T.bare lab l y hy
    exact ⟨id, n, ct, x, o, ℓ, os, ls, q, hq, table_stays e' h1, h3, r, hr, m, fun l' hl' => table_stays h2 (h4 l' hl'), h5⟩
theorem tie_ora (T : Tie U Z d a K K' L R) (z : Ora Γ) :
    Coupled (After U Z j d a K K') 1 0 (leftHost U g d a j (.ora z) L) (nowHost U Z g N d a j K (.ora z) R) := by
  convert T.ora (j := j) (g := g) z using 1
  · simp only [leftHost, under, reading, watched, real, bind_pure_comp, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [nowHost, under, mid, midBare, lawWith_map, sim_ora g, PMF.map_comp]; rfl
/-! ## Frames -/
theorem PoolTie.frame {L L' : Real Γ} {s s' : Sim Γ} {c c' : Core U Z} {tr tr' st st'} (h : PoolTie U Z d a L s c tr st id p q)
    (vault : ∀ i n, (L'.vault i).listed (id, n) = (L.vault i).listed (id, n) ∧ (L'.vault i).drawn (id, n) = (L.vault i).drawn (id, n))
    (made : s'.made = s.made) (view : s'.view = s.view) (sent : s'.sent = s.sent) (hc : Grown c c')
    (draw : ∀ n i, st' (.draw id n i) = st (.draw id n i) ∧ tr'.law (.draw id n i) = tr.law (.draw id n i))
    (coin : ∀ n, st' (.coin id n) = st (.coin id n) ∧ tr'.law (.coin id n) = tr.law (.coin id n) ∧ tr'.read (id, n) = tr.read (id, n) ∧ tr'.dealt (id, n) = tr.dealt (id, n)) :
    PoolTie U Z d a L' s' c' tr' st' id p q :=
  ⟨h.same, h.entries, h.proved, fun n => (h.shares n).frame rfl rfl rfl rfl rfl rfl (congrFun sent _) hc (coin n).1 (coin n).2.1 (coin n).2.2.1 (coin n).2.2.2,
    fun i hi hu b hb n hn => (h.draws i hi hu b hb n hn).frame rfl rfl rfl (fun _ h => h) (vault ..).1 (vault ..).2 (congrFun made _)
      (congrFun view _) hc (draw ..).1 (draw ..).2⟩
/-- A move on the pool `id` alone, which reads no oracle. -/
theorem Tie.repool (T : Tie U Z d a K K' L R) {V : Party Γ.ρ → Vault Γ} {u : LowSt U Z}
    (vault : ∀ i, ∃ x, V i = { L.1.1.1.vault i with listed := x } ∧ ∀ y : Sid × ℕ, y.1 ≠ id → x y = (L.1.1.1.vault i).listed y) (hc : Grown R.2.1.1 u.1.1)
    (cells : ∀ x : Name Γ, (∀ n, x ≠ .coin id n) → (∀ n i, x ≠ .draw id n i) → u.2 x = R.2.2 x ∧ u.1.2.law x = R.2.1.2.law x)
    (read : ∀ id' ≠ id, ∀ n, u.1.2.read (id', n) = R.2.1.2.read (id', n) ∧ u.1.2.dealt (id', n) = R.2.1.2.dealt (id', n))
    (tie : PoolTie U Z d a ⟨V, update L.1.1.1.pools id (some p')⟩ (R.1.1.put id q') u.1.1 u.1.2 u.2 id p' q')
    (after : ∀ q ∈ R.1.1.pools id, q'.set = q.set ∧ q'.order = q.order ∧ ∀ x, q.proved x ≠ none → q'.proved x ≠ none) :
    Tie U Z d a K K' (((⟨V, update L.1.1.1.pools id (some p')⟩, L.1.1.2), L.1.2), L.2) ((R.1.1.put id q', R.1.2), u) := by
  choose x hx off using vault
  obtain rfl : V = _ := funext hx
  refine ⟨T.stop, T.lone, T.ghosts, T.table, T.seen, T.keys, fun id' => ?_, fun id' b i y hy hv => ?_, T.masks, fun lab l z hz => ?_⟩
  · by_cases e : id' = id
    · subst e
      refine ⟨by simp, fun p hp q hq => ?_⟩
      obtain rfl : p' = p := by simpa using hp
      obtain rfl : q' = q := by simpa using hq
      exact tie
    · refine ⟨by simpa [e] using (T.pools id').1, fun p hp q hq => ?_⟩
      have ne {n} : (∀ m, Name.coin (Γ := Γ) id' n ≠ .coin id m) ∧ ∀ i m l, Name.draw (Γ := Γ) id' n i ≠ .draw id m l :=
        ⟨fun _ c => e (by cases c; rfl), fun _ _ _ c => e (by cases c; rfl)⟩
      exact ((T.pools id').2 p ((update_off e).symm.trans hp) q ((update_off e).symm.trans hq)).frame (fun i n => ⟨off i _ e, rfl⟩)
        rfl rfl rfl hc (fun n i => cells (.draw id' n i) nofun (ne.2 i))
        fun n => ⟨(cells (.coin id' n) ne.1 nofun).1, (cells (.coin id' n) ne.1 nofun).2, read _ e n⟩
  · obtain ⟨h1, h2, h3, q, hq, h4⟩ := T.pending id' b i y hy hv
    have := cells (.seed (id', b, i)) nofun nofun
    refine ⟨h1, this.1.trans h2, this.2.trans h3, ?_⟩
    by_cases e : id' = id
    · subst e; exact ⟨q', update_on, (after q hq).2.1 ▸ h4⟩
    · exact ⟨q, (update_off e).trans hq, h4⟩
  · obtain ⟨id', n, ct, y, o, ℓ, os, ls, q, hq, h1, h2, h3⟩ := T.bare lab l z hz
    by_cases e : id' = id
    · subst e
      obtain ⟨e1, e2, e3⟩ := after q hq
      exact ⟨id', n, ct, y, o, ℓ, os, ls, q', update_on, e2 ▸ h1, e3 _ h2, e1 ▸ h3⟩
    · exact ⟨id', n, ct, y, o, ℓ, os, ls, q, (update_off e).trans hq, h1, h2, h3⟩
/-- The two states with new values for one pool. -/
abbrev LeftSt.put (L : LeftSt Γ) (id : Sid) (p : Pool Γ) : LeftSt Γ :=
  (((⟨L.1.1.1.vault, update L.1.1.1.pools id (some p)⟩, L.1.1.2), L.1.2), L.2)
abbrev NowSt.put (R : NowSt U Z) (id : Sid) (q : Pool Γ) (u : LowSt U Z) : NowSt U Z := ((R.1.1.put id q, R.1.2), u)
theorem left_put_same (hp : p ∈ L.1.1.1.pools id) : L.put id p = L := by
  rw [LeftSt.put, ← show L.1.1.1.pools id = some p from hp, update_eq_self]
theorem left_put_put : (L.put id p).put id p' = L.put id p' := by simp only [LeftSt.put, update_idem]
theorem now_put_put {u u'} : (R.put id q u).put id q' u' = R.put id q' u' := by simp only [NowSt.put, put_put]
theorem left_put_mem : p ∈ (L.put id p).1.1.1.pools id := update_on
/-- New values for the parts of a pool that the cells do not read. -/
theorem Tie.plain (T : Tie U Z d a K K' L R) (hp : p ∈ L.1.1.1.pools id) (hq : q ∈ R.1.1.pools id) {c'} (hc : Grown R.2.1.1 c')
    (same : p'.set = q'.set ∧ p'.order = q'.order ∧ p'.joined = q'.joined ∧ p'.tossed = q'.tossed ∧ p'.spins = q'.spins ∧ p'.links = q'.links)
    (old : p'.set = p.set ∧ p'.order = p.order ∧ p'.shares = p.shares ∧ q'.shares = q.shares)
    (dealt : ∀ n, p.shares n ≠ none → p'.joined = p.joined ∧ p'.tossed = p.tossed)
    (entries : ∀ l, (l ∈ U.1 → p'.entries l = q'.entries l) ∧ (p'.entries l = none ↔ q'.entries l = none))
    (proved : ∀ x : Claimed Γ, (x.who ∈ U.1 → p'.proved x = q'.proved x) ∧ (p'.proved x = none ↔ q'.proved x = none))
    (hidden : ∀ l ∉ U.1, (l ∈ p'.joined → l ∈ p.joined) ∧ p'.entries l = p.entries l)
    (spins : ∀ n w, q.spins n = some w → q'.spins n = some w) (kept : ∀ x, q.proved x ≠ none → q'.proved x ≠ none) :
    Tie U Z d a K K' (L.put id p') (R.put id q' ((c', R.2.1.2), R.2.2)) := by
  have h := (T.pools id).2 p hp q hq
  refine T.repool (fun i => ⟨_, rfl, fun _ _ => rfl⟩) hc (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    ⟨same, entries, proved, fun n => ?_, fun i hi hu b hb n hn => (h.draws i ((hidden i hu).1 hi) hu b (old.2.1 ▸ hb) n (old.2.1 ▸ hn)).frame old.1 old.2.1 (hidden i hu).2
        (spins _) rfl rfl rfl rfl hc rfl rfl⟩
    fun q₀ h₀ => Option.mem_unique hq h₀ ▸ ⟨by rw [← same.1, old.1, h.same.1], by rw [← same.2.1, old.2.1, h.same.2.1], kept⟩
  by_cases e : p.shares n = none
  · exact ⟨by rw [old.2.2.1, old.2.2.2]; exact (h.shares n).1, fun u hu => by rw [old.2.2.1, e] at hu; cases hu⟩
  · exact (h.shares n).frame old.1 old.2.1 (dealt n e).1 (dealt n e).2 (congrFun old.2.2.1 n) (congrFun old.2.2.2 n) rfl hc rfl rfl rfl rfl
/-- Both sides name the same pool, or make the same new one. -/
theorem Tie.poolFor (T : Tie U Z d a K K' L R) (x : Ask Γ) : poolFor L.1.1.1.pools x = none ∧ poolFor R.1.1.pools x = none ∨
    ∃ p ∈ poolFor L.1.1.1.pools x, ∃ q ∈ poolFor R.1.1.pools x, Tie U Z d a K K' (L.put x.pool p) (R.put x.pool q R.2) := by
  have old : (∃ p ∈ L.1.1.1.pools x.pool, ∃ q ∈ R.1.1.pools x.pool, Tie U Z d a K K' (L.put x.pool p) (R.put x.pool q R.2)) ∨
      L.1.1.1.pools x.pool = none ∧ R.1.1.pools x.pool = none := by
    cases hp : L.1.1.1.pools x.pool
    · exact .inr ⟨rfl, (T.pools _).1.1 hp⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by rw [(T.pools _).1.2 e] at hp; cases hp
    exact .inl ⟨_, rfl, q, hq, by rw [left_put_same hp, NowSt.put, put_same hq]; exact T⟩
  cases x
  case join id S B =>
    rcases old with ⟨p, hp, q, hq, h⟩ | ⟨hp, hq⟩
    · exact .inr ⟨p, by simp [Joined.poolFor, show L.1.1.1.pools id = some p from hp], q,
        by simp [Joined.poolFor, show R.1.1.pools id = some q from hq], h⟩
    simp only [Joined.poolFor, show L.1.1.1.pools id = none from hp, show R.1.1.pools id = none from hq, Option.none_or]
    split_ifs
    · refine .inr ⟨_, rfl, _, rfl, T.repool (fun i => ⟨_, rfl, fun _ _ => rfl⟩) (.refl _) (fun _ _ _ => ⟨rfl, rfl⟩)
        (fun _ _ _ => ⟨rfl, rfl⟩) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨fun _ => rfl, Iff.rfl⟩, fun _ => ⟨fun _ => rfl, Iff.rfl⟩,
          fun _ => ⟨Iff.rfl, nofun⟩, nofun⟩ fun q e => by rw [hq] at e; cases e⟩
    · exact .inl ⟨rfl, rfl⟩
  all_goals exact old.symm

end Glaze.Game.Joined.Sess
