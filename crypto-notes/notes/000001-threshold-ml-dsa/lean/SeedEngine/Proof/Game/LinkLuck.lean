import SeedEngine.Proof.Game.LinkLuckTrail
import SeedEngine.Proof.TreeList
import SeedEngine.Proof.Game.SumsSame
/-! Lucky calls of a tree. The answers of calls on opened coins that the table lacks are averaged out. Given all these answers,
the leaves, the first claim and the masks under a digest are fixed before a call of the tree reads the digest. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
namespace LinkLuck

/-- A potential that rises by at most the cost of a call in the mean is bounded by the mean of the counted costs. -/
theorem le_count {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} {n : σ → ℕ} {cost : Q → ℕ}
    {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) (hn : ∀ x s, ∀ r ∈ (h x s).support, n r.2 = n s + cost x)
    (hh : ∀ x s, mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + cost x * δ) (p : Prog Q R α) (s : σ) :
    mean (lawWith h p s) (fun r => Ψ r.2) + n s * δ ≤ Ψ s + mean (lawWith h p s) fun r => n r.2 * δ := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure, le_refl]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const, add_comm (Ψ s), ← mean_add_const]
    exact mean_mono _ fun b _ => (ih b s).trans (add_comm _ _).le
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (ENNReal.add_le_add_iff_right (a := cost x * δ) (ENNReal.mul_ne_top (by simp) hδ)).1 ?_
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) (fun r => Ψ r.2) + n r.2 * δ := by
          rw [add_assoc, ← add_mul, ← Nat.cast_add, ← mean_add_const]
          exact mean_congr _ fun r hr => by rw [hn x s r hr]
      _ ≤ mean (h x s) fun r => Ψ r.2 + mean (lawWith h (k r.1) r.2) fun r => n r.2 * δ := mean_mono _ fun r _ => ih r.1 r.2
      _ ≤ _ := by rw [mean_add, add_right_comm]; gcongr; exact hh x s

variable (G) in
/-- An answer for each call on an opened coin. -/
abbrev Openings := G.Dg × Bool × G.K.Λ → G.Expansion × G.Tail

/-- The answers of the table, and those of a full list where it has none. -/
def filled (T : Tb G) (ω : Openings G) : Openings G := fun k => (T (.coin k.1 k.2.1 k.2.2)).getD (ω k)

/-- The mask of a part. -/
def mask (W : G.World) (j : G.H) (i : ℕ) : G.K.Λ × G.K.Λ :=
  if h : i < parts G.deep then Program.partMask j ⟨i, h⟩ none W else 0

/-- After some parts, the claims so far hold and the claimed value is true. -/
def Fine (P : G.Program) (W : G.World) (v : G.Seen) (j : G.H) (p : ℕ → G.K.Λ × G.K.Λ) (z : ℕ → G.K.Λ) (i : ℕ) : Prop :=
  TreeAt.Holds (P.order j) (P.leaves j none W v) (P.layers j) (P.goal j v) (fun k => mask W j k + p k) z i

/-- The coin `a` is lucky at the call for part `i` of a list. -/
def Ready (X : G.Profile) (s : Tape G) (c : Openings G) (g : G.Dg) (j : G.H) (i : ℕ) (h : G.Dg) (b : G.K.Λ × G.K.Λ)
    (a : G.K.Λ) : Prop :=
  ∃ t x y rid car v p z, s.marked = some t ∧ ¬ s.early x ∧ Bears X s.tab t x y rid car ∧ Trail X s.tab y.prog rid v ∧
    v.len = y.prog.tied + 3 ∧ v.now = g ∧ j ∈ y.prog.dealers ∧
    y.prog.lam v.seen = (y.prog.expand false (c (rid, false, y.prog.reply v.seen (.coin false)))).1 ∧
    y.prog.chi v.seen = (y.prog.expand true (c (rid, true, y.prog.reply v.seen (.coin true)))).2 ∧
    Grown s.tab g j p i h z ∧ p i = b ∧ i < parts (y.prog.layers j) ∧
    ¬ Fine y.prog (values t y.prog rid car) v.seen j p z i ∧ Fine y.prog (values t y.prog rid car) v.seen j p (update z i a) (i + 1)

/-- A call of a tree got a lucky coin. -/
def Lucked (X : G.Profile) (s : Tape G) (c : Openings G) : Prop :=
  ¬ s.bad ∧ Distinct s.tab ∧ ∃ g j i h b, ∃ a : G.Dg × G.K.Λ, s.tab (.link g j (i + 1) h b) = some a ∧ Ready X s c g j i h b a.2

/-- The chance of a lucky call, over the open answers on coins. -/
def pot (X : G.Profile) (s : Tape G) : ℝ≥0∞ := mean (unif (Openings G)) fun ω => ind (Lucked X s (filled s.tab ω))

/-- Leaves and the first claim read the replies before the list and the two expansions. -/
theorem leaves_congr {P : G.Program} {u u' : G.Seen} (he : ∀ r ≤ P.tied + 3, (u.step r).e = (u'.step r).e)
    (hl : P.lam u = P.lam u') (hc : P.chi u = P.chi u') (j : G.H) (W : G.World) :
    P.leaves j none W u = P.leaves j none W u' ∧ P.goal j u = P.goal j u' := by
  have r : ∀ x, P.when x ≤ P.tied + 3 → P.reply u x = P.reply u' x := fun x h => congrFun (he _ h) x
  have b : P.before (P.tied + 1) (P.replies u) = P.before (P.tied + 1) (P.replies u') := funext fun p => by
    unfold Program.before
    split_ifs with h
    · refine r (.prog p) ?_
      simp only [Program.when]
      split <;> omega
    · rfl
  have r1 : ∀ t i, P.reply u (.nbit j t i) = P.reply u' (.nbit j t i) := fun t i => r _ (by
    simp only [Program.when]; split_ifs <;> omega)
  have r2 : ∀ t i, P.reply u (.kbit j t i) = P.reply u' (.kbit j t i) := fun t i => r _ (by
    simp only [Program.when]; split_ifs <;> omega)
  have r3 : ∀ t, P.reply u (.note j t) = P.reply u' (.note j t) := fun t => r _ (by
    simp only [Program.when]; split_ifs <;> omega)
  refine ⟨funext fun x => ?_, by simp only [Program.goal, hc, r3]⟩
  unfold Program.leaves
  congr 2
  funext l
  cases l <;> simp only [Program.eta, Program.leafBit, Program.hatted, hl, hc, b, r1, r2]

/-- At most two coins are lucky at a call. -/
theorem ready_le (ok : G.Ok) (hX : X.Ok M) {s : Tape G} (hT : Distinct s.tab) (c : Openings G) (g j i h b) :
    mean (unif G.K.Λ) (fun a => ind (Ready X s c g j i h b a)) ≤ 2 / Fintype.card G.K.Λ := by
  by_cases e : ∃ a, Ready X s c g j i h b a
  swap
  · exact (mean_le _ fun a _ => (ind_neg fun k => e ⟨a, k⟩).le).trans zero_le
  obtain ⟨-, t, x, y, rid, car, v, p, z, a1, -, a2, a3, a4, a5, -, a6, a7, a8, a9, a10, a11, -⟩ := e
  haveI := ok.char
  haveI := ok.field.isDomain
  refine le_trans (mean_ind_mono _ fun a _ k => ?_) (by exact_mod_cast mean_unif_set _ 2 (TreeAt.holds_encard a10 a11))
  obtain ⟨t', x', y', rid', car', v', p', z', b1, -, b2, b3, b4, b5, -, b6, b7, b8, b9, -, -, b12⟩ := k
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  have n := a5.trans b5.symm
  obtain ⟨rfl, m⟩ := a3.unique hT b3 (a3.len_eq hT b3 (by omega) (by omega) n) n
  obtain ⟨rfl, rfl, rfl⟩ := a2.unique hX hT b2 rfl
  obtain ⟨q, rfl⟩ := grown_unique hT a8 b8 rfl
  have r : y.prog.reply v.seen = y.prog.reply v'.seen := funext fun x => congrFun (step_e (m rfl) _) x
  obtain ⟨l1, l2⟩ := leaves_congr (fun r _ => step_e (m rfl) r) (by rw [a6, b6, r]) (by rw [a7, b7, r]) j
    (values t y.prog rid car)
  rw [Fine, ← l1, ← l2] at b12
  refine (TreeAt.holds_congr (fun k hk => ?_) fun _ _ => rfl).2 b12
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | rfl
  · rw [q k l]
  · rw [a9, b9]

/-- The state after a new answer. -/
def after (X : G.Profile) (s : Tape G) (z : G.Hash) (a : Hash.Ans G z) : Tape G :=
  { s.tick z with tab := update s.tab z (some a), bad := s.bad ∨ Clash X s.tab z a }

theorem tick_marked (s : Tape G) (z : G.Hash) : (s.tick z).marked = s.marked := by cases z <;> rfl
theorem tick_early (s : Tape G) (z : G.Hash) : (s.tick z).early = s.early := by cases z <;> rfl

/-- All that makes a coin lucky stood before the newest answer. -/
theorem lucked_after {s : Tape G} {z : G.Hash} {a : Hash.Ans G z} {c : Openings G} (h₀ : s.tab z = none)
    (h : Lucked X (after X s z a) c) : Lucked X s c ∨ Distinct s.tab ∧ ∃ g j i h b, ∃ a' : G.Dg × G.K.Λ,
      z = .link g j (i + 1) h b ∧ update s.tab z (some a) (.link g j (i + 1) h b) = some a' ∧ Ready X s c g j i h b a'.2 := by
  obtain ⟨nb, hT, g, j, i, h, b, a', e, t, x, y, rid, car, v, p, z', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  have nb : ¬ (s.bad ∨ Clash X s.tab z a) := nb
  have hb := back_update h₀ fun k => nb (.inr k)
  have hT : Distinct s.tab := Distinct.of_update h₀ hT
  have e : update s.tab z (some a) (.link g j (i + 1) h b) = some a' := e
  have k := Trail.back hb a4 ⟨_, e.trans_ne (Option.some_ne_none _), Or.inl a6⟩
  have R : Ready X s c g j i h b a'.2 := ⟨t, x, y, rid, car, v, p, z', (tick_marked s z).symm.trans a1,
    fun q => a2 ((congrFun (tick_early s z) x).mpr q), Bears.back hb a3 k.2, k.1, a5, a6, a7, a8, a9,
    grown_back hb a10 ⟨_, e.trans_ne (Option.some_ne_none _), Or.inr rfl⟩, a11⟩
  by_cases q : z = .link g j (i + 1) h b
  · exact .inr ⟨hT, g, j, i, h, b, a', q, e, R⟩
  · rw [update_of_ne (Ne.symm q)] at e
    exact .inl ⟨fun k => nb (.inl k), hT, g, j, i, h, b, a', e, R⟩

/-- The calls of trees count. -/
def cost : Low G → ℕ
  | .hash (.link ..) => 1
  | _ => 0

theorem links_step (c : Low G) (s : Tape G) : ∀ r ∈ (tape X c s).support, r.2.links = s.links + cost c := by
  intro r hr
  cases c with
  | hash z => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; cases z <;> rfl
  | salt => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
  | mark t => rw [(PMF.mem_support_pure_iff _ _).1 hr]; dsimp only; split_ifs <;> rfl
  | seen z => rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl

theorem filled_update (T : Tb G) {z : G.Hash} (a : Hash.Ans G z) (hz : ∀ r b o, z ≠ .coin r b o) :
    filled (update T z (some a)) = filled T := by
  funext ω k
  rw [filled, filled, update_of_ne (hz _ _ _).symm]

theorem filled_coin {T : Tb G} {r b o} (h₀ : T (.coin r b o) = none) (a : G.Expansion × G.Tail) (ω : Openings G) :
    filled (update T (.coin r b o) (some a)) ω = filled T (update ω (r, b, o) a) := by
  funext k
  by_cases e : k = (r, b, o)
  · subst e
    simp only [filled, update_self, h₀, Option.getD_some, Option.getD_none]
  · rw [filled, filled, update_of_ne e, update_of_ne]
    intro q
    obtain ⟨q1, q2, q3⟩ := Hash.coin.inj q
    exact e (Prod.ext q1 (Prod.ext q2 q3))

theorem pot_new (ok : G.Ok) (hX : X.Ok M) {s : Tape G} {z : G.Hash} (h₀ : s.tab z = none) :
    mean (Hash.law G z) (fun a => pot X (after X s z a)) ≤ pot X s + cost (.hash z) * (2 / Fintype.card G.K.Λ) := by
  have tb : ∀ a, (after X s z a).tab = update s.tab z (some a) := fun _ => rfl
  have old : (∀ g j i h b, z ≠ .link g j i h b) → ∀ a c, Lucked X (after X s z a) c → Lucked X s c := fun hz a c k =>
    (lucked_after h₀ k).resolve_right fun ⟨_, _, _, _, _, _, _, q, _⟩ => hz _ _ _ _ _ q
  have plain : (∀ g j i h b, z ≠ .link g j i h b) → (∀ r b o, z ≠ .coin r b o) →
      mean (Hash.law G z) (fun a => pot X (after X s z a)) ≤ pot X s := fun h1 h2 => mean_le _ fun a _ => by
    rw [pot, tb, filled_update _ _ h2]
    exact mean_ind_mono _ fun ω _ => old h1 a _
  cases z with
  | name x => exact (plain (by simp) (by simp)).trans le_self_add
  | chain r g e => exact (plain (by simp) (by simp)).trans le_self_add
  | coin r b o =>
    refine le_trans ?_ le_self_add
    rw [pot, LinkTree.mean_redraw (r, b, o), mean_comm]
    refine mean_mono _ fun a _ => mean_ind_mono _ fun ω _ k => ?_
    rw [tb, filled_coin h₀] at k
    exact old (by simp) a _ k
  | link g j n h b =>
    simp only [pot, tb, cost, Nat.cast_one, one_mul]
    rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun ω _ => ?_
    simp only [fun a => filled_update s.tab (z := .link g j n h b) a (by simp)]
    by_cases hT : Distinct s.tab
    · refine (mean_ind_mono _ (E' := fun a : G.Dg × G.K.Λ => Lucked X s (filled s.tab ω) ∨
        Ready X s (filled s.tab ω) g j (n - 1) h b a.2) fun a _ k => (lucked_after h₀ k).imp_right ?_).trans
          ((mean_ind_or_le ..).trans ?_)
      · rintro ⟨-, g', j', i, h', b', a', q, e, R⟩
        cases q
        rw [update_self, Option.some.injEq] at e
        subst e
        exact R
      · rw [mean_const]
        gcongr
        simp only [Hash.law, mean_unif_prod, mean_const]
        exact ready_le ok hX hT ..
    · exact (mean_le _ fun a _ => (ind_neg fun k => hT (Distinct.of_update h₀ k.2.1)).le).trans zero_le

theorem pot_step (ok : G.Ok) (hX : X.Ok M) (c : Low G) (s : Tape G) :
    mean (tape X c s) (fun r => pot X r.2) ≤ pot X s + cost c * (2 / Fintype.card G.K.Λ) := by
  cases c with
  | hash z =>
    rcases h₀ : s.tab z with _ | a
    · simp only [tape, ro_none _ h₀, mean_map]
      exact pot_new ok hX h₀
    · simp only [tape, ro_some _ h₀, mean_map, mean_pure]
      refine le_trans (mean_ind_mono _ fun ω _ k => ?_) le_self_add
      obtain ⟨nb, hT, g, j, i, h, b, a', e, t, x, y, rid, car, v, p, z', a1, a2, a3⟩ := k
      exact ⟨fun q => nb (.inl q), hT, g, j, i, h, b, a', e, t, x, y, rid, car, v, p, z', (tick_marked s z).symm.trans a1,
        fun q => a2 ((congrFun (tick_early s z) x).mpr q), a3⟩
  | salt =>
    simp only [tape, mean_map]
    exact (mean_le _ fun g _ => mean_ind_mono _ fun ω _ k => ⟨fun q => k.1 (.inl q), k.2⟩).trans le_self_add
  | mark t =>
    simp only [tape, mean_pure]
    split_ifs
    · exact le_self_add
    · refine (mean_le _ fun ω _ => (ind_neg ?_).le).trans zero_le
      rintro ⟨-, -, g, j, i, h, b, a', -, t, x, y, rid, car, v, p, z', -, a2, a3, -⟩
      exact a2 (a3.name.trans_ne (Option.some_ne_none _))
  | seen z => simp only [tape, mean_pure]; exact le_self_add

theorem distinct_step (c : Low G) (s : Tape G) (hs : ¬ s.bad → Distinct s.tab) :
    ∀ r ∈ (tape X c s).support, ¬ r.2.bad → Distinct r.2.tab := by
  intro r hr
  cases c with
  | hash z =>
    rcases h₀ : s.tab z with _ | a
    · simp only [tape, ro_none _ h₀, PMF.map_comp] at hr
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact fun nb => distinct_update h₀ (fun q => nb (.inr q)) (hs fun q => nb (.inl q))
    · simp only [tape, ro_some _ h₀, PMF.pure_map] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      exact fun nb => hs fun q => nb (.inl q)
  | salt => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact fun nb => hs fun q => nb (.inl q)
  | mark t => rw [(PMF.mem_support_pure_iff _ _).1 hr]; dsimp only; split_ifs <;> exact hs
  | seen z => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs

/-! ## A forged list has a lucky call -/

theorem step_upto (v : G.View) {r n : ℕ} (h : r ≤ n) : (v.upto n).seen.step r = v.seen.step r := by
  unfold Seen.step
  split_ifs with e
  · rfl
  · rw [View.upto, View.seen, View.seen, List.map_take, List.getElem?_take_of_lt (by omega)]

/-- The calls behind each step of a view. -/
theorem leads_at {T : Tb G} {P : G.Program} {rid : G.Dg} {v : G.View} (h : Leads X T P rid v) {r : ℕ} (hr : r < v.len) :
    Trail X T P rid (v.upto r) ∧
    (P.Linked → r = P.tied → ∃ b, T (.coin rid false ((v.seen.step (r + 1)).e (.coin false))) = some b ∧
      (v.seen.step (r + 1)).opened = P.expand false b) ∧
    (P.Linked → r = P.tied + 2 → ∃ b, T (.coin rid true ((v.seen.step (r + 1)).e (.coin true))) = some b ∧
      (v.seen.step (r + 1)).opened = P.expand true b) ∧
    ∀ j ∈ P.dealers, r = P.tied + 3 → ∃ h, Grown T (v.upto r).now j ((v.seen.step (r + 1)).e.part j) (parts (P.layers j)) h
      ((v.seen.step (r + 1)).z j) := by
  induction h with
  | base => exact absurd hr (Nat.not_lt_zero _)
  | @step v e m a o z k _ _ _ h4 h5 ih =>
    rw [len_snoc] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with l | rfl
    · have e1 : View.upto ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ r = v.upto r := by
        simp only [View.upto, List.take_append_of_le_length l.le]
      have e2 : (View.seen ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩).step (r + 1) =
          v.seen.step (r + 1) := by
        simp only [Seen.step, View.seen, List.map_append, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [List.getElem?_append_left (by rw [List.length_map]; exact l)]
      rw [e1, e2]
      exact ih l
    · have e1 : View.upto ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ v.len = v := by
        simp only [View.upto, View.len, List.take_left']
      have e2 : (View.seen ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩).step (v.len + 1) =
          ⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩ := by
        simp [Seen.step, View.seen, View.len]
      rw [e1, e2]
      refine ⟨trail_of_leads k, fun l q => ?_, fun l q => ?_, fun j hj q => ?_⟩
      · rwa [if_pos ⟨l, by omega⟩] at h4
      · rwa [if_neg (by omega), if_pos ⟨l, by omega⟩] at h4
      · have := h5 j
        rwa [if_pos ⟨by omega, hj⟩] at this

theorem lucked_of_has (ok : G.Ok) (hX : X.Ok M) {s : Tape G} (nb : ¬ s.bad) (hT : Distinct s.tab)
    (h : s.Has X fun P W v => ∃ j, Forged P W v j) (ω : Openings G) : Lucked X s (filled s.tab ω) := by
  obtain ⟨t, x, y, rid, car, v, a1, a2, a3, a4, a5, j, hj, a6, a7⟩ := h
  haveI := ok.char
  have a3 := bears_of_carries a3
  have sh := (hX.good x y a3.parse).1.shape
  rw [lasted, leaves_las sh none hj] at a6 a7
  have lk : y.prog.Linked := ⟨j, hj⟩
  have dp : y.prog.tied + 4 ≤ v.len := by
    have := (sh.link lk).2.1
    have := y.prog.depth_le_span.trans y.prog.span_le_last
    omega
  have deep : parts (y.prog.layers j) ≤ parts G.deep := LinkTree.parts_mono (sh.dealers j hj).2.2.1
  obtain ⟨tr, -, -, gr⟩ := leads_at a4 (r := y.prog.tied + 3) (by omega)
  obtain ⟨h, gr⟩ := gr j hj rfl
  obtain ⟨b1, c1, d1⟩ := (leads_at a4 (r := y.prog.tied) (by omega)).2.1 lk rfl
  obtain ⟨b2, c2, d2⟩ := (leads_at a4 (r := y.prog.tied + 2) (by omega)).2.2.1 lk rfl
  have hl : y.prog.lam (v.upto (y.prog.tied + 3)).seen = y.prog.lam v.seen := by
    rw [Program.lam, step_upto v (by omega)]; rfl
  have hc : y.prog.chi (v.upto (y.prog.tied + 3)).seen = y.prog.chi v.seen := by
    rw [Program.chi, step_upto v (by omega)]; rfl
  obtain ⟨l1, l2⟩ := leaves_congr (fun r hr => congrArg (·.e) (step_upto v hr)) hl hc j (values t y.prog rid car)
  have last : Fine y.prog (values t y.prog rid car) (v.upto (y.prog.tied + 3)).seen j
      ((v.seen.step (y.prog.tied + 3 + 1)).e.part j) ((v.seen.step (y.prog.tied + 3 + 1)).z j) (parts (y.prog.layers j)) := by
    rw [Fine, l1, l2, TreeAt.holds_last]
    refine (TreeAt.accepts_congr (fun k hk => ?_) fun _ _ => rfl).2 a7
    have hk' : k < parts G.deep := hk.trans_le deep
    simp only [mask, Msg.part, Program.partWire, dif_pos hk', Program.reply, Program.when, hj, hk, and_self, if_true]
    rfl
  have first : ¬ Fine y.prog (values t y.prog rid car) (v.upto (y.prog.tied + 3)).seen j
      ((v.seen.step (y.prog.tied + 3 + 1)).e.part j) ((v.seen.step (y.prog.tied + 3 + 1)).z j) 0 := by
    rw [Fine, l1, l2, TreeAt.holds_zero]
    exact fun q => a6 q.symm
  obtain ⟨i, hi, n1, n2⟩ : ∃ i < parts (y.prog.layers j), ¬ Fine y.prog (values t y.prog rid car)
      (v.upto (y.prog.tied + 3)).seen j ((v.seen.step (y.prog.tied + 3 + 1)).e.part j)
        ((v.seen.step (y.prog.tied + 3 + 1)).z j) i ∧ Fine y.prog (values t y.prog rid car)
      (v.upto (y.prog.tied + 3)).seen j ((v.seen.step (y.prog.tied + 3 + 1)).e.part j)
        ((v.seen.step (y.prog.tied + 3 + 1)).z j) (i + 1) := by
    by_contra n
    push Not at n
    exact Nat.le_induction (m := 0) (P := fun i _ => i ≤ parts (y.prog.layers j) → ¬ Fine _ _ _ _ _ _ i) (fun _ => first)
      (fun i _ ih hi => n i hi (ih (Nat.le_of_succ_le hi))) _ (Nat.zero_le _) le_rfl last
  obtain ⟨h', z', a, g1, g2, g3⟩ := grown_at gr hi
  refine ⟨nb, hT, _, j, i, h', _, a, g2, t, x, y, rid, car, v.upto (y.prog.tied + 3), _, z', a1, a2, a3, tr, ?_, rfl, hj, ?_, ?_,
    g1, rfl, hi, fun q => n1 ?_, ?_⟩
  · simp only [View.upto, View.len, List.length_take] at dp ⊢
    omega
  · have : y.prog.when (.coin false) = y.prog.tied + 1 := by simp [Program.when, lk]
    rw [hl, Program.reply, this, step_upto v (by omega), filled]
    dsimp only
    rw [c1]
    exact congrArg (·.1) d1
  · have : y.prog.when (.coin true) = y.prog.tied + 3 := by simp [Program.when, lk]
    rw [hc, Program.reply, this, step_upto v (by omega), filled]
    dsimp only
    rw [c2]
    exact congrArg (·.2) d2
  · exact (TreeAt.holds_congr (fun _ _ => rfl) fun k hk => by rw [g3 k hk.le, update_of_ne hk.ne]).2 q
  · exact (TreeAt.holds_congr (fun _ _ => rfl) fun k hk => g3 k (Nat.lt_succ_iff.1 hk)).1 n2

end LinkLuck
open LinkLuck

theorem linkLuck (ok : G.Ok) (hX : X.Ok M) {α : Type} (p : Prog (Low G) Low.Ans α) :
    mean (lawWith (tape X) p Tape.first) (fun r => ind (¬ r.2.bad ∧ r.2.Has X fun P W v => ∃ j, Forged P W v j)) ≤
      mean (lawWith (tape X) p Tape.first) fun r => r.2.links * (2 / Fintype.card G.K.Λ) := by
  have h := le_count (n := Tape.links) (δ := 2 / Fintype.card G.K.Λ) (ENNReal.div_ne_top (by simp) (by simp))
    (links_step (X := X)) (pot_step ok hX) p Tape.first
  have z : pot X Tape.first = 0 := le_antisymm (mean_le _ fun ω _ => (ind_neg fun ⟨_, _, _, _, _, _, _, _, e, _⟩ => by
    simp [Tape.first] at e).le) zero_le
  rw [z, zero_add] at h
  refine (mean_mono _ fun r hr => ?_).trans (le_self_add.trans h)
  by_cases e : ¬ r.2.bad ∧ r.2.Has X fun P W v => ∃ j, Forged P W v j
  · have hT := lawWith_inv (Inv := fun s : Tape G => ¬ s.bad → Distinct s.tab) distinct_step p
      (fun _ _ _ _ _ _ q => by simp [Tape.first] at q) r hr e.1
    exact le_mean _ fun ω _ => ind_mono fun _ => lucked_of_has ok hX e.1 hT e.2 ω
  · rw [ind_neg e]; exact zero_le

end SeedEngine.Proof.Game
