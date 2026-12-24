import MoulinMajority.Sealed.Identify.Proof.CarriesVer
import MoulinMajority.Sealed.Identify.Proof.CarriesCount
import MoulinMajority.Sealed.Identify.Proof.BatchSeats
/-! # The chain carries labelled misses to the game, and the claim of progress follows -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}
open scoped ENNReal BigOperators
attribute [local irreducible] missCode candCode
set_option exponentiation.threshold 600

theorem marked_goal (W : Goal (layered D) α) (A : Threshold.Adversary (layered D) α) :
    advOf W A ≤ advOf (fun y g => (· ∧ Marked g.log fun i => (g.state i).2) <$> W y g) A := by
  have := countable_oracle (G := G)
  rw [advOf, advOf, adv_eq', adv_eq']
  refine on_le _ (fun _ c c' => c = c' ∧ Marked c.log fun i => (c.state i).2) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (marked_step x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start D × Config (layered D) => Marked y.2.log fun i => (y.2.state i).2) (.map _ ?_) g y m
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
      .ret fun _ _ _ v => by cases v
  · subst u
    simp only [Functor.map_map, s, and_true, le_refl]
variable {n k : ℕ} {s : Salts n} {m : Bytes}
def Labelled (s : Salts n) (k : ℕ) (Q : Asked) (w : Log (layered D)) (q : Party G → Desk G V) (l : List (Outcome G × Prop)) : Prop :=
  Budget w ∧ (Q.map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (u : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (u i, rid i)) I ∧
    ∀ i ∈ I, (i, rid i) ∈ Q ∧ ∃ x ∈ l, x.2 ∧ Outcome.Tags w.pub.1 q (u i) (rid i) (s.at i (rid i)) x.1
def missFin (s : Salts n) (m : Bytes) (k : ℕ) (y : Logged G × Asked) (S : Seats D) : X Bool :=
  tally (Outcome.fails S.desk m) y.1.1.2 fun l => Labelled s k y.2 S.log S.desk l ∧ Marked S.log S.desk
theorem noDraw_fails (q : Party G → Desk G V) (m) (e : Outcome G) : NoDraw (e.fails q m) := by
  cases e with
  | load => trivial
  | phase t c => rw [Outcome.fails]; cases firstLive q t c; exacts [trivial, noDraw_miss ..]
theorem fin_opens (A : Threshold.Adversary (layered D) (Logged G × Asked)) : advOf (labelled s m k) A ≤ (keyed G).chance ((worldBy D (missFin s m k)).run A) := by
  refine (marked_goal _ A).trans (opens_by _ (fun g x c S e st => le_of_eq ?_) A)
  have e₂ : (fun i => (c.state i).2) = S.desk := funext fun i => (st i).2
  rw [labelled, e₂, e, Functor.map_map, Functor.map_map, missFin, tally, lifted, Hop.via_map]
  exact congrArg (fun f => fixed g (f <$> _) true) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem fin_lost (o : Oracles) (y : Logged G × Asked) (S : Seats D) (b : ¬ Budget S.log) : fixed o (missFin s m k y S) true = 0 := by
  rw [missFin, tally_at (noDraw_fails _ _), if_neg fun u => b u.1.1]
theorem placed_of (hG : G.Ok) {w : Core.Both D} {r} (h : w.Inv r) (ap : Core.Apart w.s.seen) (bud : Budget w.S.log) (mk : Marked w.S.log w.S.desk) {g : Oracles}
    {e : Outcome G} {u rid salt} (bad : eval g (e.fails w.S.desk m)) (tags : e.Tags w.S.log.pub.1 w.S.desk u rid salt) :
    ∃ x, (x ∈ cands w.z ∧ eval g (candCode m x)) ∧ Placed w.B.log.pub.1 w.z u rid salt x := by
  rcases e with _ | ⟨t, c, p, part, ts, msg, got⟩
  · exact tags.elim
  obtain ⟨rfl, ⟨S, K, ht⟩, st, rd, same⟩ := tags
  obtain ⟨d, hd, o, root, rid', rfl, -, first, sits, mine, told, wh, pt⟩ := (h.seats hG ap st bud mk).values hG
  obtain ⟨⟨S', key, K', ht', kept⟩, ok, _, _, live⟩ := st
  cases ht.symm.trans ht'
  obtain ⟨j, hj, nj⟩ := MoulinMajority.Threshold.exists_honest hG (ok.after hG)
  rw [Task.after_old] at hj
  have hj := mem_sdiff.2 ⟨hj, nj⟩
  obtain ⟨a, ma, -⟩ := live j hj
  obtain ⟨e₁, e₂⟩ := same j hj a ma
  obtain ⟨f₁, f₂⟩ := mine j hj a ma
  let h' (i : Party G) : PartyState G := if i ∈ d.task.signers \ G.corrupt then hd i else ⟨0, 0, 0⟩
  let o' (i : Party G) : OutputShares := if i ∈ d.task.signers \ G.corrupt then o i else 0
  have eo : secretOf d.task.signers d.task.f o' = secretOf d.task.signers d.task.f o := funext fun x => total_congr fun i hi => by simp only [o', if_pos hi]
  have eh (τ) : partOf d h' τ = partOf d hd τ := by
    have sub (i) (hi : i ∈ d.task.rounders) : h' i = hd i := if_pos (mem_sdiff.2 ⟨Find.rounders_keepers hG ok (by rw [ht]; rfl) hi, disjoint_left.1 rd hi⟩)
    simp only [partOf]
    rw [shownBy_congr (x' := fun j => (hd j).received true j) fun j hj => by simp only [h', if_pos hj]]
    exact congrArg (fun f => both f + _) (funext fun k => sum_congr rfl fun i hi => by rw [sub i hi])
  obtain ⟨l, last⟩ := List.getLast?_eq_some_iff.1 first
  refine ⟨(d, h', o'), ⟨mem_toList.2 (mem_product.2 ⟨?_, mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Fintype.mem_piFinset.2 fun i => ?_⟩⟩), ?_⟩,
    ⟨sits.1, sits.2.1, fun i hi => ?_⟩, rd, ⟨S, _, K, ht, h.static.log ▸ kept⟩, by simp [last], rfl, ?_, f₂ ▸ e₂⟩
  · obtain ⟨⟨b, mb, -, tb, -⟩, -⟩ := sits.2.2 j hj
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨b, mb, tb⟩)
  · by_cases hi : i ∈ d.task.signers \ G.corrupt
    · obtain ⟨⟨b, mb, -, -, -, ob⟩, -⟩ := sits.2.2 i hi
      exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨b, mb, ob.trans (if_pos hi).symm⟩))
    · exact mem_insert.2 (.inl (if_neg hi))
  · by_cases hi : i ∈ d.task.signers \ G.corrupt
    · obtain ⟨-, b, mb, -, ob, -⟩ := sits.2.2 i hi
      exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨b, mb, ob.trans (if_pos hi).symm⟩))
    · exact mem_insert.2 (.inl (if_neg hi))
  · rw [Outcome.fails, firstLive, told] at bad
    rcases f : (List.range 32).find? (toldOf d · ≠ none) with _ | τ
    · rw [f] at bad; exact bad.elim
    rw [f, Option.elim_some, wh, (pt rd τ).1, ← eo, ← eh] at bad
    rw [cand_at (x := (d, h', o')) ht f]; exact bad
  · simpa only [h', o', if_pos hi] using sits.2.2 i hi
  · rw [← e₁, f₁]; simp [Transcript.reply, last, Core.firstReply]
theorem fin_ends (hG : G.Ok) (y : Logged G × Asked) {w : Core.Both D} {r} (h : w.Inv r) (ap : Core.Apart w.s.seen) (g : Oracles) :
    fixed g (missFin s m k y w.S) true ≤ fixed g (missVer s m k (fun _ _ => True) (w.B.log.pub.1, y.2) w.z) true := by
  rw [missFin, tally_at (noDraw_fails _ _), missVer_at]
  split_ifs with u v
  · exact le_rfl
  · obtain ⟨⟨bud, nd, I, hI, t, rid, inj, all⟩, mk⟩ := u
    refine (v ⟨trivial, nd, I, hI, t, rid, inj, fun i hi => ⟨(all i hi).1, ?_⟩⟩).elim
    obtain ⟨-, x, mx, bad, tags⟩ := all i hi
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 mx
    exact placed_of hG h ap bud mk bad tags
  all_goals exact zero_le
theorem ver_mono {E E' : List KeyInfo × Asked → GameState G → Prop} {y z} {g : Oracles} (h : E y z → E' y z) :
    fixed g (missVer s m k E y z) true ≤ fixed g (missVer s m k E' y z) true := by
  rw [missVer_at, missVer_at]
  split_ifs with u v
  exacts [le_rfl, (v ⟨h u.1, u.2⟩).elim, zero_le, le_rfl]
theorem on_split {a b c : β → GameState G → X Bool} (h : ∀ g y z, fixed g (a y z) true ≤ fixed g (b y z) true + fixed g (c y z) true) (A : Adversary G β) :
    (gameOn a).chance A ≤ (gameOn b).chance A + (gameOn c).chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  simp only [gameOn, chance_on]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Ora.law _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [Hop.play, Hop.fixed_bind, PMF.bind_apply, one_mul, add_zero, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (h ..) _) _
theorem carriesMiss : CarriesMiss := fun below G V D dec B n s m k j q n₀ M₀ S₀ r M ρ ε hG jk room keys rep hρ hε fit hq hM => by
  intro c
  have e : EndsOn (advOf (labelled s m k) (B.salted dec n s)) (missFin s m k) (keysAsked D) (missVer s m k fun _ _ => True) (B.salted dec n s) :=
    ⟨fin_opens _, guarded_by _ _, Core.books_wide fin_lost (fun o y w _ h ap _ => fin_ends hG y h ap o) Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM,
      Naming.names_on G _, game_on _ _ _⟩
  have grows := gainsGrow.1 q
  refine (add_of_near (near_on (eight Core.toBooks) hG room ⟨grows.1, grows.2.1, fun n n' μ l p => (grows.2.2 n n' μ l p).1⟩
    (grows.2.2 _ _ _ le_rfl (by positivity)).2 ((tools.meets _ _ _ _ _).1 _ q hq) hM e) (chance_nonneg ..)).trans (add_le_add ?_ le_rfl)
  let E (y : List KeyInfo × Asked) (z : GameState G) : Prop := (∀ key ∈ y.1, ∃ j, (j, key) ∈ z.2.reports) ∧ OneSession z.1
  refine (rooted_by (pick := keysAsked D) (ver' := missVer s m k E) room.1 rep (fun _ _ _ => rfl) (fun o y z a b => ?_) _).trans
    ((on_split (b := missVer s m k fun y z => E y z ∧ ¬ Stray s y.2 z.1) (fun g y z => ?_) _).trans (add_le_add ?_ le_rfl))
  · exact ver_mono fun _ => ⟨a, b⟩
  · by_cases u : Stray s y.2 z.1
    · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by rw [decide_eq_true u, Hop.fixed_pure, PMF.pure_apply_self]))
    · exact le_add_right (ver_mono fun v => ⟨v, u⟩)
  refine below G _ _ _ (fun i rid u => u = s.at i rid) m (n - 1) k j _ _ r ρ ε hG jk hρ hε fit (unlayer_all hG room hq hM) (unlayer_starts hG room hM) (unlayer_keys hG keys hM) fun g y z u => ?_
  rw [missVer_at] at u
  split_ifs at u with v
  exacts [allMiss_of hG v.1.1.1 v.1.1.2 v.1.2 v.2 j, (u rfl).elim]
theorem progress_of (below : MissBelow) (table : FromTable) (calls : SaltedCalls) (far : Strays) (labels : Labels) : Progress :=
    fun G V D dec B m n k j q n₀ M₀ S₀ r M ρ ε hG jk room keys reads rep hρ hε fit hq hM => by
  have grows := gainsGrow.1 q
  have l : own G M ≤ n₀ + own G M := Nat.le_add_left ..
  have one (s : Salts n) : advOf (fun y => missGoal m k y.1) (B.salted dec n s) ≤ strays dec B n s + (progressError G n k j q n₀ M₀ S₀ r M ρ ε - n * G.maxRuns / 2 ^ 512) := by
    have hq' (z) := calls G V D dec B n s z _ _ (hq z)
    have hM' : Common.Sends Threshold.Move.isOracle (B.salted dec n s) M := fun z => calls G V D dec B n s z _ _ (hM z)
    have a := labels G V D dec B n s m k M (.counted q) hG reads grows ((tools.meets _ _ _ _ _).1 _ q hq') hM'
    have b := carriesMiss below G V D dec B n s m k j q n₀ M₀ S₀ r M ρ ε hG jk room keys rep hρ hε fit hq' hM'
    have c₁ := (grows.2.2 _ _ (1 / 2 ^ 384) l (by positivity)).1
    have c₂ := (grows.2.2 _ _ (1 / 2 ^ 512) l (by positivity)).1
    dsimp only [progressError] at b ⊢
    linarith
  refine (table G V D dec B n (missGoal m k)).trans ((expect_le_expect fun s _ => one s).trans ?_)
  rw [expect_add_distrib, expect_const univ_nonempty]
  have := far G V D dec B n hG
  linarith
end MoulinMajority.Sealed.Identify
