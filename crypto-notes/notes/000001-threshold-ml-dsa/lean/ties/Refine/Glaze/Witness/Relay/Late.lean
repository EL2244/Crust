import Refine.Glaze.Witness.Relay.Early
/-! # What the members reply -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
open Reach (row still rho₀ units₀)
variable {K : Calls Y₁} {g : Y₁.Tables} {pub : Public × Pair} {M : Bytes} {u} {X₀ : Outer} {V : Hash → Input → Bytes → Option Bool} {o w} (T : Trace M u (K.toFuns.recode V) g pub (guarded (X₀.recode K.φ V)))
  (hX : ∀ B ≤ 1, K.X g B = guarded X₀) (hg : Y₁.Drawn g) (G : Rigged g o w)
local instance : Kit Y₁.G := kit Y₁.ρ Y₁.Δ Y₁.rules Y₁.heavy Y₁.shape
include hX hg G
theorem Trace.replies (hV : Vets g (V (guarded X₀).H)) (hM : M.length < 2 ^ 32) {E : ℤ} (hu : ∀ n < 12, ∀ i, u n i = if i = 0 then ((E : Score), 0) else 0)
    (win : row.InWindow (E + 8 * units₀ : ℤ)) : (∃ x, padded (G := Y₁.G) x = T.session.sums (Γ₀ (guarded (X₀.recode K.φ V)))) ∧
      (∀ x, padded (G := Y₁.G) x = T.session.sums (Γ₀ (guarded (X₀.recode K.φ V))) → x 0 = 0) ∧
      row.InWindow (∑ j : Party row, (number (T.session.sent j) : Score)) ∧ ∃ y : Party row → List R, ∀ i, Near₅ (y i) ∧
        T.res 11 i = .ok (pack 23 (List.ofFn fun x => (Common.modq (pairOf (y i)).1 x).val)) := by
  have R := hX 0 (by norm_num) ▸ K.reads g 0 hg
  obtain ⟨D, sh⟩ := T.dealt (congrArg (·.recode K.φ V) (hX 1 le_rfl)) hM G.pads hu
  have pl (n) (h : n ≠ 10) := T.played h
  set S := T.session with hS
  set O := common (guarded (X₀.recode K.φ V)) (T.tail 7) with hO
  set Γ := Γ₀ (guarded (X₀.recode K.φ V))
  have hk i (hi : i ∈ S.set) := (D.keys i hi).1
  have ky (i : Party row) : S.key i = keyFor (Y := Y₁) (guarded (X₀.recode K.φ V)) (dl i) i Finset.univ := by simp only [hS, Trace.session, at8_val]
  have os (i : Party row) : S.outside O i = { O with nonce := (bare (guarded (X₀.recode K.φ V)) i).nonce } := by simp only [hS, Trace.session, at8_val, Session.outside]
  have stt (n) (i : Party row) : S.state (n + 1) i = (T.c (n + 1)).2.signers i Finset.univ := by simp only [hS, Trace.session, at8_val, before₅]; rfl
  have r0 : S.Replied 0 := fun j _ => (T.started hX hg G _).1
  haveI : Nonempty Pool := ⟨⟨[], [], 0, 0, [], [], [], [], [], [], [], [], [], [], [], [], [], .ready, none, []⟩⟩
  choose! p0 F0 a0 using fun i (hi : i ∈ S.set) => Honest.not_excused r0 hi (Honest.round0 D.toPrepared (pl 0 (by decide)) hi)
  have fx (i : Party row) : (p0 i).fixed[0]! = still := (T.started hX hg G i).2 _ (stt 0 i ▸ (a0 i (set_mem i)).2)
  obtain ⟨a4, hp⟩ := Honest.round4 F0 hk (Honest.round3 F0 (Honest.round2 F0 hk (Honest.round1 F0 a0 (pl 1 (by decide))) (pl 2 (by decide)))
    (pl 3 (by decide))) (pl 4 (by decide))
  have a6 i (hi : i ∈ S.set) : (S.state 7 i).pool = some (Honest.ready O Γ S p0 i) := by
    have := Honest.round6 F0 (Honest.round5 F0 a4 (pl 5 (by decide))) (pl 6 (by decide)) hi
    rw [if_pos (Honest.sum_zero F0 D hp)] at this
    exact this.2
  choose! drawn c a7 using fun i (hi : i ∈ S.set) => Honest.round7 D F0 a6 (pl 7 (by decide)) (i := i) hi
  have dr (i : Party row) : (drawn i)[0]!.1.rho = rho₀ ∧ (∀ n : ℕ, (drawn i)[0]!.1.g[n]! = 0) ∧ Near₅ (drawn i)[0]!.2.y ∧ ∀ n : ℕ, (drawn i)[0]!.2.cells[n]! = 0 := by
    have hi := set_mem i
    obtain ⟨p', k, e⟩ := Honest.on_pool (a6 i hi) (pl 7 (by decide) i hi)
    have id : (Honest.ready O Γ S p0 i).id = str (0 : B32) := (F0 i hi).id
    rcases Honest.keep_split k with ⟨_, r, -⟩ | ⟨_, -, k⟩
    · cases (a7 i hi).1.symm.trans r
    obtain ⟨d, j, e', k⟩ := Reach.commit_first (p := Honest.ready O Γ S p0 i) (n := 11) (by rw [id, str_length]) (one_pos.trans_eq (F0 i hi).blocks.symm)
      (by simp [Honest.ready, Honest.linked, (F0 i hi).state, hS, Trace.session]) rfl rfl (by rw [id]; exact k)
    have := Honest.holds_at D F0 (.committed (drawn i) (Honest.padSeed O S i) (Honest.cm O S i)) hi
    rw [← Option.some.inj (e.symm.trans (a7 i hi).2), e'] at this
    obtain rfl : d = drawn i := (Block.committed.inj ((History.put_same _ (by simp [Honest.ready, Honest.linked, (F0 i hi).state, hS, Trace.session])).symm.trans this)).1
    rw [os, ky, id] at k
    refine drawn_first (V := V) hX hg G (tail := T.tail 7) (i := i) (p := Honest.ready O Γ S p0 i) (seed := T.seed 7 i) (sd := (Honest.toss O Γ S p0).seed)
      (Honest.digest_length ..) (fx i) (Eq.trans ?_ k)
    rw [show S.seed 7 i = str (T.seed 7 i) by simp only [hS, Trace.session, at8_val]]
    exact congrArg (Pool.attempt _ _ _ _ · 0 32) (congrArg (fun j => spliced _ (T.tail 7 j) _) (whose_at _ i)).symm
  have a8 := Honest.round8 D F0 a7 c (pl 8 (by decide))
  obtain ⟨-, len, ho⟩ := Honest.sums_of a7 c
  have typed (x) (hx : padded (G := Y₁.G) x = S.sums Γ) : Honest.cells Γ S drawn = List.ofFn fun n => padList (x n) := by
    obtain ⟨sd, hsd⟩ := exists_strs (G := Y₁.G) (S := Finset.univ) (n := 32) (x := S.set.map (Honest.padSeed O S)) (by rw [List.length_map]; rfl)
      fun b hb => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; exact Honest.read_length ..
    have := opened_eq (i := (0 : Party row)) (S := Finset.univ) R (dl 0) (fun _ => 0) key₀ (id := 0) (b := 0) (by norm_num) x sd
    simp only [G.cells, ite_self, Finset.sum_const_zero, sub_zero] at this
    rw [programs_eq, hx, ← hsd] at this
    exact Option.some.inj (ho.symm.trans this)
  obtain ⟨x₀, hx₀⟩ := exists_padded (G := Y₁.G) (b := S.sums Γ) (len.trans (show 12 * (6 * 256 * 10 / 8) = 12 * 1920 by norm_num))
  have pk (k) (hk : k < 12) : ∃ y : Pick, ((Honest.cells Γ S drawn).map fun x => O.steer (Honest.mu O Γ S) x S.set.length)[k]! = some y ∧
      y.c = chal (Common.sampleInBall o) := by
    rw [typed x₀ hx₀, List.map_ofFn, getElem!_pos _ k (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
    exact steer_pick (V := V) hX hg G ..
  obtain ⟨pick, h0, hc⟩ := pk 0 (by norm_num)
  have nine (j) (hj : j ∈ S.set) : ∃ s : List F, s.length = Γ.perBlock ∧ (S.result 9 j = .ok (putF s) ∧ (S.state 10 j).pool =
      some (Honest.holds O Γ S p0 (.bound (drawn j) (Honest.scored O Γ S p0 drawn s)) j)) ∧ s[0]! = (p0 j).coins[0]!.e + (units₀ : F) := by
    obtain ⟨i, rfl⟩ := mem_set hj
    obtain ⟨p', k, e⟩ := Honest.on_pool (a8 i hj).2 (pl 9 (by decide) i hj)
    have id : (Honest.holds O Γ S p0 (.bound (drawn i) (Honest.bound O Γ S p0)) i).id = S.id := (F0 i hj).id
    have := Honest.score_run (O := S.outside O i) (b := S.b) (κ := S.key i) (seed := S.seed 9 i)
      (p := Honest.holds O Γ S p0 (.bound (drawn i) (Honest.bound O Γ S p0)) i) (Honest.padSeed O S) (id ▸ D.sizes.1) (one_pos.trans_eq (F0 i hj).blocks.symm) (show 0 < _ by norm_num)
      (F0 i hj).set (fun _ _ => Honest.read_length ..) (Honest.holds_at D F0 _ hj) rfl (by rw [id]; rfl) (by rw [id]; exact ho)
    rw [id] at this
    rw [a8.all, Session.head, this] at k
    rcases Honest.keep_split k with ⟨_, -, k⟩ | ⟨_, r, k⟩
    · simp only [Honest.err_bind, Honest.err_pure, and_false, exists_false, or_false] at k
      obtain ⟨-, n, hn, y, hy, long⟩ := Honest.scoreFold_err k
      obtain ⟨y', e, cy⟩ := pk n hn
      cases e.symm.trans hy
      rw [cy, ky] at long
      exact absurd ((room_eq _ _).trans_le (Prem.room Reach.row_mem (keys₁.passes i _ (all_sign i (Finset.mem_univ _))).2 G.fit)) (not_le.2 long)
    obtain ⟨⟨s, j⟩, k', z⟩ := run_bind.1 k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 z)
    refine ⟨s, (History.scoreFold_each k').1, ⟨r, by rw [e, Honest.holds_put]; rfl⟩, ?_⟩
    obtain ⟨v, j', h, e⟩ := Reach.score_first (n := 11) h0 k'
    obtain ⟨a, ha⟩ := R.gives (.inr (.score (T.seed 9 i) (0, i, 0))) (by norm_num)
    obtain ⟨pos, q0, -, -, ch⟩ := draws_chain ha
    have := ch 0 (by decide)
    rw [q0, G.score, getElem!_pos _ _ (by rw [List.length_ofFn]; decide), List.getElem_ofFn] at this
    rw [ky] at h
    simp only [hS, Trace.session, at8_val] at h
    replace h : Score.dithered (Score.padded _ _ _ _) _ 0 = _ := h
    rw [Score.dithered, standard_eq Y₁.shape, Reach.padded_zero _ _ _ (dr i).2.1] at h
    erw [this] at h
    simp only [Option.map_some, Reach.nought_zero, Option.some.injEq, Prod.mk.injEq] at h
    rw [e, ← h.1, show Y₁.ρ.b = _ from Reach.row_b]
    rfl
  choose! scores l a9 sc using nine
  let ov (i : Party row) : Score := (if i = 0 then (E : Score) else 0) + units₀
  have sv (i : Party row) : (scores i)[0]! = field (ov i) := by
    rw [sc i (set_mem i), (F0 i (set_mem i)).coins, sh i 0 (by norm_num), map_add, map_intCast]
    split <;> rfl
  have sum : ∑ i, ov i = (E + 8 * units₀ : ℤ) := by simp [ov, Finset.sum_add_distrib]
  have hw : InWindow Γ (Honest.listed S scores) := by
    rw [show Honest.listed S scores = across (G := Y₁.G) Finset.univ fun i => field (ov i) from (across_map ..).trans (across_congr fun i _ => sv i)]
    exact (Late.inWindow (G := Y₁.G) ⟨rfl, rfl⟩ _ _).2 (sum ▸ win)
  have p10 : S.Played O Γ 10 ∧ S.Replied 10 → ∀ i : Party row, T.res 11 i = .ok (pack 23 (List.ofFn fun x => (Common.modq (pairOf (drawn i)[0]!.2.y).1 x).val)) := fun ⟨h, r⟩ i => by
    choose! x s a using fun i (hi : i ∈ S.set) => Honest.not_excused r hi (Honest.round10 D F0 a9 l (fun _ => h0) hw h hi)
    have := Honest.round11 D F0 pick a s (fun _ => h0) (pl 11 (by decide)) (set_mem i)
    obtain ⟨ct, hct⟩ := exists_str (n := 64) (b := (Honest.bound O Γ S p0).content) (Honest.digest_length ..)
    have e := Answer.respond_eq (dl := dl i) (f := fun _ => 0) R (p := Honest.proved O Γ S p0 drawn scores i) (F0 i (set_mem i)).set (Finset.mem_univ i) (n := 0)
      (by norm_num) ct (Common.sampleInBall o) (y := (drawn i)[0]!.2.y) (d := pairOf (drawn i)[0]!.2.y) ⟨fun _ => rfl, fun _ => rfl⟩
    simp only [Answer.response, Answer.maskAt, G.masks, neg_zero, ite_self, Finset.sum_const_zero, add_zero] at e
    rw [show timesShare (Γ := Y₁.G) (Common.sampleInBall o) ((dl i).2.2.key.share Finset.univ i) = 0 by
      erw [share_zero]; funext t; simp [timesShare, Common.scale, Common.ringMul, Common.modq], add_zero, programs_eq, hct, ← hc,
      ← show S.key i = keyFor (Y := Y₁) (guarded X₀) (dl i) i Finset.univ from ky i] at e
    rw [show S.b * Γ.perBlock + S.k = 0 from Nat.zero_mul _, show S.result 11 i = T.res 11 i by simp only [hS, Trace.session, at8_val]] at this
    refine this.trans (congrArg Except.ok (Eq.trans ?_ e))
    simp only [Pool.respond, Pool.masks, mask, stream, hO, common, sifted, withCommit, String.reduceEq, if_false, bare]
    rfl
  refine ⟨⟨x₀, hx₀⟩, fun x hx => ?_, ?_, fun i => (drawn i)[0]!.2.y, fun i => ⟨(dr i).2.2.1, p10 ?_ i⟩⟩
  · have := congrArg (·[0]!) (typed x hx)
    rw [Honest.cells, range_at _ (show 0 < Γ.perBlock from D.sizes.2.2.2.2.1)] at this
    replace this := this.trans (Late.ofFn_at (fun n => padList (x n)) (0 : Fin 12))
    funext t
    have := congrArg (·[t.val]!) this
    rw [range_at _ (show t.val < Γ.cells from t.isLt), padList, Late.ofFn_at, List.sum_eq_zero fun v hv => ?_] at this
    · exact (ZMod.val_eq_zero _).1 this.symm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    obtain ⟨i, rfl⟩ := mem_set hj
    exact (dr i).2.2.2 _
  · rw [Finset.sum_congr rfl fun (i : Party row) _ => show (number (S.sent i) : Score) = ov i from ?_, sum]
    · exact win
    have := List.map_inj_left.1 (Honest.sent_eq D a9 l).2 i (set_mem i)
    exact field.injective (by rw [map_natCast, this]; exact sv i)
  have one (i : Party row) : (S.state 10 i).step (S.outside O i) Γ (S.key i) (S.call Γ i 10) = some (S.result 10 i, S.state 11 i) ∧
      ¬ S.Unproved O Γ i := by
    have hi := set_mem i
    have hp := (a9 i hi).2
    generalize hq : Honest.holds O Γ S p0 _ i = p at hp
    have q : p.id = S.id ∧ p.blocks = 1 ∧ p.set = S.set ∧ p.fixed = (p0 i).fixed ∧ p.coins = (p0 i).coins ∧ p.toss = some (Honest.toss O Γ S p0) :=
      hq ▸ ⟨(F0 i hi).id, (F0 i hi).blocks, (F0 i hi).set, rfl, rfl, rfl⟩
    have ps : p.state[0]! = .bound (drawn i) (Honest.scored O Γ S p0 drawn (scores i)) := hq ▸ Honest.holds_at D F0 _ hi
    obtain ⟨t, c', sim⟩ := (T.link 9).2.1.1.1
    obtain ⟨_, _, _, _, L, hB⟩ := living sim (all_sign i (Finset.mem_univ _)) (stt 9 i ▸ hp)
    have good := fun values s => prove_good hg G.finish R hV (d := dl i) L (sim.keys i).2.2.1 hB (T.seed 10 i) (one_pos.trans_eq q.2.1.symm) (by decide) ps hc G.fit.2.2
      q.2.2.2.2.2 (values := values) (s := s) fun e dir ct y eκ f hy he => by
        rw [(dr i).1, G.twist]
        exact proves_flat G.fit G.shifts i eκ ((fx i).symm.trans (q.2.2.2.1 ▸ f))
          (field.injective (by rw [map_add, he, map_intCast, hy, q.2.2.2.2.1]; exact sc i hi))
    have cl := Honest.called_eq (Γ := Γ) (p := p) (k := 0) (Honest.listed S scores) (q.1 ▸ D.sizes.1) (one_pos.trans_eq q.2.1.symm) (by norm_num)
      D.sizes.2.2.2.2.1 (by norm_num) (by rw [Honest.listed, List.length_map, q.2.2.1]) ps fun z => by
        have := h0
        rw [show List.map _ _ = _ from z] at this
        cases this
    have st := T.step 10 i
    rw [T.plain 10 i Bool.false_ne_true, T.call_eq, ← hS, programs_eq] at st
    have ca : S.call Γ i 10 = .prove (p.id ++ two 0 ++ two 0 ++ putF (Honest.listed S scores)) (str (T.seed 10 i)) := by
      rw [q.1, ← (Honest.sent_eq D a9 l).1, ← show S.seed 10 i = str (T.seed 10 i) by simp only [hS, Trace.session, at8_val]]; rfl
    refine ⟨?_, ?_⟩
    · rw [os, ky, ca, hO, common_eq, ← step_prove hp cl h0 q.2.2.2.2.2 good, ← ca]
      simp only [hS, Trace.session, at8_val] at st ⊢
      exact st
    · rintro ⟨p', a, t', b, d, bd, e, pk', f, values, lf, s, hs, no⟩
      cases hp.symm.trans a
      cases q.2.2.2.2.2.symm.trans b
      cases ps.symm.trans e
      cases h0.symm.trans f
      rw [ky] at lf no
      obtain ⟨π, a, b, v⟩ := good values s (q.1 ▸ Option.join_eq_some_iff.1 lf) hs
      simp only [hS, Trace.session, at8_val] at no
      replace no : Option.map _ ((guarded (X₀.recode K.φ V)).prove _ _ _ _ _) = _ := no
      erw [a, Option.map_some, Option.filter_some, if_pos (decide_eq_true ⟨b, fun c => nomatch v.symm.trans c⟩)] at no
      cases no
  have h10 : S.Played O Γ 10 := fun j hj => by obtain ⟨i, rfl⟩ := mem_set hj; exact (one i).1
  refine ⟨h10, fun j hj => (Honest.round10 D F0 a9 l (fun _ => h0) hw h10 hj).elim (fun e => ?_) fun ⟨_, _, a, _⟩ => ⟨_, a⟩⟩
  obtain ⟨i, rfl⟩ := mem_set hj
  rcases e.2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · omega
  · omega
  · exact ((one i).2 e).elim
end Relay

end Refine.Glaze.Play
