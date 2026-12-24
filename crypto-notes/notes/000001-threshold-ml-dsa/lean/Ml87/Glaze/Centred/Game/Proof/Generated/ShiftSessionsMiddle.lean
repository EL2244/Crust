import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftSessionsLeft
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftSessionsMiddle` at the constants of ML-DSA-87.
/-! # Sessions under a shifted key: from the real run to the simulator, with the table that the first phase left -/
noncomputable section
namespace Glaze.Game.Generated.Waiting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : JointTest.Test.Counts) (K K' : PairKeys Γ.ρ)

/-- The simulator at the shift. -/
def nowAt (t : Sess.Table Γ) : NowSt U Z := (({ table := t }, {}), (core₀ U Z, {}), fun _ => none)
/-- Before the shift the watch has seen the whole table. While it runs, the table holds no collision and no hidden key. -/
structure Before (u : Watch Γ × Sess.Table Γ) : Prop where
  idle : Idle u.1
  seen : u.1.seen = u.2
  clean : u.1.stop = none → Lone U (mixed U K K') ∧ (∀ z, Secret U (blank (mixed U K K')) (fun _ => none) (fun _ => none) z → u.2 z = none) ∧
    ∀ k v, Sane U Z j g N k (top₀ U k v) { table := u.2 } (core₀ U Z)
  hit : u.1.stop = some .hit → ¬ Lone U (mixed U K K') ∨ ∃ i l ct n, i < l ∧ i ∉ U.1 ∧ l ∉ U.1 ∧ u.2 (.mask (K' i l) ct n) ≠ none
theorem before_start : Before U Z j g N K K' (watch₀ U (mixed U K K'), fun _ => none) where
  idle := idle_start U _
  seen := rfl
  clean e := ⟨by_contra fun c => (nomatch (if_neg c).symm.trans e), fun _ _ => rfl, sane_start U Z j g N⟩
  hit e := .inl fun c => nomatch (if_pos c).symm.trans e
theorem mem_tabled {z : Ora Γ} {t r} (hr : r ∈ (tabled g (.inr z) t).support) :
    r.2 = update t z (some r.1) ∧ (t z = none ∨ t z = some r.1) := by
  simp only [tabled] at hr
  rcases e : t z with _ | v <;> rw [e] at hr
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, .inl rfl⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨by rw [← e, update_eq_self], .inr rfl⟩
theorem before_step (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (z u) (h : Before U Z j g N K K' u) :
    ∀ r ∈ (Common.under (tabled g) (noting U (mixed U K K')) z u).support, Before U Z j g N K K' r.2 := fun r hr => by
  obtain ⟨w, t⟩ := u
  rcases z with z | z
  · rw [under_inl] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact h
  rw [under_inr] at hr
  obtain ⟨⟨v, t'⟩, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨rfl, old⟩ : t' = update t z (some v) ∧ (t z = none ∨ t z = some v) := mem_tabled g hy
  obtain rfl : w.seen = t := h.seen
  have cm : w.cm = fun _ => none := h.idle.1
  have view : w.view = fun _ => none := h.idle.2.1
  refine ⟨h.idle.asked .., rfl, fun e => ?_, fun e => ?_⟩
  all_goals simp only [Watch.asked, Watch.halt, cm, view, Option.or_eq_none_iff, Option.or_eq_some_iff] at e
  · obtain ⟨c1, c2, c3⟩ := h.clean e.1
    have e := e.2
    split_ifs at e with s c
    refine ⟨c1, fun y hy => (update_off fun e : y = z => s (e ▸ hy)).trans (c2 y hy), fun k x => ?_⟩
    rcases old with old | old
    · exact (c3 k x).ora hT old fun c' => c ⟨old, c'⟩
    · dsimp only at old ⊢; rw [← old, update_eq_self]; exact c3 k x
  · rcases e with e | ⟨-, e⟩
    · exact (h.hit e).imp_right fun ⟨i, l, ct, m, h1, h2, h3, h4⟩ => ⟨i, l, ct, m, h1, h2, h3, update_ne_none _ h4⟩
    split_ifs at e with s c
    any_goals cases e
    cases z with
    | padCommit | cellPad => exact absurd rfl s.2.1
    | content => exact s.elim
    | mask key ct m =>
      obtain ⟨i, l, hi, hl, ne, rfl⟩ := s
      have h1 : min i l ∉ U.1 := by rcases min_choice i l with e | e <;> rwa [e]
      have h2 : max i l ∉ U.1 := by rcases max_choice i l with e | e <;> rwa [e]
      refine .inr ⟨min i l, max i l, ct, m, min_lt_max.2 ne, h1, h2, ?_⟩
      rw [show K' (min i l) (max i l) = ((blank (mixed U K K')).vault i).pair l from (if_pos ⟨h1, h2⟩).symm]
      dsimp only; rw [update_on]; nofun

variable (d : Deal Γ.ρ) (a : Rho × Mat)
variable {U Z j g N K K'} in
theorem Before.tie {u} (h : Before U Z j g N K K' u) (e : u.1.stop = none) :
    Tie U Z d a K K' (((real₀ (keyOf d a).pub d (mixed U K K'), u.1), ∅), u.2) (nowAt U Z u.2) where
  stop := ⟨e, id, id⟩
  lone := (h.clean e).1
  ghosts := ⟨rfl, h.idle.2.1, h.idle.1⟩
  table z := by
    dsimp only; rw [secret_blank, h.idle.1, h.idle.2.1]
    split_ifs with c; exacts [(h.clean e).2.1 z c, rfl]
  seen := by dsimp only; rw [h.seen]; exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  keys _ := ⟨rfl, rfl⟩
  pools _ := ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => nomatch h⟩
  pending _ _ _ _ h := nomatch h
  masks i l ct n lt hi hl c := absurd ((h.clean e).2.1 (.mask (K' i l) ct n) ⟨i, l, hi, hl, lt.ne, by
    show mixed U K K' (min i l) (max i l) = _
    rw [min_eq_left lt.le, max_eq_right lt.le]; exact if_pos ⟨hi, hl⟩⟩) c
  bare _ _ _ _ h := nomatch h
/-- One program of moves on both sides, from states that are tied or have stopped. -/
theorem coupled_from (row : Γ.Δ.OnRows) {α : Type} (p : Prog (Move (scheme Γ)) Move.Reply α) {t : Sess.Top Γ} {L : LeftSt Γ} {R : NowSt U Z}
    (h : Halted U Z j K' L R ∨ Tie U Z d a K K' L R ∧ Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) :
    Coupled (fun r r' => Halted U Z j K' r.2.2 r'.2.2 ∨ r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Tie U Z d a K K' r.2.2 r'.2.2 ∧
      Sane U Z j g N (keyOf d a).pub r'.2.1 r'.2.2.1.1 r'.2.2.2.1.1) 1 0
      (lawWith (leftMove U j g N d a) p (t, L)) (lawWith (nowMove U Z j g N d a K) p (t, R)) := by
  have sane : ∀ m < 8, SaneAt m := fun m h => by
    interval_cases m; exacts [saneAt0, saneAt1, saneAt2, saneAt3, saneAt4, saneAt5, saneAt6, saneAt7]
  have tie : ∀ m < 8, TieAt m := fun m h => by
    interval_cases m
    exacts [tieAt0, tieAt1, tieAt2, tieAt3, tieAt4, tieAt5_of saneAt0 saneAt1 tieAt0 tieAt1, tieAt6, tieAt7]
  have keepL (x) (u : Sess.Top Γ × LeftSt Γ) (v : Sess.Top Γ × NowSt U Z) (h : Halted U Z j K' u.2 v.2) :
      ∀ r ∈ (leftMove U j g N d a x u).support, Halted U Z j K' r.2.2 v.2 :=
    fun r hr => let ⟨c, e, h⟩ := h; ⟨c, stop_moves U j g N d a x u e r hr, h⟩
  have keepR (x) (u : Sess.Top Γ × LeftSt Γ) (v : Sess.Top Γ × NowSt U Z) (h : Halted U Z j K' u.2 v.2) :
      ∀ r ∈ (nowMove U Z j g N d a K x v).support, Halted U Z j K' u.2 r.2.2 := fun r hr => by
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    exact lawWith_inv (Inv := fun R => Halted U Z j K' u.2 R) (fun y R => halted_right U Z j g N d a K K' y u.2 R) _ h y hy
  rcases h with h | h
  · exact (coupled_stopped (Stop := fun u v => Halted U Z j K' u.2 v.2) keepL keepR p p h).mono (fun _ _ => .inl) le_rfl le_rfl
  exact coupled_run (h := leftMove U j g N d a) (h' := nowMove U Z j g N d a K) (Stop := fun u v => Halted U Z j K' u.2 v.2)
    (Inv := fun u v => u.1 = v.1 ∧ Tie U Z d a K K' u.2 v.2 ∧ Sane U Z j g N (keyOf d a).pub v.1 v.2.1.1 v.2.2.1.1) keepL keepR
    (fun _ => True) (fun x ⟨t, L⟩ ⟨t', R⟩ _ ⟨e, h1, h2⟩ => by
      obtain rfl : t = t' := e
      refine (coupled_right (tie _ (kind_lt x) Γ row U Z j g N d a K K' x rfl t L R h2 h1)
        (sane _ (kind_lt x) Γ row U Z j g N d a K x rfl t R h2)).mono (fun r r' ⟨o, s⟩ => o.imp id fun o => ?_) le_rfl le_rfl
      exact ⟨o.1, o.2.1, o.2.2, (s.resolve_left o.2.2.stop.2.1).resolve_left o.2.2.stop.2.2⟩)
    p (only_true p) ⟨rfl, h⟩

variable (n : Numbers) (B : Adversary (scheme Γ) (Forgery (types Γ)))
/-- The simulator after the shift, on cells that are drawn at once and on plain draws. -/
def nowFrom (t : Sess.Table Γ) : PMF (Result Γ × NowSt U n.Z) := lawWith (nowHost U n.Z g n.counts d a j K)
  (Sess.outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (nowAt U n.Z t)
def plainFrom (t : Sess.Table Γ) : PMF (Result Γ × PlainSt U n.Z) := lawWith (plainHost U n.Z g n.counts d a j K)
  (Sess.outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (({ table := t }, {}), core₀ U n.Z, ())
theorem middle_from (row : Γ.Δ.OnRows) {u} (hu : Before U n.Z j g n.counts K K' u) (ok : Prop) :
    mean (leftFrom U n j g B d a (mixed U K K') u) (fun r => ind (LeftWin g (keyOf d a).pub r ∧ ok)) ≤
      mean (nowFrom U j g K d a n B u.2) (fun r => ind (CoreWin U g (keyOf d a).pub r.1.1 r.2.2.1.1 ∧ ok)) ∧
    mean (leftFrom U n j g B d a (mixed U K K') u) (fun r => ind (r.2.1.1.2.stop = some (.fail j) ∧ ok)) ≤
      mean (nowFrom U j g K d a n B u.2) (fun r => ind (Failed r.2.2.1.1 ∧ ok)) ∧
    mean (leftFrom U n j g B d a (mixed U K K') u) (fun r => ind (r.2.1.1.2.stop = some .hit ∧ ok)) ≤
      mean (nowFrom U j g K d a n B u.2) (fun r => ind (Hit U n.Z K' r.2)) + ind ¬ Lone U (mixed U K K') := by
  set k := (keyOf d a).pub
  let s₀ : Sess.Top Γ × LeftSt Γ := (top₀ U k (d.estimate ∅), ((real₀ k d (mixed U K K'), u.1), ∅), u.2)
  let p := B (given₀ U k ((Γ.test U n.Z).seen d) K)
  have eL (φ : Result Γ × LeftSt Γ → ℝ≥0∞) : mean (leftFrom U n j g B d a (mixed U K K') u) φ =
      mean (lawWith (leftMove U j g n.counts d a) p s₀) fun r => φ ((r.1, r.2.1), r.2.2) := by
    rw [leftFrom, Sess.outer, given_open U n.Z, mean_lawWith_serve]; rfl
  have eR (φ : Result Γ × NowSt U n.Z → ℝ≥0∞) : mean (nowFrom U j g K d a n B u.2) φ =
      mean (lawWith (nowMove U n.Z j g n.counts d a K) p (top₀ U k (d.estimate ∅), nowAt U n.Z u.2)) fun r => φ ((r.1, r.2.1), r.2.2) := by
    rw [nowFrom, Sess.outer, mean_lawWith_serve]; rfl
  simp only [eL, eR]
  by_cases lone : Lone U (mixed U K K')
  swap
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun e => lone (hu.clean e).1
    have stays : ∀ r ∈ (lawWith (leftMove U j g n.counts d a) p s₀).support, r.2.2.1.1.2.stop = some c :=
      lawWith_inv (Inv := fun u : Sess.Top Γ × LeftSt Γ => u.2.1.1.2.stop = some c) (stop_moves U j g n.counts d a) p hc
    refine ⟨le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun r hr h => ?_)) zero_le,
      le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun r hr h => ?_)) zero_le, ?_⟩
    · exact nomatch (stays r hr).symm.trans h.1.2.2
    · rcases hu.idle.2.2 c hc with rfl | rfl <;> exact nomatch (stays r hr).symm.trans h.1
    · rw [ind_pos lone]; exact (mean_ind_le_one ..).trans le_add_self
  have c := coupled_from U n.Z j g n.counts K K' d a row p (t := s₀.1) (L := s₀.2) (R := nowAt U n.Z u.2) (by
    rcases e : u.1.stop with _ | c
    · exact .inr ⟨hu.tie d a e, (hu.clean e).2.2 ..⟩
    · refine .inl ⟨c, e, ?_⟩
      rcases hu.idle.2.2 c e with rfl | rfl
      exacts [trivial, .inr (.inr ((hu.hit e).resolve_left (· lone)))])
  have use {E : Forgery (types Γ) × Sess.Top Γ × LeftSt Γ → Prop} {E' : Forgery (types Γ) × Sess.Top Γ × NowSt U n.Z → Prop}
      (h : ∀ r r', (Halted U n.Z j K' r.2.2 r'.2.2 ∨ r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Tie U n.Z d a K K' r.2.2 r'.2.2 ∧
        Sane U n.Z j g n.counts k r'.2.1 r'.2.2.1.1 r'.2.2.2.1.1) → E r → E' r') :
      mean (lawWith (leftMove U j g n.counts d a) p s₀) (fun r => ind (E r)) ≤ mean (lawWith (nowMove U n.Z j g n.counts d a K) p
        (top₀ U k (d.estimate ∅), nowAt U n.Z u.2)) fun r => ind (E' r) := by
    simpa only [one_mul, add_zero] using
      c (fun r => ind (E r)) (fun r => ind (E' r)) (fun _ => ind_le_one _) fun r r' o => ind_mono (h r r' o)
  refine ⟨use ?_, use ?_, (use ?_).trans le_self_add⟩
  · rintro r r' (⟨c, e, -⟩ | ⟨e1, e2, -, s⟩) ⟨w, o⟩
    · exact nomatch e.symm.trans w.2.2
    · refine ⟨⟨e1 ▸ w.1, fun m => ?_⟩, o⟩
      obtain ⟨i, run, x, h1, h2, h3⟩ := s.msgs.1 _ m
      exact w.2.1 i run x (e2 ▸ h1) h2 (by rw [e1]; exact h3.symm)
  · rintro r r' (⟨c, e, h⟩ | ⟨-, -, t, -⟩) ⟨w, o⟩
    · obtain rfl : c = .fail j := Option.some.inj (e.symm.trans w)
      obtain ⟨m, z, hz, h, -⟩ := h rfl
      exact ⟨⟨m, z, hz, h⟩, o⟩
    · exact nomatch t.stop.1.symm.trans w
  · rintro r r' (⟨c, e, h⟩ | ⟨-, -, t, -⟩) ⟨w, -⟩
    · obtain rfl : c = .hit := Option.some.inj (e.symm.trans w)
      exact h
    · exact nomatch t.stop.1.symm.trans w

/-! ## Cells may be drawn when they are read -/
theorem now_later_from {α : Type} (s : Sim Γ × Marks) (p : OnInner Γ α) (φ : α → Sim Γ × Marks → Core U Z × Track Γ → Stock Γ → ℝ≥0∞) :
    mean (lawWith (nowHost U Z g N d a j K) p (s, (core₀ U Z, {}), fun _ => none)) (fun r => φ r.1 r.2.1 r.2.2.1 r.2.2.2) =
      mean (lawWith (laterHost U Z g N d a j K) p (s, (core₀ U Z, {}), fun _ => none))
        fun r => mean (drawnFrom r.2.2.2) (φ r.1 r.2.1 r.2.2.1) := by
  have := run_later U Z g N d a (p.serve (Sess.mid U Z j ((Γ.test U Z).seen d) K) s) (core₀ U Z, {}) fun r => φ r.1 r.2
  simp only [mean_lawWith_serve] at this
  exact this
theorem late_from (t) (φ : Result Γ → Core U n.Z → ℝ≥0∞) :
    mean (nowFrom U j g K d a n B t) (fun r => φ r.1 r.2.2.1.1) = mean (plainFrom U j g K d a n B t) fun r => φ r.1 r.2.2.1 := by
  refine (now_later_from U n.Z j g n.counts K d a _ _ fun r _ c _ => φ r c.1).trans ?_
  have := run_plain U n.Z g n.counts d a ((Sess.outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K).serve
    (Sess.mid U n.Z j ((Γ.test U n.Z).seen d) K) ({ table := t }, {})) (c := (core₀ U n.Z, {})) (s := fun _ => none) nofun fun r => φ r.1
  simp only [mean_lawWith_serve] at this
  simp only [mean_const]
  exact this

/-! ## Hidden seeds and keys are rarely met -/
theorem hidden_from (t) {m : ℕ} (cheap : Costs Inner.cost (Sess.outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) m) :
    mean (Common.unif (PairKeys Γ.ρ)) (fun K' => mean (nowFrom U j g K d a n B t) fun r => ind (Hit U n.Z K' r.2)) ≤
      risk U ∅ ({ table := t }, {}) + m * ((1 + #(Sess.pairs U)) * Sess.guessed) := by
  have h1 := mean_le_abides (h := laterHost U n.Z g n.counts d a j K) (Inv := fun O R => Gone U n.Z O R.2) (Ψ := fun O R => risk U O R.1)
    (φ := fun r => mean (drawnFrom r.2.2.2) fun st => mean (Common.unif (PairKeys Γ.ρ)) fun K' => ind (Hit U n.Z K' (r.2.1, r.2.2.1, st)))
    (gone_step U n.Z g n.counts d a j K) (risk_step U n.Z g n.counts d a j K) (fun _ => risk_last U n.Z)
    (abides_outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) cheap
    (s := (({ table := t }, {}), (core₀ U n.Z, {}), fun _ => none)) ⟨nofun, finite_none, fun _ e => e.elim⟩
  rw [← now_later_from U n.Z j g n.counts K d a _ _ fun _ s c st =>
    mean (Common.unif (PairKeys Γ.ρ)) fun K' => ind (Hit U n.Z K' (s, c, st)), mean_comm] at h1
  exact h1
theorem risk_before (z) (t : Sess.Table Γ) : mean (tabled g z t) (fun r => risk U ∅ ({ table := r.2 }, {})) ≤
    risk U ∅ ({ table := t }, {}) + moveWeight 0 1 (2 ^ 16) (.oracle z) * ((1 + #(Sess.pairs U)) * Sess.guessed) := by
  rcases z with z | z
  · exact (mean_pure ..).le.trans le_self_add
  refine mean_le _ fun r hr => ?_
  have e : guesses r.2 ⊆ guesses t ∪ Sess.added (fun _ _ => 0) (.ora z) := by
    rw [(mem_tabled g hr).1]; exact guesses_update Set.subset_union_left (fun _ e => .inr e) _
  have e1 : ((seedsIn r.2 ∅).encard : ℝ≥0∞) ≤ (seedsIn t ∅).encard + (1 : ℕ) := by
    exact_mod_cast (seedsIn_le e ∅).trans (add_le_add le_rfl (added_le _ (.ora z)))
  have e2 : ((keysIn r.2).encard : ℝ≥0∞) ≤ (keysIn t).encard + (1 : ℕ) := by
    exact_mod_cast (keysIn_le e).trans (add_le_add le_rfl (added_le _ (.ora z)))
  simp only [risk, moveWeight]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_left e1 _)) (mul_le_mul_right (mul_le_mul_left e2 _) _)).trans_eq ?_
  ring
theorem hidden_late (row : Γ.ρ ∈ rows) (hρ : Γ.Δ.OnRows) {A : OnMoves Γ (Forgery (types Γ))} (cheap : Costs (lateWeight (2 ^ 16)) A n.calls) :
    mean (Common.unif (PairKeys Γ.ρ)) (fun K' => prize (tabled g) (fun w B t => mean (nowFrom U j g K (shift d w) a n B t)
      fun r => ind (Hit U n.Z K' r.2)) A (fun _ => none) + ind ¬ Lone U (mixed U K K')) ≤
      .ofReal ((Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256) := by
  obtain ⟨e1, e2⟩ := card_pairs U row
  have h0 : risk U ∅ ({ table := fun _ => none }, {}) = 0 := by
    have e : guesses (Γ := Γ) (fun _ => none) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h rfl
    simp only [risk, seedsIn, keysIn, e]; simp
  rw [mean_add, prize_mean]
  refine (add_le_add (prize_bound (Inv := fun _ _ => True) (Ψ := fun t => risk U ∅ ({ table := t }, {})) (fun _ _ _ _ _ _ _ => trivial)
    (fun z t _ _ => risk_before U g z t) (fun w B t m hB _ => hidden_from U j g K _ a n B t (costs_outer row hρ hB ..)) cheap trivial)
    ((lone_le U K).trans (mul_le_mul_left (Nat.cast_le.2 (e2.trans (Nat.mul_le_mul_left _
      (show 2 ^ 16 ≤ n.calls by simp only [Numbers.calls]; omega)))) _))).trans_eq ?_
  rw [h0, zero_add, e1, guessed_eq, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    div_eq_mul_inv, show ((Γ.ρ.m : ℝ) + 1 + Γ.ρ.m.choose 2) * n.calls = ((Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls : ℕ) by push_cast; rfl,
    ENNReal.ofReal_natCast]
  push_cast; ring

end Glaze.Game.Generated.Waiting
