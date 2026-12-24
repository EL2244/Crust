import ExactSeeds.SlotBatch.Proof.Prep.ComputedOut
import SeedEngine.Proof.Layouts
import ExactSeeds.SlotBatch.Proof.Prep.Relaid
import ExactSeeds.SlotBatch.Proof.Prep.ComputedLaw
import ExactSeeds.SlotBatch.Proof.ValuesLate
import ExactSeeds.Proof.BatchForms
/-! # The program computes a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open SeedEngine.Setting (known)
open scoped BigOperators

variable {N : ℕ} {D : Design N}
theorem plain_program {y : D.Order} (n : 0 < D.n) : Plain (flat y) where
  roles p := by
    rw [show (flat y).role p = role y p from rfl]
    cases p <;> simp only [role] <;> (try split_ifs) <;> dsimp only <;> intros <;> trivial
  claims c := c.elim
  tests _ _ := trivial
  carried s a := by
    simp only [SeedEngine.Setting.Program.knows, flat, address]
    split_ifs <;> rfl
  outputs s o u a := by
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 a).2
    rfl
  reads _ _ _ := ⟨rfl, rfl⟩
  bare s := by
    have := s (.opens (.top ⟨0, n⟩ 0))
    rwa [show (flat _).role (.opens (.top ⟨0, n⟩ 0)) = .opened _ _ .bare from if_pos (lt_max_of_lt_left Nat.one_pos)] at this
theorem early_named (y : D.Order) (t) {e e' : D.setting.Replies} (F : Family)
    (h : ∀ p, (flat y).round p ≤ D.times.enter F → e p = e' p) : named y t e F = named y t e' F := by
  funext x
  refine if_ctx_congr Iff.rfl (fun a => congrArg (· + _) (h _ ?_)) fun _ => rfl
  show (if _ then some _ else none : Option ℕ).getD 0 ≤ _
  split_ifs
  exacts [a ▸ le_rfl, Nat.zero_le _]
theorem carried_eq {π : D.Picker} {y : D.Order} (hy : y.Ok) (get : π.get (program y) = some y) (ρ : Rule) (car : D.setting.Cars)
    (a) (c : Carries y a) : (carried 0 y.r (heldParts (π.reading.start ρ (program y) car) y.r) a.1 a.2 : Fq) =
      D.toQ.symm (car .large a) := by
  have idx (k) (f : Name × Name → Name) (e : Protocol.partsOf y.r k = y.r.attempts.map f) :
      (Protocol.partsOf y.r k).idxOf (f (y.r.attempts.getD a.1 default)) = a.1 := by
    have := (hy.once k).idxOf_getElem a.1 (by rw [e, List.length_map]; exact c.1)
    rw [List.getD_eq_getElem _ _ c.1]
    refine Eq.trans ?_ this
    simp only [e, List.getElem_map]
  refine (congrArg _ (if_pos c)).trans ?_
  simp only [heldParts, join, Reading.start, Picker.reading, get, Option.elim_some, idx .kept _ rfl, idx .fresh _ rfl,
    at_lt _ a.1.2]
  split_ifs with d
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact congrArg (fun t => D.toQ.symm (car .large (a.1, t))) (Fin.ext (by show 768 + (a.2.val - 768) = _; omega))

theorem laid_loose {G : SeedEngine.Setting} [G.Chosen] {P : G.Program} {ℓ : Placing G} (h : ∀ p, ¬ P.Loose p) (p) :
    ¬ (laid P ℓ).Loose p := fun ⟨S, φ, w, c⟩ => by
  have c : roleIn (ℓ.place p) (P.role p) = .loose S φ w := c
  cases e : P.role p <;> rw [e] at c <;> first | exact h p ⟨_, _, _, e⟩ | cases c

theorem computed : Computed := fun N D hs π hD X P get sh => by
  obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 get
  obtain ⟨hy, rfl⟩ := π.ok _ _ get
  have hG : D.batch.Sound := ⟨forms.1, forms.2.2.1 _ hD.most.1 hD.most.2.1, hD.cover⟩
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t, t'⟩ := hD.times
  have req : π.reading.req (program y) = y.r := by simp only [Picker.reading, get, Option.elim_some]
  have pl : Plain (flat y) := plain_program hy.fits.2.2.2
  have loose (p) : ¬ (flat y).Loose p := fun ⟨_, _, _, c⟩ => by have := pl.roles p; rw [c] at this; exact this
  refine prepares_laid (P := flat y) ?_
  change Prepares ((π.link hs).at (program y)) (π.reading.at (program y)) D.A (flat y)
  refine ⟨pl, fun t => ?_,
    ⟨fun F => ⟨(t₀ F).1, (t₀ F).2.trans t₉⟩, by show D.times.enter _ < D.times.enter _; omega⟩, fun t e e' F h => ?_, ?_⟩
  · simp only [Link.at, Reading.at, Picker.link, get, Option.elim_some, req]
    exact streams_law y t
  · simp only [Link.at, Picker.link, get]
    exact early_named y t F h
  intro h x e r ε ξ κ o _ built z old run gives
  let c : Scene D := ⟨y, h, x, e, r, ε, ξ, κ, (o.upTo (D.times.enter · ≤ r)).diff,
    carried 0 y.r (heldParts (π.reading.start (dealing hs).rule (program y) h.car) y.r)⟩
  have ez : z = ⟨D.A, 0, y.r, c.p, c.names, o.upTo (D.times.enter · ≤ r)⟩ := by
    simp only [z, Link.note, Link.at, Reading.at, Picker.link, get, req]; rfl
  have k : c.Ok := ⟨hD, hy, fun n a => by
      have := (sh.places (.node n)).1
      unfold SeedEngine.Setting.Program.Fitted at this
      rw [show (program y).role (.node n) = .kept _ _ from congrArg (roleIn (G := D.setting) _) (if_pos a)] at this
      exact this.1.trans_eq (if_pos a),
    fun p => sh.round_depth (laid_loose loose p),
    by simpa only [Link.at, Picker.link, get, Option.elim_some, Design.plus_eq] using built, carried_eq hy get _ _⟩
  have ex : z.run old ξ κ = c.X := by simp only [old]; rw [ez]; rfl
  have has : z.Has = (D.times.enter · ≤ r) := by
    funext F
    rw [ez]
    exact propext ⟨fun a => by_contra fun b => a (if_neg b), fun a b => nomatch (if_pos a).symm.trans b⟩
  have eo : openedBy c.X.toStart ξ = o := by
    obtain ⟨T, a, b⟩ := gives
    rw [← ex, ← b, opened_eq hG a]; rfl
  have nonce (a : D.times.enter .nonce ≤ r) (b : Tie y.r c.p .nonce (named y (known h.t) e .nonce) 0) : c.δ = c.X.diff := by
    rw [diff_eq (x := c.X) hG (hs _ _ κ ξ c.names c.δ .nonce _ (if_pos a) b)]
    exact (if_pos a).trans (eo ▸ rfl)
  have tied (ties : Ties z) : (D.times.enter .round ≤ r → c.δ = c.X.diff) ∧ c.X.opened.upTo z.Has = z.seen := by
    have fit : Fit z o := ⟨ties, fun a => by
      have : D.times.enter .nonce ≤ r := by rw [has] at a; omega
      exact ⟨has ▸ this, ez ▸ if_pos this⟩⟩
    have tr := run_true hG fit κ (y := old) (ex ▸ eo :)
    refine ⟨fun a => nonce (by omega) ?_, ?_⟩
    · have := ties .nonce (named y (known h.t) e .nonce) (ez ▸ if_pos (show D.times.enter .nonce ≤ r by omega))
      rw [ez] at this
      exact this
    · rw [upTo_eq hG (ex ▸ tr), show openedBy c.X.toStart c.X.ξ = o from eo, has, ez]
  have read : ((π.link hs).at (program y)).read (flat y) z.pieces z.seen = read y c.p z.seen := by
    simp only [Link.at, Picker.link, get, Option.elim_some]; rw [ez]
  have sum : z.seen.sum = c.X.sum := by rw [ez, ← eo]; rfl
  have exact : ((π.link hs).at (program y)).Exact (flat y) z.pieces z.seen e ↔
      ∀ l : Fin D.n, l < 1536 * y.r.gates → e (.sum l) = D.toQ (c.X.sum (l / 1536) (Scene.spot l)) := by
    simp only [Link.at, Picker.link, get, Option.mem_def, Option.some.injEq, forall_eq', sum]
  refine ⟨fun ties p how ⟨S, φ, a⟩ le => ?_, fun p S term ws cut fixed w a => ?_, fun done => ⟨⟨fun g => ?_, fun g _ => ?_⟩, ?_⟩⟩
  · obtain ⟨H, up⟩ := tied ties
    rw [read, ← up, has]
    cases p with
    | opens q =>
      have b : D.InUse y.r q := by by_contra b; cases (if_neg b).symm.trans a
      rw [show (flat y).round (.opens q) = _ from if_pos b] at le
      refine (k.right_opens b (k.until H le)).trans ?_
      cases q <;> simp only [Times.opens] at le <;> simp only [Design.read, opened, Opened.upTo]
      · rw [if_pos (by omega)]
      · rw [if_pos (by omega)]
      · rw [if_pos (show D.times.enter .digit ≤ r by omega)]
      · rw [if_pos ⟨by omega, by omega, by omega⟩]
    | diff l =>
      have b : l < D.count y.r .round := by by_contra b; cases (if_neg b).symm.trans a
      rw [show (flat y).round (.diff l) = _ from if_pos b] at le
      refine (k.right_diff b (k.until H le)).trans ?_
      simp only [Design.read, Opened.upTo]
      rw [if_pos (by omega)]; rfl
    | enter i | node n | power u l n | sum l => simp only [flat, role] at a; split_ifs at a
  · rw [read]
    cases p with
    | sum l =>
      have b : l < 1536 * y.r.gates := by by_contra b; cases (if_neg b).symm.trans a
      obtain ⟨rfl, -⟩ := SeedEngine.Setting.Role.sum.inj ((Scene.role_sum (c := c) b).symm.trans a)
      refine (k.sum_honest b w).trans ?_
      simp only [Design.read, sum]; rfl
    | enter i | node n | opens q | power u l n | diff l => simp only [flat, role] at a; split_ifs at a
  · have all (F) : D.times.enter F ≤ r := ((t₀ F).2.trans t₉).trans done
    have col {a} (u : D.Used y.r a) : c.P.gap h c.run ⟨_, .inl a, rfl⟩ = 0 :=
      congrFun (g ⟨y.dealer a.2.2, mem_filter.2 ⟨mem_univ _, .inl a, if_pos u⟩⟩) _
    have tie (F δ) (e : F = .round → c.δ = c.X.diff ∧ δ = c.δ) : Tie y.r c.p F (named y (known h.t) c.e F) δ :=
      ⟨inverts hD hy _ _, hy.fits.1, fun a fa u d => fa ▸ (k.gap_inside done u d (by
        by_cases s : a.1 = .round
        · obtain ⟨H, rfl⟩ := e (by rw [← fa, s]; rfl)
          exact k.seen_last H (Nat.lt_succ_self _) (Nat.succ_le_succ (t₉.trans done)) a
        · exact shift_congr a fun b => (s b).elim)).1 (col u)⟩
    have H := nonce (all _) (tie .nonce 0 nofun)
    refine ⟨fun F v a => ?_, exact.2 fun l b => ?_⟩
    · rw [ez] at a ⊢
      obtain rfl := Option.some.inj ((if_pos (all F)).symm.trans a)
      exact tie F _ fun b => ⟨H, if_pos b⟩
    · have := congrFun (g ⟨y.leader l ⟨0, hD.setting.one⟩, mem_filter.2 ⟨mem_univ _, .inr (l, _), if_pos b⟩⟩) ⟨_, .inr l, rfl⟩
      exact (sub_eq_zero.1 ((if_pos b).symm.trans ((k.gap_gate done l).symm.trans this))).symm
  · have all (F) : D.times.enter F ≤ r := ((t₀ F).2.trans t₉).trans done
    have H := (tied g.1).1 (all _)
    funext ι
    rcases ι with ⟨_, a | l, rfl⟩
    · by_cases u : D.Used y.r a
      · by_cases d : c.p.inside a.2.2
        · have := g.1 a.1.family (named y (known h.t) e a.1.family) (ez ▸ if_pos (all _))
          rw [ez] at this
          refine (k.gap_inside done u d ?_).2 (this.2.2 a rfl u d)
          refine (k.seen_last H (Nat.lt_succ_self _) (Nat.succ_le_succ (t₉.trans done)) a).trans (shift_congr a fun b => ?_)
          exact (if_pos (by rw [b]; rfl)).symm
        · exact k.gap_outside H done d
      · exact (k.gap_column a).trans (if_neg u)
    · refine (k.gap_gate done l).trans ?_
      split_ifs with b
      exacts [sub_eq_zero.2 (exact.1 g.2 l b).symm, rfl]
  · intro ties ok
    have all (F) : z.Has F := has ▸ ((t₀ F).2.trans t₉).trans done
    obtain ⟨H, up⟩ := tied ties
    have u := k.until H (Nat.succ_le_succ done)
    have gv : z.Gives = c.X.opened.Gives D.batch 0 y.r := by
      funext P i
      rw [Note.Gives, ← up, upTo_all _ all, ez, and_iff_right (ez ▸ all)]
    rw [gv]
    refine ⟨?_, fun s q w a => ?_⟩
    · simp only [Reading.at, Picker.reading, get, Option.elim_some]
      exact (congrArg (·.Gives D.batch 0 y.r) ((Scene.seen_pub (c := c) _).trans (k.seen_run u))).trans k.last.2.2
    · obtain ⟨w, b, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 a).2
      rw [ex, show z.r = y.r from ez ▸ rfl]
      exact k.outputs u done (exact.1 ok) s q.1 b
end ExactSeeds.SlotBatch.Prep.Proof
