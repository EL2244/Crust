import Ml87.Nilas.Proof.UCloses
import Ml87.Nilas.Proof.UStartsFrame
import Ml87.Nilas.Proof.UPre
import Ml87.Nilas.Proof.Steps.Early
-- A copy of `Nilas.Proof.UStarts` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step A: with no target, the layer plays the box's game -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {α : Type}

/-! ## The box's oracles among all oracles -/
def placeU : LateZ P I → All P I
  | .inl (.h y) => .inr y
  | .inl x => .inl (.inl x)
  | .inr c => .inl (.inr c)
def castU : (z : LateZ P I) → All.Ans P I (placeU z) → LateV P I z
  | .inl (.h _) | .inl (.list _) | .inl (.share ..) | .inl (.key ..) | .inl (.turn _) | .inl (.nonce ..) | .inl (.spin ..)
  | .inr _ => id
theorem placeU_injective : Injective (placeU (P := P) (I := I)) := by
  rintro (x | x) (y | y) e
  · cases x <;> cases y <;> simp_all [placeU]
  · cases x <;> simp [placeU] at e
  · cases y <;> simp [placeU] at e
  · simpa [placeU] using e
theorem placeU_law (z : LateZ P I) : (laws (Local.law P I) (fun _ => unif Out) (placeU z)).map (castU z) =
    laws Point.law Veiled.Cell.law z := by
  rcases z with x | c
  · cases x <;> exact PMF.map_id _
  · exact PMF.map_id _
def movedU (z : LateZ P I) : Prog (All P I) (All.Ans P I) (LateV P I z) := castU z <$> call (placeU z)
variable (γ : (z : All P I) → All.Ans P I z)
def tab₀ : Table P I := fun z => castU z (γ (placeU z))
theorem fixed_movedU (p : Prog (LateZ P I) (LateV P I) α) : fixed γ (p.via movedU) = fixed (tab₀ γ) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem tab_empty {t : Signers P} (h : t.2.table = fun _ => none) : tab γ t = tab₀ γ := by
  funext z
  rcases z with x | c
  · cases x <;> first | rfl | (simp only [tab, h]; rfl)
  · rfl
theorem mine_top : mine P U U = ∅ := Set.eq_empty_of_forall_notMem fun h e => h.1.2.ne e
theorem ran_plainly {t : Signers P} (h : t.2.table = fun _ => none) (s) (p : Steps.Boxed P I U α) (b : Box P U) :
    ran U W γ s (boxed P I U ∅ p b) t = (left (tab₀ γ) U p b).map (·, t) := by
  rw [ran_boxed, tab_empty γ h, left, mine_top]
theorem ran_hashes {t : Signers P} (h : t.2.table = fun _ => none) (s) (p : Prg α) :
    ran U W γ s (p.via fun y => many P I (.hash y)) t = (fixed (hashAt (tab₀ γ)) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun x => (x, t)) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    refine (ran_bind U W γ s (point P I (.h y)) _ t).trans ?_
    rw [ran_point, PMF.pure_bind, tab_empty γ h]
    exact ih _
theorem fixed_onH (g : Table P I) (c) (p : Prg α) : fixed (seen g c) (onH P I p) = fixed (hashAt g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih _

/-! ## The recorded digests against the log -/
variable (g : Table P I)
/-- The party and the vouch of a finished run. -/
def tag (s : Held P I) (ℓ : ℕ) : Option (ℕ × Vouch) := (s.2.runs ℓ).bind fun r => (r.vouch s.1.1).map (r.p, ·)
/-- The Reveals of that party on that vouch whose message has the digest `μ`. -/
def weight (s : Held P I) (ℓ : ℕ) (μ : Bytes) : ℕ :=
  (tag s ℓ).elim 0 fun x => s.2.log.countP fun e => e.1 = x.1 ∧ e.2.1 = x.2 ∧ muAt (bare g) x.2.pk e.2.2 = μ
def Recorded (s : Held P I) (mus : ℕ → ℕ → Option Bytes) : Prop :=
  ∀ ℓ μ, ((Finset.range P.cap).filter fun k => mus ℓ k = some μ).card ≤ weight g s ℓ μ
variable {g}
theorem weight_mono {x : Move P I} {s s' : Held P I} (e : s'.1 = s.1) (m : Moved U x s.2 s'.2) (ℓ μ) :
    weight g s ℓ μ ≤ weight g s' ℓ μ := by
  unfold weight
  cases k : tag s ℓ with
  | none => exact Nat.zero_le _
  | some y =>
    obtain ⟨r, hr, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 k
    obtain ⟨r', hr', l, -⟩ := m.old ℓ r hr
    have : tag s' ℓ = some (r.p, v) := by rw [tag, hr', Option.bind_some, e, l.vouch hv, l.p]; rfl
    rw [this]
    rcases m.log with q | ⟨-, _, q⟩ <;> rw [q]
    simp only [Option.elim_some, List.countP_cons]; exact Nat.le_add_right ..
/-- What a Reveal that passes leaves. -/
theorem reveal_facts {s : Held P I} {b : Box P U} {ℓ n salt ds sum ctx M r} (e : s.2.runs ℓ = some r) :
    ∀ y ∈ (left g U (boxHost P I U (.reveal ℓ n salt ds sum ctx M) s) b).support, y.1.1.isOk → ∃ v, r.vouch s.1.1 = some v ∧
      y.1.2.2.log = (r.p, v, formatted ctx M) :: s.2.log ∧ tag y.1.2 ℓ = some (r.p, v) ∧
      (((y.1.2.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu) = some (muAt (bare g) v.pk (formatted ctx M)) := by
  intro y hy ok
  simp only [boxHost, e] at hy
  split_ifs at hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; cases ok
  obtain ⟨L, q, -⟩ := left_eval g U (noDraw_reveal (a := s.1.1) n salt ds sum ctx M r) b
  rw [left_bind, q, PMF.pure_bind] at hy
  rcases eval_reveal (a := s.1.1) (seen g b.cells) n salt ds sum ctx M r with ⟨_, k⟩ | ⟨o, t, en, ho, ht, -, -, -, -, -, k⟩ <;>
    rw [k] at hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; cases ok
  have hv : r.vouch s.1.1 = some ⟨r.h, o.S, PK.of s.1.1 t, o.terms⟩ := by simp only [Run.vouch, ho, ht]
  simp only [ho, update_self, Run.vouch, ht] at hy
  refine (left_leaves g U (X := fun z : Except Abort Seed × Held P I => z.2.2.log = _ ∧ tag z.2 ℓ = _ ∧
    (((z.2.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu) = _)
    (leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun w => leaves_pure ?_)) _ y hy |> fun k => ⟨_, hv, k⟩)
  refine ⟨rfl, ?_, ?_⟩
  · simp only [tag, Held.put, update_self, Option.bind_some, Run.vouch]; rfl
  · simp only [Held.put, update_self, Option.bind_some, Option.map_some, mu_bare]

/-! ## The relation -/
variable {γ} {q : ℕ × ℕ}
def Above (G : State P I) : Prop := ∀ ℓ, G.next ≤ ℓ → G.runs ℓ = none
theorem Above.lt {G : State P I} (h : Above G) (ℓ r) (e : G.runs ℓ = some r) : ℓ < G.next :=
  not_le.1 fun c => by rw [h ℓ c] at e; cases e
/-- The box's game is lost for the group `q`. -/
def Gone (q : ℕ × ℕ) (e : Held P I × Box P U) : Prop :=
  Above e.1.2 ∧ (e.2.lost ∨ Twins e.1.2 ∨ q.1 ∈ e.1.2.corrupt ∨ e.1.2.keys[q.1]? = none)
structure Core (γ : (z : All P I) → All.Ans P I z) (q : ℕ × ℕ) (e : Held P I × Box P U) (d : Desk P I U) (t : Signers P) : Prop where
  (s : d.s = e.1) (b : d.b = e.2) (grp : d.grp = some q) (flag : d.flag = .fair) (table : t.2.table = fun _ => none)
  (above : Above e.1.2) (below : ∀ ℓ r, e.1.2.runs ℓ = some r → ℓ < U) (mus : Recorded (tab₀ γ) e.1 d.mus)
theorem twins_stay {x : Move P I} {G G' : State P I} (m : Moved U x G G') : Twins G → Twins G' := by
  rintro ⟨ℓ, ℓ', r, r', e, e', c⟩
  obtain ⟨p, hp, l, -⟩ := m.old ℓ r e
  obtain ⟨p', hp', l', -⟩ := m.old ℓ' r' e'
  refine ⟨ℓ, ℓ', p, p', hp, hp', ?_⟩
  rw [l.h, l'.h, l.L, l'.L]
  exact c.imp id fun ⟨o, o', a, b, c⟩ => ⟨o, o', l.opened o a, l'.opened o' b, c⟩
theorem moved_left (x : Move P I) {s : Held P I} (h : Above s.2) (b : Box P U) : ∀ y ∈ (left g U (boxHost P I U x s) b).support,
    (y.1.2.1 = s.1 ∧ Moved U x s.2 y.1.2.2) ∧ Above y.1.2.2 :=
  left_leaves g U ((moved_boxHost x s h.lt).and (above_boxHost x s h)) b
theorem gone_stays (x : Move P I) {e : Held P I × Box P U} (h : Gone q e) :
    ∀ y ∈ (left g U (boxHost P I U x e.1) e.2).support, Gone q (y.1.2, y.2) := fun y hy => by
  obtain ⟨⟨-, m⟩, a⟩ := moved_left x h.1 e.2 y hy
  exact ⟨a, h.2.imp (fun l => left_lost g U _ _ l y hy) (.imp (twins_stay m) (.imp (m.corrupt _) fun c => m.keys ▸ c))⟩
theorem Core.after {e : Held P I × Box P U} {d : Desk P I U} {t} (h : Core γ q e d t) (x : Move P I) :
    ∀ y ∈ (left (tab₀ γ) U (boxHost P I U x e.1) e.2).support, Gone q (y.1.2, y.2) ∨
      (d.after y.1.2 y.2 = { d with s := y.1.2, b := y.2 } ∧ Core γ q (y.1.2, y.2) { d with s := y.1.2, b := y.2 } t) := fun y hy => by
  obtain ⟨⟨f, m⟩, a⟩ := moved_left x h.above e.2 y hy
  by_cases c : y.2.lost ∨ Twins y.1.2.2
  · exact .inl ⟨a, c.imp id .inl⟩
  refine .inr ⟨raise_not c _, rfl, rfl, h.grp, h.flag, h.table, a, fun ℓ r hr => ?_, fun ℓ μ => (h.mus ℓ μ).trans (weight_mono f m ℓ μ)⟩
  cases k : e.1.2.runs ℓ with
  | none => exact (m.new ℓ r hr k).2.1
  | some r => exact h.below ℓ r k
theorem offer_over {s : Held P I} (h : U ≤ s.2.next) (J J' p L i) (b : Box P U) :
    boxed P I U J (boxHost P I U (.offer p L i) s) b = boxed P I U J' (boxHost P I U (.offer p L i) s) b := by
  have no : handle P U s.2.next 0 = none := dif_neg fun c => not_lt.2 h c.1
  simp only [boxHost, commitAt, no]
  split
  · split_ifs <;> rfl
  · rfl
/-- With no target, a move is the box's move, and the relation holds after it unless the game is lost. -/
theorem host_plainly {e : Held P I × Box P U} {d : Desk P I U} {t} (h : Core γ q e d t) (x : Move P I) :
    ∃ f : (x.Reply × Held P I) × Box P U → Desk P I U,
      host P I ∅ U U x d = (fun r => (r.1.1, f r)) <$> boxed P I U ∅ (boxHost P I U x e.1) e.2 ∧
      ∀ y ∈ (left (tab₀ γ) U (boxHost P I U x e.1) e.2).support, Gone q (y.1.2, y.2) ∨ Core γ q (y.1.2, y.2) (f y) t := by
  obtain ⟨s, b⟩ := e
  obtain rfl : d.s = s := h.s
  obtain rfl : d.b = b := h.b
  have no (ℓ) : ¬ (U ≤ ℓ ∧ d.InGroup ℓ) := fun ⟨a, r, e, _⟩ => not_lt.2 a (h.below ℓ r e)
  have plainly (x : Move P I) : ∀ y ∈ (left (tab₀ γ) U (boxHost P I U x d.s) d.b).support,
      Gone q (y.1.2, y.2) ∨ Core γ q (y.1.2, y.2) (d.after y.1.2 y.2) t := fun y hy =>
    (h.after x y hy).imp id fun k => by rw [k.1]; exact k.2
  cases x with
  | point x =>
    refine ⟨fun _ => d, ?_, fun y hy => .inr ?_⟩
    · show _ = _ <$> boxed P I U ∅ ((·, d.s) <$> route P I U x) d.b
      simp only [host, boxed, Common.serve_map, Functor.map_map]
    · rw [show boxHost P I U (.point x) d.s = (·, d.s) <$> route P I U x from rfl, left_map, left_route, PMF.pure_map,
        PMF.mem_support_pure_iff] at hy
      subst hy; exact h
  | offer p L i =>
    refine ⟨fun r => if r.1.1.isOk then { d.after r.1.2 r.2 with grp := some q } else d.after r.1.2 r.2, ?_, fun y hy => ?_⟩
    · simp only [host, h.grp, reduceCtorEq, false_and, if_false, plain, Functor.map_map]
      split_ifs with c
      · rw [offer_over c.1 _ ∅]
      · rfl
    · refine (plainly _ y hy).imp id fun k => ?_
      dsimp only
      split_ifs
      · exact ⟨k.s, k.b, rfl, k.flag, k.table, k.above, k.below, k.mus⟩
      · exact k
  | «open» ℓ S ds salt sum terms =>
    refine ⟨_, ?_, plainly _⟩
    simp only [host]
    split
    · rw [if_neg fun c => no ℓ ⟨c.1, c.2.1⟩]; rfl
    · rfl
  | commit ℓ => exact ⟨_, by simp only [host, if_neg (no ℓ)]; rfl, plainly _⟩
  | finish ℓ ops =>
    refine ⟨_, ?_, plainly _⟩
    simp only [host, plain, Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => by rw [raise_not fun c => no ℓ ⟨c.1, c.2.1⟩])
  | answer ℓ n ops =>
    refine ⟨_, ?_, plainly _⟩
    simp only [host]
    exact (congrArg _ (funext fun y => if_neg fun c => no ℓ ⟨c.1, c.2.1⟩)).trans (bind_pure _)
  | other p ctx M => exact ⟨_, rfl, plainly _⟩
  | corrupt p =>
    refine ⟨fun r => (d.after r.1.2 r.2).raise (d.grp.map (·.1) = some p) .lost, by simp only [host, plain, Functor.map_map],
      fun y hy => ?_⟩
    by_cases c : q.1 = p
    · obtain ⟨⟨-, m⟩, a⟩ := moved_left _ h.above d.b y hy
      refine .inl ⟨a, .inr (.inr ?_)⟩
      cases k : d.s.2.keys[p]? with
      | none => exact .inr (by rw [c, m.keys, k])
      | some _ => exact .inl (c ▸ m.hit p rfl (by rw [k]; rfl))
    · dsimp only
      rw [raise_not fun k : d.grp.map (·.1) = some p => c (by rw [h.grp] at k; exact Option.some.inj k)]
      exact plainly _ y hy
  | reveal ℓ n salt ds sum ctx M =>
    cases e : d.s.2.runs ℓ with
    | none => exact ⟨_, by simp only [host, e]; rfl, plainly _⟩
    | some r =>
      refine ⟨fun y => if y.1.1.isOk then (d.after y.1.2 y.2).record (U ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count else d.after y.1.2 y.2, ?_,
        fun y hy => ?_⟩
      · simp only [host, e]
        rw [if_neg fun c => no ℓ ⟨c.1, c.2.1⟩, plain, Functor.map_map]
      dsimp only
      split_ifs with ok
      swap
      · exact plainly _ y hy
      refine (h.after _ y hy).imp id fun k => ?_
      obtain ⟨v, hv, lg, tg, mu⟩ := reveal_facts e y hy ok
      rw [k.1, Desk.record, raise_not fun c => no ℓ c.1]
      refine ⟨rfl, rfl, h.grp, h.flag, h.table, k.2.above, k.2.below, fun m μ => ?_⟩
      by_cases c : m = ℓ
      swap
      · simpa only [update_of_ne c] using k.2.mus m μ
      subst c
      have old := h.mus m μ
      have t0 : tag d.s m = some (r.p, v) := by rw [tag, e, Option.bind_some, hv]; rfl
      simp only [weight, t0, tg, lg, Option.elim_some, List.countP_cons, update_self, mu] at old ⊢
      by_cases w : muAt (bare (tab₀ γ)) v.pk (formatted ctx M) = μ
      · refine (Finset.card_le_card (t := insert r.count _) fun j hj => ?_).trans ((Finset.card_insert_le ..).trans
          (add_le_add old (by simp [w])))
        by_cases cj : j = r.count
        · exact cj ▸ Finset.mem_insert_self ..
        · rw [Finset.mem_filter, update_of_ne cj] at hj
          exact Finset.mem_insert_of_mem (Finset.mem_filter.2 hj)
      · refine (Finset.card_le_card fun j hj => ?_).trans (old.trans (Nat.le_add_right ..))
        rw [Finset.mem_filter] at hj ⊢
        by_cases cj : j = r.count
        · rw [cj, update_self] at hj; exact (w (Option.some.inj hj.2)).elim
        · rwa [update_of_ne cj] at hj

/-! ## The verdicts -/
variable (P I U) in
def verdictG (q : ℕ × ℕ) (out : Output I) (s : Held P I) : Code I.PK P.b Bool := (fun y => decide (afterGroup U q y)) <$> before out s
variable (P I U) in
def groupLayer (n : ℕ) (q : ℕ × ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit (BoxReply P U) Bool :=
  ⟨Held P I, Point I.PK P.b, Point.Ans, Point.law, fun _ => (Plan.first P I n).via (routeOwn P I U), boxHost P I U,
    fun out s => (verdictG P I U q out s).via (routeOwn P I U)⟩
theorem groupCaller_eq (n : ℕ) (𝒜 : Adversary P I) : groupCaller P I U n q 𝒜 = (groupLayer P I U n q).run 𝒜 := by
  funext u
  rw [groupCaller, ← aside_map]
  simp only [Layer.run, groupLayer, verdictG, Hop.via_map, _root_.map_bind]
  rfl
theorem noDraw_verdictG (out : Output I) (s : Held P I) : NoDraw (verdictG P I U q out s) := by
  have hh (y) : NoDraw (hashH (IK := I.PK) (b := P.b) y) := noDraw_call _
  exact noDraw_map _ (noDraw_bind (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_certVouch _ _) fun v => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1)
      fun _ => noDraw_bind (noDraw_apart _ _ _ _) fun _ => trivial)
/-- What the box's verdict shows at a fixed table. -/
theorem win_facts (o : (x : Point I.PK P.b) → x.Ans) {out} {s : Held P I} (h : eval o (verdictG P I U q out s) = true) :
    let pk := out.c.pk s.1.1; let m := formatted out.ctx out.M; let v : Vouch := ⟨o (.list out.L), out.c.S, pk, out.c.terms⟩
    (∀ sg ∈ out.sigs, eval o (accepts hashH 75 pk m sg)) ∧ (out.sigs.map fun sg => (eval o (recompute hashH pk m sg)).2.1).Nodup ∧
      (∀ e ∈ s.2.log, e.2.1 = v → muAt o pk e.2.2 = muAt o pk m → e.2.2 = m) ∧ ¬ Twins s.2 ∧ Winner out s.2 v q.1 ∧
      shown out (some q) = out.sigs ∧ ∃ ℓ < U, ∃ r, s.2.runs ℓ = some r ∧ r.p = q.1 ∧ rank r.L r.i = q.2 ∧ r.vouch s.1.1 = some v := by
  simp only [verdictG, before, afterGroup, tests, eval_bind, eval_mapM, eval_map, eval_pure, apart, eval_mu, certVouch, Nilas.G,
    eval_call, decide_eq_true_iff] at h
  obtain ⟨k, -, far, nd, -, tw, win, sh, ℓ, hℓ, run⟩ := h
  exact ⟨fun sg hs => k.2.2.2 _ (List.mem_map_of_mem hs), nd, fun e he hv c => not_not.1 fun ne => far
    (List.mem_map.2 ⟨_, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa [hv] using ne⟩, rfl⟩, c⟩), tw, win, sh, ℓ,
    Finset.mem_range.1 hℓ, run⟩
theorem left_last {e : Held P I × Box P U} (out : Output I) (D : ∀ b : Box P U, Decidable (¬ b.lost)) :
    fixed g (((verdictG P I U q out e.1).via (routeOwn P I U)).serve (under Point.Ans (Veiled.lateHost (mine P U U))) e.2 >>=
      fun r => second (pure (r.1 && @decide _ (D r.2)))) true ≠ 0 →
      ¬ e.2.lost ∧ eval (seen g e.2.cells) (verdictG P I U q out e.1) = true := by
  obtain ⟨L, k, c⟩ := left_eval g U (noDraw_verdictG (U := U) (q := q) out e.1) e.2
  unfold left at k
  rw [fixed_bind, k, PMF.pure_bind]
  intro n
  have := (PMF.mem_support_pure_iff ..).1 ((PMF.mem_support_iff ..).2 n)
  rw [eq_comm, Bool.and_eq_true, decide_eq_true_iff] at this
  exact ⟨(c this.2).1, this.1⟩
/-- The box's verdict gives the layer's. -/
theorem layer_wins {n : ℕ} (hq : q ∈ groups n) {e : Held P I × Box P U} {d : Desk P I U} {t} (h : Core γ q e d t) {out : Output I}
    (w : eval (seen (tab₀ γ) e.2.cells) (verdictG P I U q out e.1) = true) : fixed γ (endAt P I U W n U out (d, t)) true = 1 := by
  obtain ⟨s, b⟩ := e
  obtain rfl : d.s = s := h.s
  obtain ⟨acc, nd, far, -, ⟨_, -, _, -, -, -, few⟩, sh, ℓ, lt, r, hr, rp, rk, hv⟩ := win_facts _ w
  have some' := List.find?_isSome (xs := List.range U) (p := fun ℓ => decide (d.InGroup ℓ ∧ (d.s.2.runs ℓ).bind (Run.vouch d.s.1.1) =
    some ⟨γ (.inl (.inl (.list out.L))), out.c.S, out.c.pk d.s.1.1, out.c.terms⟩)) |>.2
    ⟨ℓ, List.mem_range.2 lt, decide_eq_true ⟨⟨r, hr, by rw [h.grp, rp, rk]⟩, by rw [hr]; exact hv⟩⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 some'
  have found := List.find?_some hm
  obtain ⟨⟨r', hr', gr⟩, hv'⟩ := of_decide_eq_true found
  rw [hr', Option.bind_some] at hv'
  have rec' := h.mus m (muAt (bare (tab₀ γ)) (out.c.pk d.s.1.1) (formatted out.ctx out.M))
  have tg : tag d.s m = some (q.1, ⟨γ (.inl (.inl (.list out.L))), out.c.S, out.c.pk d.s.1.1, out.c.terms⟩) := by
    rw [tag, hr', Option.bind_some, hv', show r'.p = q.1 from (congrArg Prod.fst (Option.some.inj (h.grp.symm.trans gr))).symm]; rfl
  obtain ⟨k, hk, pk⟩ : ∃ k, r'.key = some k ∧ PK.of d.s.1.1 k = out.c.pk d.s.1.1 := by
    unfold Run.vouch at hv'
    split at hv'
    next o k _ hk => exact ⟨k, hk, congrArg Vouch.pk (Option.some.inj hv')⟩
    · cases hv'
  rw [endAt, fixed_map]
  show (ran U W γ U (last P I n out d) t).map _ true = 1
  rw [last, ran_bind, show ran U W γ U (side P I (.inl (.list out.L))) t = .pure (γ (.inl (.inl (.list out.L))), t) from rfl,
    PMF.pure_bind]
  simp only [h.grp, sh, ran_bind, PMF.pure_bind, hm, Option.bind_some, hr', hk, Option.getD_some, ran_hashes γ h.table,
    fixed_eval _ (noDraw_winsWith ..), PMF.pure_map, ran_pure]
  rw [@decide_eq_true _ (propDecidable _), PMF.pure_apply_self]
  refine ⟨⟨q, hq, rfl⟩, .inr ⟨h.flag, ?_⟩⟩
  simp only [winsWith, eval_bind, eval_mapM, points, eval_pure, pk, hash_accepts b.cells, hash_digest]
  refine ⟨fun x hx => ?_, by simpa only [eval_map, hash_recompute b.cells] using nd, lt_of_le_of_lt (le_trans
    (Finset.card_le_card fun j hj => ?_) (rec'.trans ?_)) few⟩
  · obtain ⟨sg, hs, rfl⟩ := List.mem_map.1 hx; exact acc sg hs
  · obtain ⟨a, x, hx, c⟩ := Finset.mem_filter.1 hj
    obtain ⟨μ, hμ, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact Finset.mem_filter.2 ⟨a, hμ.trans (congrArg some c)⟩
  · rw [weight, tg, Option.elim_some, State.approvals, List.count_eq_countP]
    refine List.countP_mono_left fun e he c => ?_
    obtain ⟨c1, c2, c3⟩ := of_decide_eq_true c
    exact beq_iff_eq.2 (Prod.ext c1 (Prod.ext c2 (far e he c2 c3)))

theorem starts : Starts := by
  intro P I U W n 𝒜 q hq
  rw [groupCaller_eq, worth_on]
  refine (comp_on (groupLayer P I U n q) _ _ _ _ 𝒜).trans_le ((on_via (ν' := laws (Local.law P I) fun _ => unif Out) movedU
    (fun p => tables.1 _ _ _ _ _ _ _ placeU castU p placeU_injective placeU_law) _ _ _ 𝒜).ge.trans ?_)
  unfold Law.nest
  simp only [groupLayer]
  rw [show Veiled.lateHost (∅ : Set (Handle P U)) = Veiled.lateHost (mine P U U) by rw [mine_top]]
  refine on_le_until _ (Gone q) (fun γ e e' => Gone q e ∨ Core γ q e e'.1 e'.2) (fun γ F F' H => ?_) (fun γ x e b y hy => ?_)
    (fun γ out e b => ?_) (fun γ x e e' F F' R nb _ H => ?_) (fun γ out e e' R nb => ?_) 𝒜
  · let b₀ : Box P U := ⟨[], fun _ => none, [], [], fun _ => none, False⟩
    let d₀ (s : Held P I) : Desk P I U := ⟨s, b₀, some q, fun _ => none, fun _ _ => 0, fun _ _ => none, .fair⟩
    rw [fixed_movedU]
    refine le_trans (le_of_eq ?_) ((tracks_own (tab₀ γ) U (Plan.first P I n) b₀ (fun y => F (y.1.1, y.1.2, y.2))
      (fun y => ⨅ (t : Signers P) (_ : t.2.table = fun _ => none), F' (y.1, d₀ y.2, t)) (fun _ b => b.elim) fun y a k => ?_).trans ?_)
    · exact (congrArg (avg · F) (fixed_map ..)).trans (avg_map ..)
    · obtain ⟨m, L, rfl⟩ := k
      obtain ⟨keys, e⟩ := leaves_fixed _ (Early.first_start n) a m
      have ab : Above a.2.2 := by rw [e]; exact fun _ _ => rfl
      refine le_iInf₂ fun t ht => H _ _ _ ?_
      by_cases l : L
      · exact .inl ⟨ab, .inl l⟩
      · exact .inr ⟨rfl, by rw [eq_false l], rfl, rfl, ht, ab, by rw [e]; exact nofun, fun _ _ => by simp [d₀]⟩
    · simp only [startAt, Plan.first, manyFirst, fixed_bind, fixed_second, fixed_draw', fixed_pure, avg_bind', avg_pure, fixed_map, avg_map]
      refine avg_le_avg fun a _ => ?_
      show _ ≤ avg (ran U W γ U (first P I U n (some q) a) (a, .empty)) _
      rw [first, ran_bind, avg_bind']
      have news (k) (t : Signers P) (ht : t.2.table = fun _ => none) :
          ∀ y ∈ (ran U W γ U (each k fun _ => many P I .new) t).support, y.2.2.table = fun _ => none := by
        induction k generalizing t with
        | zero => intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ht
        | succ k ih =>
          intro y hy
          simp only [each, ran_bind, PMF.mem_support_bind_iff, ran_pure, PMF.mem_support_pure_iff] at hy
          obtain ⟨z, hz, z', hz', rfl⟩ := hy
          refine ih z.2 ?_ z' hz'
          rw [ran_many] at hz
          refine leaves_fixed _ (X := fun z : Option ℕ × Signers P => z.2.2.table = fun _ => none) (Leaves.map _ ?_) z hz
          exact leaves_ite (fun _ => leaves_seq _ fun _ => ht) fun _ => ht
      refine (avg_const _ _).ge.trans (avg_le_avg fun y hy => ?_)
      rw [ran_bind, ← via_each, ran_hashes γ (news U _ rfl y hy), avg_bind', avg_map, onH, ← via_each]
      refine (congrArg (avg · _) (fixed_onH (tab₀ γ) _ _)).trans_le (avg_le_avg fun ks _ => ?_)
      refine (iInf₂_le y.2 (news U _ rfl y hy)).trans_eq ?_
      show _ = avg (PMF.pure _) _
      rw [avg_pure]; rfl
  · rw [fixed_movedU] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ hy :)
    exact gone_stays x b z hz
  · rw [fixed_movedU]
    refine not_not.1 fun c => ?_
    obtain ⟨nl, w⟩ := left_last out (fun _ => propDecidable _) c
    obtain ⟨-, -, -, tw, ⟨_, -, k, hk, np, -⟩, -⟩ := win_facts _ w
    rcases b.2 with l | l | l | l
    exacts [nl l, tw l, np l, by rw [l] at hk; cases hk]
  · obtain ⟨f, e1, e2⟩ := host_plainly (R.resolve_left nb) x
    rw [fixed_movedU, avg_step, e1, ran_map, ran_plainly γ (R.resolve_left nb).table, PMF.map_comp, avg_map]
    exact ((congrArg (avg · F) (fixed_map ..)).trans (avg_map ..)).trans_le (avg_le_avg fun y hy => H _ _ _ (e2 y hy))
  · rw [fixed_movedU]
    refine (eq_or_ne _ 0).elim (fun c => c.trans_le zero_le) fun c => (PMF.coe_le_one ..).trans_eq ?_
    exact (layer_wins hq (R.resolve_left nb) (left_last out (fun _ => propDecidable _) c).2).symm
end Nilas.U
