import Ml87.ShortLived.Proof.Plan
import Ml87.Common.KeyOnly.Proof.Fixed
import Common.OracleGames.Proof.Mean
import Ml87.Common.Ladder.Proof.Forgery
-- A copy of `ShortLived.Proof.Ends` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A win under a uniform key solves SelfTargetMSIS

The step holds under each fixed function in place of `H`, and so under a random oracle. Until the key is fixed nothing
reads the image, so a uniform image plus the offset is a uniform target. More distinct points than sessions on the
message's digest leave a signature whose point was not set, and there the verifier's hash is `H` itself. -/
noncomputable section
namespace ShortLived.Plan
open Common Common.KeyOnly Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α β : Type} (g : Bytes → Out) (a : Rho × Mat)

/-- A bound under each fixed function holds under a random oracle. -/
theorem pr_le_of_fixed {p p' : Prg Prop} (h : ∀ g, fixed (V := fun _ => Out) g p True ≤ fixed (V := fun _ => Out) g p' True) :
    Pr p ≤ Pr p' := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Ladder.law_eq_lazy, Ladder.law_eq_lazy, ← mean_ind_true, ← mean_ind_true]
  exact averaged _ _ _ (fun _ => Out) (fun _ => unif Out) p p' ind ind fun g =>
    (mean_ind_true _).trans_le ((h g).trans_eq (mean_ind_true _).symm)
theorem bind_le (p : PMF α) {f f' : α → PMF Prop} (h : ∀ x ∈ p.support, f x True ≤ f' x True) :
    p.bind f True ≤ p.bind f' True := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact mean_mono p h
theorem fixed_mapM {F : α → Prg β} {φ : α → β} (h : ∀ x, fixed (V := fun _ => Out) g (F x) = .pure (φ x)) (l : List α) :
    fixed (V := fun _ => Out) g (l.mapM F) = .pure (l.map φ) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl

/-! ## The simulated signer under a fixed function -/
theorem fixed_look (T : Bytes → Option Out) (x : Bytes) : fixed (V := fun _ => Out) g (look T x) = .pure (laid g T x) :=
  fixed_read g T x
def simPure (p : Fixed) : (x : Move S.X S.Off) → Sim → x.Reply × Sim
  | .hash x, st => (laid g st.table x, st)
  | .key _ o, st => match st.t with
    | none => (some (p.key o).1, { st with t := some (p.key o) })
    | some _ => (none, st)
  | .open k msg r o, st => match st.t, st.sessions k with
    | some t, none => if k < S.cap then
        let x := S.form (image a.2 (p.h k) - scale (p.cs' k) t.2)
        let mu := muOf (laid g st.table) (PK.of a t.1) msg
        (some x, ⟨update st.table (mu ++ w1Encode (S.point o x)) (some (p.outs k)), st.t,
          update st.sessions k (some ⟨mu, p.cs k, (p.h k).1, r⟩)⟩)
      else (none, st)
    | _, _ => (none, st)
  | .answer k, st => match st.sessions k with
    | some e => if ∀ j, load st.sessions k j ≤ S.B * 2 ^ 32 then (some e.y, st) else (none, st)
    | none => (none, st)
theorem fixed_simStep (p : Fixed) (x : Move S.X S.Off) (st : Sim) :
    fixed (V := fun _ => Out) g (simStep S a p x st) = .pure (simPure g a p x st) := by
  cases x with
  | hash x => rw [simStep, fixed_map, fixed_look, PMF.pure_map]; rfl
  | key r o => rfl
  | answer k => rfl
  | «open» k msg r o =>
    rcases ht : st.t with _ | T
    · simp only [simStep, simPure, ht]; rfl
    · rcases hs : st.sessions k with _ | e
      · by_cases hk : k < S.cap
        · simp only [simStep, simPure, ht, hs, hk, if_true]
          rw [fixed_bind, fixed_digest (fixed_look g st.table), PMF.pure_bind]; rfl
        · simp only [simStep, simPure, ht, hs, hk, if_false]; rfl
      · simp only [simStep, simPure, ht, hs]; rfl
/-- The run of a program under the simulated signer. -/
def run (p : Fixed) (A : Prog (Move S.X S.Off) Move.Reply α) (st : Sim) : PMF (α × Sim) :=
  fixed (V := fun _ => Out) g (A.serve (simStep S a p) st)
theorem run_ask (p : Fixed) (x : Move S.X S.Off) (k : x.Reply → Prog (Move S.X S.Off) Move.Reply α) (st : Sim) :
    run g a p (.ask x k) st = run g a p (k (simPure g a p x st).1) (simPure g a p x st).2 := by
  rw [run, Prog.serve, ← bind_eq, fixed_bind, fixed_simStep, PMF.pure_bind]; rfl

/-! ## The key as the target -/
/-- Once the key is fixed, no step reads how it is fixed, and it stays. -/
theorem simPure_fixed (p : Fixed) (κ) (x : Move S.X S.Off) {st : Sim} {T} (h : st.t = some T) :
    simPure g a { p with key := κ } x st = simPure g a p x st ∧ (simPure g a p x st).2.t = some T := by
  cases x with
  | hash x => exact ⟨rfl, h⟩
  | key r o => simp only [simPure, h, and_self]
  | answer k => refine ⟨rfl, ?_⟩; rw [simPure]; split <;> [split_ifs; skip] <;> exact h
  | «open» k msg r o => refine ⟨rfl, ?_⟩; rw [simPure]; split <;> [split_ifs; skip] <;> exact h
theorem run_fixed (p : Fixed) (κ) (A : Prog (Move S.X S.Off) Move.Reply α) {st : Sim} {T} (h : st.t = some T) :
    run g a { p with key := κ } A st = run g a p A st := by
  induction A generalizing st with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b h)
  | ask x k ih =>
    obtain ⟨e, e'⟩ := simPure_fixed g a p κ x h
    rw [run_ask, run_ask, e]
    exact ih _ e'
/-- Before the key is fixed, no step but the key's request reads the fixed values, and the state stays. -/
theorem simPure_early (p p' : Fixed) {x : Move S.X S.Off} (hx : ∀ r o, x ≠ .key r o) {st : Sim} (h : st.t = none) :
    simPure g a p x st = simPure g a p' x st ∧ (simPure g a p x st).2 = st := by
  cases x with
  | hash x => exact ⟨rfl, rfl⟩
  | key r o => exact absurd rfl (hx r o)
  | answer k => refine ⟨rfl, ?_⟩; rw [simPure]; split <;> [split_ifs; skip] <;> rfl
  | «open» k msg r o => simp only [simPure, h, and_self]
/-- A uniform image plus the offset is a uniform key, whose image is the key less the offset. -/
theorem run_shift (p : Fixed) (A : Prog (Move S.X S.Off) Move.Reply α) {st : Sim} (h : st.t = none) :
    ((unif (Vec 8 Fq)).bind fun t => run g a { p with key := fun o => (t + o, t) } A st) =
      (unif (Vec 8 Fq)).bind fun t => run g a { p with key := fun o => (t, t - o) } A st := by
  induction A with
  | ret x => rfl
  | draw l k ih =>
    exact (PMF.bind_comm _ l fun t b => run g a { p with key := fun o => (t + o, t) } (k b) st).trans
      ((congrArg l.bind (funext ih)).trans (PMF.bind_comm l _ fun b t => run g a { p with key := fun o => (t, t - o) } (k b) st))
  | ask x k ih =>
    simp only [run_ask]
    by_cases hx : ∃ r o, x = .key r o
    · obtain ⟨r, o, rfl⟩ := hx
      simp only [simPure, h]
      have e : ∀ κ (T : Vec 8 Fq × Vec 8 Fq), run g a { p with key := κ } (k (some T.1)) { st with t := some T } =
          run g a p (k (some T.1)) { st with t := some T } := fun κ T => run_fixed g a p κ _ rfl
      have u := Ladder.unif_shift (T := Vec 8 Fq) o
      rw [PMF.monad_map_eq_map] at u
      conv_lhs => rw [← u, PMF.bind_map]
      refine congrArg _ (funext fun t => ?_)
      have := e (fun o' => (t - o + o', t - o)) (t - o + o, t - o)
      refine this.trans ?_
      rw [sub_add_cancel]
      exact (e (fun o' => (t, t - o')) (t, t - o)).symm
    · have hx' : ∀ r o, x ≠ .key r o := fun r o c => hx ⟨r, o, c⟩
      have e := fun p' => simPure_early g a p' p hx' h
      simp only [(e _).1, (e p).2]
      exact ih _

/-! ## The points that are set -/
/-- The key is the target, and each set point is the point of one session. -/
def Tracked (S : Signer) (t : Vec 8 Fq) (st : Sim) : Prop := (∀ T ∈ st.t, T.1 = t) ∧ ∃ pt : ℕ → Vec 8 (ZMod 16),
  ∀ x, st.table x ≠ none → ∃ k < S.cap, ∃ e ∈ st.sessions k, e.mu.length = 64 ∧ x = e.mu ++ w1Encode (pt k)
theorem tracked_step {p : Fixed} {t} (hp : ∀ o, (p.key o).1 = t) (x : Move S.X S.Off) {st : Sim} (h : Tracked S t st) :
    Tracked S t (simPure g a p x st).2 := by
  cases x with
  | hash x => exact h
  | key r o =>
    rw [simPure]; split
    · exact ⟨fun T hT => Option.some.inj hT ▸ hp o, h.2⟩
    · exact h
  | answer k => rw [simPure]; split <;> [split_ifs; skip] <;> exact h
  | «open» k msg r o =>
    rw [simPure]; split
    · rename_i T _ hk
      split_ifs with c
      · obtain ⟨h1, pt, h2⟩ := h
        refine ⟨h1, update pt k (S.point o (S.form (image a.2 (p.h k) - scale (p.cs' k) T.2))), fun x hx => ?_⟩
        by_cases e : x = muOf (laid g st.table) (PK.of a T.1) msg ++
            w1Encode (S.point o (S.form (image a.2 (p.h k) - scale (p.cs' k) T.2)))
        · exact ⟨k, c, _, update_self .., length_take64 _, by rw [update_self]; exact e⟩
        · obtain ⟨j, hj, y, hy, l, rfl⟩ := h2 x (by simpa only [update_of_ne e] using hx)
          have ne : j ≠ k := fun c => by rw [c, hk] at hy; cases hy
          exact ⟨j, hj, y, by simpa only [update_of_ne ne] using hy, l, by rw [update_of_ne ne]⟩
      · exact h
    · exact h
theorem tracked_run {p : Fixed} {t} (hp : ∀ o, (p.key o).1 = t) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ r ∈ (run g a p A .empty).support, Tracked S t r.2 :=
  fixed_keeps (V := fun _ => Out) g (simStep S a p) (Tracked S t) (fun x s hs r hr => by
    rw [fixed_simStep, PMF.mem_support_pure_iff] at hr
    exact hr ▸ tracked_step g a hp x hs) A .empty ⟨fun _ h => (nomatch h), fun _ => 0, fun _ h => absurd rfl h⟩
/-- More distinct points than sessions on `mu` leave a point that was not set. -/
theorem exists_unset {t} {st : Sim} (h : Tracked S t st) (mu : Bytes) {ws : List (Vec 8 (ZMod 16))} (nd : ws.Nodup)
    (more : ((range S.cap).filter fun k => ∃ e ∈ st.sessions k, e.mu = mu).card < ws.length) :
    ∃ w ∈ ws, st.table (mu ++ w1Encode w) = none := by
  obtain ⟨-, pt, h⟩ := h
  by_contra c
  push Not at c
  have sub : ws.toFinset ⊆ ((range S.cap).filter fun k => ∃ e ∈ st.sessions k, e.mu = mu).image pt := fun w hw => by
    obtain ⟨k, hk, e, he, -, x⟩ := h _ (c w (List.mem_toFinset.1 hw))
    obtain ⟨x1, x2⟩ := commitment_inj x
    exact mem_image.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, e, he, x1.symm⟩, x2.symm⟩
  have := (card_le_card sub).trans card_image_le
  rw [List.toFinset_card_of_nodup nd] at this
  omega

/-! ## The end -/
/-- The first candidate whose point was not set. -/
def pick (table : Bytes → Option Out) (found : List World.Target) : World.Target :=
  (found.find? fun x => table (x.1 ++ w1Encode x.2.1) = none).getD ([], 0, 0)
/-- The test of SelfTargetMSIS on a candidate. -/
def good (t : Vec 8 Fq) (x : World.Target) : Prg Prop := do
  let c ← challengeOf call x.1 x.2.1
  pure (x.1.length = 64 ∧ size (centred x.2.2) ≤ 769537 ∧
    size (centred ((fun k => (523776 * (x.2.1 k).val : Fq)) - (a.2.app x.2.2 - scale c.2 t))) ≤ 769537)
/-- What the challenger of SelfTargetMSIS runs after the reduction's run: the choice of a signature and the test. -/
def solved (t : Vec 8 Fq) (r : (Bytes × List Sig) × Sim) : Prg Prop := do
  let found ← r.1.2.mapM fun sg => do
    let x ← recompute (look r.2.table) (PK.of a t) r.1.1 sg; pure (x.1, x.2.1, sg.z)
  good a t (pick r.2.table found)
theorem wins_le_solved {t} {r : (Bytes × List Sig) × Sim} (h : Tracked S t r.2) :
    fixed (V := fun _ => Out) g (winsWith S (look r.2.table) a r.1 (r.2.t.map (·.1)) r.2.sessions) True ≤
      fixed (V := fun _ => Out) g (solved a t r) True := by
  cases ht : r.2.t with
  | none => simp [winsWith, fixed_pure]
  | some T =>
    obtain rfl := h.1 T ht
    set f := laid g r.2.table
    set pk := PK.of a T.1
    set mu := muOf f pk r.1.1
    have look := fixed_look g r.2.table
    have rc : ∀ s, fixed (V := fun _ => Out) g (recompute (ShortLived.look r.2.table) pk r.1.1 s) =
        .pure (mu, Ladder.w1At pk s (f s.ct), sampleInBall (f s.ct)) := fun s => by
      rw [Ladder.recompute_eq, fixed_bind, fixed_digest look, PMF.pure_bind, fixed_bind, look, PMF.pure_bind]; rfl
    have p1 := fixed_mapM g (fixed_accepts look pk r.1.1) r.1.2
    have p2 := fixed_mapM g (F := fun s => (·.2.1) <$> recompute (ShortLived.look r.2.table) pk r.1.1 s)
      (φ := fun s => Ladder.w1At pk s (f s.ct)) (fun s => by rw [fixed_map, rc, PMF.pure_map]) r.1.2
    have p3 := fixed_mapM g (F := fun sg : Sig => do
        let x ← recompute (ShortLived.look r.2.table) pk r.1.1 sg; pure (x.1, x.2.1, sg.z))
      (φ := fun s => (mu, Ladder.w1At pk s (f s.ct), s.z)) (fun s => by rw [fixed_bind, rc, PMF.pure_bind]; rfl) r.1.2
    rw [Option.map_some, winsWith, solved, fixed_bind, p1, PMF.pure_bind, fixed_bind, points, p2, PMF.pure_bind, fixed_bind,
      fixed_digest look, PMF.pure_bind, fixed_bind, p3, PMF.pure_bind, good, Ladder.challengeOf_eq]
    simp only [fixed_bind, fixed_call, PMF.pure_bind, fixed_pure, PMF.pure_apply]
    split_ifs with win lose
    · rfl
    · refine absurd (eq_true ?_).symm lose
      obtain ⟨ok, nd, more⟩ := of_eq_true win.symm
      obtain ⟨w, hw, un⟩ := exists_unset h mu nd (by rwa [List.length_map])
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hw
      cases hf : (r.1.2.map fun s => (mu, Ladder.w1At pk s (f s.ct), s.z)).find?
          fun x => r.2.table (x.1 ++ w1Encode x.2.1) = none with
      | none => exact absurd (decide_eq_true un) (List.find?_eq_none.1 hf _ (List.mem_map_of_mem hs₀))
      | some x =>
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
        have un : r.2.table (mu ++ w1Encode (Ladder.w1At pk s (f s.ct))) = none := by
          have := List.find?_some hf; simpa only [decide_eq_true_eq] using this
        obtain ⟨⟨hz, hc⟩, -⟩ : acc f pk r.1.1 s := ok _ (List.mem_map_of_mem hs)
        have hc : s.ct = take 64 (g (mu ++ w1Encode (Ladder.w1At pk s (f s.ct)))) := by
          refine hc.trans ?_
          show take 64 (laid g r.2.table (mu ++ w1Encode (Ladder.w1At pk s (f s.ct)))) = _
          rw [laid, un]; rfl
        have free : f s.ct = g s.ct := by
          have : r.2.table s.ct = none := by
            by_contra c
            obtain ⟨pt, h⟩ := h.2
            obtain ⟨k, -, e, -, l, x⟩ := h _ c
            have := congrArg List.length (hc.symm.trans x)
            rw [length_takeHash, List.length_append, l, length_w1Encode] at this
            omega
          show laid g r.2.table s.ct = _
          rw [laid, this]; rfl
        rw [pick, hf, Option.getD_some, ← hc, ← free]
        exact ⟨length_take64 _, show size (centred s.z) ≤ 769537 by omega, Ladder.solves a T.1 s _⟩
    · exact zero_le
    · rfl

/-- SelfTargetMSIS of the reduction, as a program on `H`. -/
def stGame (S : Signer) (W : Widths) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 8 Fq)); let (mu, w1, z) ← toSis W 𝒜 a t
  let (_, c) ← challengeOf call mu w1
  pure (mu.length = 64 ∧ size (centred z) ≤ 769537 ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (a.2.app z - scale c t))) ≤ 769537)
theorem stmsis_eq (S : Signer) (W : Widths) (𝒜 : Adversary S) : World.rom.stmsis87 (toSis W 𝒜) = Pr (stGame S W 𝒜) :=
  Ladder.rom_pr _
theorem toSis_eq (S : Signer) (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) (t : Vec 8 Fq) :
    (toSis W 𝒜 a t : Prg World.Target) = (do
      let x ← ahead S
      let s ← sample (gauss₂ W.s1 W.s2)
      let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
      let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t, t - o), x.1, x.2, kept S x.2, fun k => if hk : k < S.cap then
        (scale (kept S x.2 k) s.1 + (ys ⟨k, hk⟩).1, scale (kept S x.2 k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩) .empty
      let found ← r.1.2.mapM fun sg => do
        let x ← recompute (look r.2.table) (PK.of a t) r.1.1 sg; pure (x.1, x.2.1, sg.z)
      pure (pick r.2.table found) : Prg World.Target) := rfl
theorem ends : Ends := fun S W 𝒜 => by
  rw [stmsis_eq]
  refine pr_le_of_fixed fun g => ?_
  have rhs : fixed (V := fun _ => Out) g (stGame S W 𝒜) = (unif (Rho × Mat)).bind fun a => (unif (Vec 8 Fq)).bind fun t =>
      (fixed (V := fun _ => Out) g (ahead S)).bind fun x => (gauss₂ W.s1 W.s2).bind fun s =>
      (each S.cap fun _ => gauss₂ W.y1 W.y2).bind fun ys =>
      (run g a ⟨fun o => (t, t - o), x.1, x.2, kept S x.2, fun k => if hk : k < S.cap then
        (scale (kept S x.2 k) s.1 + (ys ⟨k, hk⟩).1, scale (kept S x.2 k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩ (𝒜 a) .empty).bind
        fun r => fixed (V := fun _ => Out) g (solved a t r) := by
    simp only [stGame, toSis_eq, run, solved, good, fixed_bind, fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_bind]
  rw [rhs]
  simp only [fixedGame, source, fixed_bind, fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_bind]
  refine bind_le _ fun a _ => ?_
  conv_rhs => rw [PMF.bind_comm (unif (Vec 8 Fq)) (fixed (V := fun _ => Out) g (ahead S))]
  refine bind_le _ fun x _ => ?_
  simp only [PMF.bind_comm (unif (Vec 8 Fq)) (gauss₂ W.s1 W.s2),
    PMF.bind_comm (unif (Vec 8 Fq)) (each S.cap fun _ => gauss₂ W.y1 W.y2)]
  refine bind_le _ fun s _ => bind_le _ fun ys _ => ?_
  let p : Fixed := ⟨fun _ => (0, 0), x.1, x.2, kept S x.2, fun k => if hk : k < S.cap then
    (scale (kept S x.2 k) s.1 + (ys ⟨k, hk⟩).1, scale (kept S x.2 k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩
  have e := congrArg (fun m : PMF _ => (m.bind fun r => fixed (V := fun _ => Out) g
    (winsWith S (look r.2.table) a r.1 (r.2.t.map (·.1)) r.2.sessions)) True) (run_shift g a p (𝒜 a) (st := .empty) rfl)
  simp only [PMF.bind_bind] at e
  refine (e.trans_le (bind_le _ fun t _ => bind_le _ fun r hr => ?_))
  exact wins_le_solved g a (tracked_run g a (p := { p with key := fun o => (t, t - o) }) (fun _ => rfl) (𝒜 a) r hr)
end ShortLived.Plan
