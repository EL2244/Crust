import Ml87.ShortLived.Proof.AnsweredPlan
import Ml87.ShortLived.Proof.Returns
import Ml87.ShortLived.Proof.Ends
-- A copy of `ShortLived.Proof.AnsweredIdeal` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The simulated signer with the test for a point that was not set

The steps Copies, Deconvolves, Returns and Ends of `ShortLived.Proof.Plan` with `unsetWith` as the last test, and the step from the
noted points to the points that were set. -/
noncomputable section
namespace ShortLived.Answered
open Common Common.Ladder ShortLived ShortLived.Plan ShortLived.Hints Classical Finset Function
open scoped ENNReal
variable {S : Signer} {W : Widths} {eS μ : ℝ}

/-! ## From real hints to a uniform key -/
/-- The run of the simulated signer on the image `t` and the hints `hs`, with the last test. -/
def onImage (𝒜 : Adversary S) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Vec 8 Fq) (hs : Fin S.cap → Pair) :
    Prg Prop := do
  let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t + o, t), x.1, x.2, kept S x.2,
    fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩) .empty
  unsetWith r.2.table a r.1 (r.2.t.map (·.1))
theorem real_same (𝒜 : Adversary S) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Pair → Vec 8 Fq) :
    Same (do let s ← sample (gauss₂ W.s1 W.s2); let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
             onImage 𝒜 a x (t s) fun k => (scale (kept S x.2 k) s.1 + (ys k).1, scale (kept S x.2 k) s.2 + (ys k).2))
      (do let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k); onImage 𝒜 a x (t y.1) y.2) :=
  .symm ((Same.sample_bind _ _ _).trans (Same.right _ fun _ => (Same.sample_bind _ _ _).trans
    (Same.right _ fun _ => Same.sample_pure _ _)))
theorem copies (fit : S.Fit W eS μ) (𝒜 : Adversary S) : Pr (unsetGame S W .real 𝒜) ≤ chi S * Pr (unsetGame S W .copy 𝒜) := by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr, ← rom_pr]
  change World.rom.env.Pr _ ≤ chi S * World.rom.env.Pr _
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s =>
    win_bind_le_mul_of _ (ahead_light S) _ fun x s hx => ?_
  refine (same_win _ (real_same 𝒜 a x (Common.image a.2)) s).trans_le ?_
  exact win_sample_le _ ((real_le_copy _ s1 s2 y1 y2 (by exact_mod_cast hB) (fills fit hx).1 (fills fit hx).2).mono
    (band_le S.cap)) (fun y => onImage 𝒜 a x (Common.image a.2 y.1) y.2) s
theorem deconvolves (fit : S.Fit W eS μ) (𝒜 : Adversary S) : Pr (unsetGame S W .copy 𝒜) ≤
    Real.exp (1792 * slack (Widths.post S.B W.s1 W.y1) + 2048 * slack (Widths.post S.B W.s2 W.y2)) *
      World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (Common.image a.2 (← sample Stock.key))) := by
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; toKey W 𝒜 a (Common.image a.2 (← sample Stock.key)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S
          let y ← sample (Stock.key.bind fun u => (copied W S.B fun k : Fin S.cap => kept S x.2 k).map fun y => (u + y.1, y.2))
          onImage 𝒜 a x (Common.image a.2 y.1) y.2) := by
    refine Same.right _ fun a => (Same.sample_comm Stock.key (ahead S) fun u x =>
      sample (copied W S.B fun k : Fin S.cap => kept S x.2 k) >>= fun y =>
        onImage 𝒜 a x (Common.image a.2 u + Common.image a.2 y.1) y.2).trans (Same.right _ fun x => ?_)
    refine .symm ((Same.sample_bind Stock.key _ _).trans (Same.right _ fun u => (Same.sample_map _ _ _).trans ?_))
    simp only [image_add']
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (same.pr World.rom.env).ge (Real.exp_pos _).le)
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s => win_bind_le_mul _ _ _ fun x s => ?_
  exact win_sample_le _ (copiedShare_le W S.B _ (by linarith [fit.posterior.1]) (by linarith [fit.posterior.2]))
    (fun y => onImage 𝒜 a x (Common.image a.2 y.1) y.2) s
theorem returns (fit : S.Fit W eS μ) (𝒜 : Adversary S) :
    World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _))) ≤ chi S * Pr (unsetGame S W .dummy 𝒜) := by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let b ← sample (unif (Vec 8 Fq))
          let y : Pair × (Fin S.cap → Pair) ← sample (copied W S.B fun k : Fin S.cap => kept S x.2 k)
          onImage 𝒜 a x (b + Common.image a.2 y.1) y.2) :=
    Same.right _ fun a => Same.sample_comm (unif (Vec 8 Fq)) (ahead S) fun b x =>
      sample (copied W S.B fun k : Fin S.cap => kept S x.2 k) >>= fun y => onImage 𝒜 a x (b + Common.image a.2 y.1) y.2
  have same' : Same (unsetGame S W .dummy 𝒜)
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let t ← sample (unif (Vec 8 Fq))
          let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k)
          onImage 𝒜 a x t y.2) :=
    Same.right _ fun a => Same.right _ fun x => Same.right (sample (unif (Vec 8 Fq))) fun t => real_same 𝒜 a x fun _ => t
  refine (same.pr World.rom.env).trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left (same'.pr World.rom.env).ge (Real.exp_pos _).le))
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s =>
    win_bind_le_mul_of _ (ahead_light S) _ fun x s hx => win_uniform_le _ s (onImage 𝒜 a x) (Common.image a.2) fun G => ?_
  refine (copy_le_real _ (measurable_restAt ?_ ?_) y1 y2 (by exact_mod_cast hB) (fills fit hx).1 (fills fit hx).2 G).trans
    (mul_le_mul_left (band_le S.cap) _)
  exacts [by linarith [fit.posterior.1], by linarith [fit.posterior.2]]

/-! ## The last tests at a fixed function -/
section Fixed
open Common.KeyOnly
variable (g : Bytes → Out) (a : Rho × Mat)
theorem fixed_recompute {h : Bytes → Prg Out} {f : Bytes → Out} (e : ∀ x, fixed (V := fun _ => Out) g (h x) = .pure (f x))
    (pk : PK) (m : Bytes) (s : Sig) : fixed (V := fun _ => Out) g (recompute h pk m s) =
      .pure (muOf f pk m, Ladder.w1At pk s (f s.ct), sampleInBall (f s.ct)) := by
  rw [Ladder.recompute_eq, fixed_bind, fixed_digest e, PMF.pure_bind, fixed_bind, e, PMF.pure_bind]; rfl
theorem fixed_points {h : Bytes → Prg Out} {f : Bytes → Out} (e : ∀ x, fixed (V := fun _ => Out) g (h x) = .pure (f x))
    (pk : PK) (m : Bytes) (l : List Sig) :
    fixed (V := fun _ => Out) g (points h pk m l) = .pure (l.map fun s => Ladder.w1At pk s (f s.ct)) := by
  rw [points]
  exact fixed_mapM g (fun s => by rw [fixed_map, fixed_recompute g e, PMF.pure_map]) l
theorem fixed_unsetWith (T : Bytes → Option Out) (out : Bytes × List Sig) (t : Vec 8 Fq) :
    fixed (V := fun _ => Out) g (unsetWith T a out (some t)) =
      .pure ((∀ b ∈ out.2.map (acc (laid g T) (PK.of a t) out.1), b) ∧
        ∃ w ∈ out.2.map fun s => Ladder.w1At (PK.of a t) s (laid g T s.ct),
          T (muOf (laid g T) (PK.of a t) out.1 ++ w1Encode w) = none) := by
  have look := fixed_look g T
  rw [unsetWith, fixed_bind, fixed_mapM g (fixed_accepts look _ out.1) out.2, PMF.pure_bind, fixed_bind, fixed_points g look,
    PMF.pure_bind, fixed_bind, fixed_digest look, PMF.pure_bind]
  rfl
theorem fixed_apartTest (x : Noted) (t : Vec 8 Fq) (ds : ℕ → Option Bytes) :
    fixed (V := fun _ => Out) g (apartTest x (some t) ds) =
      .pure ((∀ b ∈ x.2.1.2.map (acc g (PK.of x.1 t) x.2.1.1), b) ∧
        ∃ w ∈ x.2.1.2.map fun s => Ladder.w1At (PK.of x.1 t) s (g s.ct),
          ∀ k, ds k = some (muOf g (PK.of x.1 t) x.2.1.1) → x.2.2 k ≠ some w) := by
  have e : ∀ y, fixed (V := fun _ => Out) g (call y : Prg Out) = .pure (g y) := fun _ => rfl
  rw [apartTest]
  rw [fixed_bind, fixed_mapM g (fixed_accepts e _ x.2.1.1) x.2.1.2, PMF.pure_bind, fixed_bind, fixed_points g e,
    PMF.pure_bind, fixed_bind, fixed_digest e, PMF.pure_bind]
  rfl
theorem pure_le {p q : Prop} (h : p → q) : (PMF.pure p : PMF Prop) True ≤ PMF.pure q True := by
  by_cases c : p
  · rw [eq_true c, eq_true (h c)]
  · rw [PMF.pure_apply, if_neg fun e : True = p => c (e ▸ trivial)]; exact zero_le

/-! ## The end -/
theorem unset_le_solved {t} {r : (Bytes × List Sig) × Sim} (h : Tracked S t r.2) :
    fixed (V := fun _ => Out) g (unsetWith r.2.table a r.1 (r.2.t.map (·.1))) True ≤
      fixed (V := fun _ => Out) g (solved a t r) True := by
  cases ht : r.2.t with
  | none => simp [unsetWith, fixed_pure]
  | some T =>
    obtain rfl := h.1 T ht
    rw [Option.map_some, fixed_unsetWith]
    set f := laid g r.2.table
    set pk := PK.of a T.1
    set mu := muOf f pk r.1.1
    have rc : ∀ s, fixed (V := fun _ => Out) g (recompute (ShortLived.look r.2.table) pk r.1.1 s) =
        .pure (mu, Ladder.w1At pk s (f s.ct), sampleInBall (f s.ct)) := fixed_recompute g (fixed_look g r.2.table) pk r.1.1
    have p3 := fixed_mapM g (F := fun sg : Sig => do
        let x ← recompute (ShortLived.look r.2.table) pk r.1.1 sg; pure (x.1, x.2.1, sg.z))
      (φ := fun s => (mu, Ladder.w1At pk s (f s.ct), s.z))
      (fun s => by rw [fixed_bind, rc, PMF.pure_bind]; rfl) r.1.2
    rw [solved, fixed_bind, p3, PMF.pure_bind, good, Ladder.challengeOf_eq]
    simp only [fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
    refine pure_le fun ⟨ok, w, hw, un⟩ => ?_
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
end Fixed
open Common.KeyOnly in
theorem ends (S : Signer) (W : Widths) (𝒜 : Adversary S) : Pr (unsetGame S W .dummy 𝒜) ≤ World.rom.stmsis87 (toSis W 𝒜) := by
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
  simp only [unsetGame, source, fixed_bind, fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_bind]
  refine bind_le _ fun a _ => ?_
  conv_rhs => rw [PMF.bind_comm (unif (Vec 8 Fq)) (fixed (V := fun _ => Out) g (ahead S))]
  refine bind_le _ fun x _ => ?_
  simp only [PMF.bind_comm (unif (Vec 8 Fq)) (gauss₂ W.s1 W.s2),
    PMF.bind_comm (unif (Vec 8 Fq)) (each S.cap fun _ => gauss₂ W.y1 W.y2)]
  refine bind_le _ fun s _ => bind_le _ fun ys _ => ?_
  let p : Fixed := ⟨fun _ => (0, 0), x.1, x.2, kept S x.2, fun k => if hk : k < S.cap then
    (scale (kept S x.2 k) s.1 + (ys ⟨k, hk⟩).1, scale (kept S x.2 k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩
  have e := congrArg (fun m : PMF _ => (m.bind fun r => fixed (V := fun _ => Out) g
    (unsetWith r.2.table a r.1 (r.2.t.map (·.1)))) True) (run_shift g a p (𝒜 a) (st := .empty) rfl)
  simp only [PMF.bind_bind] at e
  refine (e.trans_le (bind_le _ fun t _ => bind_le _ fun r hr => ?_))
  exact unset_le_solved g a (tracked_run g a (p := { p with key := fun o => (t, t - o) }) (fun _ => rfl) (𝒜 a) r hr)

theorem ideal : Ideal := fun S W eS μ fit 𝒜 => by
  have h3 := copies fit 𝒜
  have h4 := deconvolves fit 𝒜
  have h5 := returns fit 𝒜
  have h6 := ends S W 𝒜
  have split : World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (Common.image a.2 (← sample Stock.key))) =
      World.rom.mlwe87 (toKey W 𝒜) + World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _))) := by
    simp only [World.mlwe87, World.mlwe, lwe, World.Pr]; ring
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have c0 : 0 < chi S := Real.exp_pos _
  set d := Real.exp (1792 * slack (Widths.post S.B W.s1 W.y1) + 2048 * slack (Widths.post S.B W.s2 W.y2)) with hd
  have d0 : 0 < d := Real.exp_pos _
  have key : keyFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d := rfl
  have fin : endFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d * chi S := rfl
  rw [key, fin]
  rw [split] at h4
  have a := h5.trans (mul_le_mul_of_nonneg_left h6 c0.le)
  have b := h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) d0.le)
  have c := h3.trans (mul_le_mul_of_nonneg_left b c0.le)
  exact (mul_le_mul_of_nonneg_left c k0).trans_eq (by ring)

/-! ## The noted points are the points that were set -/
section Notes
open Common.KeyOnly
variable {α : Type} (g : Bytes → Out) (a : Rho × Mat)
/-- The notes after a move and its reply. -/
def noteOf : (x : Move S.X S.Off) → x.Reply → Notes → Notes
  | .open k _ _ o, y, N => y.elim N fun x => update N k (some (S.point o x))
  | _, _, N => N
theorem serve_noting (x : Move S.X S.Off) (k : x.Reply → Prog (Move S.X S.Off) Move.Reply α) (N : Notes) :
    (Prog.ask x k).serve notingStep N = .ask (Env.Move.core x) fun y => (k y).serve notingStep (noteOf x y N) := by
  cases x <;> rfl
/-- Each set point is a session's digest with its note. -/
def Marked (N : Notes) (st : Sim) : Prop :=
  ∀ x, st.table x ≠ none → ∃ k e w, st.sessions k = some e ∧ N k = some w ∧ x = e.mu ++ w1Encode w
theorem marked_step (p : Fixed) (x : Move S.X S.Off) {N : Notes} {st : Sim} (h : Marked N st) :
    Marked (noteOf x (simPure g a p x st).1 N) (simPure g a p x st).2 := by
  cases x with
  | hash x => exact h
  | key r o => rw [simPure]; split <;> exact h
  | answer k => rw [simPure]; split <;> [split_ifs; skip] <;> exact h
  | «open» k msg r o =>
    rw [simPure]; split
    · rename_i T _ hk
      split_ifs with c
      · intro x hx
        by_cases e : x = muOf (laid g st.table) (PK.of a T.1) msg ++
            w1Encode (S.point o (S.form (Common.image a.2 (p.h k) - scale (p.cs' k) T.2)))
        · exact ⟨k, _, _, update_self .., update_self .., e⟩
        · obtain ⟨j, y, w, hy, hw, rfl⟩ := h x (by simpa only [update_of_ne e] using hx)
          have ne : j ≠ k := fun c => by rw [c, hk] at hy; cases hy
          exact ⟨j, y, w, (update_of_ne ne ..).trans hy, (update_of_ne ne ..).trans hw, rfl⟩
      · exact h
    · exact h
theorem noted_le (p : Fixed) (K : (α × Notes) × Sim → PMF Prop) (K' : α × Sim → PMF Prop)
    (H : ∀ out N st, Marked N st → K ((out, N), st) True ≤ K' (out, st) True) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ N st, Marked N st → ((fixed (V := fun _ => Out) g ((A.serve notingStep N).serve (Env.simHost S a p) st)).bind K) True ≤
      ((run g a p A st).bind K') True := by
  induction A with
  | ret out =>
    intro N st h
    exact (congrArg (· True) (PMF.pure_bind ..)).trans_le ((H out N st h).trans_eq (congrArg (· True) (PMF.pure_bind ..)).symm)
  | draw l k ih =>
    intro N st h
    exact (congrArg (· True) (PMF.bind_bind ..)).trans_le ((bind_le l fun b _ => ih b N st h).trans_eq
      (congrArg (· True) (PMF.bind_bind ..)).symm)
  | ask x k ih =>
    intro N st h
    rw [run_ask, serve_noting, Prog.serve, ← bind_eq, fixed_bind, Env.simHost, fixed_simStep, PMF.pure_bind]
    exact ih _ _ _ (marked_step g a p x h)
theorem apart_le_unset {out : Bytes × List Sig} {N : Notes} {st : Sim} (h : Marked N st) :
    fixed (V := fun _ => Out) g ((apartTest (a, out, N) (st.t.map (·.1)) (Env.digests st.sessions)).via (look st.table)) True ≤
      fixed (V := fun _ => Out) g (unsetWith st.table a out (st.t.map (·.1))) True := by
  rw [KeyOnly.fixed_via g _ (laid g st.table) (fixed_look g st.table)]
  cases st.t with
  | none => exact le_rfl
  | some T =>
    rw [Option.map_some, fixed_apartTest, fixed_unsetWith]
    refine pure_le fun ⟨ok, w, hw, far⟩ => ⟨ok, w, hw, not_not.1 fun c => ?_⟩
    obtain ⟨k, e, w', he, hn, x⟩ := h _ c
    obtain ⟨x1, x2⟩ := commitment_inj x
    exact far k (by rw [Env.digests, he]; exact congrArg some x1.symm) (x2 ▸ hn)
end Notes
open Common.KeyOnly in
theorem unset : Unset := fun S W 𝒜 => by
  refine pr_le_of_fixed fun g => ?_
  simp only [Env.Plan.fixedGame, unsetGame, fixed_bind, fixed_sample]
  refine bind_le _ fun a _ => bind_le _ fun x _ => bind_le _ fun y _ => ?_
  rw [noting, Common.serve_map, fixed_map, PMF.bind_map]
  exact noted_le g a _ _ _ (fun out N st h => apart_le_unset g a h) (𝒜 a) _ _ fun _ c => absurd rfl c
end ShortLived.Answered
