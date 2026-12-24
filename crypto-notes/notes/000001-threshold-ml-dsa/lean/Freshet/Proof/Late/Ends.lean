import Freshet.Proof.Late.Tracked
import ShortLived.Proof.Ends
/-! # A forgery at an unset point solves SelfTargetMSIS

Until the key is fixed nothing reads its image part, so a uniform image plus the offset is a uniform target. At a point
that was not set the verifier's hash is `H` itself, and no input of 48 bytes is ever set. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Classical Finset Function MeasureTheory
open Common.KeyOnly (laid muOf fixed_bind fixed_pure fixed_call fixed_digest fixed_accepts)
open scoped ENNReal
variable {S : Signer} {α β : Type} (a : Rho × Mat)

/-- A bound under each fixed function holds under a random oracle, from each table. -/
theorem oddsAt_le_of_fixed {p p' : Prg Prop}
    (h : ∀ g, fixed (V := fun _ => Out) g p True ≤ fixed (V := fun _ => Out) g p' True) (T) : oddsAt p T ≤ oddsAt p' T := by
  let : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have e : ∀ q : Prg Prop, oddsAt q T = avg (lazy (fun _ => unif Out) q T) ind := fun q => by
    rw [avg_eq_mean, lazy_eq_lawWith, mean_map]; rfl
  rw [e, e, lazy_eq_integral, lazy_eq_integral]
  exact lintegral_mono fun g => (mean_ind_true _).trans_le ((h _).trans_eq (mean_ind_true _).symm)
theorem oddsAt_mono (q : P α) (T) {f f' : α → P Prop}
    (h : ∀ r ∈ (lawWith (ro fun _ => unif Out) q T).support, oddsAt (f r.1) r.2 ≤ oddsAt (f' r.1) r.2) :
    oddsAt (q >>= f) T ≤ oddsAt (q >>= f') T := by
  simp only [oddsAt_seq]; exact mean_mono _ h
theorem same_leaves {I : α → Prop} {q : Prg α} {f f' : α → Prg β} (hq : Leaves I q) (e : ∀ x, I x → (f x).Same (f' x)) :
    (q >>= f).Same (q >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hq s r hr) σ h r.2

/-! ## The key as the target -/
/-- Only the key's request reads how the key is fixed. -/
theorem step_other (p : Fixed) (κ) (g : Option ℕ) {x : Move S.X S.Off} (hx : ∀ r o, x ≠ .key r o) (st : Sim) :
    simStep S a { p with key := κ } g x st = simStep S a p g x st := by
  cases x with
  | key r o => exact absurd rfl (hx r o)
  | _ => rfl
theorem step_keyless (p : Fixed) (g : Option ℕ) {x : Move S.X S.Off} (hx : ∀ r o, x ≠ .key r o) {st : Sim} (h : st.t = none) :
    Leaves (fun r => r.2.t = none) (simStep S a p g x st) := by
  cases x with
  | key r o => exact absurd rfl (hx r o)
  | hash x => exact leaves_map _ fun _ => h
  | «show» k r => simp only [simStep, h]; exact h
  | bind k msg w => simp only [simStep, h]; exact h
  | answer k =>
    simp only [simStep]
    split
    · split <;> exact h
    · exact h
/-- Once the key is fixed, no step reads how it is fixed. -/
theorem serve_fixed (p : Fixed) (κ) (g : Option ℕ) (A : Prog (Move S.X S.Off) Move.Reply α) {st : Sim} (h : st.t ≠ none) :
    A.serve (simStep S a { p with key := κ } g) st = A.serve (simStep S a p g) st := by
  refine serve_congr (Inv := fun st : Sim => st.t ≠ none) (fun x s hs => ?_)
    (fun x s hs => Plan.leaves_mono (leaves_next a p g x s) fun r n => ?_) A h
  · cases x with
    | key r o =>
      obtain ⟨T, e⟩ := Option.ne_none_iff_exists'.1 hs
      simp only [simStep, e]
    | _ => rfl
  · generalize r.2 = s' at n
    cases n with
    | key o e => exact absurd e hs
    | _ => exact hs
/-- A uniform image plus the offset is a uniform key, whose image part is the key less the offset. -/
theorem serve_shift (p : Fixed) (g : Option ℕ) (fin : α × Sim → Prg β) (A : Prog (Move S.X S.Off) Move.Reply α) {st : Sim}
    (h : st.t = none) :
    (sample (unif (Vec 6 Fq)) >>= fun t => A.serve (simStep S a { p with key := fun o => (t + o, t) } g) st >>= fin).Same
      (sample (unif (Vec 6 Fq)) >>= fun t => A.serve (simStep S a { p with key := fun o => (t, t - o) } g) st >>= fin) := by
  induction A using Prog.induction_do generalizing st with
  | hp x => exact .refl _
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact (Prog.Same.sample_swap _ _ _).trans ((Prog.Same.right _ fun b => ih b h).trans (Prog.Same.sample_swap _ _ _))
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    by_cases hx : ∃ r o, x = .key r o
    · obtain ⟨r, o, rfl⟩ := hx
      let G (T : Vec 6 Fq × Vec 6 Fq) := (k (some T.1)).serve (simStep S a p g) { st with t := some T } >>= fin
      have e : ∀ κ, (simStep S a { p with key := κ } g (.key r o) st >>= fun y =>
          (k y.1).serve (simStep S a { p with key := κ } g) y.2 >>= fin) = G (κ o) := fun κ => by
        simp only [simStep, h, pure_bind]
        rw [serve_fixed a p κ g _ (Option.some_ne_none _)]
      simp only [e]
      refine .trans (.of_eq ?_) (Prog.Same.sample_unif_equiv (Equiv.addRight o) fun t => G (t, t - o))
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    · have hx' : ∀ r o, x ≠ .key r o := fun r o c => hx ⟨r, o, c⟩
      simp only [step_other a p _ g hx']
      exact (Prog.Same.sample_comm _ _ _).trans ((same_leaves (step_keyless a p g hx' h) fun y hy => ih y.1 hy).trans
        (Prog.Same.sample_comm _ _ _).symm)
theorem keyed_run {p : Fixed} {t} (hp : ∀ o, (p.key o).1 = t) (g : Option ℕ) (A : Prog (Move S.X S.Off) Move.Reply α) :
    Leaves (fun r : α × Sim => ∀ T ∈ r.2.t, T.1 = t) (A.serve (simStep S a p g) .empty) :=
  leaves_run a p g (Inv := fun st => ∀ T ∈ st.t, T.1 = t) (fun _ _ n h => by
    cases n with
    | key o e => exact fun T hT => Option.some.inj hT ▸ hp o
    | _ => exact h) A fun _ h => nomatch h

/-! ## The end -/
/-- What the challenger of SelfTargetMSIS runs after the reduction's run. -/
def solved (t : Vec 6 Fq) (out : Bytes × Salt × Sig) (st : Sim) : Prg Prop := do
  let x ← recompute (look st.table) (PK.of a t) (formatted out.2.1 out.1) out.2.2
  Plan.good a t (x.1, x.2.1, out.2.2.z)
theorem passes_le_solved {t} (out : Bytes × Salt × Sig) {st : Sim} (h : Tracked S st) (key : ∀ T ∈ st.t, T.1 = t) (T) :
    oddsAt (passes a Unset out st) T ≤ oddsAt (solved a t out st) T := by
  refine oddsAt_le_of_fixed (fun g => ?_) T
  cases ht : st.t with
  | none => simp [passes, ht, fixed_pure]
  | some U =>
    obtain rfl := key U ht
    obtain ⟨msg, salt, s⟩ := out
    set f := laid g st.table
    set pk := PK.of a U.1
    set mu := muOf f pk (formatted salt msg)
    have look := Plan.fixed_look g st.table
    have rc : fixed (V := fun _ => Out) g (recompute (ShortLived.look st.table) pk (formatted salt msg) s) =
        .pure (mu, Ladder.w1At pk s (f s.ct), sampleInBall (f s.ct)) := by
      rw [Ladder.recompute_eq, fixed_bind, fixed_digest look, PMF.pure_bind, fixed_bind, look, PMF.pure_bind]; rfl
    simp only [passes, ht, solved]
    rw [fixed_bind, fixed_accepts look, PMF.pure_bind, fixed_bind, rc, PMF.pure_bind, fixed_bind, rc, PMF.pure_bind, Plan.good,
      Ladder.challengeOf_eq]
    simp only [fixed_bind, fixed_call, PMF.pure_bind, fixed_pure, PMF.pure_apply]
    split_ifs with win lose
    · rfl
    · refine absurd (eq_true ?_).symm lose
      obtain ⟨⟨⟨hz, hc⟩, -⟩, un⟩ := of_eq_true win.symm
      have un : st.table (mu ++ w1Encode (Ladder.w1At pk s (f s.ct))) = none := un
      have hc : s.ct = take 48 (g (mu ++ w1Encode (Ladder.w1At pk s (f s.ct)))) := by
        refine hc.trans ?_
        show take 48 (laid g st.table (mu ++ w1Encode (Ladder.w1At pk s (f s.ct)))) = _
        rw [laid, un]; rfl
      have free : f s.ct = g s.ct := by
        have : st.table s.ct = none := by
          by_contra c
          obtain ⟨k, z, mu', w, b, -, l, x⟩ := h.2 _ c
          have := congrArg List.length (hc.symm.trans x)
          rw [length_take48, List.length_append, l, length_w1Encode] at this
          omega
        show laid g st.table s.ct = _
        rw [laid, this]; rfl
      rw [← hc, ← free]
      exact ⟨length_take64 _, show size (centred s.z) ≤ 724481 by omega, Ladder.solves a U.1 s _⟩
    · exact zero_le
    · rfl

/-- The values fixed ahead, from the share and the nonces. -/
def fixedOf (S : Signer) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (s : Pair) (ys : Fin S.cap → Pair) : Fixed :=
  ⟨fun _ => (0, 0), x.1, x.2, x.2, fun k => if hk : k < S.cap then
    (scale (x.2 k) s.1 + (ys ⟨k, hk⟩).1, scale (x.2 k) s.2 + (ys ⟨k, hk⟩).2) else 0⟩
/-- SelfTargetMSIS of the reduction, as a program on the hash. -/
def stGame (W : Widths) (g : Option ℕ) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq))
  let x ← ahead S
  let s ← sample (gauss₂ W.s1 W.s2)
  let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
  let r ← (𝒜 a).serve (simStep S a { fixedOf S x s ys with key := fun o => (t, t - o) } g) .empty
  solved a t r.1 r.2
theorem toSis_eq (W : Widths) (g : Option ℕ) (𝒜 : Adversary S) (t : Vec 6 Fq) :
    (toSis W g 𝒜 a t : Prg World.Target) = (do
      let x ← ahead S
      let s ← sample (gauss₂ W.s1 W.s2)
      let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
      let r ← (𝒜 a).serve (simStep S a { fixedOf S x s ys with key := fun o => (t, t - o) } g) .empty
      let x ← recompute (look r.2.table) (PK.of a t) (formatted r.1.2.1 r.1.1) r.1.2.2
      pure (x.1, x.2.1, r.1.2.2.z) : Prg World.Target) := rfl
theorem stmsis_eq (W : Widths) (g : Option ℕ) (𝒜 : Adversary S) : World.rom.stmsis65 (toSis W g 𝒜) = Pr (stGame W g 𝒜) := by
  refine (Ladder.rom_pr (do
    let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq))
    let x ← (toSis W g 𝒜 a t : Prg World.Target)
    Plan.good a t x)).trans (congrArg Pr ?_)
  simp only [stGame, toSis_eq, solved, LawfulMonad.bind_assoc, pure_bind]

theorem ends : Ends := fun S W 𝒜 g => by
  rw [stmsis_eq, pr_eq, ENNReal.ofReal_toReal (oddsAt_ne_top _ _), stGame, oddsAt_sample]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_of_same (Prog.Same.sample_comm _ (ahead S) _), idealAt]
  refine oddsAt_mono _ _ fun x _ => ?_
  simp only [oddsAt_sample, Hints.realHints, mean_bind', mean_pure']
  rw [mean_comm (unif (Vec 6 Fq)) (gauss₂ W.s1 W.s2), mean_comm (unif (Vec 6 Fq)) (gauss₂ W.s1 W.s2)]
  refine mean_mono _ fun s _ => ?_
  rw [mean_comm (unif (Vec 6 Fq)), mean_comm (unif (Vec 6 Fq))]
  refine mean_mono _ fun ys _ => ?_
  have e := oddsAt_of_same (serve_shift a (fixedOf S x.1 s ys) g (fun r => passes a Unset r.1 r.2) (𝒜 a) (st := .empty) rfl) x.2
  rw [oddsAt_sample, oddsAt_sample] at e
  refine e.trans_le (mean_mono _ fun t _ => oddsAt_mono _ _ fun r hr => ?_)
  exact passes_le_solved a _ (lawWith_leaves (tracked_run a _ g (𝒜 a)) _ r hr)
    (lawWith_leaves (keyed_run a (fun _ => rfl) g (𝒜 a)) _ r hr) _
end Freshet.Core.Late
