import Ml87.Glaze.Game.Proof.Generated.PlantWritesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantWritesEarly` at the constants of ML-DSA-87.
/-! # At level 3 the cells of a deal may be drawn early, and a stop stays -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ α β γ : Type}

namespace Fills
theorem mean {W : β → Cells ρ → ℝ≥0∞} (p : PMF β) (h : ∀ b, Fills (W b)) : Fills fun T => mean p fun b => W b T := fun c T l e => by
  rw [mean_comm]; exact congrArg _ (funext fun b => h b c T l e)
theorem read (c' : Cell ρ) {W : c'.Val → Cells ρ → ℝ≥0∞} (h : ∀ a, Fills (W a)) :
    Fills fun T => Common.mean (ro Cell.law c' T) fun r => W r.1 r.2 := fun c T l e => by
  by_cases s : c' = c
  · subst s
    simp only [ro_none _ e, mean_map]
    refine congrArg _ (funext fun a => ?_)
    rw [ro_some _ (update_self ..), mean_pure]
  · have k (a : c.Val) : update T c (some a) c' = T c' := update_of_ne s ..
    rcases t : T c' with _ | w
    · simp only [ro_none _ t, fun a => ro_none Cell.law ((k a).trans t), mean_map]
      rw [mean_comm]
      refine congrArg _ (funext fun w => ?_)
      rw [h w c _ l ((update_of_ne (Ne.symm s) ..).trans e)]
      simp only [update_comm s]
    · simp only [ro_some _ t, fun a => ro_some Cell.law ((k a).trans t), mean_pure]
      exact h w c T l e
theorem write {W : Cells ρ → ℝ≥0∞} (h : Fills W) {c' : Cell ρ} (n : ¬ c'.Lazy) (a) : Fills fun T => W (update T c' a) := fun c T l e => by
  have s : c' ≠ c := fun s => n (s ▸ l)
  simp only [h c _ l ((update_of_ne (Ne.symm s) ..).trans e), update_comm s]
theorem look {W : γ → Cells ρ → ℝ≥0∞} (h : ∀ a, Fills (W a)) {g : Cells ρ → γ} (hg : ∀ c T a, c.Lazy → g (update T c a) = g T) :
    Fills fun T => W (g T) T := fun c T l e => by
  simp only [hg c T _ l]; exact h _ c T l e
end Fills

theorem put_ora (m : Mach Γ R) (T z a) : put m (update T (.ora z) a) = { put m T with table := update (put m T).table z a } := by
  have e : (fun w => update T (.ora z) a (.ora w)) = update (fun w => T (.ora w)) z a := funext fun w => by
    by_cases s : w = z
    · subst s; simp
    · rw [update_of_ne s, update_of_ne fun c => s (Cell.ora.inj c)]
  simp only [put, e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
theorem put_piece (m : Mach Γ R) (T z a) : put m (update T (.piece z) a) =
    { put m T with pieces := @update _ _ (fun a b => propDecidable (a = b)) (put m T).pieces z a } := by
  have e : (fun w => update T (.piece z) a (.piece w)) = @update _ _ (fun a b => propDecidable (a = b)) (fun w => T (.piece w)) z a := funext fun w => by
    by_cases s : w = z
    · subst s; simp
    · unfold update; rw [dif_neg s, dif_neg fun c => s (Cell.piece.inj c)]
  simp only [put, e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
theorem put_noise (m : Mach Γ R) (T z a) : put m (update T (.noise z) a) =
    { put m T with noises := @update _ _ (fun a b => propDecidable (a = b)) (put m T).noises z a } := by
  have e : (fun w => update T (.noise z) a (.noise w)) = @update _ _ (fun a b => propDecidable (a = b)) (fun w => T (.noise w)) z a := funext fun w => by
    by_cases s : w = z
    · subst s; simp
    · unfold update; rw [dif_neg s, dif_neg fun c => s (Cell.noise.inj c)]
  simp only [put, e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
theorem put_pair (m : Mach Γ R) (T z a) : put m (update T (.pair z) a) =
    { put m T with pairs := @update _ _ (fun a b => propDecidable (a = b)) (put m T).pairs z a } := by
  have e : (fun w => update T (.pair z) a (.pair w)) = @update _ _ (fun a b => propDecidable (a = b)) (fun w => T (.pair w)) z a := funext fun w => by
    by_cases s : w = z
    · subst s; simp
    · unfold update; rw [dif_neg s, dif_neg fun c => s (Cell.pair.inj c)]
  simp only [put, e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]

section
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (X : Fin R → Full Γ) (i : Party Γ.ρ) (run : ℕ) (m : Mach Γ R)
theorem commit_three (t salt A) : answer test C 3 X (.act i run (.commit t salt A)) m =
    m.read (.salt (t.step 1) (m.coins (t.step 1))) >>= fun r => r.2.read (.matrix r.1.2) >>= fun r' =>
      byCode test C 3 i run (t.step 1) (.commit t salt A)
        ({ r'.2 with seed := update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) }.halt (salt ≠ r.1.1 ∨ A ≠ r'.1)) := by
  simp only [answer, Nat.reduceLeDiff, if_false]
theorem open_three (t) : answer test C 3 X (.act i run (.open t)) m = sample (Common.unif B32) >>= fun fresh =>
    pure (((m.secrets (i, run)).part, fresh),
      { m with table := update m.table (.commit i (t.take 4) (m.secrets (i, run)).part fresh) (some (t.step 5 i).digest) }) := by
  simp only [answer, Nat.reduceLeDiff, if_false, if_true, pure_bind]
end

/-- A step keeps the freedom to draw a cell early. -/
def Keeps (H : Host Γ σ) (f : Mach Γ R → OnHash Γ (β × Mach Γ R)) : Prop := ∀ F : (β × Mach Γ R) × σ → ℝ≥0∞,
  (∀ a m h, Fills fun T => F ((a, put m T), h)) → ∀ m h, Fills fun T => mean (lawWith H (f (put m T)) h) F
namespace Keeps
variable {H : Host Γ σ} {f : Mach Γ R → OnHash Γ (β × Mach Γ R)}
theorem off (e : ∀ m T, f (put m T) = (fun r => (r.1, put r.2 T)) <$> f m) : Keeps H f := fun F hF m h => by
  simp only [e, mean_lawWith_map]; exact .mean _ fun r => hF _ _ _
theorem bind {g : β → Mach Γ R → OnHash Γ (γ × Mach Γ R)} (hf : Keeps H f) (hg : ∀ a, Keeps H (g a)) :
    Keeps H fun m => f m >>= fun r => g r.1 r.2 := fun F hF m h => by
  simp only [mean_lawWith_seq]; exact hf _ (fun a m h => hg a F hF m h) m h
theorem draw (p : PMF γ) {g : γ → Mach Γ R → OnHash Γ (β × Mach Γ R)} (hg : ∀ a, Keeps H (g a)) :
    Keeps H fun m => sample p >>= fun a => g a m := fun F hF m h => by
  simp only [mean_lawWith_sample_seq]; exact .mean _ fun a => hg a F hF m h
theorem map (hf : Keeps H f) (j : β → γ) {u : β → Mach Γ R → Mach Γ R} (e : ∀ a m T, u a (put m T) = put (u a m) T) :
    Keeps H fun m => (fun r => (j r.1, u r.1 r.2)) <$> f m := fun F hF m h => by
  simp only [mean_lawWith_map]; exact hf _ (fun a m h => by simpa only [e] using hF (j a) (u a m) h) m h
theorem pre (hf : Keeps H f) {u : Mach Γ R → Mach Γ R} (e : ∀ m T, u (put m T) = put (u m) T) : Keeps H fun m => f (u m) :=
  fun F hF m h => by simpa only [e] using hf F hF (u m) h
theorem given {g : γ → Mach Γ R → OnHash Γ (β × Mach Γ R)} (hg : ∀ a, Keeps H (g a)) {a : Mach Γ R → γ}
    (e : ∀ m T c b, c.Lazy → a (put m (update T c b)) = a (put m T)) : Keeps H fun m => g (a m) m := fun F hF m h =>
  Fills.look (W := fun x T => mean (lawWith H (g x (put m T)) h) F) (fun x => hg x F hF m h) (g := fun T => a (put m T))
    fun c T b l => e m T c b l
theorem write (hf : Keeps H f) {z : Ora₅ Γ.ρ} (n : ¬ (Cell.ora z).Lazy) (a) :
    Keeps H fun m => f { m with table := update m.table z a } := fun F hF m h => by
  simpa only [put_ora] using (hf F hF m h).write n a
theorem ret (a : β) : Keeps H fun m : Mach Γ R => pure (a, m) := off fun _ _ => rfl
theorem serve {Q : Type} {A : Q → Type} {k : (x : Q) → Mach Γ R → OnHash Γ (A x × Mach Γ R)} (hk : ∀ x, Keeps H (k x)) (p : Prog Q A β) :
    Keeps H (p.serve k) := by
  induction p with
  | ret a => exact ret a
  | draw l f ih => exact draw l ih
  | ask x f ih => exact (hk x).bind ih
theorem cell (c : Cell Γ.ρ) {f : Mach Γ R → OnHash Γ (c.Val × Mach Γ R)} (e : ∀ m T, f (put m T) =
    (T c).elim ((fun a => (a, put m (update T c (some a)))) <$> sample c.law) fun a => pure (a, put m T)) : Keeps H f := fun F hF m h => by
  have this (T) : mean (lawWith H (f (put m T)) h) F = mean (ro Cell.law c T) fun r => F ((r.1, put m r.2), h) := by
    rw [e]
    rcases t : T c with _ | a
    · simp only [Option.elim_none, mean_lawWith_map, mean_lawWith_sample, ro_none _ t, mean_map]
    · simp only [Option.elim_some, mean_lawWith_pure, ro_some _ t, mean_pure]
  simp only [this]; exact .read c fun a => hF a m h
theorem read (z : Ora₅ Γ.ρ) : Keeps H fun m : Mach Γ R => m.read z := cell (.ora z) fun m T => by simp only [put_ora]; rfl
theorem ask (C : Finset (Party Γ.ρ)) (c x) : Keeps H fun m : Mach Γ R => m.ask C c x :=
  off fun m T => by simp only [Mach.ask, Functor.map_map]; rfl
theorem still (p : OnHash Γ β) : Keeps H fun m : Mach Γ R => (·, m) <$> p := off fun m T => by simp only [Functor.map_map]
theorem ite {c : Prop} [Decidable c] {g : Mach Γ R → OnHash Γ (β × Mach Γ R)} (hf : Keeps H f) (hg : Keeps H g) :
    Keeps H fun m => if c then f m else g m := by split <;> assumption
theorem low (C : Finset (Party Γ.ρ)) (k i v y) : Keeps H (low (R := R) C k i v y) := by
  rcases y with (z | z) | x
  · exact still _
  · cases z with
    | coin => exact ite (still _) (read _)
    | commit => exact ite (still _) (read _)
    | digest => exact ite (off fun m T => by simp only [Functor.map_map]; rfl) (read _)
    | piece s salt U =>
      refine ite (cell (.piece (v, U)) fun m T => ?_) (read _)
      simp only [put_piece, Game.cell]
      show _ <$> (T (.piece (v, U))).elim _ _ = _
      cases T (.piece (v, U)) <;> rfl
    | noiseKey => exact ite (ret _) (read _)
    | noise x salt G =>
      refine ite (cell (.noise (v, G)) fun m T => ?_) (read _)
      simp only [put_noise, Game.cell]
      show _ <$> (T (.noise (v, G))).elim _ _ = _
      cases T (.noise (v, G)) <;> rfl
    | pairKey a b s salt =>
      refine ite (cell (.pair (v, a, b)) fun m T => ?_) (read _)
      simp only [put_pair, Game.cell]
      show _ <$> (T (.pair (v, a, b))).elim _ _ = _
      cases T (.pair (v, a, b)) <;> rfl
    | salt => exact read _
    | matrix => exact read _
  · exact ask C _ x
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ))
theorem code (k i run v) (p : Secrets Γ.ρ × Loaded Γ → Calls₅ Γ (β × Secrets Γ.ρ × Loaded Γ)) : Keeps H fun m : Mach Γ R =>
    (fun r => (r.1.1, { r.2 with secrets := update r.2.secrets (i, run) r.1.2.1, keys := update r.2.keys i r.1.2.2 })) <$>
      (p (m.secrets (i, run), m.keys i)).serve (Plant.low C k i v) m := by
  have one (s) := (serve (H := H) (low (R := R) C k i v) (p s)).map Prod.fst
    (u := fun a m => { m with secrets := update m.secrets (i, run) a.2.1, keys := update m.keys i a.2.2 }) fun _ _ _ => rfl
  exact given one (a := fun m => (m.secrets (i, run), m.keys i)) fun _ _ _ _ _ => rfl
theorem byCode (k i run v x) : Keeps H (byCode (R := R) test C k i run v x) := code C k i run v (operate₅ test i run x)
theorem numbering (X v) (c : β) : Keeps H fun m : Mach Γ R => (c, ·) <$> numbering C 3 X v m := by
  have e (m : Mach Γ R) : (c, ·) <$> Plant.numbering C 3 X v m = pure (c, if h : Due C m v then
      { m with count := m.count + 1, number := update m.number v (some ⟨m.count, h.2.2⟩), coins := update m.coins v (coinsOf m v) } else m) := by
    split
    · next h => rw [numbering_three C h]; rfl
    · next h => rw [numbering_not C h]; rfl
  simp only [e]
  refine given (g := fun s m => pure (c, if h : Due C m v then
      { m with count := m.count + 1, number := update m.number v (some ⟨m.count, h.2.2⟩), coins := update m.coins v s } else m))
    (a := fun m => coinsOf m v) (fun s => off fun m T => ?_) fun m T c b l => ?_
  · by_cases h : Due C m v
    · rw [dif_pos h, dif_pos (show Due C (put m T) v from h)]; rfl
    · rw [dif_neg h, dif_neg (show ¬ Due C (put m T) v from h)]; rfl
  · have this (i s) : update T c b (.ora (.coin i s)) = T (.ora (.coin i s)) := update_of_ne (fun e => by subst e; exact l) ..
    funext i; simp only [coinsOf, put, this]
theorem answer (X y) : Keeps H (answer (R := R) test C 3 X y) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact still _
  · exact read _
  · exact ask C c x
  cases x with
  | ora z => exact read _
  | coin v =>
    have e := funext fun m : Mach Γ R => answer_coin test C (k := 3) (by decide) X i run v m
    rw [e]
    exact draw _ fun c => ((numbering C X v c).pre
      (u := fun m => { m with opened := update m.opened v (update (m.opened v) i (some (c, (m.secrets (i, run)).seeds))) })
      fun _ _ => rfl).write (z := .coin i c) id (some (v i).digest)
  | commit t salt A =>
    rw [funext fun m : Mach Γ R => commit_three test C X i run m t salt A]
    have last (y : Dig × Rho) (A' : Mat) := (byCode (H := H) (R := R) test C 3 i run (t.step 1) (.commit t salt A)).pre
      (u := fun m => { m with seed := update m.seed (t.step 1) (y.1, y.2, A') }.halt (salt ≠ y.1 ∨ A ≠ A')) fun _ _ => rfl
    have one (s) := (read (.salt (t.step 1) s)).bind fun y => (read (.matrix y.2)).bind (last y)
    exact given one (a := fun m => m.coins (t.step 1)) fun _ _ _ _ _ => rfl
  | «open» t =>
    rw [funext fun m : Mach Γ R => open_three test C X i run m t]
    have one (s : Part) := draw (Common.unif B32) fun fresh =>
      (ret (H := H) (R := R) (s, fresh)).write (z := .commit i (t.take 4) s fresh) id (some (t.step 5 i).digest)
    exact given one (a := fun m => (m.secrets (i, run)).part) fun _ _ _ _ _ => rfl
  | _ => exact byCode test C 3 i run (fun _ => {}) _
variable (n : Numbers) (Qr R₀ : ℕ)
theorem machine (X y) : Keeps H (machine (R := R) test C n Qr R₀ 3 X y) := by
  have after (a) (m : Mach Γ R) (T) : (put m T).after y a = put (m.after y a) T := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
    cases x with
    | digests => simp only [Mach.after]; split <;> rfl
    | test => simp only [Mach.after]; split <;> rfl
    | session => cases a <;> rfl
    | _ => rfl
  have before : Keeps H fun m : Mach Γ R => Plant.answer test C 3 X y (m.before C y) := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact answer test C X _
    cases x with
    | «open» t =>
      refine given (g := fun s m => Plant.answer test C 3 X (.act i run (.open t))
        { m with echo := update m.echo (t.step 1) ((m.echo (t.step 1)).or (some (t.take 5, s))) })
        (a := fun m => ∑ l ∈ C, (anyOf fun x : Part × B32 => m.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0
          (trim Γ.ρ ·.1)) (fun s => (answer test C X _).pre
          (u := fun m => { m with echo := update m.echo (t.step 1) ((m.echo (t.step 1)).or (some (t.take 5, s))) }) fun _ _ => rfl)
        fun m T c b l => ?_
      have this (i t x s) : update T c b (.ora (.commit i t x s)) = T (.ora (.commit i t x s)) := update_of_ne (fun e => by subst e; exact l) ..
      simp only [put, this]
    | _ => exact answer test C X _
  exact (before.pre (u := fun m => m.halt (¬ m.Allows C n Qr R₀ y)) fun m T => by rw [propext (allows_put m T y)]; rfl).map id
    (u := fun a m => m.after y a) after
end Keeps

variable {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
/-- **Early draws.** At level 3 an empty cell of a deal may be drawn before the rest of the run. -/
theorem run_fills (H : Host Γ σ) (X) (D : Prog (Inner Γ) Inner.Ans α) (F : (α × Mach Γ R) × σ → ℝ≥0∞)
    (hF : ∀ a m h, Fills fun T => F ((a, put m T), h)) (m h) :
    Fills fun T => mean (lawWith H (D.serve (machine test C n Qr R₀ 3 X) (put m T)) h) F :=
  Keeps.serve (Keeps.machine test C n Qr R₀ X) D F hF m h

/-! ## A stop stays -/
namespace Stays
variable {m : Mach Γ R} (h : m.stop)
include h
theorem still (p : OnHash Γ β) {f : β → γ × Mach Γ R} (e : ∀ b, (f b).2.stop = m.stop) : Leaves (fun r => r.2.stop) (f <$> p) :=
  leaves_map (leaves_all (P := fun _ => True) p fun _ => trivial) fun b _ => (e b).symm ▸ h
theorem read (z) : Leaves (fun r => r.2.stop) (m.read z) := by
  rw [Mach.read]; cases m.table z
  · exact still h _ fun _ => rfl
  · exact h
theorem low (k i v y) : Leaves (fun r => r.2.stop) (low C k i v y m) := by
  rcases y with (z | z) | x
  · exact still h _ fun _ => rfl
  · have ite {β : Type} {c : Prop} [Decidable c] {p q : OnHash Γ (β × Mach Γ R)} (a : Leaves (fun r => r.2.stop) p)
        (b : Leaves (fun r => r.2.stop) q) : Leaves (fun r => r.2.stop) (if c then p else q) := by split <;> assumption
    cases z with
    | coin l c => exact ite (still h _ fun _ => rfl) (read h (.coin l c))
    | commit l t x s => exact ite (still h _ fun _ => rfl) (read h (.commit l t x s))
    | digest v U s => exact ite (still h _ fun _ => rfl) (read h (.digest v U s))
    | piece s salt U => exact ite (still h _ fun _ => rfl) (read h (.piece s salt U))
    | noiseKey G s => exact ite h (read h (.noiseKey G s))
    | noise x salt G => exact ite (still h _ fun _ => rfl) (read h (.noise x salt G))
    | pairKey a b s salt => exact ite (still h _ fun _ => rfl) (read h (.pairKey a b s salt))
    | salt v c => exact read h (.salt v c)
    | matrix rho => exact read h (.matrix rho)
  · exact still h _ fun _ => rfl
theorem byCode (k i run v x) : Leaves (fun r => r.2.stop) (byCode test C k i run v x m) :=
  leaves_map (leaves_serve (I := fun m : Mach Γ R => m.stop) (fun y _ s => low s k i v y) (leaves_all (P := fun _ => True) _ fun _ => trivial) h)
    fun _ r => r.2
theorem answer (X y) : Leaves (fun r => r.2.stop) (answer test C 3 X y m) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact still h _ fun _ => rfl
  · exact read h _
  · exact still h _ fun _ => rfl
  cases x with
  | ora z => exact read h _
  | coin v =>
    rw [answer_coin test C (by decide)]
    intro c
    show Leaves _ ((c, ·) <$> numbering C 3 X v (tossed m i run v c))
    by_cases d : Due C (tossed m i run v c) v
    · rw [numbering_three C d]; exact h
    · rw [numbering_not C d]; exact h
  | commit t salt A =>
    rw [commit_three]
    exact leaves_bind (read h _) fun r a => leaves_bind (read a _) fun r' b =>
      byCode (by exact Or.inl b) 3 i run (t.step 1) (.commit t salt A)
  | «open» t => rw [open_three]; exact fun _ => h
  | sign x => exact byCode h 3 i run _ (.sign x)
  | check l x => exact byCode h 3 i run _ (.check l x)
  | toss => exact byCode h 3 i run _ .toss
  | deal v => exact byCode h 3 i run _ (.deal v)
  | digests v => exact byCode h 3 i run _ (.digests v)
  | test x => exact byCode h 3 i run _ (.test x)
  | load x => exact byCode h 3 i run _ (.load x)
  | session x y => exact byCode h 3 i run _ (.session x y)
end Stays
theorem machine_stop (X y) (m : Mach Γ R) (h : m.stop ∨ ¬ m.Allows C n Qr R₀ y) :
    Leaves (fun r => r.2.stop) (machine test C n Qr R₀ 3 X y m) := by
  have before : ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y).stop := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact h
    cases x <;> exact h
  refine leaves_map (Stays.answer before X y) fun r s => ?_
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact s
  cases x with
  | digests => simp only [Mach.after]; split <;> exact s
  | test => simp only [Mach.after]; split <;> exact s
  | session => obtain ⟨_ | a, m⟩ := r <;> exact s
  | _ => exact s
theorem run_stop (X) (D : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (h : m.stop) :
    Leaves (fun r => r.2.stop) (D.serve (machine test C n Qr R₀ 3 X) m) :=
  leaves_mono (leaves_serve (I := fun m : Mach Γ R => m.stop) (fun y m s => machine_stop X y m (.inl s))
    (leaves_all (P := fun _ => True) _ fun _ => trivial) h) fun _ r => r.2

end Glaze.Game.Generated.Plant.Writing
