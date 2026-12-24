import Fips204.ReadsOn.Wide.Statement
import Fips204.ReadsOn.Proof.More
noncomputable section
namespace ReadsOn.Wide
open Common Common.Hop Fips204.LongBall Classical
open Fips204 (Xof Bound Params Bits ml65 ml87 stream vstep sampleInBall_fold sampleInBall_keeps missRate ballOn onBytes)
variable {I Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem mass : (unif Out).toOuterMeasure short87 ≤ 1 / 2 ^ 331 := by
  refine le_of_eq_of_le (Eq.trans ?_ (Fips204.Main.ballExact ml87 (.inr (.inr rfl)) ⟨256, 0, 0, 0⟩ 256 [] (by norm_num) le_rfl).1)
    (Fips204.Main.rare.2.1 256 le_rfl).2.2
  rw [← PMF.toOuterMeasure_apply_singleton]
  unfold ballOn onBytes
  rw [show ∀ (f : Out → Option (Fin 256 → ℤ)) (p : PMF Out), f <$> p = p.map f from fun _ _ => rfl, PMF.toOuterMeasure_map_apply]
  congr 1
  ext o
  simp [short87]
/-- The counter that starts higher stays higher. -/
theorem ahead {p p' : Params} {h h' : Bits} (l : List (Fin 256)) (s s' : Fips204.R × ℕ) (e : s.2 ≤ s'.2) (e' : s'.2 ≤ 256) :
    (l.foldl (vstep p h) s).2 ≤ (l.foldl (vstep p' h') s').2 ∧ (l.foldl (vstep p' h') s').2 ≤ 256 := by
  induction l generalizing s s' with
  | nil => exact ⟨e, e'⟩
  | cons j l ih => refine ih _ _ ?_ ?_ <;> simp only [vstep] <;> split_ifs <;> omega
theorem seldom : Seldom := ⟨mass, fun o h => by
  simp only [short, shortAt, short87, Set.mem_setOf_eq, sampleInBall_fold, ite_eq_right_iff, reduceCtorEq, imp_false] at h ⊢
  exact fun e => h (le_antisymm (ahead (p := ml65) (h := []) _ (.replicate _ 0, 0) _ (Nat.zero_le _) (Nat.sub_le ..)).2
    (e.ge.trans (ahead _ _ _ (by decide) (Nat.sub_le ..)).1))⟩
theorem sameChallenge : SameChallenge := by
  intro X b ct hb h
  have e : Fips204.sampleInBall ml87 X { b with ball := 256 } ct =
      Fips204.sampleInBall ml87 ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ ⟨256, 0, 0, 0⟩ [] := by
    have h (n : ℕ) (hn : n ≤ 256) : X.h ct n = Xof.h ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ [] n := by
      unfold Xof.h
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [stream, Xof.out, dif_pos (i.2.trans_le hn)]
    rw [sampleInBall_fold, sampleInBall_fold, h 8 (by norm_num), h 256 le_rfl]
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (show Fips204.sampleInBall ml87 X { b with ball := 256 } ct ≠ none by rw [e]; exact h)
  exact ⟨c, sampleInBall_keeps (p := ml87) (X := X) ct { b with ball := 256 } b ⟨hb, le_rfl, le_rfl, le_rfl⟩ c hc, hc⟩
theorem lifts : Lifts := fun _ _ _ H _ _ hc => ⟨fun _ h => pr_at H mass h (.inl hc), fun _ h => abs_sub_le_iff.2
  ⟨sub_le_iff_le_add'.2 (pr_at H mass (h.flip.mono fun _ _ e => e ▸ id) (.inr hc)),
    sub_le_iff_le_add'.2 (pr_at H mass (h.mono fun _ _ e => e ▸ id) (.inl hc))⟩⟩
theorem marks : Marks := ⟨fun _ _ _ _ _ _ => .rfl, fun i => if i.val < 57 then 0 else 255, by
  simp only [short87, Set.mem_setOf_eq]
  decide +kernel, fun h => by
  have : (ball (stream fun i : Fin 256 => if i.val < 57 then 0 else 255) 256).isSome := by decide +kernel
  rw [show ball (stream fun i : Fin 256 => if i.val < 57 then 0 else 255) 256 = none from h] at this
  cases this⟩

theorem within_random (H : HashAt ν short87) {p : Prog Z V Prop} {n : ℕ} {x : ℝ} (hc : Law.Calls H.isH p n) (h : (Env.random ν).Pr p ≤ x) :
    Within H p (x + n / 2 ^ 331) := fun p' e => ((lifts _ _ _ H p n hc).1 p' e).trans (add_le_add h le_rfl)
theorem within_lazy (H : HashAt ν short87) {p : Prog Z V Prop} {n : ℕ} {x : ℝ} (hc : Law.Calls H.isH p n)
    (h : (lazy ν p (fun _ => none) True).toReal ≤ x) : Within H p (x + n / 2 ^ 331) :=
  within_random H hc (by rwa [Env.Pr, Env.law_random])
theorem counted_one (q n : ℕ) : max 0 ((Gains.counted q).search 1 n (1 / 2 ^ 331)) = (q + n : ℕ) / 2 ^ 331 :=
  (max_eq_right (by simp only [Gains.counted]; positivity)).trans (by simp [Gains.counted, div_eq_mul_inv])
theorem within_on (H : HashAt ν short87) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {o : Q → Bool}
    {w N : ℕ} {v : Gains} {A : I → Prog Q R α}
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, lower (h x s) = .ask (.inr z) fun r => .ret (u r, s))
    (first : Law.Calls H.isH f w) (step : ∀ x s, ¬ o x → Law.Calls H.isH (h x s) w) (last : ∀ a s, Law.Calls H.isH (l a s) w)
    (b : v.Bounds o A) (n : Sends o A N) :
    WithinGames (Game.on ν f h l) H o A ((Game.on ν f h l).chance A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 331))) := by
  refine games_at mass (Γ := Game.on ν f h l) H (fun x s e => ?_) b ((owns _ _ _ _ _ _ _ _ (Game.on ν f h l) o _ A N n).1 (fun _ => True) w
    ⟨fun _ => spends_of (calls_lowered first) (leaves_true _), fun x s e _ => spends_of (calls_lowered (step x s e)) (leaves_true _),
      fun a s _ => calls_lowered (last a s)⟩)
  obtain ⟨z, u, e⟩ := one x e
  exact ⟨.ask (.inr z) fun r => .ret (u r), e s, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end ReadsOn.Wide
