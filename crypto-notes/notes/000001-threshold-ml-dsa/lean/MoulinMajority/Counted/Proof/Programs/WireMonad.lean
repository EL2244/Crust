import Cost.Proof.EachMore
import MoulinMajority.Counted.Proof.Programs.Plan
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library}

abbrev Opt (σ : Type) (R : Q → Type) := OptionT (StateT σ (Prog Q R))
def steps (m : Opt σ R α) : Steps Unit σ R α :=
  .mk fun s => (m s).bind fun y => .ret (y.1.elim (.error ()) .ok, y.2)
theorem steps_pure (a : α) : steps (pure a : Opt σ R α) = pure a := rfl
theorem steps_bind (m : Opt σ R α) (k : α → Opt σ R β) : steps (m >>= k) = steps m >>= fun a => steps (k a) := by
  funext s
  change ((m s).bind _).bind _ = ((m s).bind _).bind _
  rw [bind_bind, bind_bind]
  refine congrArg _ (funext fun y => ?_)
  rcases y with ⟨_ | a, s'⟩ <;> rfl
theorem steps_map (f : α → β) (m : Opt σ R α) : steps (f <$> m) = f <$> steps m := by
  rw [← bind_pure_comp, steps_bind, ← bind_pure_comp]; rfl
theorem steps_ite (P : Prop) (d : Decidable P) (m m' : Opt σ R α) :
    steps (@ite _ P d m m') = @ite _ P (propDecidable P) (steps m) (steps m') := by split_ifs <;> rfl
theorem steps_mapM (f : α → Opt σ R β) : ∀ l : List α, steps (l.mapM f) = l.mapM fun a => steps (f a)
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, steps_bind, steps_mapM f l, steps_pure]
theorem filterM_eq {m : Type → Type 1} [Monad m] [LawfulMonad m] (p : α → m Bool) (l : List α) : l.filterM p =
    (fun b => ((l.zip b).filter (·.2)).map (·.1)) <$> l.mapM p := by
  have aux : ∀ (l acc : List α), List.filterAuxM p l acc =
      (fun b => (((l.zip b).filter (·.2)).map (·.1)).reverse ++ acc) <$> l.mapM p := fun l => by
    induction l with
    | nil => simp [List.filterAuxM]
    | cons a l ih =>
      intro acc
      rw [List.filterAuxM, List.mapM_cons]
      simp only [ih, _root_.map_bind, bind_pure_comp, Functor.map_map]
      refine congrArg _ (funext fun b => ?_)
      cases b <;> simp
  simp [List.filterM, aux]
theorem Sim.ofSteps {γ : Type} {m : Opt σ R α} {s : σ} {M : _root_.Cost.Run γ} {P : Except Unit α × σ → γ → ℕ → Prop}
    {P' : Option α × σ → γ → ℕ → Prop} (h : Sim δ J P ((steps m).run.run s) M)
    (H : ∀ o s y g, P (o.elim (.error ()) .ok, s) y g → P' (o, s) y g) : Sim δ J P' (m s) M := by
  have e : m s = ((steps m).run.run s).bind fun y => .ret (y.1.toOption, y.2) := by
    change _ = ((m s).bind _).bind _
    rw [bind_bind]
    conv_lhs => rw [← Sim.bind_ret (m s)]
    refine congrArg _ (funext fun y => ?_)
    rcases y with ⟨_ | a, s'⟩ <;> rfl
  rw [e]
  refine h.left _ ?_
  rintro ⟨_ | a, s'⟩ y g hP
  exacts [H none s' y g hP, H (some a) s' y g hP]
theorem Sim.below {γ : Type} {U U' : Port Q R} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {M : _root_.Cost.Run γ}
    (hc : U'.call = U.call) (hr : U'.reply = U.reply) (hf : ∀ x, U'.fee x = U.fee x + 64 + 6) (h : Sim δ U' P p M) :
    Sim δ (atop E U) P (p.via fun y => .ask (.inl y) .ret) M := by
  induction h with
  | ret h => exact .ret h
  | ask h _ ih => rw [hc] at h; exact .ask h fun r w e => by have := ih r w (by rw [hr]; exact e); rwa [hf] at this
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike (by rw [_root_.Cost.via_serve, _root_.Cost.via_serve]; exact (h.serve_left _ _).bind_left _) h' ih

variable {ε : Type} {Φ : σ → ℕ} {S : _root_.Cost.Rep σ} {re : _root_.Cost.Rep ε} {v : Val} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {c c' : Code} {n k : ℕ}
theorem again_paid {f : β → α → Steps ε σ R β} (u : α → ℕ) (I : ℕ → _root_.Cost.Rep β) : ∀ (l : List α) (b : β) (x y o : Val) (s t),
    (∀ i < l.length, ∀ (y : Held (I (i + 1))) (z : Held r), St E δ J Φ re (pair (pair v y.w) z.w) S (f y.a z.a) (I i) S c (n + u z.a)) →
    many r k l x → I l.length b y → o.fst = num 1 → o.snd = y → S s t →
    Sim δ J (fun a (y : Val × ℕ) g => outcome re (I 0) a.1 y.1.snd.fst ∧ S a.2 y.1.snd.snd ∧
      y.2 + g + Φ a.2 ≤ l.length * (n + k.size + 56) + (l.map u).sum + 1 + Φ s) ((l.foldlM f b).run.run s)
      (_root_.Cost.again (run E (stRound (foldIn c) foldOk)) l.length (pair (pair (pair v y) x) (pair o t)))
  | [], b, x, y, o, s, t, _, _, hb, h1, h2, hS => .ret ⟨⟨h1, h2 ▸ hb⟩, hS, by simp⟩
  | a :: l, b, x, y, o, s, t, h, hl, hb, _, _, hS => by
    obtain ⟨w, x', rfl, g1, g2⟩ := hl.split
    have := Nat.size_le_size hl.1
    simp only [List.length_cons, List.map_cons, List.sum_cons] at *
    refine Sim.stRound (P := fun b (z : Val × ℕ) g => outcome re (I l.length) b.1 z.1.fst ∧ S b.2 z.1.snd ∧
      z.2 + g + Φ b.2 ≤ n + u a + 12 + Φ s) (((h _ (Nat.lt_succ_self _) ⟨b, y, hb⟩ ⟨a, w, g1⟩).out s t hS).right _
        fun _ _ _ ⟨a, b, c⟩ => ⟨a, b, by simp only at *; omega⟩) (fun e s' z g ⟨h1, h2, h3⟩ => ⟨h1.1, fun j hj =>
      ⟨⟨rfl, h1.2⟩, h2, by simp only [Nat.succ_mul] at *; omega⟩⟩) fun a' s' z g ⟨h1, h2, h3⟩ => ⟨by rw [h1.1]; simp,
        pair (num 1) (pair (pair (pair v z.1.fst.snd) x') z.1), 26, rfl, fun d hd => ?_⟩
    rw [if_neg (by simp [Val.fst])]
    have e : z.1 = pair z.1.fst z.1.snd := by have := h1.1; cases hz : z.1 <;> simp_all [Val.fst, Val.snd]
    change Sim _ _ _ _ (_root_.Cost.again _ _ (pair (pair (pair v z.1.fst.snd) x') z.1))
    rw [e]
    exact (again_paid u I l a' x' _ _ s' _ (fun i hi => h i (by omega)) g2 h1.2 h1.1 rfl h2).mono
      fun b w g' ⟨h4, h5, h6⟩ => ⟨h4, h5, by simp only [Nat.succ_mul] at *; omega⟩
theorem St.foldPaid {f : β → α → Steps ε σ R β} {b : β} {l : List α} {c'' : Code} {n' n'' : ℕ} (u : α → ℕ) (I : ℕ → _root_.Cost.Rep β)
    (h : Ev E v l (many r k) c n) (h' : Ev E v b (I l.length) c' n') (step : ∀ i < l.length, ∀ (y : Held (I (i + 1))) (z : Held r),
      St E δ J Φ re (pair (pair v y.w) z.w) S (f y.a z.a) (I i) S c'' (n'' + u z.a)) :
    St E δ J Φ re v S (l.foldlM f b) (I 0) S (foldStCode c c' c'') (n + n' + k * (n'' + k.size + 56) + 37 + (l.map u).sum) :=
  ⟨fun s t hS => by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  rw [run, run, run, run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E (.pair c c') v) _) _) _) _) _)
  rw [e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (_root_.Cost.again _ x.rounds (pair (pair (pair v y) x) (pair (pair (num 1) y) t))) _) _)
  rw [h1.2.1]
  refine ((again_paid u I l b x y _ s t step h1 h4 rfl rfl hS).right' _).right _ ?_
  rintro a _ g ⟨z, ⟨h6, h7, h8⟩, rfl⟩
  have := Nat.mul_le_mul_right (n'' + k.size + 56) h1.1
  exact ⟨h6, h7, by simp only [Nat.size_one]; omega⟩⟩
abbrev mapCode (c c' : Code) : Code := andThen (foldStCode c (.num 0) (consSt c'))
  (tagged 1 (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))))
theorem St.mapPaid {f : α → Steps ε σ R β} {l : List α} {n' : ℕ} (u : α → ℕ) (h : Ev E v l (many r k) c n)
    (h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (f z.a) r' S c' (n' + u z.a)) :
    St E δ J Φ re v S (l.mapM f) (many r' k) S (mapCode c c') (n + k * (n' + 2 * k.size + 133) + 86 + (l.map u).sum) := by
  rw [List.mapM_eq_reverse_foldlM_cons]
  refine (St.map (h := ((St.foldPaid (n'' := n' + 49) u (fun i => many r' (l.length - i)) h ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩
    fun i hi y z => ?_).mono (fun _ _ => id) (fun _ _ u => u.le (u.1.trans h.long)) (fun _ _ => id) le_rfl))
    (h' := fun z => inferInstance)).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (le_of_eq (by rw [Nat.size_zero]; ring))
  refine (St.bind' (k := fun b => Pure.pure (b :: y.a)) (r := r') (S₁ := S) (n := n' + u z.a + 12) (n' := 7 + 7) ⟨fun a t hS => ?_⟩
    (fun b => St.pure (h := ⟨_, _, rfl, many_step b.ok y.ok hi, le_rfl⟩)) fun _ _ => id).mono (fun _ _ => id) (fun _ _ => id)
    (fun _ _ => id) (by omega)
  exact ((h' z).out a t hS).right _ fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp only; omega⟩
end MoulinMajority.Counted.Programs
