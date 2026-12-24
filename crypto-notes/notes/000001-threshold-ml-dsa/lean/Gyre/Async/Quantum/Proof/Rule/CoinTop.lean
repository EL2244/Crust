import Gyre.Async.Proof.Signing.ReducePure
import Gyre.Async.Quantum.Proof.Rule.Coin
open Common Common.Ahead
noncomputable section
namespace Gyre.Async.Ahead
open Classical Gyre.Async.Arith Gyre.Async.Base
open Common (mean ind mean_congr mean_pure mean_map)
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem val_coins (h : (x : Q) → σ → R x × σ) (g : α → σ → ℝ≥0∞) (a : Coin.Prog Q R α) :
    ∀ s, val h g (ofCoins a) s = worth h g a s := by
  induction a with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun s => mean_congr _ fun i _ => ih i s
  | ask x k ih => exact fun s => (mean_pure _ _).trans (ih _ _)
theorem plain_coins {a : Coin.Prog Q R α} : Base.Plain a → (ofCoins a).Plain := by
  induction a with
  | ret a => exact id
  | coin n k ih => exact id
  | ask x k ih => exact fun h r => ih r (h r)
theorem exists_coins {p : Prog Q R α} : p.Plain → ∃ c, Base.Plain c ∧ ofCoins c = p := by
  induction p with
  | ret a => exact fun _ => ⟨.ret a, trivial, rfl⟩
  | draw p k ih => exact False.elim
  | ask x k ih =>
    intro h
    choose c h1 h2 using fun r => ih r (h r)
    exact ⟨.ask x c, h1, congrArg _ (funext h2)⟩
theorem calls_coins (c : Q → Bool) (a : Coin.Prog Q R α) : ∀ n, a.Calls c n → Law.Calls c (ofCoins a) n := by
  induction a with
  | ret a => exact fun _ _ => trivial
  | coin m k ih => exact fun n h i _ => ih i n (h i)
  | ask x k ih => exact fun n h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem coined : Coined := fun Q α R a => by
  refine ⟨fun o μ x e => ⟨fun H σ ν h hit out hp hid => ?_, fun H σ ν h hit out hp hid => ?_⟩,
    fun σ h g => val_coins h g a, fun c => calls_coins c a⟩
  · simp only [funext (val_coins _ _ a)]
    exact H σ ν h hit out hp fun P hP => by simpa only [funext (val_coins _ _ P)] using hid _ (plain_coins hP)
  · simpa only [funext (val_coins _ _ a)] using H σ ν h hit out hp fun P hP => by
      obtain ⟨c, hc, rfl⟩ := exists_coins hP
      simpa only [funext (val_coins _ _ c)] using hid c hc

theorem coinedOn {β : Q → Q} {o} {a : Coin.Prog Q R α} {μ x e} : RuleCOn β o a μ x e ↔ RuleOn β o (ofCoins a) μ x e := by
  refine ⟨fun H σ ν h hit out hp inv hid => ?_, fun H σ ν h hit out hp inv hid => ?_⟩
  · simp only [funext (val_coins _ _ a)]
    exact H σ ν h hit out hp inv fun P hP => by simpa only [funext (val_coins _ _ P)] using hid _ (plain_coins hP)
  · simpa only [funext (val_coins _ _ a)] using H σ ν h hit out hp inv fun P hP => by
      obtain ⟨c, hc, rfl⟩ := exists_coins hP
      simpa only [funext (val_coins _ _ c)] using hid c hc

theorem plain_of {o : Q' → Bool} {f : Coin.Prog Q' R' β} : ∀ {k}, Common.Plain o f k → Base.Plain f := by
  induction f with
  | ret a => exact fun _ => trivial
  | coin n k ih => exact False.elim
  | ask y c ih => exact fun h r => ih r (h.2.2 r)
theorem plain_ends {f : Coin.Prog Q' R' β} (d : (y : Q') → R' y) : Base.Plain f → Nonempty β := by
  induction f with
  | ret a => exact fun _ => ⟨a⟩
  | coin n k ih => exact False.elim
  | ask y c ih => exact fun h => ih (d y) (h _)
theorem evalQ_same {o : Q' → Bool} {h h' : (y : Q') → σ → R' y × σ} (e : ∀ y s, o y → h y s = h' y s) (d : β)
    {f : Coin.Prog Q' R' β} : ∀ {k} s, Common.Plain o f k → evalQ h d f s = evalQ h' d f s := by
  induction f with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun _ => False.elim
  | ask y c ih => intro k s hf; rw [evalQ, evalQ, e y s hf.1]; exact ih _ _ (hf.2.2 _)
theorem shape {o : Q → Bool} {o' : Q' → Bool} {an : (x : Q) → τ → Coin.Prog Q' R' (R x × τ)} (h : Pointwise o o' 1 an) {x}
    (t : τ) (hx : o x) : (∃ r, an x t = .ret (r, t)) ∨
      ∃ y, ∃ f : R' y → R x, o' y ∧ an x t = .ask y fun r => .ret (f r, t) := by
  obtain ⟨f, hf, e⟩ := h x t hx
  cases f with
  | ret r => exact .inl ⟨r, e⟩
  | coin => exact hf.elim
  | ask y c =>
    have : ∀ r, ∃ v, c r = .ret v := fun r => by
      have := hf.2.2 r
      generalize c r = z at this
      cases z with
      | ret v => exact ⟨v, rfl⟩
      | coin => exact this.elim
      | ask => exact absurd this.2.1 (by decide)
    choose f hf' using this
    refine .inr ⟨y, f, hf.1, e.trans ?_⟩
    rw [funext hf']
    rfl
theorem worth_through (h : (y : Q') → σ → R' y × σ) (g : β → σ → ℝ≥0∞) (φ : α × τ → β)
    (an : (x : Q) → τ → Coin.Prog Q' R' (R x × τ)) (hp : ∀ x m, Base.Plain (an x m)) (d : (x : Q) → R x)
    (p : Coin.Prog Q R α) : ∀ m s, worth h g (φ <$> p.serve an m) s =
      worth (fun x (z : τ × σ) => let r := evalQ h (d x, z.1) (an x z.1) z.2; (r.1.1, r.1.2, r.2))
        (fun a z => g (φ (a, z.1)) z.2) p (m, s) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun m s => mean_congr _ fun i _ => ih i m s
  | ask x k ih =>
    intro m s
    show worth h g (φ <$> (an x m >>= fun r => (k r.1).serve an r.2)) s = _
    rw [map_bind, worth_bind h g _ (d x, m) _ _ (hp x m)]
    exact ih _ _ _

theorem servedOn {β : Q → Q} {β' : Q' → Q'} {o o'} {a : Coin.Prog Q R α} {an : (x : Q) → τ → Coin.Prog Q' R' (R x × τ)} {m μ x e}
    (h1 : ∀ y, o (β y) = o y) (h2 : ∀ w, o' (β' w) = o' w)
    (h3 : ∀ y t, (Cfg.head ⟨an (β y) t, ()⟩).map β' = (Cfg.head ⟨an y t, ()⟩).map β') (hpt : Pointwise o o' 1 an)
    (hmsg : ∀ y t, ¬ o y → ∃ k, Common.Plain (fun z => !o' z) (an y t) k) (H : RuleCOn β o a μ x e) :
    RuleCOn β' o' (Prod.fst <$> a.serve an m) μ x e := fun σ ν h hit out hp inv hid => by
  have pl (y t) : Base.Plain (an y t) := by
    by_cases hy : o y
    · rcases shape hpt t hy with ⟨r, e⟩ | ⟨z, f, -, e⟩ <;> rw [e]
      exacts [trivial, fun _ => trivial]
    · exact (hmsg y t hy).elim fun _ => plain_of
  let d (y : Q) : R y := (plain_ends (fun z => (h false z ν.support_nonempty.some).1) (pl y m)).some.1
  let aim (t : τ) (y : Q) : Option Q' := if o y then Cfg.head ⟨an y t, ()⟩ else none
  have key := H (τ × σ) (ν.map fun s => (m, s))
    (fun b y z => let r := evalQ (h b) (d y, z.1) (an y z.1) z.2; (r.1.1, r.1.2, r.2))
    (fun z y => ∃ w ∈ aim z.1 y, o' w ∧ hit z.2 w) (fun r z => out r z.2) ⟨fun b y z hy => ?_, fun y z hy => ?_⟩
    (fun z y => ?_) fun P hP => ?_
  · simpa only [mean_map, funext (worth_through _ _ _ an pl d a m)] using key
  · rcases shape hpt z.1 hy with ⟨r, e⟩ | ⟨w, f, hw, e⟩ <;> simp only [e, evalQ]
    rw [hp.keep _ _ _ hw]
  · by_cases ho : o y
    · rcases shape hpt z.1 ho with ⟨r, e⟩ | ⟨w, f, hw, e⟩ <;> simp only [e, evalQ]
      rw [hp.same w z.2 fun k => hy ⟨ho, w, by simp only [aim, if_pos ho, e, Cfg.head]; rfl, k⟩]
    · obtain ⟨k, hk⟩ := hmsg y z.1 ho
      simp only [evalQ_same (fun w s hw => hp.same w s fun c => by simp [c.1] at hw) _ z.2 hk]
  · have stem (A : Option Q') : (∃ w ∈ A, o' w ∧ hit z.2 w) ↔ ∃ w ∈ A.map β', o' w ∧ hit z.2 w := by
      cases A <;> simp [h2, inv]
    have e : (aim z.1 (β y)).map β' = (aim z.1 y).map β' := by
      simp only [aim, h1]
      split_ifs
      exacts [h3 y z.1, rfl]
    rw [stem, e, ← stem]
  · have := hid ((fun r => r.1.bind (aim r.2)) <$> P.serve an m) ((Plain.serve pl m hP).map _)
    rw [funext (worth_through _ _ _ an pl d P m)] at this
    rw [mean_map]
    refine le_of_eq_of_le (mean_congr _ fun s _ => ?_) this
    congr 1
    funext r z
    refine congrArg ind (propext ⟨fun ⟨y, h1, _, w, h2, h3⟩ => ⟨w, Option.mem_bind_iff.2 ⟨y, h1, h2⟩, h3⟩,
      fun ⟨w, h1, h3⟩ => ?_⟩)
    obtain ⟨y, h1, h2⟩ := Option.mem_bind_iff.1 h1
    refine ⟨y, h1, by_contra fun ho => ?_, w, h2, h3⟩
    simp [aim, ho] at h2
theorem served : Served := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpt hmsg H σ ν h hit out hp =>
  servedOn (β := id) (β' := id) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hpt hmsg
    (fun σ ν h hit out hp _ => H σ ν h hit out hp) σ ν h hit out hp fun _ _ => Iff.rfl
theorem coined_stems : CoinedOn := fun _ _ _ _ _ _ _ _ _ => coinedOn
theorem served_stems : ServedOn := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => servedOn
end Gyre.Async.Ahead
