import Refine.Nilas.Proof.Game.Plan
import Common.Tools.Calls
import Common.Tools.StatDistBind
import Common.OracleGames.Proof.WholeTop
/-! # From single moves to the whole game, and the counts of the reduction -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function MeasureTheory

section Programs
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem fixed_bind (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    Common.fixed g (p.bind f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := by
  induction p with
  | ret a => simp [Prog.bind, Common.fixed]
  | draw l k ih => simp only [Prog.bind, Common.fixed, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, Common.fixed, ih]
theorem bind_bind {γ : Type} (p : Prog Q R α) (f : α → Prog Q R β) (k : β → Prog Q R γ) :
    (p.bind f).bind k = p.bind fun a => (f a).bind k := by
  induction p with
  | ret a => rfl
  | draw l c ih => simp only [Prog.bind, ih]
  | ask x c ih => simp only [Prog.bind, ih]
theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p.bind f).via h = (p.via h).bind fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw l c ih => simp only [Prog.bind, Prog.via, ih]
  | ask x c ih => simp only [Prog.bind, Prog.via, ih, bind_bind]
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p.bind f).serve h s = (p.serve h s).bind fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l c ih => simp only [Prog.bind, Prog.serve, ih]
  | ask x c ih => simp only [Prog.bind, Prog.serve, ih, bind_bind]
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) (f : α → Prog Q R β) (h : ∀ a, Leaves P (f a)) : Leaves P (p.bind f) := by
  induction p with
  | ret a => exact h a
  | draw l c ih => exact ih
  | ask x c ih => exact ih
theorem leaves_serve {P : α → Prop} {P' : β → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α × σ → β)
    (hf : ∀ r, P r.1 → P' (f r)) (p : Prog Q R α) (hp : Leaves P p) (s : σ) : Leaves P' (f <$> p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hf _ hp
  | draw l c ih => exact fun b => ih b (hp b) s
  | ask x c ih =>
    show Leaves P' (Prog.bind (Prog.bind _ _) _)
    rw [bind_bind]
    exact leaves_bind _ _ fun r => ih r.1 (hp r.1) r.2
theorem coupled_left {α β γ : Type} {R : β → γ → Prop} (p : PMF α) {f : α → PMF β} {q : PMF γ}
    (h : ∀ x, Coupled R 1 0 (f x) q) : Coupled R 1 0 (p.bind f) q := by
  have := (Coupled.refl p).bind (f := f) (f' := fun _ => q) fun x _ _ => h x
  rwa [one_mul, add_zero, PMF.bind_const] at this
theorem coupled_right {α β γ : Type} {R : β → γ → Prop} (p : PMF α) {f : α → PMF γ} {q : PMF β}
    (h : ∀ x, Coupled R 1 0 q (f x)) : Coupled R 1 0 q (p.bind f) := by
  have := (Coupled.refl p).bind (f := fun _ => q) (f' := f) fun _ x _ => h x
  rwa [one_mul, add_zero, PMF.bind_const] at this
theorem coupled_each {α β γ : Type} {R : β → γ → Prop} (p : PMF α) {f : α → PMF β} {f' : α → PMF γ}
    (h : ∀ x, Coupled R 1 0 (f x) (f' x)) : Coupled R 1 0 (p.bind f) (p.bind f') := by
  have := (Coupled.refl p).bind (Rel₂ := R) (k₂ := 1) (ε₂ := 0) (f := f) (f' := f') fun x _ e => e ▸ h x
  rwa [one_mul, add_zero] at this
end Programs

variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)
theorem run_follows (hf : ∀ x, Follows C g a ps x) {α : Type} (p : Prog (Move Y) Move.Reply α) :
    ∀ s t m, Rel (C.O g a) ps s t m → Coupled (fun u v => u.1 = v.1.1 ∧ Rel (C.O g a) ps u.2 v.1.2 v.2) 1 0
      (Common.fixed g (p.serve (host C.X (C.O g a)) s))
      (Common.fixed g (((p.serve early t).serve (Nilas.host Y.P Y.I a) m).via (Nilas.signing Y.P Y.I (keysOf ps)))) := by
  induction p with
  | ret x => exact fun s t m r => Coupled.pure ⟨rfl, r⟩
  | draw l k ih =>
    intro s t m r
    have := (Coupled.refl l).bind fun b b' e => by subst e; exact ih b s t m r
    rw [one_mul, add_zero] at this
    exact this
  | ask x k ih =>
    intro s t m r
    simp only [Prog.serve, serve_bind, via_bind, fixed_bind]
    have c := hf x s t m r
    rw [onModel, ← PMF.map_id (onCode C g a x s)] at c
    have := c.of_map.bind (Rel₂ := fun u v => u.1 = v.1.1 ∧ Rel (C.O g a) ps u.2 v.1.2 v.2) (k₂ := 1) (ε₂ := 0)
      (f := fun u => Common.fixed g ((k u.1).serve (host C.X (C.O g a)) u.2))
      (f' := fun v => Common.fixed g ((((k v.1.1).serve early v.1.2).serve (Nilas.host Y.P Y.I a) v.2).via
        (Nilas.signing Y.P Y.I (keysOf ps)))) fun u v e => by
      obtain ⟨e1, e2⟩ := e
      have := ih u.1 u.2 v.1.2 v.2 e2
      dsimp only [id] at e1
      rwa [e1] at this ⊢
    rw [one_mul, add_zero] at this
    exact this

theorem seed_met {n : ℕ} (ρ : Fin n → Rho) : mean (unif (Rho × Mat)) (fun a => ind (∃ i, ρ i = a.1)) ≤ n / 2 ^ 256 := by
  rw [mean_unif_prod]
  simp only [mean_const]
  have := mean_unif_set (Set.range ρ) n (by rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans (by simp))
  refine this.trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num

/-! ## The identities -/
theorem fixed_each {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) {n : ℕ} (p : Fin n → Prog Q R α) :
    Common.fixed f (each n p) = each n fun i => Common.fixed f (p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (fixed_bind ..).trans (congrArg (PMF.bind _) (funext fun x => (fixed_bind ..).trans ?_))
    rw [ih]; rfl
theorem each_map' {α β : Type} (f : α → β) (p : PMF α) (n : ℕ) :
    (each n fun _ => p.map f) = (each n fun _ => p).map fun v i => f (v i) := by
  induction n with
  | zero => exact ((PMF.pure_map _ _).trans (congrArg PMF.pure (Subsingleton.elim _ _))).symm
  | succ n ih =>
    rw [each_cons, each_cons, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    rw [comp, ih, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- The fresh bytes of a party, and the seed and the key that the model's scheme makes of them. -/
def coinLaw : PMF (Coins × Dig) := (unif Coins).bind fun s => (unif Dig).map (s, ·)
def rhoOf (seed : Coins) : Rho := (C.keys g seed).choose
def madeOf (seed : Coins) : Option (Bytes × Bytes) := (C.keys g seed).choose_spec.choose
def keyFrom (c : Coins × Dig) : Bytes × Kept := (((madeOf C g c.1).map (·.1)).getD [], ⟨c.1, (madeOf C g c.1).map (·.2), c.2⟩)
theorem fixed_enrol : Common.fixed g (Nilas.onH Y.P Y.I Y.K.enrol) = coinLaw.map (keyFrom C g) := by
  rw [coinLaw, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun l => ?_)
  show Common.fixed g (Prog.via Nilas.hashH (Prog.bind (Y.K.keygen s) _)) = _
  rw [via_bind, fixed_bind, show Common.fixed g (Prog.via Nilas.hashH (Y.K.keygen s)) = _ from
    (C.keys g s).choose_spec.choose_spec.1, PMF.pure_bind]
  rfl
theorem enrol_all (H : Claim) (cs : List (Coins × Dig)) (h : ∀ c ∈ cs, rhoOf C g c.1 ≠ a.1) :
    ∃ ps, cs.mapM (@enrol (C.X (C.O g a)) Y.ids) = some ps ∧ keysOf ps = cs.map (keyFrom C g) ∧ Good C g a ps := by
  induction cs with
  | nil => exact ⟨[], rfl, rfl, nofun⟩
  | cons c cs ih =>
    obtain ⟨ps, e, k, good⟩ := ih fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    obtain ⟨k1, k2⟩ := (C.keys g c.1).choose_spec.choose_spec.2 a (h c List.mem_cons_self)
    obtain ⟨r, er, r1, r2⟩ := WP.spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 0 Y.P
      ⟨0, 0, 0, []⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.X (C.O g a)) Y.ids (arr 32#usize c.1) (C.runs g a).1)
    rw [show Rust.fixed 32 (arr 32#usize c.1).val = c.1 from fixed_arr 32#usize _, k1] at r1
    refine ⟨⟨c.1, c.2, r⟩ :: ps, ?_, ?_, fun x hx => ?_⟩
    · rw [List.mapM_cons, e]; unfold enrol; rw [value_ok er]; rfl
    · refine congrArg₂ List.cons ?_ k
      rw [keyFrom, madeOf, ← r1]; cases r <;> rfl
    · rcases List.mem_cons.1 hx with rfl | hx
      swap; · exact good x hx
      intro i hi
      obtain rfl : r = some i := hi
      have := k2 _ r1.symm
      exact ⟨r2 i rfl, this.1 ▸ h c List.mem_cons_self, this.2⟩

theorem game_le (H : Claim) (hf : ∀ a ps, Good C g a ps → Carries C g a ps) (hw : ∀ a ps, Good C g a ps → WinCarries C g a ps)
    (n : ℕ) (A : Adversary Y) : Common.fixed g (game C.toOutside g n A) True ≤
      Common.fixed g (Nilas.game Y.P Y.I n (toModel C.mat A)) True + n / 2 ^ 256 := by
  rw [← mean_ind_true, ← mean_ind_true]
  have seq : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β), p >>= f = p.bind f := fun _ _ => rfl
  have map : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → β), f <$> p = p.bind fun x => .ret (f x) :=
    fun _ _ => rfl
  have drawn : Common.fixed g (sample (unif (Rho × Mat)) : Nilas.Code Bytes Y.row.b _) = unif (Rho × Mat) := PMF.bind_pure _
  have coins : Common.fixed g (do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting) :
    Nilas.Code Bytes Y.row.b _) = coinLaw := rfl
  have keys := (fixed_each g fun _ : Fin n => Nilas.onH Y.P Y.I Y.K.enrol).trans
    ((congrArg (each n) (funext fun _ => fixed_enrol C g)).trans (each_map' ..))
  have fb : ∀ {α β : Type} (p : Nilas.Code Bytes Y.row.b α) (f : α → Nilas.Code Bytes Y.row.b β),
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun x => Common.fixed g (f x) := fun p f => fixed_bind g p f
  rw [game, Nilas.game, fb, fb (sample _), drawn, mean_bind, mean_bind]
  have bad : mean (unif (Rho × Mat)) (fun a => mean (each n fun _ => coinLaw)
      fun cs => ind (∃ i, rhoOf C g (cs i).1 = a.1)) ≤ n / 2 ^ 256 := by
    rw [mean_comm]; exact (mean_mono _ fun cs _ => seed_met _).trans_eq (mean_const _ _)
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [fb, show ∀ f : _ → Nilas.Code Y.I.PK Y.P.b Prop, Common.fixed g ((each n fun _ => Nilas.onH Y.P Y.I Y.I.keygen) >>= f) =
      ((each n fun _ => coinLaw).map fun v i => keyFrom C g (v i)).bind fun x => Common.fixed g (f x) from
      fun f => (fixed_bind ..).trans (congrArg (PMF.bind · _) keys), fixed_each, coins, mean_bind, mean_bind, mean_map, ← mean_add]
  refine mean_mono _ fun cs _ => ?_
  by_cases hb : ∃ i, rhoOf C g (cs i).1 = a.1
  · rw [eq_true hb, ind_true]
    exact (mean_le_one _ fun _ => ind_le_one _).trans le_add_self
  refine le_trans ?_ le_self_add
  obtain ⟨ps, e, k, good⟩ := enrol_all C g a H (List.ofFn cs) fun c hc e => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact hb ⟨i, e⟩
  have k' : List.ofFn (fun i => keyFrom C g (cs i)) = keysOf ps := by rw [k, List.map_ofFn]; rfl
  have pk : (keysOf ps).map (·.1) = ps.map Party.key := List.map_map
  simp only [e, k', pk, toModel, seq, map, fixed_bind, mean_bind, serve_bind, via_bind]
  have ret : ∀ x : Prop, Common.fixed g (pure x : Nilas.Code Bytes Y.row.b Prop) = PMF.pure x := fun _ => rfl
  refine (hf a ps good (A (a, ps.map Party.key)) _ (fun o m => mean (Common.fixed g (Nilas.wins Y.P Y.I a (o.read (C.mat a)) m)) ind)
    (fun u => mean_le_one _ fun _ => ind_le_one _) (fun _ _ => mean_le_one _ fun _ => ind_le_one _) fun o s t m r => ?_).trans_eq ?_
  · by_cases w : @wins Y (C.X (C.O g a)) o s
    · simp [hw a ps good o s t m r w, w, ret]
    · simp [ret, w]
  · simp [Prog.serve, Prog.via, Common.fixed]

theorem chance_le {n : ℕ} {A : Adversary Y} (h : ∀ g, Common.fixed g (game C.toOutside g n A) True ≤
      Common.fixed g (Nilas.game Y.P Y.I n (toModel C.mat A)) True + n / 2 ^ 256) :
    chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.chance Y.P Y.I n (toModel C.mat A)) + n / 2 ^ 256 := by
  let _ : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Nilas.Point Bytes Y.row.b, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Nilas.Point Bytes Y.row.b, Countable z.Ans := fun z => by cases z <;> infer_instance
  have e := Common.drawn _ _ _ Nilas.Point.law (Nilas.game Y.P Y.I n (toModel C.mat A)) ind
  rw [Nilas.chance, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine add_le_add_left (le_trans (lintegral_mono fun g => (mean_ind_true _).ge) e.ge) _

/-- Each move of the adversary makes at most one move of the model's game, and of the same kind. -/
theorem relay_calls (o : Move Y → Bool) (o' : Nilas.Move Y.P Y.I → Bool)
    (h1 : ∀ x, o' (.point x) = o (.point x)) (h2 : ∀ p l i L j, o' (.offer p L j) = o (.offer p l i))
    (h3 : ∀ ℓ r τ S ds salt sum τ', o' (.open ℓ S ds salt sum τ') = o (.open ℓ r τ)) (h4 : ∀ ℓ, o' (.commit ℓ) = o (.commit ℓ))
    (h5 : ∀ ℓ r ops, o' (.finish ℓ ops) = o (.finish ℓ r))
    (h6 : ∀ ℓ n r c M salt ds sum c' M', o' (.reveal ℓ n salt ds sum c' M') = o (.reveal ℓ n r c M))
    (h7 : ∀ ℓ n r ops, o' (.answer ℓ n ops) = o (.answer ℓ n r)) (h8 : ∀ p c M c' M', o' (.other p c' M') = o (.other p c M))
    (h9 : ∀ p, o' (.corrupt p) = o (.corrupt p)) (x : Move Y) (t : Notes) : (relay x t).Calls o' (1 * (o x).toNat) := by
  have hp : ∀ {α : Type} (z : Nilas.Move Y.P Y.I) (f : z.Reply → Below Y α) (n : ℕ), (o' z).toNat ≤ n →
      (∀ r, ∃ v, f r = pure v) → (ask z >>= f).Calls o' n := fun z f n l e =>
    ⟨l, fun r => by obtain ⟨v, e⟩ := e r; show (f r).Calls o' _; rw [e]; trivial⟩
  have hn : ∀ ℓ fits (f : Note → Below Y (Said × Notes)) n, (∀ r, (f r).Calls o' n) → (onNote ℓ t fits f).Calls o' n := by
    intro ℓ fits f n h; unfold onNote; split
    · split; exacts [h _, trivial]
    · trivial
  rw [one_mul]
  cases x with
  | point x => exact ⟨(congrArg Bool.toNat (h1 x)).le, fun _ => trivial⟩
  | offer p l i =>
    simp only [relay]; split
    · exact fun _ => hp _ _ _ (congrArg Bool.toNat (h2 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
    · trivial
  | «open» ℓ r τ =>
    refine hn _ _ _ _ fun _ => ?_
    dsimp only; split; · trivial
    split; · trivial
    split; · trivial
    exact hp _ _ _ (congrArg Bool.toNat (h3 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
  | commit ℓ => exact hn _ _ _ _ fun _ _ => hp _ _ _ (congrArg Bool.toNat (h4 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
  | finish ℓ r =>
    refine hn _ _ _ _ fun _ => ?_
    split; · trivial
    exact hp _ _ _ (congrArg Bool.toNat (h5 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
  | reveal ℓ n r c M =>
    refine hn _ _ _ _ fun _ => ?_
    dsimp only; split; · trivial
    split; · trivial
    exact hp _ _ _ (congrArg Bool.toNat (h6 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
  | answer ℓ n r =>
    refine hn _ _ _ _ fun _ => ?_
    dsimp only; split; · trivial
    exact hp _ _ _ (congrArg Bool.toNat (h7 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
  | other p c M => exact hp _ _ _ (congrArg Bool.toNat (h8 ..)).le fun r => by cases r <;> exact ⟨_, rfl⟩
  | corrupt p => exact ⟨(congrArg Bool.toNat (h9 ..)).le, fun r => by cases r; exacts [trivial, fun _ => trivial]⟩

theorem counted (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) {q qS U w : ℕ} (h : Counted A q qS U w) :
    Nilas.Counted Y.P Y.I (toModel mat A) q qS U w := fun i => by
  obtain ⟨h1, h2, h3, h4⟩ := h i
  refine ⟨?_, ?_, ?_, leaves_serve _ _ (fun r l => by simpa [Output.read] using l) _ h4 _⟩
  · simpa [toModel] using (Prog.Calls.serve (relay_calls _ Nilas.Move.isOracle (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) h1 _).map
  · simpa [toModel] using (Prog.Calls.serve (relay_calls _ (fun x => !x.isOracle) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) h2 _).map
  · simpa [toModel] using (Prog.Calls.serve (relay_calls _ Nilas.Move.isOffer (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) h3 _).map

theorem carried_of (H : Claim) (hf : ∀ (Y : Setting) (C : Calls Y) g a ps, Y.Ok → Good C g a ps → Carries C g a ps)
    (hw : ∀ (Y : Setting) (C : Calls Y) g a ps, Good C g a ps → WinCarries C g a ps) : Carried := fun Y C n A ok =>
  have h g := game_le C g H (fun a k => hf Y C g a k ok) (hw Y C g) n A
  ⟨h, chance_le C h, fun _ _ _ _ => counted _ A⟩

theorem secure_of (hc : Carried) (hb : Nilas.Bound) (hr : ShortLived.RowsFit) : Secure := fun Y C n q qS U w qI A ok hI hA =>
  (hc Y C n A ok).2.1.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (hb Y.P Y.I _ _ _ n q qS U w qI _
    (hr Y.row (List.mem_of_find?_eq_some ok) Y.row.cap).1 hI ((hc Y C n A ok).2.2 q qS U w hA))) _)
end Refine.Nilas.Code
