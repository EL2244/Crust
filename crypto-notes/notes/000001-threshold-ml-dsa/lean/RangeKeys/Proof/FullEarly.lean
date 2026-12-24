import RangeKeys.Proof.FullBase
/-! # The full game is the layer on the box of seeds drawn early -/
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {Ev : Ending G → Prop} {Q Z K W α β : Type} {R : Q → Type} {V : Z → Type}

/-! ## A cell that is read once is a draw -/
/-- No marked call repeats a mark, and none has a mark in `D`. -/
def Fresh (mark : Q → Option K) : Set K → Prog Q R α → Prop
  | _, .ret _ => True
  | D, .draw _ k => ∀ b, Fresh mark D (k b)
  | D, .ask y k => (∀ c ∈ mark y, c ∉ D) ∧ ∀ x, Fresh mark (D ∪ {c | c ∈ mark y}) (k x)
variable {mark : Q → Option K}
theorem Fresh.mono {D D' : Set K} {p : Prog Q R α} (h : Fresh mark D p) (le : D' ⊆ D) : Fresh mark D' p := by
  induction p generalizing D D' with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b) le
  | ask y k ih => exact ⟨fun c hc x => h.1 c hc (le x), fun x => ih x (h.2 x) (Set.union_subset_union_left _ le)⟩
theorem fresh_then {D : Set K} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only (mark · = none) p)
    (l : Leaves P p) (hf : ∀ a, P a → Fresh mark D (f a)) : Fresh mark D (p >>= f) := by
  induction p with
  | ret a => exact hf a l
  | draw _ k ih => exact fun b => ih b (hp b) (l b)
  | ask y k ih =>
    exact ⟨fun c hc => by simp [hp.1] at hc, fun x => (ih x (hp.2 x) (l x)).mono (by simp [show mark y = none from hp.1])⟩
theorem fresh_only {D : Set K} {p : Prog Q R α} (hp : Only (mark · = none) p) : Fresh mark D p :=
  bind_pure p ▸ fresh_then hp (RangeKeys.leaves_true p) fun _ _ => trivial
theorem fixed_once (g : (z : Z) → V z) (μ : PMF W) {late : (y : Q) → Prog Z V (R y)}
    {mid : (y : Q) → Prog (Z ⊕ K) (Two V fun _ => W) (R y)} (h1 : ∀ y, mark y = none → mid y = onLeft (late y))
    (h2 : ∀ y c, mark y = some c → ∃ f : W → Prog Z V (R y), mid y = (call (Sum.inr c) >>= fun w => onLeft (f w)) ∧
      fixed g (late y) = μ.bind fun w => fixed g (f w)) {p : Prog Q R α} {T : K → Option W} (hp : Fresh mark {c | T c ≠ none} p) :
    fixed g (Prod.fst <$> (p.via mid).serve (keeps fun _ => μ) T) = fixed g (p.via late) := by
  induction p using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs γ l k ih =>
    simp only [Common.via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, Hop.fixed_bind]
    exact congrArg _ (funext fun b => ih b (hp b))
  | hc y k ih =>
    simp only [Common.via_bind, via_call, serve_seq, _root_.map_bind, Hop.fixed_bind]
    cases hm : mark y with
    | none =>
      rw [h1 y hm, keeps_onLeft, Hop.fixed_map, PMF.bind_map]
      exact congrArg _ (funext fun x => ih x ((hp.2 x).mono Set.subset_union_left))
    | some c =>
      obtain ⟨f, e1, e2⟩ := h2 y c hm
      have no : T c = none := by by_contra x; exact hp.1 c hm x
      rw [e1, e2, serve_seq, serve_call]
      simp only [keeps, no, bind_map_left, keeps_onLeft, Hop.fixed_bind, Hop.fixed_map, PMF.bind_bind, PMF.bind_map]
      rw [show fixed g (sample μ) = μ from PMF.bind_pure _]
      refine congrArg _ (funext fun w => congrArg _ (funext fun x => (Hop.fixed_map ..).symm.trans
        (ih x (T := update T c (some w)) ((hp.2 x).mono fun c' hc' => ?_))))
      by_cases e : c' = c
      · exact .inr (by simp [hm, e])
      · exact .inl (by simpa [upd e] using hc')
where upd {K W : Type} {d : DecidableEq K} {T : K → Option W} {c c' : K} {v} (e : c' ≠ c) : @update _ _ d T c v c' = T c' :=
  update_of_ne e ..
def scoreMark : Want G X → Option (Fin G.U × Party G) | .score κ i _ => some (κ, i) | _ => none
theorem only_pt {γ : Type} (p : O G γ) : Only (scoreMark · = none) (p.via fun z => want (X := X) (.pt z)) :=
  only_via (only_true p) fun _ _ => only_call rfl
theorem only_wantH {γ : Type} (p : P γ) : Only (scoreMark · = none) (p.via (wantH (G := G) (X := X))) :=
  only_via (only_true p) fun _ _ => only_call rfl
theorem fresh_serve (a : Rho × Mat) (sk) {fin : α × State G → Core G X β} (hf : ∀ y, Only (scoreMark · = none) (fin y))
    (p : Prog (Move G X) Move.Reply α) (s : State G) : Fresh scoreMark s.2 (p.serve (coreHost a sk) s >>= fin) := by
  induction p using Prog.induction_do generalizing s with
  | hp x => exact fresh_only (hf _)
  | hs γ l k ih => exact fun b => ih b s
  | hc x k ih =>
    rw [serve_seq, serve_call, LawfulMonad.bind_assoc]
    have same {q : Core G X (x.Reply × State G)} (h : Only (scoreMark · = none) q) (l : Leaves (·.2.2 = s.2) q) :
        Fresh scoreMark s.2 (q >>= fun y => (k y.1).serve (coreHost a sk) y.2 >>= fin) :=
      fresh_then h l fun y e => e ▸ ih y.1 y.2
    cases x with
    | base x => exact same (only_map _ (only_pt _)) (RangeKeys.leaves_map _ fun _ => rfl)
    | draw e σ => exact same (only_map _ (only_call rfl)) (RangeKeys.leaves_map _ fun _ => rfl)
    | points κ i =>
      simp only [coreHost]; split
      · exact same (only_seq (only_each fun _ => only_call rfl) fun _ => only_seq (only_call rfl) fun _ => trivial)
          (leaves_any _ fun _ => leaves_any _ fun _ => rfl)
      · exact ih _ s
    | seeds κ l =>
      simp only [coreHost]; split
      · split
        · exact same (only_map _ (only_each fun _ => only_each fun _ => by split; exacts [only_call rfl, trivial]))
            (RangeKeys.leaves_map _ fun _ => rfl)
        · exact ih _ s
      · exact ih _ s
    | scores κ i φ =>
      simp only [coreHost]; split
      · rename_i c
        refine ⟨fun _ hc => Option.some.inj hc ▸ c.2, fun x => (ih _ (s.1, insert (κ, i) s.2)).mono ?_⟩
        rintro y (h | h)
        exacts [.inr h, .inl (Option.some.inj h).symm]
      · exact ih _ s
theorem fresh_core (𝒜 : Adversary G X) : Fresh scoreMark ∅ (core Ev 𝒜) := fun a =>
  fresh_then (p := each G.N fun _ => G.Γ.keygen.via wantH) (only_each fun _ => only_wantH _) (RangeKeys.leaves_true _)
    fun k _ => fresh_serve a (fun i => (k i).2) (fun _ => only_wantH _) _ (.empty, ∅)

/-! ## The cells -/
def earlyAns : (x : Seeds G) → Prog (SeedCell G) (SeedCell.Ans X) (Seeds.Reply X x)
  | .ask n x => call (Keyed.Cell.base n x)
  | .eval h x _ => .ask (.name h) fun n => call (Keyed.Cell.base n x)
  | .show h => call (Keyed.Cell.name h)
theorem early_chance (B : Caller (Seeds.Reply X)) : (Keyed.early Eq (drawLaw X)).chance B =
    (lazy (Keyed.Cell.law (drawLaw X)) ((B ()).via earlyAns) (fun _ => none) true).toReal := by
  rw [Keyed.early, Hop.box, chance_on, Hop.play]
  congr 3
  refine (congrArg (fun h => Prog.serve h (B ()) () >>= _) (?_ : _ = fun x s => (·, s) <$> earlyAns x)).trans ?_
  · funext x s; cases x <;> rfl
  · rw [serve_still, bind_map_left]; simp
abbrev Near1 (G : Setting) (X : Dealing G) := SeedCell G ⊕ Side G X
abbrev Near1.Ans (G : Setting) (X : Dealing G) : Near1 G X → Type := Two (SeedCell.Ans X) Side.Ans
/-- The value of the masks at 0, and their points at the honest parties of `E`. -/
abbrev Hid (G : Setting) (X : Dealing G) := Mask X × (Fin G.f → Mask X)
abbrev Joint (G : Setting) (X : Dealing G) : Near1 G X ⊕ Fin G.U × Party G → Type := Two (Near1.Ans G X) fun _ => Hid G X
def Joint.law (G : Setting) (X : Dealing G) : (z : Near1 G X ⊕ Fin G.U × Party G) → PMF (Joint G X z) :=
  laws (laws (Keyed.Cell.law (drawLaw X)) Side.law) fun _ => unif _
variable (E : Fin G.f ↪ Party G)
def mix {M : Type} (o h : Fin G.f → M) : Fin G.f → M := fun k => if E k ∈ G.C then o k else h k
def spread : (z : Point G X) → Prog _ (Joint G X) z.Ans
  | .h x => call (Sum.inl (Sum.inr (Side.h x)))
  | .g e op => call (Sum.inl (Sum.inr (Side.g e op)))
  | .draw e σ => call (Sum.inl (Sum.inl (Keyed.Cell.base σ e)))
  | .coef e => call (Sum.inl (Sum.inr (Side.coef e)))
  | .seed e => .ask (.inl (.inl (.name e))) fun σ : Op => .ask (.inl (.inr (.seed e))) fun u : Fin G.f → Op =>
      .ret (σ, coefOf E σ u)
  | .mask κ i => .ask (.inr (κ, i)) fun h : Hid G X => .ask (.inl (.inr (.mask κ i))) fun o : Fin G.f → Mask X =>
      .ret (h.1, coefOf E h.1 (mix E o h.2))
def owns : Near1 G X ⊕ Fin G.U × Party G → Point G X → Prop
  | .inl (.inr (.h x)), z => z = .h x
  | .inl (.inr (.g e op)), z => z = .g e op
  | .inl (.inl (.base σ e)), z => z = .draw e σ
  | .inl (.inr (.coef e)), z => z = .coef e
  | .inl (.inl (.name e)), z | .inl (.inr (.seed e)), z => z = .seed e
  | .inr (κ, i), z | .inl (.inr (.mask κ i)), z => z = .mask κ i
  | .inl (.inl (.own ..)), _ => False
/-- Swaps the points at corrupt parties. -/
def swap {M : Type} : (Fin G.f → M) × (Fin G.f → M) ≃ (Fin G.f → M) × (Fin G.f → M) :=
  Involutive.toPerm (fun p => (mix E p.2 p.1, mix E p.1 p.2)) fun p =>
    Prod.ext (funext fun k => by simp only [mix]; split <;> rfl) (funext fun k => by simp only [mix]; split <;> rfl)
variable {E}
theorem unif_coef {M : Type} [AddCommGroup M] [Module Fq M] [Fintype M] (hN : G.N ≤ 128) (v : M)
    (φ : (Fin G.f → M) → ENNReal) : mean (unif (Fin G.f → M)) (fun u => φ (coefOf E v u)) = mean (unif _) φ :=
  mean_unif_equiv (Equiv.ofBijective _ (coefOf_bijective (E := E) hN v)) φ
theorem unif_mix {M : Type} [Fintype M] [Nonempty M] (φ : (Fin G.f → M) → ENNReal) :
    mean (unif (Fin G.f → M)) (fun h => mean (unif (Fin G.f → M)) fun o => φ (mix E o h)) = mean (unif _) φ := by
  have := mean_unif_equiv (swap (M := M) E) fun p => φ p.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this
theorem lazy_two {ν : (z : Z) → PMF (V z)} {T : Tab V} {z z' : Z} (h : T z = none) (h' : T z' = none) (ne : z' ≠ z)
    (f : V z → V z' → α) : lazy ν (.ask z fun v => .ask z' fun v' => .ret (f v v')) T =
      (ν z).bind fun v => (ν z').bind fun v' => .pure (f v v') :=
  (lazy_ask_none _ h).trans (congrArg _ (funext fun _ => lazy_ask_none _ ((update_of_ne ne ..).trans h')))
theorem lazy_spread (hN : G.N ≤ 128) (p : Code G X α) :
    lazy (Joint.law G X) (p.via (spread E)) (fun _ => none) = lazy Point.law p fun _ => none := by
  refine Reshare.lazy_via_cells (spread E) owns ?_ ?_ (fun z => Reshare.lazyT_inside ?_) ?_ p
  · rintro ((⟨_ | _ | _⟩ | ⟨_ | _ | _ | _ | _⟩) | ⟨_, _⟩) z z' h h' <;> first | exact h.trans h'.symm | exact h.elim
  · rintro (_ | _ | _ | _ | _ | _)
    exacts [fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial]
  · rcases z with _ | _ | _ | _ | _ | _ <;> simp [spread, call, Prog.Calls, owns]
  · rintro (x | ⟨e, op⟩ | ⟨e, σ⟩ | e | e | ⟨κ, i⟩) T h
    · exact (lazy_ask_none _ (h (.inl (.inr (.h x))) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.inl (.inr (.g e op))) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.inl (.inl (.base σ e))) rfl)).trans (PMF.bind_pure _)
    · refine (lazy_two (h (.inl (.inl (.name e))) rfl) (h (.inl (.inr (.seed e))) rfl) (by simp) _).trans ?_
      refine ext_mean fun φ => ?_
      show mean ((unif Op).bind fun σ => (unif (Fin G.f → Op)).bind fun u => PMF.pure (σ, coefOf E σ u)) φ = mean (unif _) φ
      simp only [mean_bind, mean_pure, mean_unif_prod]
      exact congrArg _ (funext fun σ => unif_coef hN σ fun c => φ (σ, c))
    · exact (lazy_ask_none _ (h (.inl (.inr (.coef e))) rfl)).trans (PMF.bind_pure _)
    · refine (lazy_two (h (.inr (κ, i)) rfl) (h (.inl (.inr (.mask κ i))) rfl) (by simp) _).trans ?_
      refine ext_mean fun φ => ?_
      show mean ((unif (Hid G X)).bind fun h => (unif (Fin G.f → Mask X)).bind fun o =>
        PMF.pure (h.1, coefOf E h.1 (mix E o h.2))) φ = mean (unif _) φ
      simp only [mean_bind, mean_pure, mean_unif_prod]
      exact congrArg _ (funext fun v => (unif_mix fun u => φ (v, coefOf E v u)).trans (unif_coef hN v fun c => φ (v, c)))

/-! ## The three ways to meet wants -/
variable (E)
def early (y : Want G X) : Prog _ (Near1.Ans G X) y.Ans := (seeded E y).via (Reshare.beside earlyAns)
/-- The true scores, given the hidden values of the masks. -/
def trueScore (κ : Fin G.U) (i : Party G) (φ : Weights G X) (h : Hid G X) : Prog _ (Near1.Ans G X) (Party G → Mask X) := do
  let n : Lot G → Op ← each G.Λ fun b => call (Sum.inl (Keyed.Cell.name (κ, i, b)))
  let u : Lot G → Fin G.f → Op ← each G.Λ fun b => call (Sum.inr (Side.seed (κ, i, b)))
  let c : Lot G → Coins G ← each G.Λ fun b => early E (.pt (.coins (κ, i, b)))
  let o : Fin G.f → Mask X ← call (Sum.inr (Side.mask κ i))
  pure fun j => through E h.1 (mix E o h.2) j + φ fun b => (through E (n b) (u b) j, (c b).share j)
def mid : (y : Want G X) → Prog _ (Joint G X) y.Ans
  | .score κ i φ => call (Sum.inr (κ, i)) >>= fun h => onLeft (trueScore E κ i φ h)
  | y => onLeft (early E y)
variable {E} {w : ℕ}
theorem poly_coef {M : Type} [AddCommGroup M] [Module Fq M] (hN : G.N ≤ 128) (v : M) (u : Fin G.f → M) :
    poly (v, coefOf E v u) = through E v u := funext fun l => through_coef hN v u l
theorem atC_through (hG : G.Fit E w) {M : Type} [AddCommGroup M] [Module Fq M] (v v' : M) {u u' : Fin G.f → M}
    (h : ∀ k, E k ∈ G.C → u k = u' k) : atC (through E v u) = atC (through E v' u') := funext fun j => by
  simp only [atC]; split
  · rename_i c; obtain ⟨k, rfl⟩ := hG.corrupt j c; rw [through_at hG.size.2, through_at hG.size.2, h k c]
  · rfl
theorem fixed_ite (g : (z : Z) → V z) (c : Prop) [Decidable c] (p p' : Prog Z V α) :
    fixed g (if c then p else p') = if c then fixed g p else fixed g p' := by split <;> rfl
theorem fixed_each_pure (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i))
    (k : (Fin n → α) → Prog Z V β) : fixed g (each n f >>= k) = fixed g (k v) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, LawfulMonad.bind_assoc, Hop.fixed_bind, h, PMF.pure_bind, LawfulMonad.bind_assoc,
      ih fun i => h i.succ, pure_bind]
    exact congrArg (fun v => fixed g (k v)) (Fin.cons_self_tail v)
section
variable (g : (z : Near1 G X) → Near1.Ans G X z)
def nameIn (e : Label G) : Op := g (.inl (.name e))
def seedIn (e : Label G) : Fin G.f → Op := g (.inr (.seed e))
def maskIn (κ : Fin G.U) (i : Party G) : Fin G.f → Mask X := g (.inr (.mask κ i))
def coinsIn (e : Label G) : Coins G :=
  ⟨X.shape e.2.2 (g (.inl (.base (nameIn g e) e))).1, (g (.inl (.base (nameIn g e) e))).2, g (.inr (.coef e))⟩
theorem fixed_trueScore (κ i φ h) : fixed g (trueScore E κ i φ h) = .pure fun j => through E h.1 (mix E (maskIn g κ i) h.2) j +
    φ fun b => (through E (nameIn g (κ, i, b)) (seedIn g (κ, i, b)) j, (coinsIn g (κ, i, b)).share j) := by
  rw [trueScore, fixed_each_pure g (v := fun b => nameIn g (κ, i, b)) fun _ => rfl,
    fixed_each_pure g (v := fun b => seedIn g (κ, i, b)) fun _ => rfl,
    fixed_each_pure g (v := fun b => coinsIn g (κ, i, b)) fun _ => rfl]
  rfl
theorem fixed_score (hN : G.N ≤ 128) (κ i φ) :
    fixed g (early E (.score κ i φ)) = (unif (Hid G X)).bind fun h => fixed g (trueScore E κ i φ h) := by
  let v (k : Fin G.f) (b : Lot G) : Op × Dealt := (seedIn g (κ, i, b) k, (coinsIn g (κ, i, b)).share (E k))
  let v₀ (b : Lot G) : Op × Dealt := (nameIn g (κ, i, b), (coinsIn g (κ, i, b)).op, modq (coinsIn g (κ, i, b)).x.1)
  have e1 : fixed g (early E (.score κ i φ)) = (unif (Hid G X)).map (scoreOf E φ (maskIn g κ i) v) := by
    simp only [early, seeded, Common.via_bind, via_each]
    rw [fixed_each_pure g (v := fun b => seedIn g (κ, i, b)) fun _ => rfl,
      fixed_each_pure g (v := fun b => coinsIn g (κ, i, b)) fun _ => rfl]
    rfl
  have hv (j : Party G) : (fun b => (through E (nameIn g (κ, i, b)) (seedIn g (κ, i, b)) j, (coinsIn g (κ, i, b)).share j)) =
      through E v₀ v j := funext fun b => by
    rw [show through E v₀ v j b = through E (v₀ b) (fun k => v k b) j from through_map E (LinearMap.proj b) v₀ v j,
      through_pair, through_share hN]
  refine e1.trans ((congrArg (PMF.map _) (unif_map_add ((φ v₀, fun k => φ (v k)) : Hid G X)).symm).trans ?_)
  rw [PMF.map_comp]
  refine congrArg (unif (Hid G X)).bind (funext fun h => ?_)
  simp only [fixed_trueScore, hv, through_map, ← through_add]
  refine congrArg PMF.pure (funext fun j => ?_)
  show through E (φ v₀ + h.1) (fun k => if E k ∈ G.C then maskIn g κ i k + φ (v k) else φ (v k) + h.2 k) j = _
  rw [add_comm h.1]
  congr 1; funext k; simp only [mix]; split
  · rfl
  · exact add_comm ..
end
theorem fixed_mid (hG : G.Fit E w) (g : (z : _) → Joint G X z) (y : Want G X) :
    fixed g ((real y).via (spread E)) = fixed g (mid E y) := by
  have hN := hG.size.2
  let g' : (z : Near1 G X) → Near1.Ans G X z := fun z => g (.inl z)
  have left {γ : Type} (p : Prog _ (Near1.Ans G X) γ) : fixed g (onLeft p) = fixed g' p := fixed_via' g _ g' (fun _ => rfl) p
  cases y with
  | pt z => cases z <;> rfl
  | draw e σ => rfl
  | seedPts e =>
    exact congrArg PMF.pure ((congrArg atC (poly_coef hN (nameIn g' e) (seedIn g' e))).trans (atC_through hG _ _ fun _ _ => rfl))
  | maskPts κ i =>
    exact congrArg PMF.pure ((congrArg atC (poly_coef hN (g (.inr (κ, i))).1 (mix E (maskIn g' κ i) (g (.inr (κ, i))).2))).trans
      (atC_through hG _ _ fun _ c => if_pos c))
  | seedShare e l => exact congrArg PMF.pure (congrFun (poly_coef hN (nameIn g' e) (seedIn g' e)) l)
  | score κ i φ =>
    show _ = fixed g (onLeft (trueScore E κ i φ (g (.inr (κ, i)))))
    rw [left, fixed_trueScore]
    simp only [real, Common.via_bind, via_each]
    rw [fixed_each_pure g (v := fun b => (nameIn g' (κ, i, b), coefOf E (nameIn g' (κ, i, b)) (seedIn g' (κ, i, b)))) fun _ => rfl,
      fixed_each_pure g (v := fun b => coinsIn g' (κ, i, b)) fun _ => rfl]
    show PMF.pure (fun j => poly ((g (.inr (κ, i))).1, coefOf E (g (.inr (κ, i))).1 (mix E (maskIn g' κ i) (g (.inr (κ, i))).2)) j + _) = _
    simp only [poly_coef hN]
theorem chance_early (hG : G.Fit E w) (𝒜 : Adversary G X) :
    chance 𝒜 Ev ≤ (Keyed.early Eq (drawLaw X)).chance ((seeding E X Ev).run 𝒜) := by
  rw [chance_core, early_chance, seeding_run, Reshare.via_aside, Reshare.lazy_aside, ← lazy_spread (E := E) hG.size.2, via_via,
    via_via]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans (lazy_le_of_fixed _ (p' := (core Ev 𝒜).via (mid E)) fun g =>
    le_of_eq (congrFun (congrArg _ (Reshare.fixed_via_congr g (fixed_mid hG g) _)) _)) ?_)
  rw [Joint.law, ← Reshare.lazy_aside]
  refine lazy_le_of_fixed _ fun g => le_of_eq (congrFun (congrArg _ ?_) _)
  refine fixed_once (mark := scoreMark) g (unif _) (late := early E) (fun y h => ?_) (fun y c h => ?_)
    ((fresh_core 𝒜).mono fun _ h => (h rfl).elim)
  · cases y <;> first | rfl | cases h
  · cases y <;> cases h
    exact ⟨_, rfl, fixed_score g hG.size.2 ..⟩
end RangeKeys.Full
