import SeedEngine.Setup.Proof.MarksClash
import SeedEngine.Setup.Proof.MarksAlike
/-! From one table of keys on marks to keys by origin and pair, and the whole step from uniform secrets. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Marking
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

section Tools
variable {α β Y Y' K : Type}
theorem coupled_left {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} {P : α → Prop} (c : Coupled Rel 1 0 p p')
    (h : ∀ a ∈ p.support, P a) : Coupled (fun a b => Rel a b ∧ P a) 1 0 p p' := fun F F' h1 hF => by
  rw [mean_congr p (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_
  · split_ifs; exacts [h1 a, zero_le]
  · split_ifs with k; exacts [hF a b ⟨r, k⟩, zero_le]

/-- One table at some points and another at the rest. -/
def mix (e : Y ≃ Y') (D : Y → Prop) (κ : Y' → K) (t : Y → K) : Y → K := fun y => if D y then κ (e y) else t y

variable [Fintype Y] [Fintype Y'] [Fintype K] [Nonempty K]
variable (Y K) in
/-- A uniform table. -/
def whole : PMF (Y → K) := unif (Y → K)
theorem ro_whole (p : Prog Y (fun _ => K) α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro fun _ => unif K) p fun _ => none) (fun r => φ r.1) = mean (whole Y K) fun u => mean (fixed u p) φ :=
  ro_eager p _ φ
theorem aside_whole {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Y) (Two R fun _ => K) α) (s : σ)
    (φ : α × σ → ℝ≥0∞) : mean (lawWith h (aside (fun _ => unif K) p) s) φ =
      mean (whole Y K) fun u => mean (lawWith h (p.via (answering u)) s) φ := by
  rw [aside, mean_lawWith_map]; exact keeps_eager h p _ s φ

theorem mean_mix (e : Y ≃ Y') (D : Y → Prop) (φ : (Y → K) → ℝ≥0∞) :
    mean (whole Y K) φ = mean (whole Y' K) fun κ => mean (whole Y K) fun t => φ (mix e D κ t) := by
  unfold whole
  let s : Equiv.Perm ((Y → K) × (Y → K)) := Function.Involutive.toPerm
    (fun x => (mix (.refl Y) D x.1 x.2, mix (.refl Y) D x.2 x.1)) fun x => by
      ext y <;> by_cases h : D y <;> simp [mix, h]
  have h := mean_unif_equiv s fun x => φ x.1
  simp only [mean_unif_prod, mean_const] at h
  rw [← h, ← mean_unif_congr (e.arrowCongr (.refl K))]
  refine mean_congr _ fun a _ => mean_congr _ fun b _ => congrArg φ (funext fun y => ?_)
  show (if D y then a y else b y) = _
  simp [mix]
end Tools

variable {G : Setting} {W : G.Wiring} {α : Type}

/-- An input of the hash is an origin with a pair. -/
def split (G : Setting) : G.Pairing G.Mark ≃ G.Origin × Sym2 G.H :=
  ⟨fun y => ((y.1, y.2.2), y.2.1), fun y => (y.1.1, y.2, y.1.2), fun _ => rfl, fun _ => rfl⟩
/-- The input is one of an honest pair, and holds a slot. -/
def Inside (y : G.Pairing G.Mark) : Prop := Quiet y.2.1 ∧ (y.2.2.1.isLeft ∨ y.2.2.2.isLeft)

/-- The answers of links under the keys `κ`. -/
def underAll (W : G.Wiring) (κ : G.Origin × Sym2 G.H → G.K) : Fn G (G.Link G.Origin) := fun y =>
  if Quiet y.2.2.1 then W.F (κ (y.1.1, y.2.2.1)) y.2.label else y.1.2 y.2.label

variable (z : Seeds W.κ G.H G.Slot)
/-- The box with keys from a table. -/
def box₁ (t : G.Pairing G.Mark → G.K) : Box W (G.Call G.K) Call.Ans G.Mark G.K :=
  markBox z (fun y => pure (t y)) (fun y => pure (t y)) fun c => .ask c .ret
/-- The link that an input gives. -/
def linkOf (W : G.Wiring) (t : G.Pairing G.Mark → G.K) (y : G.Pairing G.Mark) : G.Link G.Origin :=
  if Quiet y.2.1 then ((y.1, y.2.2), Classical.arbitrary _) else ((y.1, y.2.2), W.F (t y))
/-- The box with origins. -/
def box₂ (t : G.Pairing G.Mark → G.K) : Box W (G.Call (G.Link G.Origin)) Call.Ans G.Mark (G.Link G.Origin) :=
  markBox z (fun y => pure (t y)) (fun y => pure (linkOf W t y)) fun c => .ask c .ret

/-- The honest parties on fixed answers. -/
abbrev onFixed {L : Type} (g : Fn G L) : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L) := fun c s => fixed g (honest c s)

theorem law_ask {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x s) : lawWith h (.ask x .ret) s = h x s :=
  lawWith_call h x s

variable (κ : G.Origin × Sym2 G.H → G.K) (t : G.Pairing G.Mark → G.K)
/-- The same kept marks, and related states. -/
def Pair (u : G.Kept G.Mark × G.State G.K) (u' : G.Kept G.Mark × G.State (G.Link G.Origin)) : Prop :=
  u.1 = u'.1 ∧ StateRel (underF W) (underAll W κ) u.2 u'.2 ∧ KeptOk u.1 u.2

theorem pair_step (ok : G.Ok) (c u u') (i : Pair (W := W) κ u u') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair (W := W) κ r.2 r'.2) 1 0
      (under (onFixed (underF W)) (layer (box₁ z (mix (split G) Inside κ t))) c u)
      (under (onFixed (underAll W κ)) (layer (box₂ z t)) c u') := by
  obtain ⟨k, s⟩ := u
  obtain ⟨_, s'⟩ := u'
  obtain ⟨rfl, h, ko⟩ := i
  dsimp only at h ko
  have pass {A : Type} {p : PMF (A × G.State G.K)} {p' : PMF (A × G.State (G.Link G.Origin))} {k' : G.Kept G.Mark}
      (a : Alike (underF W) (underAll W κ) p p') (b : ∀ r ∈ p.support, KeptOk k' r.2) :
      Coupled (fun r r' : (A × G.Kept G.Mark) × _ => r.1.1 = r'.1.1 ∧ Pair (W := W) κ (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
        (p.map fun r => ((r.1, k'), r.2)) (p'.map fun r => ((r.1, k'), r.2)) :=
    .map ((coupled_left a b).mono (fun _ _ e => ⟨e.1.1, rfl, e.1.2, e.2⟩) le_rfl le_rfl)
  have keeps (c : G.Call G.K) (n : ∀ m links, c ≠ .inl (.deal m links)) : ∀ r ∈ (fixed (underF W) (honest c s)).support,
      KeptOk k r.2 := fun r hr => let ⟨_, mv⟩ := fixed_move _ hr; ko.move mv fun m l e => absurd e (n m l)
  refine Coupled.map ?_
  dsimp only
  rcases c with (_ | y | ⟨m, j, τ⟩ | ⟨m, salts⟩ | ⟨m, cts⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
  · exact .pure ⟨rfl, rfl, h, ko⟩
  · exact .pure ⟨if_neg fun c => c.2.elim nofun nofun, rfl, h, ko⟩
  · simp only [layer, box₁, box₂, markBox, lawWith_map, law_ask]
    exact pass (alike_start h m j τ) (keeps (.inl (.start m j τ)) nofun)
  · rw [box₁, box₂, layer_name, layer_name, lawWith_seq, lawWith_seq, law_ask, law_ask]
    refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (coupled_left (alike_name h m salts) fun r hr => fixed_move _ hr) ?_).mono
      (fun _ _ e => e) (by simp) (by simp)
    rintro ⟨a, s₁⟩ ⟨_, s₁'⟩ ⟨⟨rfl, h₁⟩, U, mv⟩
    dsimp only at mv h₁ ⊢
    rcases move_name mv with ⟨rfl, rfl⟩ | ⟨j, τ, e, rfl, rfl⟩
    · exact .pure ⟨rfl, rfl, h₁, ko⟩
    · simp only [lawWith_map, lawWith_sends, PMF.map_comp]
      exact .map ((coupled_left (Coupled.refl _) (sends_marked z m _)).mono
        (fun a b d => d.1 ▸ ⟨rfl, rfl, h₁, ko.name e d.2⟩) le_rfl le_rfl)
  · cases e : k m with
    | none => rw [box₁, box₂, layer_deal_none _ _ _ _ e, layer_deal_none _ _ _ _ e]; exact .pure ⟨rfl, rfl, h, ko⟩
    | some p =>
      obtain ⟨hd, mine⟩ := p
      obtain ⟨x, k1, k2, k3, k4⟩ := ko m hd mine e
      have pu {L : Type} (a : L) (f : G.H → G.Mark → L) : (fun l => (mine l).elim (pure a : Prog (G.Call L) Call.Ans L) fun e =>
        pure (f l e)) = fun l => pure ((mine l).elim a (f l)) := funext fun l => by cases mine l <;> rfl
      rw [box₁, box₂, layer_deal _ _ _ _ e, layer_deal _ _ _ _ e, pu, pu, eachOf_pure, eachOf_pure, pure_bind, pure_bind,
        lawWith_map, lawWith_map, law_ask, law_ask]
      refine pass (alike_deal h ok k1 (.mk _ _ _ _ _ fun l hl w => ?_)) fun r hr => let ⟨_, mv⟩ := fixed_move _ hr; ko.deal mv
      obtain ⟨a, ea, left⟩ := k4 l (k3 ▸ hl)
      simp only [ea, Option.elim, underF, underAll, linkOf, mix]
      by_cases q : Quiet s(hd.party, l)
      · have ins : Inside (entry z hd cts l a) := ⟨q, by
          have := left (q l (by simp))
          unfold entry; split_ifs; exacts [.inl this, .inr this]⟩
        rw [if_pos ins, if_pos q, if_pos (show Quiet (entry z hd cts l a).2.1 from q)]; rfl
      · rw [if_neg fun c : Inside (entry z hd cts l a) => q c.1, if_neg q, if_neg (show ¬ Quiet (entry z hd cts l a).2.1 from q)]
  · simp only [layer, box₁, box₂, markBox, lawWith_map, law_ask]
    exact pass (alike_echo h ok m got) (keeps (.inl (.echo m got)) nofun)
  · simp only [layer, box₁, box₂, markBox, lawWith_map, law_ask]
    exact pass (alike_finish h m macs) (keeps (.inl (.finish m macs)) nofun)
  · simp only [layer, box₁, box₂, markBox, lawWith_map, law_ask]
    exact pass (alike_look h c) (keeps (.inr c) nofun)

theorem pair_le (ok : G.Ok) (A : Network W Prop) :
    mean (lawWith (onFixed (underF W)) (A.serve (layer (box₁ z (mix (split G) Inside κ t))) fun _ => none) (blank G _))
      (fun r => ind (r.1.1 ∨ r.2.Twice)) ≤
    mean (lawWith (onFixed (underAll W κ)) (A.serve (layer (box₂ z t)) fun _ => none) (blank G _)) fun r => ind (r.1.1 ∨ r.2.Twice) := by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  refine (run_rel (pair_step z κ t ok) A (s := (fun _ => none, blank G _)) (t := (fun _ => none, blank G _))
    ⟨rfl, fun _ => .unused, nofun⟩ _ _ (fun _ => ind_le_one _) fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero])
  exact ind_mono (Or.imp e.1.mp e.2.2.1.twice)

/-- The game on marks, on a whole table. -/
theorem fixed_game (A : Network W α) : fixed t (game z A) =
    lawWith (onFixed (underF W)) (A.serve (layer (box₁ z t)) fun _ => none) (blank G _) := by
  have a : A.serve (layer (box₁ z t)) (fun _ => none) = (A.serve (layer (keyBox z)) fun _ => none).via (answering t) := by
    simp only [via_serve, layer_via]; rfl
  rw [a, lawWith_via, game, fixed_serve]
  congr 1; funext c s
  rcases c with c | y
  · exact (fixed_via t (fun _ => noDraw_pure _) _).trans (lawWith_call (onFixed (underF W)) c s).symm
  · rfl

/-- Keys by origin and pair may be drawn at the start. -/
theorem keys_eager {O : Type} [Fintype O] (F : G.K → G.Known) (D : Prog (G.Keyed O) Keyed.Ans Prop) :
    (underKeys F).law D True = mean (whole (O × Sym2 G.H) G.K) fun κ => mean (fixed (fun y : G.Keyed O => F (κ y.1) y.2) D) ind := by
  let k (y : G.Keyed O) : Prog (O × Sym2 G.H) (fun _ => G.K) y.Ans := (F · y.2) <$> call y.1
  have a := lawWith_abs (h := (underKeys F).answer) Prod.fst (h' := fun y T => lawWith (ro fun _ => unif G.K) (k y) T)
    (fun y u => by
      simp only [underKeys, Env.served, under, lawWith_map, lawWith_fetch, PMF.map_comp, k, lawWith_call]; rfl) D (fun _ => none, ())
  have b := ro_whole (D.via k) ind
  rw [lawWith_via, ← a, mean_map] at b
  rw [Env.law_true]
  refine Eq.trans ?_ (b.trans ?_)
  · exact (mean_map ..).trans (mean_pure ..)
  · refine mean_congr _ fun κ _ => ?_
    rw [fixed_via _ fun y => noDraw_map _ (noDraw_call _)]; rfl

/-- The world of keys by origin and pair, on whole tables. -/
theorem keyed_eq (A : Network W Prop) :
    (underKeys W.F).law ((fun r => r.1 ∨ r.2.Twice) <$> (play (inner A)).via hashed) True =
    mean (whole (G.Origin × Sym2 G.H) G.K) fun κ => mean (seeds W.κ Slot.host) fun z => mean (whole (G.Pairing G.Mark) G.K) fun t =>
      mean (lawWith (onFixed (underAll W κ)) (A.serve (layer (box₂ z t)) fun _ => none) (blank G _)) fun r => ind (r.1.1 ∨ r.2.Twice) := by
  rw [keys_eager]
  refine mean_congr _ fun κ _ => ?_
  have nd (y : G.Link G.Origin × G.Plain) : NoDraw (hashed y) := noDraw_ite (noDraw_call _) trivial
  have e : (fun y => eval (fun y : G.Keyed G.Origin => W.F (κ y.1) y.2) (hashed y)) = underAll W κ := by
    funext y; unfold hashed reach underAll; split_ifs <;> rfl
  rw [fixed_map, mean_map, fixed_via _ nd, e, Setting.play, fixed_serve, Setting.inner, mean_lawWith_sample_seq]
  refine mean_congr _ fun z _ => ?_
  rw [aside_whole]
  refine mean_congr _ fun t _ => ?_
  have b : boxVia (onMarks z) (answering t) = box₂ z t := by
    refine congrArg (markBox z _ · _) (funext fun y => ?_)
    unfold linkOf
    show Prog.via _ (if _ then _ else _) = _
    split_ifs <;> rfl
  rw [via_map, mean_lawWith_map, via_serve]
  simp only [layer_via, b]

theorem card_key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_cast

end SeedEngine.Setup.Proof.Marking

namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting Marking
open GyreHelped.Links (Key)
open scoped ENNReal

/-- **Uniform secrets give way to marks.** -/
theorem marks {G : Setting} (ok : G.Ok) (W : G.Wiring) : Marks W := fun A q hA => by
  have real : (2 * (q + (Fintype.card G.Id * Fintype.card G.H : ℕ)) / 2 ^ 256 : ℝ) =
      (((2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹).toReal := by
    rw [card_key, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast; rw [div_eq_mul_inv]
  rw [real]
  refine toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) ?_
  rw [GyreHelped.Links.Kem.law_sample, Setting.game, keyed_eq, mean_comm (whole _ _)]
  refine (mean_mono _ fun z _ => (values_le z A).trans (mean_mono _ (g' := fun r : ((Prop × G.Kept G.Mark) × G.State G.K) × Keys' G => ind (r.1.1.1 ∨ r.1.2.Twice) +
    ind (Clash (V := fun _ => G.K) (onPair (val z.uniform)) r.2 ∧ ¬ r.1.2.Twice)) fun r _ =>
      (ind_mono (by tauto)).trans (ind_or_le _ _))).trans ?_
  simp only [mean_add]
  refine add_le_add (mean_mono _ fun z _ => ?_) ?_
  · refine (ro_whole (game z A) fun a => ind (a.1.1 ∨ a.2.Twice)).trans_le ?_
    rw [mean_mix (split G) Inside]
    exact mean_mono _ fun κ _ => mean_mono _ fun t _ => by rw [fixed_game]; exact pair_le z κ t ok A
  · rw [GyreHelped.Links.Kem.mean_seeds]
    exact mean_le _ fun keys _ => mean_le _ fun links _ => @clash_le G W Prop ⟨keys, links, 0⟩ (_) A q hA

end SeedEngine.Setup.Proof
