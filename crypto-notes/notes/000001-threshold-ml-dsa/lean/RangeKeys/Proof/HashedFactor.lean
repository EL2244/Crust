import RangeKeys.Proof.HashedPlan
import RangeKeys.Proof.Frame
import RangeKeys.Proof.Cells
import RangeKeys.Proof.FullBase
import Common.Hops.Main
import Common.Hops.Proof.Table
import Common.Tools.Mean
import Common.Tools.Calls
import RangeKeys.Proof.Top
/-! # Names that show their corrupt places cost the price of a function of small range -/
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators ENNReal
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type}

/-! ## Points whose values are known -/
section Known
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (known : Z → Prop) [DecidablePred known] (val : (z : Z) → known z → V z)
/-- Known points are answered by their values. -/
def answering : (z : Z) → Prog Z V (V z) := fun z => if h : known z then pure (val z h) else call z
/-- A run with known values in its table is a run that answers known points itself, on the table without them. -/
theorem lazy_known (p : Prog Z V α) (T T' : Tab V) (hk : ∀ z (h : known z), T z = some (val z h))
    (ho : ∀ z, ¬ known z → T' z = T z) : lazy ν p T = lazy ν (p.via (answering known val)) T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T T' hk ho)
  | ask z k ih =>
    show lazy ν (.ask z k) T = lazy ν ((answering known val z) >>= fun v => (k v).via (answering known val)) T'
    by_cases h : known z
    · rw [lazy_ask_some k (hk z h)]
      simp only [answering, dif_pos h, pure_bind]
      exact ih _ T T' hk ho
    · simp only [answering, dif_neg h]
      rw [show (call z >>= fun v => (k v).via (answering known val)) = Prog.ask z fun v => (k v).via (answering known val)
        from rfl]
      rcases e : T z with _ | v
      · rw [lazy_ask_none k e, lazy_ask_none _ ((ho z h).trans e)]
        refine congrArg _ (funext fun v => ih v _ _ (fun z' h' => ?_) fun z' h' => ?_)
        · rw [update_of_ne (by rintro rfl; exact h h')]; exact hk z' h'
        · by_cases c : z' = z
          · subst c; simp
          · rw [update_of_ne c, update_of_ne c]; exact ho z' h'
      · rw [lazy_ask_some k e, lazy_ask_some _ ((ho z h).trans e)]
        exact ih v T T' hk ho
end Known

/-! ## One step, for any class of points with digests as answers -/
section Step
variable (c : Cut G) {I Q β σ W C : Type} {R : Q → Type} {VW : W → Type} (νW : (z : W) → PMF (VW z)) (sh : C → Finset (Party G))
abbrev Pt (c : Cut G) := Fin c.M × Bits G
abbrev Digs (VW : W → Type) (C : Type) : W ⊕ C → Type := Two VW fun _ => Dig
abbrev Firsts (c : Cut G) (VW : W → Type) (C : Type) : W ⊕ C → Type := Two VW fun _ => Fin c.M
abbrev BoxV (c : Cut G) (C : Type) := fun _ : C => Pt c
/-- Points of the class are answered by a first part, which shows their places under `f`. -/
def veiling (f : Fin c.M → Bits G) : (z : W ⊕ C) → Prog (W ⊕ C) (Firsts c VW C) (Digs VW C z)
  | .inl z => call (Sum.inl z)
  | .inr x => c.hide f (sh x) <$> call (Sum.inr x)
def shift (x : C) (rt : Pt c) : Dig := c.parts.symm (rt.1, rt.2 + bitsOf (sh x))
def toTop : (z : W ⊕ C) → Prog (C ⊕ W) (Two (BoxV c C) VW) (Digs VW C z)
  | .inl z => call (Sum.inr z)
  | .inr x => shift c sh x <$> call (Sum.inl x)
variable (first : Prog (W ⊕ C) (Digs VW C) (I × σ)) (hst : (x : Q) → σ → Prog (W ⊕ C) (Digs VW C) (R x × σ))
  (last : β → σ → Prog (W ⊕ C) (Digs VW C) Bool)
def layer : Layer I R β Unit (BoxV c C) Bool where
  σ := σ
  Z := W
  V := VW
  ν := νW
  first _ := first.via (toTop c sh)
  host x u := (hst x u).via (toTop c sh)
  last f u := (last f u).via (toTop c sh)
theorem run_layer (A : I → Prog Q R β) : (layer c νW sh first hst last).run A () =
    aside νW ((Hop.play first hst last A).via (toTop c sh)) := by
  simp only [Layer.run, layer, Hop.play, Common.via_bind, Common.via_serve]
  rfl
def swapF : (y : C ⊕ W) → Prog (W ⊕ C) (Two VW (BoxV c C)) (Two (BoxV c C) VW y)
  | .inl x => call (Sum.inr x)
  | .inr z => call (Sum.inl z)
theorem serve_false (p : Prog (C ⊕ W) (Two (BoxV c C) VW) Bool) :
    Prod.fst <$> p.serve (Hop.under VW fun x (u : Unit) => (·, u) <$> (call x : Prog C (BoxV c C) (Pt c))) () = p.via (swapF c) := by
  rw [show Hop.under VW (fun x (u : Unit) => (·, u) <$> (call x : Prog C (BoxV c C) (Pt c))) =
    fun y u => (·, u) <$> swapF c y from funext fun y => funext fun u => by rcases y with x | z <;> rfl, serve_still,
    Functor.map_map]
  exact id_map _
def m0 : (z : W ⊕ C) → Two VW (BoxV c C) (id z) → Digs VW C z
  | .inl _, v => v | .inr x, v => shift c sh x v
theorem top_false (z : W ⊕ C) : (toTop (VW := VW) c sh z).via (swapF c) = m0 c sh z <$> call (id z) := by
  rcases z with z | x
  · exact (id_map _).symm
  · rfl
theorem laws_false (z : W ⊕ C) : ((laws νW fun _ : C => unif (Pt c)) (id z)).map (m0 c sh z) = (laws νW fun _ : C => unif Dig) z := by
  rcases z with z | x
  · show (νW z).map id = νW z
    exact PMF.map_id (νW z)
  · show (unif (Pt c)).map (shift c sh x) = unif Dig
    exact unif_map_equiv (((Equiv.refl (Fin c.M)).prodCongr (Equiv.addRight (bitsOf (sh x)))).trans c.parts.symm)
theorem false_eq (A : I → Prog Q R β) :
    (factoring (Fin c.M) (fun _ : Unit => Bits G) (fun _ : C => ()) false).chance ((layer c νW sh first hst last).run A) =
      (lazy (laws νW fun _ : C => unif Dig) (Hop.play first hst last A) (fun _ => none) true).toReal := by
  rw [show factoring (Fin c.M) (fun _ : Unit => Bits G) (fun _ : C => ()) false = Hop.box (V := BoxV c C) (fun _ => unif _) ()
    (fun x u => (·, u) <$> call x) (fun _ => True) from rfl, box_aside νW _ () _ (run_layer c νW sh first hst last A), serve_false,
    Common.via_via, show (fun z => (toTop c sh z).via (swapF c)) = fun z => m0 c sh z <$> call (id z) from funext (top_false c sh),
    (Hop.tables).1 _ _ _ _ _ _ _ id (m0 c sh) _ injective_id (laws_false c νW sh)]
abbrev CellZ (c : Cut G) (C : Type) := C ⊕ Unit × Fin c.M
abbrev CellV (c : Cut G) (C : Type) : CellZ c C → Type := SmallRange.Cell C (Fin c.M) (fun _ : Unit => Bits G)
abbrev BoxA (c : Cut G) (VW : W → Type) (C : Type) : W ⊕ CellZ c C → Type := Two VW (CellV c C)
def swapT : (y : C ⊕ W) → Prog (W ⊕ CellZ c C) (BoxA c VW C) (Two (BoxV c C) VW y)
  | .inl x => (SmallRange.factored (Y := Fin c.M) (Z := fun _ : Unit => Bits G) (fun _ : C => ()) x).via fun z => call (Sum.inr z)
  | .inr z => call (Sum.inl z)
theorem serve_true (p : Prog (C ⊕ W) (Two (BoxV c C) VW) Bool) :
    Prod.fst <$> p.serve (Hop.under VW fun x (u : Unit) =>
      (·, u) <$> (SmallRange.factored (Y := Fin c.M) (Z := fun _ : Unit => Bits G) (fun _ : C => ()) x : Prog (CellZ c C) (CellV c C) (Pt c))) () =
      p.via (swapT c) := by
  rw [show Hop.under VW (fun x (u : Unit) =>
      (·, u) <$> (SmallRange.factored (Y := Fin c.M) (Z := fun _ : Unit => Bits G) (fun _ : C => ()) x : Prog (CellZ c C) (CellV c C) (Pt c))) =
    fun y u => (·, u) <$> swapT c y from funext fun y => funext fun u => by
      rcases y with x | z
      · exact Common.via_map _ _ _
      · rfl, serve_still, Functor.map_map]
  exact id_map _
def isG : W ⊕ CellZ c C → Bool | .inr (.inr _) => true | _ => false
def gVal (g : Fin c.M → Bits G) : (z : W ⊕ CellZ c C) → isG c z = true → BoxA c VW C z
  | .inr (.inr (_, r)), _ => g r
def table (g : Fin c.M → Bits G) : Tab (BoxA c VW C)
  | .inr (.inr (_, r)) => some (g r) | _ => none
def e2 : W ⊕ C → W ⊕ CellZ c C | .inl z => .inl z | .inr x => .inr (.inl x)
def m2 : (w : W ⊕ C) → BoxA c VW C (e2 c w) → Firsts c VW C w
  | .inl _, v => v | .inr _, v => v
theorem e2_inj : Injective (e2 (W := W) (C := C) c) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp_all [e2]
def cellLaw : (z : CellZ c C) → PMF (CellV c C z) | .inl _ => unif _ | .inr _ => unif _
theorem top_true (g : Fin c.M → Bits G) (z : W ⊕ C) :
    ((toTop (VW := VW) c sh z).via (swapT c)).via (answering (isG c · = true) (gVal c g)) =
    (veiling c sh g z).via fun w => m2 c w <$> call (e2 c w) := by
  rcases z with z | x <;> rfl
theorem laws_true (w : W ⊕ C) : ((laws νW (cellLaw (C := C) c)) (e2 c w)).map (m2 c w) = (laws νW fun _ : C => unif (Fin c.M)) w := by
  rcases w with w | x <;> exact PMF.map_id _
/-- The chance when the class shows its places under `g`. -/
def shownAt (p : Prog (W ⊕ C) (Digs VW C) Bool) (g : Fin c.M → Bits G) : ℝ :=
  (lazy (laws νW fun _ : C => unif (Fin c.M)) (p.via (veiling c sh g)) (fun _ => none) true).toReal
theorem shown_at (p : Prog (W ⊕ C) (Digs VW C) Bool) (g : Fin c.M → Bits G) :
    shownAt c νW sh p g = (lazy (laws νW (cellLaw (C := C) c)) (p.via fun z =>
      ((toTop c sh z).via (swapT c)).via (answering (isG c · = true) (gVal c g))) (fun _ => none) true).toReal := by
  rw [show (fun z => ((toTop c sh z).via (swapT c)).via (answering (isG c · = true) (gVal c g))) = fun z =>
    (veiling c sh g z).via fun w => m2 c w <$> call (e2 c w) from funext (top_true c sh g), ← Common.via_via,
    (Hop.tables).1 _ _ _ _ _ _ _ (e2 c) (m2 c) _ (e2_inj c) (laws_true c νW), shownAt]
def e1 (r : Fin c.M) : W ⊕ CellZ c C := .inr (.inr ((), r))
theorem e1_inj : Injective (e1 (W := W) (C := C) c) := fun a b h => by simpa [e1] using h
instance (r : Fin c.M) : Fintype (BoxA c VW C (e1 c r)) := inferInstanceAs (Fintype (Bits G))
instance (r : Fin c.M) : Nonempty (BoxA c VW C (e1 c r)) := inferInstanceAs (Nonempty (Bits G))
theorem true_eq (A : I → Prog Q R β) :
    (factoring (Fin c.M) (fun _ : Unit => Bits G) (fun _ : C => ()) true).chance ((layer c νW sh first hst last).run A) =
      𝔼 g, shownAt c νW sh (Hop.play first hst last A) g := by
  rw [show factoring (Fin c.M) (fun _ : Unit => Bits G) (fun _ : C => ()) true = Hop.box (V := CellV c C) (cellLaw c) ()
    (fun x u => (·, u) <$> SmallRange.factored (Y := Fin c.M) (Z := fun _ : Unit => Bits G) (fun _ : C => ()) x) (fun _ => True)
    from by unfold factoring; dsimp only; congr 1; funext z; rcases z with _ | _ <;> rfl,
    box_aside νW (cellLaw c) () _ (run_layer c νW sh first hst last A), serve_true, Common.via_via]
  rw [← Moment.fill_all (ν := laws νW (cellLaw (C := C) c)) (e := e1 c) (T := fun _ => none) (e1_inj c) (fun _ => rfl)
    (fun _ => rfl) (table c) (fun _ _ => rfl) (fun g z h => by
      rcases z with z | x | ⟨u, r⟩
      · rfl
      · rfl
      · exact absurd rfl (h r))]
  generalize Hop.play first hst last A = p
  have each (g : Fin c.M → Bits G) : lazy (laws νW (cellLaw (C := C) c))
      (p.via fun z => (toTop c sh z).via (swapT c)) (table c g) true = .ofReal (shownAt c νW sh p g) := by
    rw [lazy_known _ (isG c · = true) (gVal c g) _ (table c g) (fun _ => none) (fun z h => by
        rcases z with z | x | ⟨u, r⟩
        · cases h
        · cases h
        · rfl) (fun z h => by
        rcases z with z | x | ⟨u, r⟩
        · rfl
        · rfl
        · exact absurd rfl h), Common.via_via, shown_at, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [show ((unif ((r : Fin c.M) → BoxA c VW C (e1 c r))).bind fun g => lazy (laws νW (cellLaw (C := C) c))
      (p.via fun z => (toTop c sh z).via (swapT c)) (table c g)) true =
      mean (unif (Fin c.M → Bits G)) fun g => .ofReal (shownAt c νW sh p g) from by
    rw [PMF.bind_apply]
    refine tsum_congr fun g => congrArg₂ (· * ·) ?_ (each g)
    rw [PMF.uniformOfFintype_apply]
    exact (congrArg (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (Fintype.card_congr (Equiv.refl (Fin c.M → Bits G)))).trans
      (PMF.uniformOfFintype_apply (α := Fin c.M → Bits G) g).symm]
  rw [mean_unif, Fintype.expect_eq_sum_div_card, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun g _ => ENNReal.toReal_ofReal ENNReal.toReal_nonneg
theorem via_top {γ : Type} {p : Prog (W ⊕ C) (Digs VW C) γ} {m : ℕ} (h : p.Calls Sum.isRight m) :
    (p.via (toTop c sh)).Calls (onBelow fun _ => true) m :=
  (Prog.Calls.via (k := 1) (fun z => by
    rcases z with z | x
    · exact Prog.Calls.call _
    · exact Prog.Calls.map (Prog.Calls.call _)) h).mono (by omega)
/-- One step: the game answers an oracle call by one call, and each other step reads at most one point of the class. -/
theorem step {o : Q → Bool} [Nonempty σ] (one : ∀ x u, o x → ∃ (z : W ⊕ C) (m : Digs VW C z → R x), hst x u = .ask z fun v => .ret (m v, u))
    (c1 : first.Calls Sum.isRight 1) (c2 : ∀ x u, ¬ o x → (hst x u).Calls Sum.isRight 1) (c3 : ∀ f u, (last f u).Calls Sum.isRight 1)
    {A : I → Prog Q R β} {n : ℕ} {v : Gains} (hS : Sends o A n) (hv : v.Bounds o A) :
    (lazy (laws νW fun _ : C => unif Dig) (Hop.play first hst last A) (fun _ => none) true).toReal ≤
      (𝔼 g, shownAt c νW sh (Hop.play first hst last A) g) + v.factor 1 (n + 2) c.M := by
  have own : (layer c νW sh first hst last).Own o (onBelow fun _ => true) A (n + 2) := by
    have := (Hop.owns _ _ _ _ _ _ _ _ (layer c νW sh first hst last) o (onBelow fun _ => true) A n hS).1 (fun _ => True) 1
      ⟨fun _ => spends_of ((via_top c sh c1).law) (Hop.leaves_true _),
        fun x u hx _ => spends_of ((via_top c sh (c2 x u hx)).law) (Hop.leaves_true _), fun f u _ => (via_top c sh (c3 f u)).law⟩
    simpa using this
  have pro : (layer c νW sh first hst last).Profile o (fun _ => true) (max · 1) := fun x u hx => by
    obtain ⟨z, m, e⟩ := one x u hx
    refine ⟨m <$> toTop c sh z, ?_, fun k => weigh_map _ ?_⟩
    · show (hst x u).via _ = _
      rw [e]; rcases z with z | z <;> rfl
    · rcases z with z | z
      exacts [weigh_side _ (le_max_right _ _), weigh_map _ (weigh_below rfl (le_max_left _ _))]
  have b := (Hop.passes _ _ _ _ _ _ _ _ (layer c νW sh first hst last) o (fun _ => true) (max · 1) pro).1 ‹Nonempty σ› A v
    (n + 2) own hv
  have f := Hop.factors C Unit (Fin c.M) (fun _ => Bits G) (fun _ => ()) ((layer c νW sh first hst last).run A) _ c.M false
    (Fin.pos_iff_nonempty.2 inferInstance) (by simp) b
  rw [false_eq, show (!false) = true from rfl, true_eq] at f
  simpa [Gains.under] using f
end Step

/-! ## The game as three steps of code -/
abbrev Keys' (B : Book G) := (Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)
def first0 : Code B X (((Rho × Mat) × (Fin B.n → G.Γ.PK)) × Keys' B × State B) := do
  let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
  pure ((a, fun j => (k j).1), (a, k), .empty)
def host0 (x : Move B X) (u : Keys' B × State B) : Code B X (x.Reply × Keys' B × State B) :=
  (fun r => (r.1, u.1, r.2)) <$> (host u.1.1 x u.2).via (below fun j => (u.1.2 j).2)
def last0 (f : Forgery B) (u : Keys' B × State B) : Code B X Bool := do
  let d : Dig ← call (Sum.inr (Name.list (.inl f.L)))
  let ok ← onH (passes u.1.1 (fun j => (u.1.2 j).1) f d)
  pure (decide (Ending.Kept ⟨u.1.1, f, d, ok, u.2⟩))
theorem play_eq (𝒜 : Adversary B X) : Hop.play first0 host0 last0 𝒜 = (fun r => decide r.Kept) <$> run 𝒜 := by
  simp only [Hop.play, first0, run, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  unfold host0
  rw [Reshare.serve_const (H := fun (k : Keys' B) x s => (host k.1 x s).via (below fun j => (k.2 j).2)), bind_map_left, Common.via_serve]
  simp only [last0, map_pure]
theorem box_odds_eq (𝒜 : Adversary B X) :
    odds 𝒜 Ending.Kept = (lazy Point.law (Hop.play first0 host0 last0 𝒜) (fun _ => none) true).toReal := by
  rw [odds, lazy_map, Full.map_decide, play_eq, lazy_map]

/-! ## Counts -/
/-- The points of the hash of lists (`b`) or of sessions. -/
def isKind (b : Bool) : Point B X → Bool | .inr (.session _) => !b | .inr (.list _) => b | _ => false
def isKind' (b : Bool) : Point B X ⊕ Fin B.n × Bytes → Bool | .inl z => isKind b z | .inr _ => false
variable (b : Bool)
theorem box_onH_calls (p : P α) : (onH p : Code B X α).Calls (isKind b) 0 :=
  (Prog.Calls.via (k := 0) (o := fun _ => false) (fun _ => Prog.Calls.call _) (Prog.Calls.none p 0)).mono (by omega)
theorem box_lots_calls (p : Full.Code (bare G) (bareDealing X) α) : (lots p : Upper B X α).Calls (isKind' b) 0 :=
  (Prog.Calls.via (k := 0) (o := fun _ => false) (fun _ => Prog.Calls.call _) (Prog.Calls.none p 0)).mono (by omega)
theorem below_calls (sk : Fin B.n → G.Γ.SK) (y : Point B X ⊕ Fin B.n × Bytes) :
    (below sk y).Calls (isKind b) (1 * (isKind' b y).toNat) := by
  rcases y with z | y
  · exact (Prog.Calls.call _).mono (by simp [isKind'])
  · exact box_onH_calls b _
theorem signs_calls (u : Front B) (j : Fin B.n) (x : Members B ⊕ Bytes) (pk : PK) (terms : Bytes) (o : Option (Fin G.U × Party G)) :
    (signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) u j x pk terms o : Upper B X _).Calls (isKind' b) 1 :=
  .bind (o := isKind' b) (a := 1) (b := 0) (Prog.Calls.call_one _) fun _ => .map ((Prog.Calls.call _).mono (by rfl))
theorem host_calls (a : Rho × Mat) (x : Move B X) (hx : ¬ Move.isHash x) (s : State B) : (host a x s).Calls (isKind' b) 1 := by
  cases x with
  | hash | commit | draw | name => exact absurd rfl hx
  | «open» x => cases b; exacts [⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  | turn κ S t => simp only [host]; split; exacts [.map ((box_lots_calls b _).mono (by omega)), .pure _ _]
  | vouch κ i pk =>
    simp only [host]; split
    · split; exacts [.map (signs_calls ..), .pure _ _]
    · exact .pure _ _
  | other j x pk terms => simp only [host]; split; exacts [.map (signs_calls ..), .pure _ _]
  | sign j m => simp only [host]; split; exacts [.map ((Prog.Calls.call _).mono (by simp [isKind'])), .pure _ _]
theorem host0_calls (x : Move B X) (hx : ¬ Move.isHash x) (u : Keys' B × State B) : (host0 x u).Calls (isKind b) 1 :=
  .map ((Prog.Calls.via (k := 1) (below_calls b _) (host_calls b u.1.1 x hx u.2)).mono (by omega))
theorem first0_calls : (first0 : Code B X _).Calls (isKind b) 1 :=
  .sample_bind fun _ => .bind_le (.each fun _ => box_onH_calls b _) (fun _ => .pure _ 0) (by simp)
theorem last0_calls (f : Forgery B) (u : Keys' B × State B) : (last0 (X := X) f u).Calls (isKind b) 1 :=
  (Prog.Calls.bind (Prog.Calls.call_one _) fun _ => .bind (box_onH_calls b _) fun _ => .pure _ 0).mono (by simp)
theorem host0_one (x : Move B X) (u : Keys' B × State B) (hx : x.isHash) : ∃ (z : Point B X) (m : z.Ans → x.Reply), host0 x u = .ask z fun v => .ret (m v, u) := by
  cases x with
  | hash y => exact ⟨.inl (.h y), id, rfl⟩
  | commit e op => exact ⟨.inl (.g e op), id, rfl⟩
  | draw e σ => exact ⟨.inl (.draw e σ), id, rfl⟩
  | name y => exact ⟨.inr y, id, rfl⟩
  | _ => cases hx
/-- The step for the game read through `t`, which answers each point by one call. -/
theorem step_via (c : Cut G) {W C : Type} {VW : W → Type} (νW : (z : W) → PMF (VW z)) (sh : C → Finset (Party G))
    (t : (z : Point B X) → Prog (W ⊕ C) (Digs VW C) z.Ans)
    (ht : ∀ z, ∃ (y : W ⊕ C) (m : Digs VW C y → z.Ans), t z = .ask y (fun v => .ret (m v)) ∧ y.isRight = isKind b z)
    {𝒜 : Adversary B X} {n : ℕ} {v : Gains} (hS : Sends Move.isHash 𝒜 n) (hv : v.Bounds Move.isHash 𝒜) :
    (lazy (laws νW fun _ : C => unif Dig) ((Hop.play first0 host0 last0 𝒜).via t) (fun _ => none) true).toReal ≤
      (𝔼 g, shownAt c νW sh ((Hop.play first0 host0 last0 𝒜).via t) g) + v.factor 1 (n + 2) c.M := by
  obtain ⟨k⟩ := nonempty_of_prog G.Γ.keygen
  have : Nonempty (Keys' B × State B) := ⟨(((0, 0), fun _ => k), .empty)⟩
  have pass {γ : Type} {p : Code B X γ} (h : p.Calls (isKind b) 1) : (p.via t).Calls Sum.isRight 1 :=
    (Prog.Calls.via (k := 1) (fun z => by
      obtain ⟨y, m, e, e'⟩ := ht z
      rw [e, one_mul, ← e']; exact ⟨le_rfl, fun _ => trivial⟩) h).mono (by omega)
  rw [via_play]
  refine step c νW sh _ _ _ (fun x u hx => ?_) (pass (first0_calls b)) (fun x u hx => pass (host0_calls b x hx u))
    (fun f u => pass (last0_calls b f u)) hS hv
  obtain ⟨z, m, e⟩ := host0_one x u hx
  obtain ⟨y, m', e', -⟩ := ht z
  refine ⟨y, m ∘ m', ?_⟩
  rw [e]; show t z >>= _ = _
  rw [e']; rfl

/-! ## The two steps -/
abbrev FP (G : Setting) (X : Full.Dealing G) := Full.Point (bare G) (bareDealing X)
abbrev Sess := Dig × Bytes × Bytes
abbrev Lst (B : Book G) := Members B ⊕ Bytes
variable (c : Cut G)
def shL (x : Lst B) : Finset (Party G) := x.elim Members.bad fun _ => ∅
def r1 : Point B X → (FP G X ⊕ Sess) ⊕ Lst B
  | .inl z => .inl (.inl z) | .inr (.session x) => .inl (.inr x) | .inr (.list y) => .inr y
def n1 : (z : Point B X) → Digs (Digs Full.Point.Ans Sess) (Lst B) (r1 z) → z.Ans
  | .inl _, v => v | .inr (.session _), v => v | .inr (.list _), v => v
def r2 : (FP G X ⊕ Sess) ⊕ Lst B → (FP G X ⊕ Lst B) ⊕ Sess
  | .inl (.inl z) => .inl (.inl z) | .inl (.inr x) => .inr x | .inr y => .inl (.inr y)
def n2 : (z : (FP G X ⊕ Sess) ⊕ Lst B) → Digs (Firsts c Full.Point.Ans (Lst B)) Sess (r2 z) → Firsts c (Digs Full.Point.Ans Sess) (Lst B) z
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr _, v => v
def r3 : Cell B X → (FP G X ⊕ Lst B) ⊕ Sess
  | .inl z => .inl (.inl z) | .inr (.session x) => .inr x | .inr (.list y) => .inl (.inr y)
def n3 : (z : Cell B X) → Firsts c (Firsts c Full.Point.Ans (Lst B)) Sess (r3 z) → Cell.Ans c z
  | .inl _, v => v | .inr (.session _), v => v | .inr (.list _), v => v
def t1 (z : Point B X) : Prog ((FP G X ⊕ Sess) ⊕ Lst B) (Digs (Digs Full.Point.Ans Sess) (Lst B)) z.Ans := n1 z <$> call (r1 z)
def t2 (f : Fin c.M → Bits G) (z : Point B X) : 
    Prog ((FP G X ⊕ Lst B) ⊕ Sess) (Digs (Firsts c Full.Point.Ans (Lst B)) Sess) z.Ans :=
  ((t1 z).via (veiling c shL f)).via fun w => n2 c w <$> call (r2 w)
theorem factors : Factors := by
  intro G B X c 𝒜 n v hS hv
  have s1 := step_via true c (laws Full.Point.law fun _ : Sess => unif Dig) shL t1 (fun z => by
    rcases z with z | x | y <;> exact ⟨_, _, rfl, rfl⟩) hS hv.1
  have s2 (f : Fin c.M → Bits G) := step_via false c (laws Full.Point.law fun _ : Lst B => unif (Fin c.M))
    (fun x : Sess => c.show f x.1) (t2 c f) (fun z => by rcases z with z | x | y <;> exact ⟨_, _, rfl, rfl⟩) hS hv.1
  have kept (f g) : keptAt c (f, g) 𝒜 = (lazy (laws Full.Point.law (Own.law c))
      ((Hop.play first0 host0 last0 𝒜).via (showing c (f, g))) (fun _ => none) true).toReal := by
    rw [keptAt, Common.via_map, lazy_map, Full.map_decide, play_eq, Common.via_map, lazy_map]
  rw [box_odds_eq]
  generalize Hop.play first0 host0 last0 𝒜 = p at s1 s2 kept ⊢
  have e1 : lazy (laws (laws Full.Point.law fun _ : Sess => unif Dig) fun _ : Lst B => unif Dig) (p.via t1) (fun _ => none) =
      lazy Point.law p fun _ => none := (Hop.tables).1 _ _ _ _ _ _ _ r1 n1 p
    (fun a b h => by rcases a with a | a | a <;> rcases b with b | b | b <;> simp_all [r1])
    fun z => by rcases z with z | x | y <;> exact PMF.map_id _
  have e2 (f) : (lazy (laws (laws Full.Point.law fun _ : Lst B => unif (Fin c.M)) fun _ : Sess => unif Dig) (p.via (t2 c f))
      (fun _ => none) true).toReal = shownAt c (laws Full.Point.law fun _ : Sess => unif Dig) shL (p.via t1) f := by
    rw [shownAt, ← (Hop.tables).1 _ _ _ _ _ _ (laws (laws Full.Point.law fun _ : Lst B => unif (Fin c.M)) fun _ : Sess => unif Dig)
      r2 (n2 c) ((p.via t1).via (veiling c shL f))
      (fun a b h => by rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp_all [r2])
      (fun z => by rcases z with (z | x) | y <;> exact PMF.map_id _), Common.via_via, Common.via_via]
    refine congrArg (fun t => (lazy _ (p.via t) (fun _ => none) true).toReal) (funext fun z => ?_)
    rcases z with z | x | y <;> rfl
  have e3 (f g) : shownAt c (laws Full.Point.law fun _ : Lst B => unif (Fin c.M)) (fun x : Sess => c.show f x.1) (p.via (t2 c f)) g =
      keptAt c (f, g) 𝒜 := by
    rw [kept, shownAt, ← (Hop.tables).1 _ _ _ _ _ _
      (laws (laws Full.Point.law fun _ : Lst B => unif (Fin c.M)) fun _ : Sess => unif (Fin c.M)) r3 (n3 c) (p.via (showing c (f, g)))
      (fun a b h => by rcases a with a | a | a <;> rcases b with b | b | b <;> simp_all [r3])
      (fun z => by rcases z with z | x | y <;> exact PMF.map_id _), Common.via_via, Common.via_via]
    refine congrArg (fun t => (lazy _ (p.via t) (fun _ => none) true).toReal) (funext fun z => ?_)
    rcases z with z | x | y <;> rfl
  simp only [e2, e3] at s2
  rw [e1] at s1
  have s3 := expect_le_expect (s := univ) fun f _ => s2 f
  rw [expect_add_distrib, expect_const univ_nonempty, ← expect_product', univ_product_univ] at s3
  linarith
end RangeKeys.Hashed
