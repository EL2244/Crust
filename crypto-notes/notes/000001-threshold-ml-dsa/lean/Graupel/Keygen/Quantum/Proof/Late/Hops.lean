import Graupel.Keygen.Quantum.Proof.Late.HopCounts
import Graupel.Keygen.Links.Proof.Delays
import Graupel.Keygen.Links.Proof.Flattens
import Graupel.Keygen.Links.Proof.Lays
import Graupel.Keygen.Links.Proof.NamedPads
import Graupel.Keygen.Links.Proof.Planted
import Graupel.Keygen.Quantum.Proof.Factors
/-! # The hops joined -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links Links.Laying
open Common.Channels (win win_le_one)
open MoulinUnaided (Bits)
open MoulinUnaided.EngineWire (value)
open scoped ENNReal
variable {Λ : Tools} (N : ℕ) (C : Finset Party)

/-! ## The hosts for G are code on a random oracle -/
section
variable {X Id Rnd Fp W : Type} [Fintype Fp] [Inhabited Fp] [Fintype W]
theorem hidden_prints [Inhabited W] [∀ x : Prints.Call X Id Rnd Fp, Nonempty (x.Ans W)] :
    Hidden (Prints.real (X := X) (Id := Id) (Rnd := Rnd) (Fp := Fp) (W := W)) (fun _ => none) onPrints := by
  refine hidden_of (V := fun _ : X × Id × Rnd => Fp × W) (fun _ => unif _) (fun
    | .G x, (s : Unit) => (·, s) <$> call x | .peek _, s => pure ((), s) | .lost, s => pure (False, s)) () Prod.snd 1 ?_ ?_
  · rintro (x | x | _) u
    · rw [lawWith_map, lawWith_call, PMF.map_comp, Prints.real, value_eq]; exact PMF.map_id _
    · exact PMF.pure_map ..
    · exact PMF.pure_map ..
  · rintro (x | x | _) t hx <;> try cases hx
    exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem hidden_vows [Fintype Rnd] [Inhabited Rnd] [AddCommGroup W] [∀ x : Vows.Call X Id Rnd W, Nonempty (x.Ans Fp)] :
    Hidden (Vows.host (Cx := X) (Id := Id) (Rnd := Rnd) (Fp := Fp) (W := W) false) (fun _ => none, fun _ => none) onVows := by
  let upon (a b : X × Id × Rnd → Option (Fp × W)) : X × Id × Rnd → Option (Fp × W) := fun x => (a x).or (b x)
  refine hidden_of (V := fun _ : X × Id × Rnd => Fp × W) (fun _ => unif _) (fun
    | .G x, (s : Vows.State X Id Rnd Fp W) => (·, s) <$> (s.1 x).elim (call x) pure
    | x, s => sample (Vows.host false x s)) (fun _ => none, fun _ => none) (fun u => (upon u.1.1 u.2, u.1.2)) 1 ?_ ?_
  · rintro (x | ⟨c, i, x⟩ | ⟨i, x⟩) ⟨⟨w, v⟩, T⟩
    · simp only [Vows.host, value_eq]
      rcases e : w x with _ | y
      · rw [Option.elim, lawWith_map, lawWith_call, PMF.map_comp]
        rcases e' : T x with _ | y
        · rw [ro_none _ e', ro_none (V := fun _ => Fp × W) _ (by simp [upon, e, e']), PMF.map_comp, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun y => congrArg (y, ·, v) (funext fun z => ?_))
          by_cases z = x <;> simp_all [upon]
        · rw [ro_some _ e', ro_some (V := fun _ => Fp × W) _ (by simp [upon, e, e'] : upon w T x = some y), PMF.pure_map, PMF.pure_map]; rfl
      · rw [ro_some (V := fun _ => Fp × W) _ (by simp [upon, e] : upon w T x = some y), PMF.pure_map]; exact PMF.pure_map ..
    · simp only [lawWith_sample, PMF.map_comp, Vows.host]
      cases v i <;> simp only [PMF.map_comp, PMF.pure_map] <;> rfl
    · simp only [lawWith_sample, PMF.map_comp, Vows.host]
      rcases v i with _ | ⟨c, y, x', _ | r⟩ <;> simp only [PMF.map_comp, PMF.pure_map] <;> try rfl
      refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext (funext fun z => ?_) rfl))
      by_cases z = (c, i, r) <;> simp_all [upon]
  · rintro (x | _ | _) s hx <;> try cases hx
    refine ⟨_, ?_, rfl⟩
    cases s.1 x
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
end

/-! ## The last store, with its flag unread -/
section
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h h' : Hosting R σ} {g g' : Hosting R' σ'} {u : σ × σ'}
theorem both_inl {x} (e : h x u.1 = h' x u.1) : both h g (.inl x) u = both h' g' (.inl x) u := congrArg (PMF.map _) e
theorem both_inr {x} (e : g x u.2 = g' x u.2) : both h g (.inr x) u = both h' g' (.inr x) u := congrArg (PMF.map _) e
theorem quiet_congr {β : Type} {o : Q → Bool} (e : ∀ y, ¬ o y → ∀ s, h y s = h' y s) (p : Prog Q R β) (c : p.Calls o 0) (s : σ) :
    lawWith h p s = lawWith h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (c b) s)
  | ask y k ih => exact congrArg₂ PMF.bind (e y (by simpa using c.1) s) (funext fun r => ih r.1 ((c.2 r.1).mono (Nat.sub_le ..)) r.2)
end
theorem parts_congr {σ₁ σ₂ σ₃ β : Type} {tags vows pads reads}
    {a b : Hosting (Prints.Call.Ans (X := Digest) (Id := Party) (Rnd := Digest) (Fp := Digest) Bits) σ₂}
    (e : (∀ x s, a (.G x) s = b (.G x) s) ∧ ∀ x s, a (.peek x) s = b (.peek x) s) (p : Pieces Λ β) (c : p.Calls (quiet false) 0)
    (s : Six Λ σ₁ σ₂ σ₃) : lawWith (parts tags vows pads a reads) p s = lawWith (parts tags vows pads b reads) p s := by
  refine quiet_congr (fun y hy s => ?_) p c s
  rcases y with _ | _ | _ | _ | (_ | _ | _) | _
  exacts [both_inl rfl, both_inr (both_inl rfl), both_inr (both_inr (both_inl rfl)), both_inr (both_inr (both_inr (both_inl rfl))),
    both_inr (both_inr (both_inr (both_inr (both_inl (e.1 ..))))), both_inr (both_inr (both_inr (both_inr (both_inl (e.2 ..))))),
    absurd rfl hy, both_inr (both_inr (both_inr (both_inr (both_inr rfl))))]
theorem flattens (v : Links.Early) (Z : Steps Λ Prop) : worth false false (Links.Named.ideal (honest N C)) unread (Plant.planted v) .init
    ⟨fun _ => none, fun _ => none, False⟩ (fun _ => none, fun _ => False) (laid N C true Z) ≤ lastOpen N C v Z := by
  have same (x) (w : Lay Λ) (s) : lawWith (parts false false (Links.Named.ideal (honest N C)) unread (Plant.planted v))
      (Lay.answer N C true x w) s = lawWith (ideals N C v) (Lay.answer N C true x w) s :=
    parts_congr ⟨fun _ _ => by rw [unread]; nofun, fun _ _ => by rw [unread]; nofun⟩ _ (quiet_answer false true x w nofun) s
  have := lawWith_abs (h := both (ro dist) (Mid.answer N C v))
    (h' := under (parts false false (Links.Named.ideal (honest N C)) unread (Plant.planted v)) (Lay.answer N C true))
    (fun s : Answers × Mid Λ => (lay s.2, six s.1 s.2)) (fun x s => ?_) Z (fun _ => none, .init v)
  · rw [worth_laid _ _ _ _ _ _ _ _ N C true (fun _ => False) fun _ => rfl, lastOpen]
    exact (congrArg (mean · _) this.symm).le.trans ((mean_map ..).le.trans (mean_mono _ fun _ _ => ind_mono And.left))
  rw [under, same]
  rcases x with z | x
  · rw [six, law_oracle, both, PMF.map_comp, PMF.map_comp]; rfl
  · rw [law_answer, both, PMF.map_comp, PMF.map_comp]; rfl

/-! ## The steps on the parts -/
theorem tags_le (Z : Steps Λ Prop) {n : ℕ} (hn : Law.Calls (isTest Λ) Z n) :
    realParts N C true true false Z ≤ realParts N C false true false Z + n / 2 ^ 256 := by
  obtain ⟨P, c, e⟩ := laid_calls N C true false hn
  simp only [realParts, worth_same e]
  refine Gap.right _ _ (Gap.left _ _ fun A hA => ?_) P c
  rw [← card_Key, div_eq_mul_inv]
  exact MoulinUnaided.EngineWire.Tags.win_le A (hA.of_le fun x => by cases x <;> exact id) _
variable {q d n : ℕ} {Z : Steps Λ Prop}
set_option exponentiation.threshold 600
theorem vows_near (h : Hides) (u : Acts onSteps q d n fun _ : Unit => Z) :
    Near (realParts N C false true false Z).toReal (realParts N C false false false Z).toReal
      ((Gains.quantum q d n).hideX 1 0 (1 / 2 ^ 512)) ((Gains.quantum q d n).hideE 1 0 (1 / 2 ^ 512)) := by
  have card : (Fintype.card Digest : ℝ) = 2 ^ 512 := by exact_mod_cast congrArg ENNReal.toReal card_Dig
  refine Gain.right (P := fun a b => Near a.toReal b.toReal _ _) (hidden_ro _ _) (Gain.right (hidden_plain _ _)
    (Gain.right (hidden_plain _ _) (Gain.left (hidden_prints.both (hidden_plain _ _)) fun A hA => ?_)))
    _ (acts_laid false u)
  exact card ▸ h _ _ _ _ _ A q d n (by convert hA using 2 with x; cases x <;> rfl)
theorem plants_le (h : Splits) (u : Acts onSteps q d n fun _ : Unit => Z) :
    Near (realParts N C false false true Z).toReal (mean (unif Links.Early) (lastOpen N C · Z)).toReal (smallRange q d n (2 ^ 512)) 0 := by
  have card : Fintype.card Digest = 2 ^ 512 := by exact_mod_cast card_Dig
  obtain ⟨P, c, e⟩ := prune (calls_none (laid N C true Z))
  have a := Gap.right (ro dist) (fun _ => none) (Gap.right (MoulinUnaided.EngineWire.Tags.host (X := Λ.Paired Λ.Name Λ.Hist) (Tag := Key) false)
    (fun _ => none) (Gap.left (o := fun _ => false) (n := 0) (ε := 0) (both (Vows.host false) (both Prints.real Plant.real))
      ((fun _ => none, fun _ => none), fun _ => none, fun _ => none) fun A _ =>
      (Links.Named.claim _ _ _ (honest N C) A).trans_eq (add_zero _).symm)) P c
  have b := Gain.right (P := fun a b => Near a.toReal b.toReal (smallRange q d n (2 ^ 512)) 0) (hidden_ro dist fun _ => true)
    (Gain.right (hidden_plain (MoulinUnaided.EngineWire.Tags.host (X := Λ.Paired Λ.Name Λ.Hist) (Tag := Key) false) (fun _ => none))
    (Gain.right (hidden_plain (Links.Named.ideal (honest N C)) .init) (Gain.right hidden_vows
    (Gain.left (hidden_plain Plant.real (fun _ => none)) fun A hA => 
      card ▸ h _ _ _ _ _ A q d n (by convert hA using 2 with x; cases x <;> rfl))))) _ (acts_laid (N := N) (C := C) true u)
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)) ?_)).trans
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_) _) le_rfl b)
  · rw [add_zero] at a
    exact (worth_same e).trans_le (a.trans_eq (worth_same e).symm)
  · exact (Mix.right _ _ (Mix.right _ _ (Mix.right _ _ (Mix.right _ _ (Mix.right _ _ (Plant.claim _ _ _ _))))) _).trans_le
      (mean_mono _ fun v _ => flattens N C v Z)
theorem hops_of (h₁ : Hides) (h₂ : Splits) (h₃ : Clashes) : Hops := fun Λ T N C loads E F A q d h M l _ u s => by
  have w := acts_watched u s
  have one := h₃ Λ T N C loads E F A q d h M u s
  have fin {b c : Bool} : realParts N C false b c (watched A) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)
  have two : (win (store Λ N C) (watched A) (.init Λ, fun _ => none)).toReal ≤
      (realParts N C false true false (watched A)).toReal + 128 * M / 2 ^ 256 := by
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, by finiteness⟩) ((lays Λ N C _ (fresh_watched l)).trans (tags_le N C _ (few_tests s)))).trans_eq ?_
    rw [ENNReal.toReal_add fin (by finiteness)]; simp
  have three := vows_near N C h₁ w
  have four : Near _ _ _ 0 := (Real.sqrt_le_sqrt (ENNReal.toReal_mono fin (delays Λ N C _))).trans (plants_le N C h₂ w)
  have c0 : 0 ≤ (gains q d h M).collide 1 (256 * M) (1 / 2 ^ 512) := by simp only [gains, Gains.quantum]; positivity
  have e0 : 0 ≤ (gains q d h M).hideE 1 0 (1 / 2 ^ 512) := by simp only [gains, Gains.quantum]; positivity
  have x0 : 0 ≤ (gains q d h M).hideX 1 0 (1 / 2 ^ 512) := by simp only [gains, Gains.quantum]; positivity
  have := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg e0) (by positivity) x0
    (chains.1 ((wire Λ T N C loads F).chance N C A) _ (128 * M / 2 ^ 256 + (gains q d h M).collide 1 (256 * M) (1 / 2 ^ 512)) (by linarith)) three
  refine chains.2.2.1 _ _ _ _ _ _ _ ?_ ?_ (chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (by positivity) (by positivity)
    (range_nonneg ..) this four)
  · exact add_le_add_right (le_of_eq (by simp only [extra, gains]; ring)) _
  · exact (congrArg (· + _) (zero_add _)).le
end Graupel.Keygen.Quantum.Late
