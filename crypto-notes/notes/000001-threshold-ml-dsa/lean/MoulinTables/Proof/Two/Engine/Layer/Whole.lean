import MoulinTables.Proof.Two.Engine.Layer.Ideal
import MoulinTables.Proof.Two.Engine.Layer.Counts
import MoulinTables.Proof.Two.Engine.Layer.CountsGame

/-! # From pads, parts and draws on keys to the ideal ones, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open MoulinCores.Run.Swap (lift aside_serve)
open scoped ENNReal
namespace Keying
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (ν : Shares → PMF Pair)
variable {α τ : Type} (N : ℕ)

theorem law_three {Q Z₁ Z₂ Z₃ : Type} {R : Q → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {V₃ : Z₃ → Type} (W : Env Q R) (ν₁ ν₂ ν₃)
    (x : Prog (((Q ⊕ Z₁) ⊕ Z₂) ⊕ Z₃) (Two (Two (Two R V₁) V₂) V₃) α) : W.law (aside ν₁ (aside ν₂ (aside ν₃ x))) = W.start.bind fun s =>
      lazy (both (both ν₁ ν₂) ν₃) (Prod.fst <$> x.serve (lift (lift (drawing W.answer))) s) fun _ => none := by
  rw [Layer.law_aside]
  refine congrArg _ (funext fun s => ?_)
  rw [aside_serve, aside_serve, map_aside, map_aside, lazy_aside, lazy_aside]
instance (z : A L) : Countable (AV L z) := by
  rcases z with ((_ | _ | _ | _) | _) | (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> exact Finite.to_countable
theorem fixed_true {Z : Type} {Y : Z → Type} (g : (z : Z) → Y z) {Q : Type} {R : Q → Type} (μ : PMF τ) (k : (c : Q) → τ → Prog Z Y (R c × τ))
    (x : Prog Q R Prop) : fixed g (sample μ >>= fun t => Prod.fst <$> x.serve k t) True =
      mean μ fun t => mean (lawWith (fun c t => fixed g (k c t)) x t) fun r => ind r.1 := by
  rw [← mean_ind_true, KeyOnly.fixed_bind, KeyOnly.fixed_sample, mean_bind]
  exact mean_congr _ fun t _ => by rw [KeyOnly.fixed_map, mean_map, Late.fixed_serve]
variable (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (g : (z : A L) → AV L z)
theorem fixed_common (k : (c : A L ⊕ (scheme L ν).Want) → Prog (A L) (AV L) (Two (AV L) (Scheme.Want.Ans _) c)) (ω : Wants L ν) (e₀ : ∀ z, k (.inl z) = call z)
    (e₁ : ∀ l, fixed g (k (.inr (.inl l))) = .pure (ω.own l)) (e₂ : ∀ n j v, fixed g (k (.inr (.inr (⟨.inr n, j⟩, v)))) = ω.draw n j v) (μ P) :
    fixed g ((progD L ν N h μ P).via k) True = mean μ fun t => mean (lawWith (HD h g ω) (bodyD L ν N P) t) fun r => ind r.1 := by
  simp only [progD, via_bind, via_sample, via_map, via_serve]
  rw [fixed_true]
  congr 3
  funext t; congr 2; funext c t
  rcases c with c | l | ⟨⟨l | n, j⟩, v⟩
  · simp only [codeD, via_via, via_call, e₀]; rw [via_self]; exact fixed_lift h g c t
  · rw [codeD, via_map, via_call, KeyOnly.fixed_map, e₁, PMF.pure_map]; rfl
  · exact j.elim
  · rw [codeD, via_map, via_call, KeyOnly.fixed_map, e₂]; rfl
/-- The inputs of the family, in the other order. -/
def turned : (Bytes ⊕ Wire.Table F.R) ⊕ L.Ask → A L | .inl (.inl z) => .inl (.inr z) | .inl (.inr z) => .inr z | .inr z => .inl (.inl z)
def back : (z : (Bytes ⊕ Wire.Table F.R) ⊕ L.Ask) → AV L (turned z) → Two (Two (fun _ => Out) Table.Val) Layers.Ask.Ans z
  | .inl (.inl _) | .inl (.inr _) | .inr _ => id
theorem far_eq (x : Prog (Far L) Far.Ans Prop) (t : τ) :
    lazy (both (both (fun _ => unif Out) Table.law) L.law) (Prod.fst <$> x.serve (lift (lift (drawing h))) t) (fun _ => none) =
      lazy (law L) (Prod.fst <$> x.serve (fun c t => (lift (lift (drawing h)) c t).via fun z => back z <$> call (turned z)) t) fun _ => none := by
  rw [← via_serve, ← via_map]
  refine (lazy_rename _ _ turned ?_ back ?_ _).symm
  · rintro ((_ | _) | _) ((_ | _) | _) e <;> cases e <;> rfl
  · rintro ((_ | _) | _) <;> exact (PMF.map_id _).symm
theorem fixed_far (c : Far L) (t : τ) : fixed g ((lift (lift (drawing h)) c t).via fun z => back z <$> call (turned z)) = Hi g h c t := by
  rcases c with ((c | z) | z) | z
  · exact PMF.bind_pure _
  all_goals rfl

variable (W : Env V.Call (Outer.Ans V.O.Ans)) (κ κ₀ : (F.setting C C').KeyName → L.Secret) (P : KeyShown → L.Player (Bytes × Sig))
theorem mapped_le {β γ : Type} (μ : PMF β) (f : β → γ) {x y : γ → ℝ≥0∞} (e : ∀ b, x (f b) ≤ y (f b)) : mean (μ.map f) x ≤ mean (μ.map f) y := by
  rw [mean_map, mean_map]; exact mean_mono _ fun b _ => e b
theorem unif_inst {β : Type} {i i' n n'} : @unif β i n = @unif β i' n' := by congr; exact Subsingleton.elim ..
theorem shielded_eq (x : V.Game α) : W.law (shielded V L.label (S p C) κ x) = (W.served (shield V L.label (S p C) κ) ∅).law x := W.law_serve ..
theorem real_bound : W.law (shielded V L.label (S p C) κ (L.play N P)) True ≤
    lazy (law L) ((progD L ν N (sh W.answer κ₀) (W.start.map (∅, ·)) P).via ((scheme L ν).real κ)) (fun _ => none) True := by
  rw [shielded_eq, play_eq, law_three, ← lazy_sample]
  refine lazy_le _ fun g => ?_
  rw [fixed_true, fixed_common ν N _ g _ (cells ν κ g) (fun _ => rfl) (fun l => by rcases l with ⟨_ | _, _⟩ <;> rfl) fun n j v => rfl]
  simp only [fixed_lift]
  exact mapped_le W.start (∅, ·) fun u => real_le ν W.answer κ κ₀ g N P u
theorem ideal_bound : lazy (law L) ((progD L ν N (sh W.answer κ₀) (W.start.map (∅, ·)) P).via (scheme L ν).ideal) (fun _ => none) True ≤
    W.law (shielded V L.label (S p C) κ (onKeysShown N ν fun w => L.unpadded (P w))) True := by
  rw [shielded_eq, shown_eq, law_three]
  simp only [far_eq]
  rw [← lazy_sample]
  refine lazy_le _ fun g => ?_
  rw [fixed_true, fixed_common ν N _ g _ (tables ν g) (fun _ => rfl) (fun l => rfl) fun n j v => rfl]
  simp only [fixed_far]
  exact mapped_le W.start (∅, ·) fun u => ideal_le ν N W.answer κ κ₀ g P u
theorem bound (hk : Keyless) {δ c q} (near : L.Near ν δ) (hP : ∀ w, L.Calls (P w) c q) :
    (mean (unif ((F.setting C C').KeyName → L.Secret)) fun κ => W.law (shielded V L.label (S p C) κ (L.play N P)) True) ≤
      (mean (unif ((F.setting C C').KeyName → L.Secret)) fun κ => W.law (shielded V L.label (S p C) κ (onKeysShown N ν fun w => L.unpadded (P w))) True) +
        .ofReal (L.cost δ q c.moves) := by
  let κ₀ : (F.setting C C').KeyName → L.Secret := Classical.arbitrary _
  have n := progD_counts (ν := ν) (N := N) (sh W.answer κ₀) (W.start.map (∅, ·)) hP
  have b := hk (scheme L ν) δ (scheme_ok L near) _ q c.moves _ n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2
  simp only [Fintype.card_eq_nat_card] at b
  refine (mean_mono _ fun κ _ => real_bound ν N W κ κ₀ P).trans (((congrArg (mean · _) unif_inst).trans_le b).trans
    (add_le_add ?_ (congrArg ENNReal.ofReal ?_).le))
  · exact (mean_const (unif ((F.setting C C').KeyName → L.Secret)) _).symm.trans_le (mean_mono _ fun κ _ => ideal_bound ν N W κ κ₀ P)
  · rw [Layers.cost]; push_cast; ring
end Keying
open Keying

theorem layersToKeys_of (hw : Shields) (hk : Keyless) : LayersToKeys := by
  intro p F C C' X V L N ν δ P c q near hP
  refine ⟨?_, fun w => unpadded_calls (hP w)⟩
  obtain ⟨W, e⟩ := hw _ V X.profile matching L.label (S p C) fun x y h j m => by
    rcases x with o | _
    · simp only [Rules.profile] at h
      split_ifs at h
      cases h; exact mem_sdiff.1 m
    · cases h
  have pos : 0 ≤ L.cost δ q c.moves := by have := (scheme_ok L near).pos; unfold Layers.cost; positivity
  have fin (x : V.Game Prop) : (mean (unif ((F.setting C C').KeyName → L.Secret)) fun κ => W.law (shielded V L.label (S p C) κ x) True) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => PMF.coe_le_one ..)
  refine (e _).trans_le (((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (bound ν N W P hk near hP))).trans_eq ?_)
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pos]
  exact congrArg (· + _) (e _).symm

end MoulinTables.Two.Run
