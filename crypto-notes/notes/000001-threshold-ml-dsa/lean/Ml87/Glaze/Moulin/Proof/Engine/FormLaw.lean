import Ml87.Glaze.Moulin.Proof.Engine.FactsPrime
import Ml87.Glaze.Moulin.Proof.Engine.FormCalc
import Ml87.Glaze.Moulin.Proof.Engine.FormLawDrawn
import Ml87.Glaze.Moulin.Proof.Engine.FormLawMod
import Ml87.Glaze.Moulin.Proof.Engine.FormLawMore
-- A copy of `Moulin.Proof.Engine.FormLaw`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ι : Type} (j : Party G)
attribute [local irreducible] family elt hidden poly co onCo pos

theorem secrets_law (l : Dist) : lawD true (secrets j l) = lawD (G := G) true (do
    let gb ← drawList 2 1 l; let gc ← drawList 44 16 l; let gk ← drawCover l
    pure (coverW gk (part j (nth gb ·) gc), coverE gk (noise j gc))) := secrets_law' j l
theorem eight_law (l : Dist) : lawD (G := G) true (do
    let gb ← drawList 2 1 l; let e0 ← drawList 1 1 l; let e1 ← drawList 1 1 l; pure (eight gb e0 e1)) =
    lawD (G := G) true (drawList 4 1 l) := eight_law' l
theorem drawn_law : lawD true (drawn j) = lawD (G := G) true (do
    let n ← drawList 176 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
    let loose ← drawLoose; let X ← drawCover .small
    let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
    pure (full (sec j n b c loose) X ym cu (masks cu ga u))) := drawn_law' j
theorem six_law (p : PartyProg G O) : (lawD true (family fun _ : Fin 2 => p)).map (fun g (i : Fin 2) (r : Fin 1) => nth g (1 * i + r)) =
    lawD true (family fun _ : Fin 2 => family fun _ : Fin 1 => p) := by
  rw [lawD_eq, lawD_eq]; exact family_grid _ rfl p
def modOf : Field G → ℕ | .line l => l.mod | .ka _ | .kb _ => QK | _ => Q
theorem Line.mod_pos (l : Relation G) : 0 < l.mod := by
  cases l with
  | cl c => show 0 < (if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q); split_ifs <;> norm_num
  | _ => unfold Relation.mod; norm_num
theorem modOf_pos (f : Field G) : 0 < modOf f := by
  cases f with
  | line l => exact Line.mod_pos l
  | _ => unfold modOf; norm_num
theorem Line.stride_dvd (l : Relation G) : l.stride ∣ 16384 := by cases l <;> unfold Relation.stride <;> norm_num
theorem Part.stride_dvd (p : Part G) : p.stride ∣ 16384 := by cases p <;> unfold Part.stride <;> norm_num
theorem Field.stride_dvd (f : Field G) : f.stride ∣ 16384 := by
  cases f with
  | line l => exact Line.stride_dvd l
  | tau l => exact Line.stride_dvd l
  | z p => exact Part.stride_dvd p
  | _ => unfold Field.stride; norm_num
theorem flat_eq : (flat : PartyProg G (Field G → O)) =
    (fun u f => u f.merged) <$> family fun f : Field oneSeat => elt f.stride (below (modOf f)) := by
  unfold flat; congr 2; funext f; cases f <;> rfl
theorem modOf_merged (f : Field G) : modOf f = modOf f.merged := by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem shift_merged {s : Field G → O} (hs : ∀ f, In f.stride (s f)) (h0 : s = padded s 0) :
    ∃ s' : Field oneSeat → O, (∀ f, s f = s' f.merged) ∧ ∀ f, In f.stride (s' f) := by
  refine ⟨fun | .cm g => s (.cm g) | .line .ca => s (.line .ca) | .line (.cb g) => s (.line (.cb g)) | _ => 0,
    fun f => (congrFun h0 f).trans ?_, fun f => ?_⟩
  · rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _
    case line.ca => exact hs (.line .ca)
    case line.cb => exact hs (.line (.cb _))
    case cm => exact hs (.cm _)
    all_goals exact In_zero (Field.stride_dvd _)
theorem family_shift {G' : Setup} {s : Field G' → O} (hs : ∀ f, In f.stride (s f)) :
    (lawOf (portLaw (G := G) true) (family fun f : Field G' => elt f.stride (below (modOf f)))).map
      (fun u f => pos (modOf f) (s f + u f)) = lawOf (portLaw (G := G) true) (family fun f => elt f.stride (below (modOf f))) := by
  rw [← lawOf_family_map _ (fun f u => pos (modOf f) (s f + u))]
  refine lawOf_family_congr _ _ fun f => ?_
  rw [lawOf_map]
  simp only [add_comm (s f)]
  exact lawOf_elt_below_add _ (Field.stride_dvd f) (modOf_pos f) (hs f)
theorem map_through {α β : Type} (μ : PMF α) {f : α → β} {g : β → β} {g' : α → α} (h : ∀ a, g (f a) = f (g' a))
    (hμ : μ.map g' = μ) : (μ.map f).map g = μ.map f :=
  (PMF.map_comp _ _ _).trans ((congrArg (PMF.map · μ) (funext h)).trans ((PMF.map_comp _ _ _).symm.trans (congrArg _ hμ)))
theorem flat_shift (s : Field G → O) (hs : ∀ f, In f.stride (s f)) (h0 : s = padded s 0) :
    (lawD true (flat : PartyProg G (Field G → O))).map (fun u f => pos (modOf f) (s f + u f)) = lawD (G := G) true flat := by
  obtain ⟨s', e1, hs'⟩ := shift_merged hs h0
  rw [lawD_eq, flat_eq, lawOf_map]
  exact map_through _ (fun u => funext fun f => by beta_reduce; rw [e1, modOf_merged]) (family_shift hs')
theorem flat_split : lawD true (flat : PartyProg G (Field G → O)) =
    lawD (G := G) true (do let u ← flat; let u' ← flat; pure (padded u u')) := by
  let S (f : Field oneSeat) : Prop := match f with | .cm _ | .line .ca | .line (.cb _) => True | _ => False
  have h (u u' : Field oneSeat → O) : padded (fun f : Field G => u f.merged) (fun f => u' f.merged) =
      fun f => if S f.merged then u f.merged else u' f.merged := by
    funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp [padded, S, Field.merged, Relation.merged]
  rw [lawD_eq, lawD_eq, flat_eq, lawOf_map, family_mix _ _ S]
  simp only [lawOf_bind, lawOf_map, lawOf_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, h]
private theorem claim_dvd (c : Fin 36) : (Relation.cl (G := G) c).mod ∣ Q := by
  show (if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q) ∣ Q
  split_ifs
  exacts [dvd_rfl, QK_dvd_Q, Q0_dvd_Q, dvd_rfl]
theorem claim_law (s : Fin 36 → O) (hs : ∀ c, In 128 (s c)) :
    (lawD true (drawGm (G := G))).map (fun u c => pos (Relation.cl (G := G) c).mod (s c + u c)) =
      (lawD true (flat : PartyProg G (Field G → O))).map fun u c => u (.line (.cl c)) := by
  rw [lawD_eq, lawD_eq, flat_eq, lawOf_map, PMF.map_comp]
  refine Eq.trans ?_ (family_restrict _ (e := fun c : Fin 36 => (Field.line (Relation.cl c) : Field oneSeat))
    (fun a b h => by cases h; rfl) _).symm
  rw [drawGm, ← lawOf_family_map _ (fun c u => pos (Relation.cl (G := G) c).mod (s c + u))]
  refine lawOf_family_congr _ _ fun c => ?_
  rw [lawOf_map]
  show _ = lawOf _ (elt 128 (below (Relation.cl (G := G) c).mod))
  have hQ := lawOf_elt_below_add (portLaw (G := G) true) (d := 128) (N := Q) (by norm_num) (by norm_num) (hs c)
  simp only [add_comm (s c)]
  have hd := claim_dvd (G := G) c
  have h0 := Line.mod_pos (G := G) (.cl c)
  generalize (Relation.cl (G := G) c).mod = M at hd h0 ⊢
  obtain ⟨K, hK⟩ := hd
  have hM := elt_below_mod (portLaw (G := G) true) (d := 128) (K := K) (M := M)
    (Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hK; norm_num at hK) h0
  rw [show K * M = Q from (Nat.mul_comm _ _).trans hK.symm] at hM
  rw [← hM]
  conv_rhs => rw [← hQ, PMF.map_comp]
  simp only [Function.comp_def, pos_pos ⟨K, hK⟩]
theorem ints_on (x : ι → O) (i : ℕ) (l : Dist) (k : ℕ) (f : (ι → O) → Fin k → ℤ) : Alike (ints (hintOn (G := G) x) i l k f)
    (OptionT.lift ((f x + ·) <$> family fun _ : Fin k => draw l)) := by
  have hl : ∀ {α β : Type} (g : α → β) (q : PartyProg G α), g <$> (OptionT.lift q : Steps G α) = OptionT.lift (g <$> q) := by
    intro α β g q; exact (monadLift_map (n := Steps G) g q).symm
  unfold ints hintOn
  rw [hl, Functor.map_map]
  refine Alike.of_same (Same.lift (Same.of_lawD (Quiet.map _ (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)))
    (Quiet.map _ (Quiet.family fun _ => Quiet.draw _)) ?_))
  rw [lawD_eq, lawD_eq, lawOf_map, lawOf_map]
  have h1 : (fun (g : Fin k → O) r => co (((fun r => ((f x r : ℤ) : O)) + g) r) 0) = fun g r => f x r + co (g r) 0 := by
    funext g r; rw [Pi.add_apply, co_add, co_intCast, if_pos rfl]
  rw [h1, ← lawOf_family_map _ (fun r (y : O) => f x r + co y 0)]
  refine Eq.trans ?_ (lawOf_family_map _ (fun r z => f x r + z) fun _ => draw l)
  refine lawOf_family_congr _ _ fun r => ?_
  rw [lawOf_map, lawOf_map, lawOf_elt_family, PMF.map_comp,
    ← lawOf_family_eval _ (fun _ : Fin (16384 / 16384) => draw (G := G) l) ⟨0, by norm_num⟩, PMF.map_comp]
  congr 1; funext v
  simp only [Function.comp_apply]
  rw [co_poly, if_pos (by norm_num), nth_at _ (by norm_num)]
theorem ym_law : lawD true (drawYm (G := G)) = lawD (G := G) true (do
    let y0 ← family fun _ : Fin 256 => draw (.wide 21 182778553957199204)
    let y1 ← family fun _ : Fin 256 => draw (.wide 5 5778); let y2 ← family fun _ : Fin 256 => draw (.wide 6 0)
    pure ![y0, y1, y2]) := by
  rw [lawD_eq, lawD_eq, drawYm, family_three]; rfl
theorem ga_law : (lawD (G := G) true (family fun _ : Fin 24 => draw (.wide 51 0))).map
    (fun g (l : Fin 3) (d : Fin 8) => nth g (8 * l + d)) = lawD true (drawGa (G := G)) := by
  rw [lawD_eq, lawD_eq]; exact family_grid _ rfl _
theorem ends_lift {α : Type} {P : α → Prop} {q : PartyProg G α} (h : Yields P q) : Ends P (OptionT.lift q : Steps G α).run := by
  show Ends P (q >>= fun a => pure (some a))
  induction q with
  | ret b => exact fun x hx => by cases hx; exact h
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => exact fun r => ih r (h r)
theorem ends_covers : Ends (fun k => ∀ i, In (strides i) (k.known i)) (covers (G := G)).run := by
  unfold covers hidden
  refine ends_lift (yields_bind fun _ => yields_bind fun _ => yields_bind fun _ => yields_bind fun _ => yields_pure ?_)
  intro i; unfold build; exact In_poly (by unfold strides; split_ifs <;> norm_num) _
theorem ends_drawGm : Ends (fun u => ∀ c, In 128 (u c)) (OptionT.lift drawGm : Steps G _).run :=
  ends_lift (yields_family fun _ => yields_elt (by norm_num) _)
end Moulin.Engine.Hiding
