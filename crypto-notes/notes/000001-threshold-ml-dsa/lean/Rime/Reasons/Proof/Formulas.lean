import Rime.Proof.KeyGeneration.ShellRunList
import Rime.Reasons.Proof.Explain.Keys
import Rime.Reasons.Statement.Formulas
open Rime.Model
noncomputable section
namespace Rime.Reasons.Formulas
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans)

theorem find_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a (by simp), ih fun b m => h b (by simp [m])]
theorem fails {c : Option Unit} {b : Prop} {_ : Decidable b} (h : c = some () ↔ ¬ b) : c.isNone = decide b := by
  cases c <;> by_cases e : b <;> simp_all
theorem val_naming {l} {c : Party (setting ρ W) → Y (signer ρ W) Unit} {b : Party (setting ρ W) → Prop}
    (h : ∀ j ∈ l, Live.val g (c j) = some () ↔ ¬ b j) : Live.val g (Reasons.naming l c) = some (naming l b) := by
  rw [Reasons.naming, val_bind, val_failing, find_congr fun j m => fails (h j m)]; rfl
theorem val_unnamed {l} {c : Party (setting ρ W) → Y (signer ρ W) Unit} {b : Party (setting ρ W) → Prop}
    (h : ∀ j ∈ l, Live.val g (c j) = some () ↔ ¬ b j) : Live.val g (Reasons.unnamed l c) = some (unnamed l b) := by
  rw [Reasons.unnamed, val_bind, val_failing, find_congr fun j m => fails (h j m)]; rfl
theorem val_namingBelow {i} {c : Party (setting ρ W) → Y (signer ρ W) Unit} {b : Party (setting ρ W) → Prop}
    (h : ∀ j, Live.val g (c j) = some () ↔ ¬ b j) : Live.val g (Reasons.namingBelow i c) = some (namingBelow i b) := by
  rw [Reasons.namingBelow, val_bind, val_failing, find_congr fun j _ => fails (h j)]; rfl
theorem val_orSay (w) {c : Y (signer ρ W) Unit} {b : Prop} (h : Live.val g c = some () ↔ b) :
    Live.val g (orSay w c) = some (if b then none else some w) := by
  rw [orSay, val_bind, val_attempt, Option.bind_some, val_pure]
  rcases e : Live.val g c with _ | ⟨⟩ <;> simp_all
theorem step {c : Y (signer ρ W) (Option Why)} {l d o w} (h : Live.val g c = some o) (h' : Live.val g (firstOf l d) = some w) :
    Live.val g (firstOf (c :: l) d) = some (o.getD w) := by
  rw [val_firstOf, h, Option.bind_some, h']; cases o <;> rfl
theorem guard {w} {c : Y (signer ρ W) Unit} {b : Prop} {_ : Decidable b} {l d v} (h : Live.val g c = some () ↔ b)
    (h' : b → Live.val g (firstOf l d) = some v) : Live.val g (firstOf (orSay w c :: l) d) = some (if b then v else w) := by
  rw [val_firstOf, val_orSay g w h, Option.bind_some]
  by_cases e : b
  · simp only [if_pos e]; exact h' e
  · simp only [if_neg e]; rfl
theorem flip {b c : Prop} {v : Why} {_ : Decidable c} {_ : Decidable ¬ b} :
    (if c then (if ¬ b then .coordinator else v) else .coordinator) = if b ∧ c then v else Why.coordinator := by
  by_cases b <;> by_cases c <;> simp [*]
theorem getD_or {α : Type} (a b : Option α) (d : α) : (a <|> b).getD d = a.getD (b.getD d) := by cases a <;> rfl
theorem val_keyId (K sid) (i j : Party (setting ρ W)) : ∃ x, Live.val g (keyId K sid i j) = some x := ⟨_, rfl⟩
theorem val_load (P : Public (setting ρ W)) (i secret) : Live.val g (loadWhy i P secret) = some (load g P i secret) := by
  have E (C) : ((held i).map fun C => Live.val g (piece (secret.getD (ρ.n + (held i).idxOf C) 0) P.sid C))[(held i).idxOf C]?.join.map
      (·.2) = if C ∈ held i then (Live.val g (piece (secret.getD (ρ.n + (held i).idxOf C) 0) P.sid C)).map (·.2) else none := by
    rw [Keygen.Shell.On.map_idx]; split <;> rfl
  rw [loadWhy, val_bind, val_mapM g _ _ _ fun C _ => val_attempt g _]
  simp only [Option.bind_some, val_bind, val_expand, E]
  simp only [load, getD_or, ne_eq, ite_not]
  refine guard g ?_ fun _ => step g (val_namingBelow g fun j => ?_) (step g (val_namingBelow g fun j => ?_)
    (step g (val_namingBelow g fun j => ?_) (guard g ?_ fun _ => rfl)))
  rotate_right
  · rw [val_test_some]
    refine forall₂_congr fun S _ => iff_of_eq (congrArg (fun f => keyCheck _ _ _ _ (shareOf f i S) = true) (funext fun C => ?_))
    split <;> rfl
  · obtain ⟨x, e⟩ := val_keyId g (hk g (.rootKey (secret.getD 0 0))).1 P.sid i i
    simp only [val_bind, val_H, Option.bind_some, e, val_test_some, Option.some.injEq]
  · obtain ⟨x, e⟩ := val_keyId g (secret.getD (1 + (others i).idxOf j) 0) P.sid i j
    by_cases c : j = i
    · simp [c]
    · simp only [if_false, val_bind, e, Option.bind_some, val_test_some, c, not_false_eq_true, true_and, not_not]
  · rw [val_test_some]; push Not
    exact forall₂_congr fun C m => imp_congr_right fun _ => by simp [m, Option.isSome_iff_ne_none]
  · rw [val_test_some]; push Not
    refine forall₂_congr fun C m => imp_congr_right fun _ => ?_
    rw [if_pos m]
    cases Live.val g (piece _ P.sid C) <;> simp
theorem val_round (p i) (a : Run (setting ρ W)) (r) :
    Live.val g (roundKeys i a r >>= fun k => roundWhy p i k a r) = some (if Shaped i r then round g p i a r else .coordinator) := by
  cases a <;> cases r <;> try exact congrArg some (ite_self _).symm
  · refine Eq.trans ?_ (congrArg some flip.symm)
    refine guard g (val_test_some g _ ()) fun _ => step g (val_naming g fun j _ => ?_) rfl
    simp [val_all]
  · simp only [Shaped, round, second, ne_eq, getD_or, if_true, ite_not]
    refine guard g (val_test_some g _ ()) fun _ => step g (val_unnamed g fun j _ => ?_) (step g (val_naming g fun j _ => ?_)
      (step g (val_naming g fun j _ => ?_) rfl))
    all_goals simp
  · simp only [Shaped, round, ne_eq, getD_or, flip]
    refine guard g (val_test_some g _ ()) fun _ => step g (val_naming g fun j m => ?_) (step g (val_naming g fun j m => ?_) rfl)
    all_goals
      simp only [val_bind, val_H, Option.bind_some, val_test_some, not_not]
      rw [getD_map_idxOf m]
  · rename_i run rs v v' rho sid e₃ ps got mine e
    have sp : Live.val g ((held i).mapM fun C => (dealer C).elim (pure 0) fun j =>
        if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0) : Y (signer ρ W) (List Key)) =
        some ((held i).map fun C => (dealer C).elim 0 fun j => if j = i then g (.h (.dealDraw rs (.seed C))) else
          (got j).getD ((sent j i).idxOf C) 0) := val_mapM g _ _ _ fun C _ => by
      cases dealer C
      · rfl
      · simp only [Option.elim_some]; split <;> rfl
    have pads : Live.val g ((parties _).mapM fun j => (e j).elim (pure []) fun op => do pure (List.ofFn (← H (.image v j op)).2)) =
        some ((parties _).map fun j => (e j).elim [] fun op => List.ofFn (hk g (.image v j op)).2) :=
      val_mapM g _ _ _ fun j _ => by cases e j <;> rfl
    have im : (fun C : PieceSet (setting ρ W) => (do
        let j ← dealer C; let k := (dealtBy j).idxOf C
        Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← ((parties _).map fun j => (e j).elim [] fun op =>
          List.ofFn (hk g (.image v j op)).2)[j.val]?)[k]?)) : Option (Vec 6 Fq))) = imageOf g v e₃ e := by
      funext C
      unfold imageOf
      cases dealer C with
      | none => rfl
      | some j =>
        have : ((parties (setting ρ W)).map fun j => (e j).elim [] fun op => List.ofFn (hk g (.image v j op)).2)[j.val]? =
            some ((e j).elim [] fun op => List.ofFn (hk g (.image v j op)).2) := by
          rw [List.getElem?_map, show (parties (setting ρ W))[j.val]? = some j by simp [parties]]; rfl
        simp only [Option.bind_eq_bind, Option.bind_some, this]
        cases e j <;> simp
    simp only [roundKeys, roundWhy, val_bind, sp, pads, val_mapM', val_H, mapM_some, Option.bind_some, val_pure]
    have im' (C) := congrFun im C
    simp only [im', Shaped, round, fourth, ne_eq, getD_or, flip]
    refine guard g (val_test_some g _ ()) fun _ => step g (val_naming g fun j _ => ?_) (step g (val_naming g fun j _ => ?_) (val_load g ..))
    · cases e j <;> simp
    · simp [Option.isSome_iff_ne_none]
theorem values : Values := fun ρ W g C s => by
  refine ⟨fun p hp m j a r e c => ?_, fun p hp j r c => ?_, fun m k a hd sd v c e n u => ?_⟩
  · rw [← val_round]
    simp only [why, whyWith, val_bind, val_need, Option.mem_def.1 hp, e, Option.bind_some, val_test, if_pos c]
  · simp only [why, whyWith, val_bind, val_need, Option.mem_def.1 hp, Option.bind_some, val_test, if_pos c, val_attempt]
    refine guard g (val_test_some g _ ()) fun _ => ?_
    unfold recover
    rw [unboxed, val_bind]
    cases (Live.val g (check p r)).bind _
    exacts [rfl, val_load g ..]
  · simp only [why, whyWith, sessionWhy, val_bind, val_need, e, u, Option.bind_some, val_test, if_pos n, val_failing, val_pure]
    refine congrArg (fun o => some (Option.elim o _ _)) (find_congr fun j _ => ?_)
    refine fails ?_
    rw [val_session, Option.bind_some]
    simp
end Rime.Reasons.Formulas
