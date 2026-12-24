import Rime.Proof.KeyGeneration.ShellFourOps
import Rime.Reasons.Statement.Formulas
import Rime.Witness.Honest.KeyCertify
open Rime.Model Rime.Reasons.Formulas
noncomputable section
namespace Rime.Reasons.Witness.HonestRun
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Witness.Controls
open Rime.Witness.Honest (Rite)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {α β ι : Type} {g : (z : Ora (signer ρ W)) → z.Ans}

def Under (g : (z : Ora (signer ρ W)) → z.Ans) (p q : Y (signer ρ W) α) : Prop := ∀ a, Live.val g p = some a → Live.val g q = some a
theorem Under.rfl {p : Y (signer ρ W) α} : Under g p p := fun _ => id
theorem Under.bind {p q : Y (signer ρ W) α} {f f' : α → Y (signer ρ W) β} (h : Under g p q) (h' : ∀ a, Under g (f a) (f' a)) :
    Under g (p >>= f) (q >>= f') := fun b e => by
  rw [val_bind] at e ⊢
  obtain ⟨a, u, v⟩ := Option.bind_eq_some_iff.1 e
  rw [h a u]; exact h' a b v
theorem Under.test {b : Prop} {r : Bool} : Under g (_root_.Rime.test (r → b)) (_root_.Rime.test (false → b)) := fun _ _ => (val_test_some ..).2 nofun
theorem Under.ite {c : Prop} {d : Decidable c} {p q p' q' : Y (signer ρ W) α} (h : Under g p q) (h' : Under g p' q') :
    Under g (@_root_.ite _ c d p p') (@_root_.ite _ c d q q') := by split <;> assumption
theorem Under.mapM {l : List ι} {f f' : ι → Y (signer ρ W) α} (h : ∀ a, Under g (f a) (f' a)) : Under g (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .rfl
attribute [local irreducible] Under in
theorem round_under (x : Tests) (p seed i) (a : Run (setting ρ W)) (r) :
    Under g (Model.round x p seed i a r) (Model.round ⟨false, x.emptyDeals⟩ p seed i a r) := by
  obtain ⟨b, e⟩ := x
  cases a <;> cases r
  all_goals
    simp only [Model.round]
    repeat' first
      | with_reducible first | exact .rfl | exact .test | apply Under.bind | apply Under.ite | apply Under.mapM | intro _

variable (d : Rite ρ W) (i : Party (setting ρ W))
theorem two_drawn (x) {o} (h : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₂ i) (.two d.e₂)) = some o) :
    ∀ C ∈ dealtBy i, (Live.val d.g (piece (d.sp i C) d.toss.2 C)).isSome := fun C m => by
  simp only [Rite.a₂, Model.round, val_bind, val_H, Option.bind_some, val_viewAt, val_expand, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, E, e, -⟩ := h
  by_contra c
  rw [val_mapM_none _ _ _ C m (by rw [val_bind, val_H]; exact Option.not_isSome_iff_eq_none.1 c)] at e
  cases e
theorem why_two : Formulas.round d.g d.p i (d.a₂ i) (.two d.e₂) = .nobody ∨ ¬ d.Listed := by
  refine or_iff_not_imp_right.2 fun l => ?_
  replace l := not_not.1 l
  simp only [Rite.a₂, Formulas.round, ne_eq, not_true_eq_false, if_false, second, Formulas.naming, Formulas.unnamed]
  rw [List.find?_eq_none.2 fun j _ c => (@of_decide_eq_true _ (_) c) (d.round_ok j l ..),
    List.find?_eq_none.2 fun j _ c => (@of_decide_eq_true _ (_) c) (d.w.valid _),
    List.find?_eq_none.2 fun j _ c => (@of_decide_eq_true _ (_) c) rfl]
  rfl
def Fine : Prop := ∀ S : SignerSet (setting ρ W), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf (fun C => (d.N C).2) i S)
theorem share_congr {E E' : PieceSet (setting ρ W) → Pair} (h : ∀ C, i ∉ C.1 → E C = E' C) (S) : shareOf E i S = shareOf E' i S := by
  refine sum_congr rfl fun C _ => ?_
  by_cases m : i ∈ C.1
  · simp [m]
  · rw [h C m]
theorem seed_at {C} (h : C ∈ held i) : (d.secret i).getD (1 + (ρ.n - 1) + (held i).idxOf C) 0 = d.seedOf C := by
  have e : ((others i).map (d.key i)).length = ρ.n - 1 := by rw [List.length_map]; exact length_others i
  rw [Rite.secret, show 1 + (ρ.n - 1) + (held i).idxOf C = (ρ.n - 1 + (held i).idxOf C) + 1 by omega, List.cons_append, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by omega), e, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, map_idx h]; rfl
theorem pair_id {j} (ne : j ≠ i) : (d.pub.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? =
    some (idAt d.g ((d.secret i).getD (1 + (others i).idxOf j) 0) d.toss.2 i j) := by
  erw [secret_pair i j (mem_others.2 ne) (d.root i) (d.key i) ((held i).map d.seedOf)]
  rcases lt_or_gt_of_ne ne with l | l
  · rw [min_eq_right l.le, max_eq_left l.le]
    refine (map_idx (mem_above.2 l) _).trans ?_
    rw [Rite.key, if_pos l, idAt, idAt, pairNumber, pairNumber, min_comm, max_comm]; rfl
  · rw [min_eq_left l.le, max_eq_right l.le]
    refine (map_idx (mem_above.2 l) _).trans ?_
    rw [Rite.key, if_neg l.not_gt]; rfl
theorem seed_got {C j} (hC : C ∈ held i) (hj : dealer C = some j) :
    (if j = i then d.g (.h (.dealDraw (d.rs i) (.seed C))) else (d.got i j).getD ((sent j i).idxOf C) 0) = d.sp j C := by
  split
  · next e => subst e; rfl
  · next ne =>
    have l : j < i := lt_of_le_of_ne (Keygen.Shell.Four.lead_le hj hC) ne
    rw [d.got_eq l, Rite.pay, List.getD_eq_getElem?_getD, map_idx (Keygen.Shell.Four.mem_sent hj hC)]; rfl
variable (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) (n : d.Drawn)
include t
theorem image_eq (C : PieceSet (setting ρ W)) : imageOf d.g d.vw₂ d.e₃ d.e₄ C = some (d.im C) := by
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  have m := mem_led hj
  have l := List.idxOf_lt_length_of_mem m
  simp only [imageOf, hj, Option.bind_eq_bind, Option.bind_some]
  simp [Rite.e₃, Rite.e₄, List.ne_nil_of_mem m, l, Rite.cover]
include n
theorem piece_at {C} (h : C ∈ held i) :
    Live.val d.g (piece ((d.secret i).getD (1 + (ρ.n - 1) + (held i).idxOf C) 0) d.toss.2 C) = some (d.N C) := by
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  rw [seed_at d i h, Rite.seedOf, hj]; exact n C j hj
theorem load_fine {o} (h : Live.val d.g (load d.pub i (d.secret i)) = some o) : Fine d i := fun S m => by
  simp only [load, val_bind, val_H, val_expand, Option.bind_some, if_true, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, E, e, _, -, _, c, -⟩ := h
  erw [val_mapM d.g (held i) _ d.N fun C hC => piece_at d i t n hC] at e
  cases e
  exact (congrArg _ (share_congr i (fun C h => (d.share_piece h).symm) S)).trans ((val_test_some ..).1 c S m)
theorem four_fine (x) {o} (h : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₄ i) (.four d.e₄)) = some o) : Fine d i := by
  let pads (j : Party (setting ρ W)) : List Wide := if dealtBy j = [] then [] else List.ofFn (d.cover j).2
  have img (C : PieceSet (setting ρ W)) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (d.e₃ j).images).2[k]?) (← (← ((parties (setting ρ W)).map pads)[j.val]?)[k]?))) = some (d.im C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    have m := mem_led hj
    have l := List.idxOf_lt_length_of_mem m
    have q : ((parties (setting ρ W)).map pads)[j.val]? = some (pads j) := by rw [List.getElem?_map]; simp [parties]
    simp only [hj, Option.bind_eq_bind, Option.bind_some, q]
    simp [Rite.e₃, List.ne_nil_of_mem m, pads, l]
  simp only [Rite.a₄, Model.round, val_bind, val_H, val_test, val_viewAt, Option.bind_some, val_pure] at h
  rw [if_pos ⟨trivial, fun j => by rw [Rite.e₄]; split <;> simp [*]⟩, Option.bind_some, val_mapM d.g _ _ pads fun j _ => by
    rw [Rite.e₄]; unfold pads; split
    · rfl
    · next h =>
      simp only [Option.elim_some, val_bind, val_H, Option.bind_some, val_test, Rite.e₃, if_neg h, Option.map_some, val_pure]
      exact step rfl rfl] at h
  have himg := funext fun C => congrArg (Option.getD · 0) (img C)
  beta_reduce at himg
  rw [Option.bind_some, himg] at h
  simp only [Option.bind_some, img, Option.isSome_some, implies_true, if_true, Option.getD_some] at h
  rw [val_mapM d.g (others i) _ (d.key i) fun j hj => by exact congrArg some (d.kept_eq (mem_others.1 hj)), Option.bind_some,
    val_mapM d.g (held _) _ d.seedOf fun C hC => ?_, Option.bind_some] at h
  · erw [Witness.Controls.val_unbox d.g (d.seed i) d.gid _ (d.secret_fits i), Option.bind_some, keys_flat, val_discard] at h
    obtain ⟨_, u, -⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, v, -⟩ := Option.map_eq_some_iff.1 u
    exact load_fine d i t n v
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  simp only [hj, Rite.seedOf, Option.elim_some, val_ite, val_H, val_pure]
  rw [← seed_got d i hC hj]; split <;> rfl
theorem why_four : Formulas.round d.g d.p i (d.a₄ i) (.four d.e₄) = if Fine d i then .nobody else .keyCheck := by
  have four : fourth d.g d.vw₂ d.e₃ d.e₄ = none := by
    simp only [fourth, Formulas.naming]
    rw [List.find?_eq_none.2, List.find?_eq_none.2]
    · rfl
    · intro k _ c
      obtain ⟨D, -, c⟩ := @of_decide_eq_true _ (_) c
      rw [image_eq d t] at c; cases c
    · intro k _ c
      obtain ⟨op, m, c⟩ := @of_decide_eq_true _ (_) c
      revert m c
      unfold Rite.e₄ Rite.e₃
      split
      · nofun
      · rintro ⟨⟩ c; exact c rfl
  have pub : published d.g d.vw₂ d.e₃ d.e₄ d.toss.1 d.toss.2 = d.pub := by
    simp only [published, image_eq d t]; rfl
  have sec : hk d.g (.dealDraw (d.rs i) .root) :: ((others i).map fun j => hk d.g (.pairKey (d.kept i j))) ++
      (held i).map (fun C => (dealer C).elim 0 fun j =>
        if j = i then hk d.g (.dealDraw (d.rs i) (.seed C)) else (d.got i j).getD ((sent j i).idxOf C) 0) = d.secret i := by
    refine congrArg₂ (fun a b => _ :: a ++ b) (List.map_congr_left fun j m => d.kept_eq (mem_others.1 m))
      (List.map_congr_left fun C m => ?_)
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    rw [Rite.seedOf, hj]; exact seed_got d i m hj
  have at' {C} (h : C ∈ held i) : Live.val d.g (piece ((d.secret i).getD (ρ.n + (held i).idxOf C) 0) d.pub.sid C) = some (d.N C) := by
    rw [show ρ.n + (held i).idxOf C = 1 + (ρ.n - 1) + (held i).idxOf C by omega]; exact piece_at d i t n h
  simp only [Rite.a₄, Formulas.round, ne_eq, not_true_eq_false, if_false, four, Option.getD_none]
  rw [pub, sec]
  simp only [Formulas.load, Formulas.namingBelow]
  rw [if_neg (fun c => c rfl), List.find?_eq_none.2 fun j _ c => (@of_decide_eq_true _ (_) c).2 (pair_id d i (@of_decide_eq_true _ (_) c).1),
    List.find?_eq_none.2 fun j _ c => ?_, List.find?_eq_none.2 fun j _ c => ?_]
  · refine if_congr (forall₂_congr fun S _ => iff_of_eq (congrArg (fun y => keyCheck _ _ _ _ y = true) (share_congr i (fun C h => ?_) S))) rfl rfl
    rw [if_pos (mem_held.2 h), at' (mem_held.2 h)]; rfl
  · obtain ⟨C, m, -, y, e, c⟩ := @of_decide_eq_true _ (_) c
    rw [at' m] at e; cases e; exact c rfl
  · obtain ⟨C, m, -, c⟩ := @of_decide_eq_true _ (_) c
    rw [at' m] at c; cases c
end Rime.Reasons.Witness.HonestRun
