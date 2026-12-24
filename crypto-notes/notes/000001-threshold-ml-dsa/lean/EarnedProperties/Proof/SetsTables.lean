import EarnedProperties.Statement.FallsAny
import EarnedProperties.Proof.Count
/-! # Any signer set: one table for the static game and for the keys that the set V holds -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeEarned RimeCapped.Counts
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
open scoped ENNReal
variable {G : Sharing} {D : Any.Draws G} {V : PieceSet G} {α : Type}

abbrev Val {G : Sharing} (D : Any.Draws G) : Call G → Type := Two (fun _ => Out) (Two (Any.Cell.Ans D) Keyed.Ans)
variable (D V) in
abbrev Both : Call (moved G V) ⊕ Keyed G → Type := Two (Val (drawsAt D V)) Keyed.Ans
def lawOf {G : Sharing} (D : Any.Draws G) : (z : Call G) → PMF (Val D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr c) => c.law
variable (D V) in
def lawB : (z : Call (moved G V) ⊕ Keyed G) → PMF (Both D V z) | .inl z => lawOf _ z | .inr c => c.law
variable (V) in
def keyedAt : Keyed G → Keyed (moved G V) | .own x y => .own x y | .tag x y z => .tag x y z | .mask x y z => .mask x y z
variable (V) in
def keyedOf : (c : Keyed G) → (keyedAt V c).Ans → c.Ans | .own .. | .tag .. | .mask .. => id
theorem cellAt_inj : Injective (cellAt V) := by
  intro c c' e
  cases c <;> cases c' <;> simp only [cellAt, reduceCtorEq] at e <;> cases e <;> rfl
theorem keyedAt_inj : Injective (keyedAt V) := by
  intro c c' e
  cases c <;> cases c' <;> simp only [keyedAt, reduceCtorEq] at e <;> cases e <;> rfl
variable (D V) in
/-- The calls of code that runs inside the layer. -/
def outer : (z : Call G) → Prog _ (Both D V) (Val D z)
  | .inl y => call (R := Both D V) (.inl (.inl y))
  | .inr (.inl c) => valueOf D V c <$> call (R := Both D V) (.inl (.inr (.inl (cellAt V c))))
  | .inr (.inr c) => call (R := Both D V) (.inr c)
variable (D V) in
/-- The calls of the game with all parties: F under a key that V holds lies beside, and under each other key below. -/
def split : (z : Call G) → Prog _ (Both D V) (Val D z)
  | .inr (.inr c) => if Touches V.1 c then call (R := Both D V) (.inr c) else keyedOf V c <$> call (R := Both D V) (.inl (.inr (.inr (keyedAt V c))))
  | z => outer D V z
variable (T : Tab (Both D V))
def hashes : Bytes → Option Out := fun y => T (.inl (.inl y))
def cells (c : Any.Cell G) : Option (c.Ans D) := (T (.inl (.inr (.inl (cellAt V c))))).map (valueOf D V c)
def below (c : Keyed G) : Option c.Ans := (T (.inl (.inr (.inr (keyedAt V c))))).map (keyedOf V c)
/-- The table as the layer, the game with all parties and the static game read it. -/
def tabO : Tab (Val D) | .inl y => hashes T y | .inr (.inl c) => cells T c | .inr (.inr c) => T (.inr c)
def tabA : Tab (Val D) | .inl y => hashes T y | .inr (.inl c) => cells T c | .inr (.inr c) => if Touches V.1 c then T (.inr c) else below T c
def tabS : Tab (Val (drawsAt D V)) := fun z => T (.inl z)
theorem ev_outer (p : Any.Code D α) : ev T (p.via (outer D V)) = ev (tabO T) p :=
  ev_via (by rintro (_ | _ | _) <;> simp [outer, tabO, hashes, cells]) p
theorem ev_split (p : Any.Code D α) : ev T (p.via (split D V)) = ev (tabA T) p :=
  ev_via (by rintro (_ | _ | c) <;> simp only [split, outer, tabA, hashes, cells, below, ev_map, ev_call]; split_ifs <;> simp) p
theorem ev_left (p : Any.Code (drawsAt D V) α) : ev T (p.via (left _)) = ev (tabS T) p := ev_via (T := tabS T) (g := left _) (fun z => ev_call (T := T) (.inl z)) p
theorem worth_split (p : Any.Code D Prop) : worth (lawOf D) p (fun _ => none) = worth (lawB D V) (p.via (split D V)) fun _ => none := by
  rw [worth_via (ν := lawOf D) tabA]
  · congr 1; funext z; rcases z with _ | _ | z <;> simp [tabA, hashes, cells, below]
  have one {z z'} (f : Both D V z' → Val D z) (T : Tab (Both D V)) := ro_abs (ν := lawOf D) (ν' := lawB D V) (abs := tabA) (z := z) (z' := z') f T
  rintro (y | c | c) T
  · refine (congrArg (fun p => (lawWith _ p T).map _) (id_map _).symm).trans (one (z := .inl y) (z' := .inl (.inl y)) id T (by simp [tabA, hashes])
      (fun v => ?_) (PMF.map_id _).symm)
    funext z; rcases z with y' | _ | z
    · by_cases e : y' = y
      · subst e; simp [tabA, hashes]
      · simp [tabA, hashes, e]
    · simp [tabA, cells]
    · simp [tabA, below]
  · refine one (z := .inr (.inl c)) (z' := .inl (.inr (.inl (cellAt V c)))) (valueOf D V c) T rfl (fun v => ?_) (by cases c <;> exact (PMF.map_id _).symm)
    funext z; rcases z with _ | c' | z
    · simp [tabA, hashes]
    · by_cases e : c' = c
      · subst e; simp [tabA, cells]
      · simp [tabA, cells, e, cellAt_inj.ne e]
    · simp [tabA, below]
  · by_cases h : Touches V.1 c
    · rw [split, if_pos h]
      refine (congrArg (fun p => (lawWith _ p T).map _) (id_map _).symm).trans (one (z := .inr (.inr c)) (z' := .inr c) id T (by simp [tabA, h])
        (fun v => ?_) (PMF.map_id _).symm)
      funext z; rcases z with _ | _ | c'
      · simp [tabA, hashes]
      · simp [tabA, cells]
      · by_cases e : c' = c
        · subst e; simp [tabA, h]
        · simp [tabA, below, e]
    · rw [split, if_neg h]
      refine one (z := .inr (.inr c)) (z' := .inl (.inr (.inr (keyedAt V c)))) (keyedOf V c) T (by simp [tabA, h, below]) (fun v => ?_)
        (by cases c <;> exact (PMF.map_id _).symm)
      funext z; rcases z with _ | _ | c'
      · simp [tabA, hashes]
      · simp [tabA, cells]
      · by_cases e : c' = c
        · subst e; simp [tabA, h, below]
        · simp [tabA, below, e, keyedAt_inj.ne e]

/-! ## Single calls on the three readings -/
@[simp] theorem askA (c) : ev (tabA T) (Any.Code.ask D c) = cells T c := ev_call _
@[simp] theorem askO (c) : ev (tabO T) (Any.Code.ask D c) = cells T c := ev_call _
theorem askS (c) : (ev (tabS T) (Any.Code.ask _ (cellAt V c))).map (valueOf D V c) = cells T c := congrArg _ (ev_call _)
@[simp] theorem lowS (g l x) : ev (tabS T) (Any.Code.ask _ (.low g l x)) = cells T (.low g l x) := Option.map_id'.symm.trans (askS T (.low g l x))
@[simp] theorem highS (g l x) : ev (tabS T) (Any.Code.ask _ (.high g l x)) = cells T (.high g l x) := Option.map_id'.symm.trans (askS T (.high g l x))
@[simp] theorem viewS (g S l x) : ev (tabS T) (Any.Code.ask _ (.view g S l x)) = cells T (.view g S l x) := Option.map_id'.symm.trans (askS T (.view g S l x))
@[simp] theorem orderS (g l x) : ev (tabS T) (Any.Code.ask _ (.order g l x)) = cells T (.order g l x) := Option.map_id'.symm.trans (askS T (.order g l x))
@[simp] theorem drawS (g l x) : ev (tabS T) (Any.Code.ask _ (.draw g l x)) = cells T (.draw g l x) := Option.map_id'.symm.trans (askS T (.draw g l x))
@[simp] theorem view2S (g l x) : ev (tabS T) (Any.Code.ask _ (.view2 g l x)) = cells T (.view2 g l x) := Option.map_id'.symm.trans (askS T (.view2 g l x))
@[simp] theorem view3S (g l x) : ev (tabS T) (Any.Code.ask _ (.view3 g l x)) = cells T (.view3 g l x) := Option.map_id'.symm.trans (askS T (.view3 g l x))
@[simp] theorem tagS (g l x) : ev (tabS T) (Any.Code.ask _ (.tag g l x)) = cells T (.tag g l x) := Option.map_id'.symm.trans (askS T (.tag g l x))
@[simp] theorem maskS (g j l x) : ev (tabS T) (Any.Code.ask _ (.mask g j l x)) = cells T (.mask g j l x) := Option.map_id'.symm.trans (askS T (.mask g j l x))
theorem ev_digest {G : Sharing} {D : Any.Draws G} (X : Tab (Val D)) (k msg) :
    ev X (digest (Any.Code.hash D) k msg) = ev (fun y => X (.inl y)) (digest (call : Bytes → P Out) k msg) := by
  rw [← via_digest]; exact ev_via (fun _ => ev_call _) _
theorem ev_challenge {G : Sharing} {D : Any.Draws G} (X : Tab (Val D)) (mu w) :
    ev X (challengeOf (Any.Code.hash D) mu w) = ev (fun y => X (.inl y)) (challengeOf (call : Bytes → P Out) mu w) := by
  have : challengeOf (Any.Code.hash D) mu w = (challengeOf (call : Bytes → P Out) mu w).via (Any.Code.hash D) := by
    rw [via_challengeOf', funext (via_call _)]
  rw [this]; exact ev_via (fun _ => ev_call _) _
@[simp] theorem digestS (k msg) : ev (tabS T) (digest (Any.Code.hash _) k msg) = ev (tabA T) (digest (Any.Code.hash D) k msg) :=
  (ev_digest ..).trans (ev_digest ..).symm
@[simp] theorem digestO (k msg) : ev (tabO T) (digest (Any.Code.hash D) k msg) = ev (tabA T) (digest (Any.Code.hash D) k msg) :=
  (ev_digest ..).trans (ev_digest ..).symm
@[simp] theorem challengeS (mu w) : ev (tabS T) (challengeOf (Any.Code.hash _) mu w) = ev (tabA T) (challengeOf (Any.Code.hash D) mu w) :=
  (ev_challenge ..).trans (ev_challenge ..).symm
@[simp] theorem challengeO (mu w) : ev (tabO T) (challengeOf (Any.Code.hash D) mu w) = ev (tabA T) (challengeOf (Any.Code.hash D) mu w) :=
  (ev_challenge ..).trans (ev_challenge ..).symm
theorem pair_mem {N : ℕ} {C : Finset (Fin N)} {i l : Fin N} : min i l ∈ C ∨ max i l ∈ C ↔ i ∈ C ∨ l ∈ C := by
  rcases le_total i l with h | h <;> simp [h, or_comm]
theorem touches_tag {i l : Party G} {C d} : Touches C (.tag (min i l) (max i l) d) ↔ i ∈ C ∨ l ∈ C := pair_mem
theorem touches_mask {i l : Party G} {C d} : Touches C (.mask (min i l) (max i l) d) ↔ i ∈ C ∨ l ∈ C := pair_mem
variable {i l : Party G}
/-- A tag or a mask lies below if two holders share it, and beside if a party of V does. -/
theorem tag_below (hi : i ∉ V.1) (hl : l ∉ V.1) (vw) : ev (tabS T) (Any.Code.tag (drawsAt D V) vw i l) = ev (tabA T) (Any.Code.tag D vw i l) := by
  simp only [Any.Code.tag, ev_bind]
  rw [tagS, askA]
  refine congrArg _ (funext fun d => ?_)
  rw [Any.Code.keyed, Any.Code.keyed, ev_call, ev_call, tabA, if_neg (mt touches_tag.1 (not_or.2 ⟨hi, hl⟩))]
  exact Option.map_id'.symm
theorem tag_beside (h : i ∈ V.1 ∨ l ∈ V.1) (vw) : ev (tabO T) (Any.Code.tag D vw i l) = ev (tabA T) (Any.Code.tag D vw i l) := by
  simp only [Any.Code.tag, ev_bind, askO, askA]
  refine congrArg _ (funext fun d => ?_)
  rw [Any.Code.keyed, ev_call, ev_call, tabA, if_pos (touches_tag.2 h)]; rfl
theorem mask_below (hi : i ∉ V.1) (hl : l ∉ V.1) (d) : ev (tabS T) (Any.Code.keyed (drawsAt D V) (.mask (min i l) (max i l) d)) =
    ev (tabA T) (Any.Code.keyed D (.mask (min i l) (max i l) d)) := by
  rw [Any.Code.keyed, Any.Code.keyed, ev_call, ev_call, tabA, if_neg (mt touches_mask.1 (not_or.2 ⟨hi, hl⟩))]
  exact Option.map_id'.symm
theorem mask_beside (h : l ∈ V.1) (d) : ev (tabO T) (Any.Code.keyed D (.mask (min i l) (max i l) d)) =
    ev (tabA T) (Any.Code.keyed D (.mask (min i l) (max i l) d)) := by
  rw [Any.Code.keyed, ev_call, ev_call, tabA, if_pos (touches_mask.2 (.inr h))]; rfl
end EarnedProperties.Sets
