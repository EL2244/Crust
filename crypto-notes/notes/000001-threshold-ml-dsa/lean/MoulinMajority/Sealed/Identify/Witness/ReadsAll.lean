import MoulinMajority.Sealed.Identify.Witness.Reads
import MoulinMajority.Proof.Packed.SizeSized
import MoulinMajority.Proof.LinkFindEmptyWide
/-! # A code that the coordinator can read, for plain and packed batches -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Shared.Games Moulin.Proof MoulinMajority.Check
open MoulinMajority.Linking.Empty (Wide wide_coins)
open Moulin.Engine (nth)
open Moulin (Fp)
variable {G : Setup} {V O Q α β : Type} {R : Q → Type} {D : Form G V} {dec : Bytes → Inner G}

/-- The message is narrow but for its covered values, of which it has at most 2^20. -/
def Broad (b : Message G) : Prop := Narrow { b with covered := 0 } ∧ RunsOut (2 ^ 20, 0) b.covered
theorem each_imp {P P' : Message G → Prop} (u : ∀ b, P b → P' b) {p : PartySteps G O Q R β} (h : Each P p) : Each P' p := by
  induction p with
  | send s k ih => exact ⟨fun o => u _ (h.1 o), fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
  | _ => trivial
theorem broad_of {b : Message G} (h : Narrow b) : Broad b := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := narrow_iff.1 h
  exact ⟨narrow_iff.2 ⟨h₁, h₂, h₃, h₄, rfl⟩, h₅ ▸ ends_zero _⟩
theorem broad_wire (h : G.n ≤ 128) : ∃ (W : Wire G) (dec : Bytes → Inner G), ∀ t i past (x : Inner G), Broad x.1 → x.1.seeds = (fun _ => none) →
    dec (List.ofFn (W.code t i past x)) = x := by
  obtain ⟨e⟩ := ((short_packed (G := G) (2 ^ 21) (2 ^ 18) (2 ^ 12)).prod (short_p.pi (2 ^ 20))).code
  generalize hn : _ + 6 * 2 ^ 20 = n at e
  have : Nonempty (Packed G (2 ^ 21) (2 ^ 18) (2 ^ 12) × (Fin (2 ^ 20) → Fp)) := ⟨((0, 0, 0, fun _ => none, 0), 0)⟩
  refine ⟨⟨fun _ _ _ => n, fun _ _ _ x => e (pack _ _ _ x, fun k => (x.1.covered k).1), fun _ _ _ => by omega⟩,
    fun y => let z := invFun e fun k : Fin n => y.getD k 0; ({ (unpack z.1).1 with covered := ofP (nth z.2) }, (unpack z.1).2), fun t i past x u s => ?_⟩
  have : (fun k : Fin n => (List.ofFn (e (pack _ _ _ x, fun k => (x.1.covered k).1))).getD k 0) = e (pack _ _ _ x, fun k => (x.1.covered k).1) :=
    funext fun k => by simp [List.getD_eq_getElem?_getD]
  dsimp only
  rw [this, leftInverse_invFun e.injective]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := narrow_iff.1 u.1
  have e₁ := unpack_pack (x := ({ x.1 with covered := 0 }, x.2)) h₁ h₂ h₃ h₄ h₅ s
  have e₂ : ofP (nth fun k : Fin (2 ^ 20) => (x.1.covered k).1) = x.1.covered := funext fun k => Prod.ext (by
    show nth (fun k : Fin (2 ^ 20) => (x.1.covered k).1) k = (x.1.covered k).1; unfold nth; split_ifs with v
    exacts [rfl, ((u.2 k).1 (Nat.not_lt.1 v)).symm]) ((u.2 k).2 (Nat.zero_le _)).symm
  rw [show pack (2 ^ 21) (2 ^ 18) (2 ^ 12) x = pack _ _ _ ({ x.1 with covered := 0 }, x.2) from rfl, e₁, e₂]
theorem legible_broad (h : ∀ t i past (x : Inner G), Broad x.1 → x.1.seeds = (fun _ => none) → dec (List.ofFn (D.wire.code t i past x)) = x) (t i)
    {E : List (Broadcast G) → β → Prop} (all : ∀ past b, E past b) {p : PartySteps G O Q R β} (e : Each Broad p) (past) :
    Legible D (fun _ _ _ m => some (dec m)) t i E p past := by
  induction p generalizing past with
  | send s k ih => exact ⟨fun o seeds tags _ => ⟨_, rfl, by rw [h _ _ _ _ (e.1 o) rfl]; exact ⟨rfl, rfl, fun _ _ => rfl⟩⟩, fun r l => ih r l (e.2 r l) _⟩
  | ask x k ih => exact fun y => ih y (e y) _
  | done b => exact all _ _
  | fail => trivial

/-! ## Packed batches -/
variable {t : Task G} {i : Party G}
theorem ends_covered (r n) {l : List Packed.SlotRelation} (h : l.length ≤ 2 ^ 20) (o) : RunsOut (2 ^ 20, 0) (Packed.covered t i r n l o) := fun k =>
  ⟨fun u => by show (l[k]?.elim 0 _ : Fp) = 0; rw [List.getElem?_eq_none (h.trans u)]; rfl, fun _ => rfl⟩
theorem broad_openings (hK : t.attempts ≤ 32) (hv : Packed.polysPerVector t ≤ 2 ^ 16) (r) (p : Program Affine β) {w} (h : Wide p w) (hw : ∀ n, w n ≤ 2 ^ 18) :
    ∀ n seen u, Each Broad (Packed.openings t i r p n seen u) := by
  induction h with
  | done => intro _ _ _; trivial
  | fail => intro _ _ _; trivial
  | @step c k w len _ ih =>
    intro n seen u
    have := hw 0
    have a : Packed.ahead t n ≤ 2 ^ 16 := by unfold Packed.ahead; split_ifs <;> omega
    rw [Packed.openings]
    by_cases h₁ : n < 11
    · rw [if_pos h₁]
      refine ⟨fun o => ⟨narrow_iff.2 ⟨?_, ?_, fun j => ?_, ?_, rfl⟩, ends_covered _ _ (by simp [Packed.leading]; omega) o⟩, fun _ _ => ih _ (fun n => hw _) _ _ _⟩
      · dsimp only; split_ifs
        exacts [ends_padded t i o _ _ (by omega), ends_zero _]
      · dsimp only; split_ifs
        exacts [(ends_cut _ _).mono (by norm_num) (by norm_num), ends_zero _]
      · dsimp only; split_ifs <;> exact ends_zero _
      · dsimp only; split_ifs <;> rfl
    · rw [if_neg h₁]
      refine ⟨fun o => ⟨narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _, ends_covered _ _ (by simp; omega) o⟩, fun _ _ => ?_⟩
      dsimp only; split_ifs <;> trivial
theorem broad_check (h : (Packed.plan t).k1 + (Packed.plan t).k2 ≤ 3880) (l l') : Each Narrow (Packed.check t i l l') := by
  have fold (n F σ x x' m) (u : F.len ≤ 2 ^ 12) : Each Narrow (Packed.foldRound t i n F σ x x' m) := by
    unfold Packed.foldRound
    exact (each_exchange fun o => narrow_of ((ends_cut (16 * F.len - 16, 0) _).mono (by dsimp only; omega) le_rfl) (ends_zero _) fun _ => ends_zero _).bind fun _ => trivial
  unfold Packed.check
  refine (each_listing i _ _ _ fun o => (ends_cat (8, 0) _ (ends_narrow _)).mono (by norm_num) (by norm_num)).bind fun l₀ => (each_fitted ..).bind fun y => ?_
  refine (each_require _).bind fun _ => (fold _ _ _ _ _ _ (show (Packed.plan t).k1 ≤ _ by omega)).bind fun τ₂ => ?_
  refine (each_coin t i fun o => (_, 0)).bind fun ⟨r₁, _⟩ => (fold _ _ _ _ _ _ (show (Packed.plan t).k2 + 1 ≤ _ by omega)).bind fun τ₄ => ?_
  refine (each_coin t i fun o => (_, 0)).bind fun ⟨r₂, _⟩ => (each_require _).bind fun _ => ?_
  refine (each_listing i _ _ _ fun o => (ends_cat (24, 0) _ (m := (32, 16)) (.ite _ (ends_cat (24, 0) _ (ends_narrow _)) (ends_zero _))).mono
    (by norm_num) (by norm_num)).bind fun e => ?_
  exact (each_fitted ..).bind fun _ => (each_fitted ..).bind fun _ => each_require _
/-- Among at most 128 machines some code is read in each batch. -/
theorem reads_all (hG : G.Ok) (hn : G.n ≤ 128) : ∃ (W : Wire G) (dec : Reader G), ∀ (V : Type) (D : Form G V), D.wire = W → Reads D dec := by
  obtain ⟨W, dec, h⟩ := broad_wire hn
  refine ⟨W, fun _ _ _ m => some (dec m), fun V D eW S key K i ok _ s k s' k' e e' r l => ?_⟩
  subst eW
  have load (word told) : Each Broad (openMaskedKey (Task.batch S key K : Task G).afterCommit i key word told) := each_imp (fun _ => broad_of) (each_loading _ i key word told)
  refine legible_broad h _ _ (fun past κ _ word => legible_broad h _ _ (fun _ _ => trivial) (load word _) past) ?_ _
  obtain ⟨n, a, b⟩ := K
  by_cases z : a = 0
  · subst z
    obtain rfl : b = 0 := ok.2.2.2.2.2.2.elim (·.2) fun u => absurd u.1 (by simp)
    cases e; cases e'
    exact each_imp (fun _ => broad_of) ((decodes G hG hn).2 S key n i ok).1
  set t : Task G := .batch S key ⟨n, a, b⟩
  have sz := Packed.sized (t := t) ⟨hG, ok, z⟩
  have hK : t.attempts ≤ 32 := ok.2.2.2.2.1
  have pu : Packed.polysPerUnit t ≤ 128 := by have := sz.units.2.1; have := sz.sizes.2.1; have := sz.sizes.2.2.1; nlinarith
  have hv : Packed.polysPerVector t ≤ 11 * 128 * 32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ pu) hK
  have gr := sz.units.2.2.2.1
  have : t.plan.party t i = .send {} fun _ _ => Packed.engine t i := by unfold Plan.party; rw [if_pos (show t.slots ≠ 0 from z)]; rfl
  rw [this] at e; cases e
  unfold Packed.engine at e'; cases e'
  refine Each.bind (p := exchange _) (each_exchange fun o => ⟨narrow_of (ends_zero _) (.ite _ ((ends_cut _ _).mono (Nat.zero_le _)
    (show 2816 * t.candidates ≤ _ by have := sz.units.2.2.2.2.2.2; omega)) (ends_zero _)) fun _ => ends_zero _,
    ends_covered _ _ (by simp [Packed.roots]; omega) o⟩) fun ⟨r₃, _⟩ => (each_require _).bind fun _ => ?_
  refine (broad_openings hK (by omega) _ _ (w := fun _ => 2 ^ 18) (.step (by simp [Packed.zeroed]; omega) fun _ => (wide_coins (by have := sz.units.2.2.1; omega) _).mono fun j => ?_)
    (fun _ => le_rfl) _ _ _).bind fun ⟨_, _, _⟩ => Each.bind (each_imp (fun _ => broad_of) (broad_check sz.check.2.2.2 _ _)) fun _ => ?_
  · have : [320, 352, 373, 75, 30, 15, 244].getD j 0 ≤ 373 := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp
    nlinarith
  · exact (each_exchange fun _ => broad_of (narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _)).bind fun _ => (each_require _).bind fun _ => trivial
end MoulinMajority.Sealed.Identify
