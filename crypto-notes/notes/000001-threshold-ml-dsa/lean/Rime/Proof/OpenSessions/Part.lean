import Rime.Proof.OpenSessions.Pad.Box
import Rime.Proof.OpenSessions.Pad.Draw
open Common.Hop Rime.Sess.Pair
noncomputable section
namespace Rime
namespace Sess
namespace Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Tool.Hyb
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n}
def isCm : Pt ℓ W → Bool | .cm .. => true | _ => false
abbrev Cm (ℓ : Line) (W : World ℓ.n) := Dig × Parties ℓ × Set ℓ W
abbrev Pads (ℓ : Line) (W : World ℓ.n) : Cm ℓ W → Type := fun _ => Wraps ℓ
abbrev Cell2 (ℓ : Line) (W : World ℓ.n) : Cm ℓ W × Seed → Type := fun x => Dig × Pads ℓ W x.1
abbrev Over (ℓ : Line) (W : World ℓ.n) : (Cm ℓ W × Seed) ⊕ Rest (isCm (W := W)) → Type := Common.Two (Cell2 ℓ W) (Rest.Ans isCm)
def partH : (x : Pt ℓ W) → Prog _ (Over ℓ W) x.Ans
  | .cm g i S x => above (R := Cell2 ℓ W) ((g, i, S), x)
  | .ns a b c d => aside' (.ns a b c d) rfl | .cs a b c d => aside' (.cs a b c d) rfl | .offer a b c => aside' (.offer a b c) rfl
  | .handle a => aside' (.handle a) rfl | .tau a b c d e => aside' (.tau a b c d e) rfl | .nonce a b => aside' (.nonce a b) rfl
  | .ct a b c d e f => aside' (.ct a b c d e f) rfl | .floor a b c => aside' (.floor a b c) rfl
def parting : Sim ℓ W (Over ℓ W) := written partH fun y => call (Sum.inr (Sum.inl y))

theorem overlaid_cases (x : Pt ℓ W) (K : Kept ℓ W) : (∀ {Q : Type} {R : Q → Type} (b : (x : Pt ℓ W) → Prog Q R x.Ans), overlaid b x K = b x) ∨
    ∃ v, ∀ {Q : Type} {R : Q → Type} (b : (x : Pt ℓ W) → Prog Q R x.Ans), overlaid b x K = pure v := by
  have one (st : Stem ℓ W) (s) : K.cells (st, s) = none ∨ ∃ v, K.cells (st, s) = some v := by cases K.cells (st, s) <;> simp
  cases x
  case ns a b c x => exact (one (.ns a b c) x).imp (fun e _ _ _ => by simp only [overlaid, split, e]; rfl) (.imp fun v e _ _ _ => by simp only [overlaid, split, e]; rfl)
  case cs a b c x => exact (one (.cs a b c) x).imp (fun e _ _ _ => by simp only [overlaid, split, e]; rfl) (.imp fun v e _ _ _ => by simp only [overlaid, split, e]; rfl)
  case cm a b c x => exact (one (.cm a b c) x).imp (fun e _ _ _ => by simp only [overlaid, split, e]; rfl) (.imp fun v e _ _ _ => by simp only [overlaid, split, e]; rfl)
  all_goals exact .inl fun _ => rfl
section Same
variable {Q Q' τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {w : (x : Q) → τ → PMF (R x × τ)} {w' : (x : Q') → τ' → PMF (R' x × τ')}
  {b : (x : Pt ℓ W) → Prog Q R x.Ans} {b' : (x : Pt ℓ W) → Prog Q' R' x.Ans} {f f'}
theorem match_written (hb : ∀ t t' x, Twin w w' t t' (b x) (b' x)) (hf : ∀ t t' y, Twin w w' t t' (f y) (f' y)) (cap : ℕ) :
    Match w w' (written b f) (written b' f') cap fun _ _ x => x.K' = x.K where
  left := rfl
  right := rfl
  mono h _ _ := h
  same h := by rw [h]; exact ⟨rfl, rfl, rfl⟩
  note a d h := congrArg (Kept.note · a d) h
  set a b c h := congrArg (fun K : Kept ℓ W => ({ K with next := a, passed := b, rows := c } : Kept ℓ W)) h
  h {_ _ x} y h := by
    rw [h]
    show Twin w w' _ _ (overlaid b y x.K) (overlaid b' y x.K)
    rcases overlaid_cases y x.K with e | ⟨v, e⟩ <;> rw [e, e]
    exacts [hb _ _ y, .pure v]
  f := hf
  close st _ _ h _ _ := (Both.up (.sample st.law)).mono fun _ _ e => by subst e; exact ⟨h, rfl⟩
  «show» {_ _ x} st _ v h _ := Cpl.map (Twin.sample (unif Seed)) fun _ _ _ _ ⟨e, _, _⟩ => by
    subst e; rw [h]; exact ⟨rfl, rfl, rfl⟩
theorem written_tame : (written b f).Tame := shaped_tame (m := written b f) rfl
  (fun _ _ _ K => leaves_map _ fun _ => Eq.refl K.next) fun _ _ _ K => leaves_map _ fun _ => Eq.refl K.next
theorem ends_same (E : Event ℓ W) {out : Bool → τ → Bool} {out' : Bool → τ' → Bool} (h : ∀ b t t', out b t → out' b t') :
    Ends (fun _ _ x => x.K' = x.K) E E out out' := fun _ _ _ _ _ _ _ e i => by cases e; exact h _ _ _ i
end Same

def whole : Rest (isCm (W := W)) ⊕ Cm ℓ W × Seed → Bytes ⊕ Own ℓ W
  | .inl (.inl y) => .inl y | .inl (.inr x) => .inr (.h x.1) | .inr x => .inr (.h (.cm x.1.1 x.1.2.1 x.1.2.2 x.2))
def wholeBack : (z : Rest isCm ⊕ Cm ℓ W × Seed) → Low ℓ W (whole z) → Common.Two (Rest.Ans isCm) (Cell2 ℓ W) z
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr _, v => v
def parted : Rest (isCm (W := W)) ⊕ (Cm ℓ W × Seed) ⊕ Cm ℓ W × Dig → Bytes ⊕ Own ℓ W
  | .inl (.inl y) => .inl y | .inl (.inr x) => .inr (.h x.1) | .inr (.inl x) => .inr (.h (.cm x.1.1 x.1.2.1 x.1.2.2 x.2))
  | .inr (.inr x) => .inr (.pad x.1.1 x.1.2.1 x.1.2.2 x.2)
def partedBack : (z : Rest isCm ⊕ (Cm ℓ W × Seed) ⊕ Cm ℓ W × Dig) → Low ℓ W (parted z) →
    Common.Two (Rest.Ans isCm) (SmallRange.Cell (Cm ℓ W × Seed) Dig (Pads ℓ W)) z
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr (.inl _), v => v.1 | .inr (.inr _), v => v
theorem whole_injective : Injective (whole (ℓ := ℓ) (W := W)) := by
  rintro ((_ | ⟨x, h⟩) | ⟨⟨_, _, _⟩, _⟩) ((_ | ⟨x', h'⟩) | ⟨⟨_, _, _⟩, _⟩) e <;> simp only [whole] at e <;> cases e <;>
    first | rfl | cases h | cases h'
theorem parted_injective : Injective (parted (ℓ := ℓ) (W := W)) := by
  rintro ((_ | ⟨x, h⟩) | ⟨⟨_, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, _⟩) ((_ | ⟨x', h'⟩) | ⟨⟨_, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, _⟩) e <;>
    simp only [parted] at e <;> cases e <;> first | rfl | cases h | cases h'
theorem unif_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α := by
  ext a
  have h (p : PMF α) : avg p (fun b => if a = b then 1 else 0) = p a := by
    simp only [avg, mul_ite, mul_one, mul_zero]; exact (tsum_congr fun b => if_congr eq_comm rfl rfl).trans (tsum_ite_eq ..)
  rw [← h, ← h, Tool.Hyb.avg_map, avg_prod]
  exact congrArg _ (funext fun b => Tool.Hyb.avg_const _ (if a = b then 1 else 0))
theorem card_dig : 2 ^ 512 ≤ Fintype.card Dig := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 512 = 8 * 64 from rfl, pow_mul]; norm_num
end Pair
open Shared.Games Shared.GamesRime Common Rime.Sess.Pair in
theorem parts (T : Tools) : Parts := fun ℓ W C' c B _ _ v N hv hB => by
  let L := simLayer C' (restLaw isCm) parting c (sharp c)
  have read {P : {α : Type} → Prog _ (Over ℓ W) α → Prop} (h : ∀ x, P (partH x)) (p : ∀ {α : Type} (a : α), P (pure a)) (x K) :
      P (parting.h x K) := by
    show P (overlaid partH x K)
    rcases overlaid_cases x K with e | ⟨v, e⟩ <;> rw [e]
    exacts [h x, p v]
  have prof : L.Profile isOra (fun _ => true) (max · 1) := sim_profile _ _ _ _ (fun x K k =>
    read (P := fun p => Weigh (fun _ => true) k p (max k 1)) (fun x => by
      cases x <;> first | exact weigh_below rfl (le_max_left ..) | exact weigh_side _ (le_max_right ..))
      (fun _ => trivial) x K) fun _ _ => weigh_side _ (le_max_right ..)
  have gains := (T.passes _ _ _ _ _ _ _ _ L isOra _ _ prof).1 ⟨.start 0 0 0 fun _ => (W.identity.gen 0).1⟩ B v _
    (sim_own _ _ _ _ T (shaped_costs (m := parting) (a := 1) rfl (read (P := fun p => Law.Calls _ p 1)
      (fun x => by cases x <;> exact calls_one _) fun _ => trivial) (fun _ => calls_one _)
      (fun _ _ _ => .up (calls_sample _)) fun _ _ _ _ => Law.calls_map.2 (calls_sample _)) hB) hv
  have hop := T.factors _ _ Dig (Sess.Pair.Pads ℓ W) Prod.fst (L.run B) _ (2 ^ 512) false (by positivity) card_dig gains
  have lo : (factoring Dig (Sess.Pair.Pads ℓ W) Prod.fst false).chance (L.run B) = _ := Pair.lift C' _ _ _ _ _ _ _ _
    (fun z => wholeBack z <$> call (Sess.Pair.whole z)) (fun p => T.tables.1 _ _ _ _ _ _ _ Sess.Pair.whole wholeBack p
      whole_injective (by rintro ((_ | _) | _) <;> exact PMF.map_id _)) B
  have hi : (factoring Dig (Sess.Pair.Pads ℓ W) Prod.fst true).chance (L.run B) = _ := Pair.lift C' _ _ _ _ _ _ _ _
    (fun z => partedBack z <$> call (parted z)) (fun p => T.tables.1 _ _ _ _ _ _ _ parted partedBack p parted_injective (by
      rintro ((_ | _) | _ | _) <;> first | exact PMF.map_id _ | exact unif_fst)) B
  refine le_trans ?_ ((lo.symm.trans_le hop).trans (add_le_add (hi.trans_le ?_) (by simp only [Gains.under, max_self, mul_one, one_mul, zero_add, le_refl])))
  · rw [late, low_eq]
    refine pres_le C' written_tame (fun _ _ _ x => x.K' = x.K) (fun g => match_written (fun _ _ x => ?_) (fun _ _ y => ?_) _)
      (fun _ => rfl) (fun _ => ends_same _ fun _ _ _ h => by simp [h]) B
    · cases x <;> exact .value (fun F => (val_call ..).trans ((avg_pure ..).trans rfl)) fun F => (val_call ..).trans (avg_pure ..)
    · exact .value (val_plain g (.inl y) ·) fun F => (val_call ..).trans (avg_pure ..)
  · rw [late, low_eq]
    refine pres_le C' written_tame (fun _ _ _ x => x.K' = x.K) (fun g => match_written (fun _ _ x => ?_) (fun _ _ y => ?_) _)
      (fun _ => rfl) (fun _ => ends_same _ fun _ _ _ h => by simpa using h) B
    · cases x
      case cm a b c x =>
        refine .value (a := ((g (.inr (.h (.cm a b c x)))).1, g (.inr (.pad a b c (g (.inr (.h (.cm a b c x)))).1))))
          (fun F => (val_call ..).trans (avg_pure ..)) fun F => ?_
        refine (Tool.Hyb.val_bind ..).trans ((val_plain g (.inr (.h (.cm a b c x))) _).trans ?_)
        exact (Tool.Hyb.val_bind ..).trans ((val_plain g (.inr (.pad a b c _)) _).trans (Tool.Hyb.val_pure ..))
      all_goals exact .value (fun F => (val_call ..).trans (avg_pure ..)) (fun F => (val_call ..).trans ((avg_pure ..).trans rfl))
    · exact .value (fun F => (val_call ..).trans (avg_pure ..)) (val_plain g (.inl y) ·)
end Sess
end Rime
