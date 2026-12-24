import Moulin.Proof.Signer.Whole.BaseNoise
import MoulinHelped.Proof.KeyConsistency.AboveInv
import MoulinHelped.Proof.KeyConsistency.AboveKeeps
import MoulinHelped.Proof.KeyConsistency.Rare
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def RevealsAt (g : Oracles) (x : Move G) (z : Upst G) (m : ℕ) : Prop :=
  ¬ z.Listed m ∧ ∃ r ∈ (upStep0 g x z).support, r.2.Listed m
def onlyAt (m : ℕ) (ω : Omega) : ℕ → Omega := Function.update 0 m ω

structure MovesKeep (G : Setup) (g : Oracles) (Inv : Upst G → Prop) : Prop where
  same : ∀ (x : Move G) z (a : ℕ → Omega) m, Inv z → z.2.2 = false → RevealsAt g x z m →
    upStep g x (z.plant a) = upStep0 g x (z.plant a)
  commutes : ∀ (x : Move G) z (a n : ℕ → Omega) m, Inv z → z.2.2 = false → RevealsAt g x z m →
    (∀ m', Changed g x z m' → n m' = 0) →
    upStep g x ((z.plant a).plant n) = (upStep g x (z.plant a)).map fun r => (r.1, r.2.plant n)
  kept : ∀ (x : Move G) z (a : ℕ → Omega), Inv z → (∀ m, a m ≠ 0 → RevealsAt g x z m) →
    ∀ r ∈ (upStep0 g x (z.plant a)).support, Inv r.2
  one : ∀ (x : Move G) z m m', Inv z → z.2.2 = false → RevealsAt g x z m → (RevealsAt g x z m' ∨ Changed g x z m') →
    m' = m
  listed : ∀ (x : Move G) z (a : ℕ → Omega) m, Inv z → z.2.2 = false → RevealsAt g x z m →
    ∀ r ∈ (upStep g x (z.plant a)).support, ∀ m',
    (r.2.Listed m' ↔ z.Listed m' ∨ RevealsAt g x z m') ∧ (z.Listed m' → (r.2.Fooled g m' ↔ z.Fooled g m'))
  settled : ∀ (x : Move G) z (a : ℕ → Omega) m, Inv z → z.2.2 = false → RevealsAt g x z m →
    ∀ r ∈ (upStep g x (z.plant a)).support,
    ∀ n n' : ℕ → Omega, (∀ m', m' ≠ m → n m' = n' m') → r.2.plant n = r.2.plant n'

def RevealBelow (G : Setup) (Inv : Upst G → Prop) : Prop := ∀ z m, Inv z → z.Listed m → m < G.maxKeys

def RevealRare (G : Setup) (g : Oracles) (Inv : Upst G → Prop) : Prop := ∀ (x : Move G) z m, Inv z → z.2.2 = false →
  RevealsAt g x z m →
  ∃ (rid : Dig) (s1 : Vec 5 ℤ) (mb : Fin 21 → Moulin.Fp) (mq : Vec 5 Fq) (mbq : Fin 21 → Fq) (r : Vals), size s1 ≤ 15 ∧
    ∀ ω, ∀ y ∈ (upStep g x (z.plant (onlyAt m ω))).support, y.2.Fooled g m →
      (∃ k, mq k + ((r k).1.valMinAbs : Fq) + (r k).2 ≠ (s1 k : Fq)) ∧ Test26 (g (.tie rid ω)) r (movedOf s1 mb mq mbq)

namespace Key
theorem passed_plant (z : Upst G) (a : ℕ → Omega) :
    (z.plant a).1.committed = z.1.committed.zipIdx.map fun y => (y.1.1, y.1.2 + z.shift a y.2) := rfl
theorem passed_plant_get (z : Upst G) (a : ℕ → Omega) (no : ℕ) :
    (z.plant a).1.committed[no]? = (z.1.committed[no]?).map fun p => (p.1, p.2 + z.shift a no) := by
  rw [passed_plant, List.getElem?_map, List.getElem?_zipIdx]
  cases z.1.committed[no]? <;> simp
theorem keyNo_plant (z : Upst G) (a : ℕ → Omega) (no : ℕ) : (z.plant a).keyNo no = z.keyNo no := by
  unfold Upst.keyNo
  rw [passed_plant, ← List.map_take, List.countP_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 z.1.committed, ← List.map_take, List.countP_map]
  rfl
theorem pending_plant (z : Upst G) (a : ℕ → Omega) (no : ℕ) : (z.plant a).Pending no ↔ z.Pending no := by
  have tags : ∀ I, (z.plant a).2.1.firstTag I = z.2.1.firstTag I := fun _ => rfl
  simp only [Upst.Pending, passed_plant_get, tags]
  constructor
  · intro h I v e
    exact h I (v + z.shift a no) (by rw [e]; rfl)
  · intro h I v e
    cases e' : z.1.committed[no]? with
    | none => rw [e'] at e; simp at e
    | some p =>
      rw [e'] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]
      exact h p.1 p.2 e'
theorem shift_plant (z : Upst G) (a b : ℕ → Omega) : (z.plant a).shift b = z.shift b := by
  funext no j
  simp only [Upst.shift, passed_plant_get, keyNo_plant, pending_plant]
  cases z.1.committed[no]? <;> rfl
theorem ofP_plus (x y : ℕ → Moulin.Fp) : ofP (x + y) = ofP x + ofP y := funext fun i => by simp [ofP]
theorem nth_plus (x y : Omega) : nth (x + y) = nth x + nth y := funext fun i => by
  simp only [nth, Pi.add_apply]; split_ifs <;> simp
theorem runs_plant (z : Upst G) (a : ℕ → Omega) : (z.plant a).2.1.runs =
    z.2.1.runs.map fun r => { r with own := (r.own.1, r.own.2 + z.shift a r.own.1 r.party) } := rfl
theorem shift_add (z : Upst G) (a b : ℕ → Omega) (no : ℕ) (j : Party G) :
    z.shift a no j + z.shift b no j = z.shift (a + b) no j := by
  simp only [Upst.shift]
  rcases z.1.committed[no]? with _ | ⟨⟨t, -, -⟩, v⟩
  · simp
  · cases t with
    | keygen ρ =>
      simp only
      split_ifs
      · rw [← Pi.single_add, ← smul_add, ← ofP_plus, ← nth_plus, Pi.add_apply]
      · simp
    | batch _ _ _ => simp
    | reshare _ _ _ => simp
theorem plant_plant (z : Upst G) (a b : ℕ → Omega) : (z.plant a).plant b = z.plant (a + b) := by
  have hp : ((z.plant a).plant b).1.committed = (z.plant (a + b)).1.committed := by
    rw [passed_plant, shift_plant, passed_plant, passed_plant]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
    refine Prod.ext rfl (funext fun j => ?_)
    simp only [Pi.add_apply, add_assoc, shift_add]
  have hr : ((z.plant a).plant b).2.1.runs = (z.plant (a + b)).2.1.runs := by
    rw [runs_plant, shift_plant, runs_plant, runs_plant, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, add_assoc, shift_add]
  exact Prod.ext (by simp only [Upst.plant] at hp ⊢; rw [hp]) (Prod.ext (by simp only [Upst.plant] at hr ⊢; rw [hr]) rfl)

theorem plant_zero (z : Upst G) : z.plant 0 = z := by
  have hs : z.shift 0 = fun _ _ => 0 := by
    funext no j
    simp only [Upst.shift]
    rcases z.1.committed[no]? with _ | ⟨⟨t, -, -⟩, v⟩
    · rfl
    · cases t with
      | keygen ρ =>
        simp only
        split_ifs
        · have : ofP (nth ((0 : ℕ → Omega) (z.keyNo no))) = 0 := funext fun k => by simp [ofP, nth]
          rw [this, smul_zero, Pi.single_zero]
        · rfl
      | batch _ _ _ => rfl
      | reshare _ _ _ => rfl
  have hp : (z.plant 0).1.committed = z.1.committed := by
    rw [passed_plant, hs]
    simp only [show ∀ v : Party G → OutputShares, (v + fun _ => 0) = v from fun v => add_zero v]
    conv_rhs => rw [← List.zipIdx_map_fst 0 z.1.committed]
  have hr : (z.plant 0).2.1.runs = z.2.1.runs := by
    rw [runs_plant, hs]
    simp
  exact Prod.ext (by simp only [Upst.plant] at hp ⊢; rw [hp]) (Prod.ext (by simp only [Upst.plant] at hr ⊢; rw [hr]) rfl)
def famAt (R : ℕ) (n : Fin R → Omega) : ℕ → Omega := fun m => if h : m < R then n ⟨m, h⟩ else 0
theorem fam_eq (z : Upst G) (R : ℕ) (n : Fin R → Omega) : z.fam R n = z.plant (famAt R n) := rfl
theorem famAt_update {R m : ℕ} (hm : m < R) (n : Fin R → Omega) (ω : Omega) :
    famAt R (update n ⟨m, hm⟩ ω) = onlyAt m ω + famAt R (update n ⟨m, hm⟩ 0) := by
  funext m'
  by_cases e : m' = m
  · subst e; simp [famAt, onlyAt, hm]
  · have e' : ∀ h : m' < R, (⟨m', h⟩ : Fin R) ≠ ⟨m, hm⟩ := fun h h' => e (congrArg Fin.val h')
    simp only [famAt, onlyAt, Pi.add_apply, update_of_ne e, Pi.zero_apply, zero_add]
    split_ifs with h
    · rw [update_of_ne (e' h), update_of_ne (e' h)]
    · rfl
theorem fooled_listed {z : Upst G} {g : Oracles} {m : ℕ} (h : z.Fooled g m) : z.Listed m := by
  obtain ⟨no, I, v, d, e, k, mk, t, -⟩ := h
  exact ⟨no, I, v, e, k, mk, by simp [t]⟩
theorem ind_le {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (h : A → B ∨ C) :
    (if A then (1 : ℝ≥0∞) else 0) ≤ (if B then 1 else 0) + (if C then 1 else 0) := by
  by_cases a : A
  · rcases h a with b | c
    · simp [a, b]
    · simp [a, c]
  · simp [a]

end Key
open MoulinHelped.Key

theorem famReveal_of (g : Oracles) (good : G.maxKeys = 0 ∨ Up.Good g) (lost : UpLost G g) (mk : MovesKeep G g (Upst.Inv g))
    (ri : RevealBelow G (Upst.Inv g)) (rare : RevealRare G g (Upst.Inv g)) : FamReveal G g (Upst.Inv g) := by
  intro x z F hz ⟨m, hm0, r0, hr0, hl0⟩ hF0 hF
  cases hl : z.2.2
  swap
  · have zero (n : Fin G.maxKeys → Omega) : avg (upStep g x (z.fam G.maxKeys n)) F = 0 := by
      rw [← Up.mean_const (upStep g x (z.fam G.maxKeys n)) 0]
      exact Up.mean_congr _ fun r hr => hF0 r.1 r.2 (lost x (z.fam G.maxKeys n) (show (z.fam G.maxKeys n).2.2 = true from hl) r hr)
    simp only [zero, Up.mean_const]
    exact zero_le
  have hrev : RevealsAt g x z m := ⟨hm0, r0, hr0, hl0⟩
  have hr0' : r0 ∈ (upStep0 g x (z.plant 0)).support := by rw [plant_zero]; exact hr0
  have hmR : m < G.maxKeys := ri r0.2 m (mk.kept x z 0 hz (fun _ h => absurd rfl h) r0 hr0') hl0
  have inv (ω : Omega) : ∀ r ∈ (upStep g x (z.plant (onlyAt m ω))).support, Upst.Inv g r.2 := by
    rw [mk.same x z _ m hz hl hrev]
    refine mk.kept x z (onlyAt m ω) hz fun m' h => ?_
    by_cases e : m' = m
    · exact e ▸ hrev
    · exact absurd (by simp [onlyAt, e]) h
  obtain ⟨rid, s1, mb, mq, mbq, rr, hs, hfool⟩ := rare x z m hz hl hrev
  let i : Fin G.maxKeys := ⟨m, hmR⟩
  let P : Omega → Prop := fun ω => (∃ k, mq k + ((rr k).1.valMinAbs : Fq) + (rr k).2 ≠ (s1 k : Fq)) ∧
    Test26 (g (.tie rid ω)) rr (movedOf s1 mb mq mbq)
  let U := (range G.maxKeys).filter fun m' => ¬ z.Listed m'
  have hmU : m ∈ U := by simp [U, hmR, hm0]
  have moved (n : Fin G.maxKeys → Omega) (ω : Omega) : avg (upStep g x (z.fam G.maxKeys (update n i ω))) F =
      avg (upStep g x (z.plant (onlyAt m ω))) fun r => F (r.1, r.2.fam G.maxKeys n) := by
    rw [fam_eq, famAt_update hmR, ← plant_plant, mk.commutes x z _ _ m hz hl hrev fun m' h => ?_, Up.mean_map]
    · refine Up.mean_congr _ fun r hr => ?_
      rw [fam_eq]
      congr 2
      refine mk.settled x z _ m hz hl hrev r hr _ _ fun m' e => ?_
      simp only [famAt]
      split_ifs with h'
      · have e' : (⟨m', h'⟩ : Fin G.maxKeys) ≠ i := fun h'' => e (congrArg Fin.val h'')
        rw [update_of_ne e']
      · rfl
    · rw [mk.one x z m m' hz hl hrev (.inr h)]
      simp [famAt, hmR]
  have potle (ω : Omega) : ∀ r ∈ (upStep g x (z.plant (onlyAt m ω))).support, r.2.pot g G.maxKeys ≤
      (if ∃ m', z.Fooled g m' then 1 else 0) + (if P ω then 1 else 0) + ((U.card - 1 : ℕ) : ℝ≥0∞) * (3 / 2 ^ 148) := by
    intro r hr
    have L := mk.listed x z (onlyAt m ω) m hz hl hrev r hr
    have only (m') (h : RevealsAt g x z m') : m' = m := mk.one x z m m' hz hl hrev (.inl h)
    have fil : (range G.maxKeys).filter (fun m' => ¬ r.2.Listed m') = U.erase m := by
      ext m'
      simp only [U, mem_filter, mem_erase, mem_range, (L m').1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h2 (.inr (e ▸ hrev)), h1, fun h => h2 (.inl h)⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h1, fun h => h.elim h2 fun h => h0 (only m' h)⟩
    have e1 : r.2.pot g G.maxKeys = (if ∃ m', r.2.Fooled g m' then 1 else 0) + ((U.erase m).card : ℝ≥0∞) * (3 / 2 ^ 148) := by
      rw [Upst.pot, fil]
    rw [e1, card_erase_of_mem hmU]
    refine add_le_add (ind_le ?_) le_rfl
    rintro ⟨m', f⟩
    by_cases e : m' = m
    · exact .inr (hfool ω r hr (e ▸ f))
    · have l := (L m').1.1 (fooled_listed f)
      have lz : z.Listed m' := l.elim id fun h => absurd (only m' h) e
      exact .inl ⟨m', ((L m').2 lz).1 f⟩
  have rareP : avg (unif Omega) (fun ω => if P ω then 1 else 0) ≤ 3 / 2 ^ 148 := by
    by_cases W : ∃ k, mq k + ((rr k).1.valMinAbs : Fq) + (rr k).2 ≠ (s1 k : Fq)
    · have gd : Up.Good g := good.resolve_left (by omega)
      refine le_trans (le_of_eq (Up.mean_congr _ fun ω _ => ?_)) (keyRare g rid s1 mb mq mbq rr gd hs W)
      simp only [P, W, true_and]
    · refine le_trans (le_of_eq ?_) zero_le
      rw [← Up.mean_const (unif Omega) 0]
      exact Up.mean_congr _ fun ω _ => by simp [P, W]
  have hU : (U.card : ℝ≥0∞) = ((U.card - 1 : ℕ) : ℝ≥0∞) + 1 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (card_pos.2 ⟨m, hmU⟩)]
  rw [(Up.Lens.entry i).redraw]
  simp only [Up.Lens.entry, moved]
  calc _ = avg (unif Omega) (fun ω => avg (upStep g x (z.plant (onlyAt m ω))) fun r =>
          avg (unif (Fin G.maxKeys → Omega)) fun n => F (r.1, r.2.fam G.maxKeys n)) := by
        rw [Up.mean_comm]
        congr 1
        funext ω
        rw [Up.mean_comm]
    _ ≤ avg (unif Omega) (fun ω => avg (upStep g x (z.plant (onlyAt m ω))) fun r => r.2.pot g G.maxKeys) :=
        Up.mean_mono _ fun ω _ => Up.mean_mono _ fun r hr => hF r.1 r.2 (inv ω r hr)
    _ ≤ avg (unif Omega) (fun ω => (if ∃ m', z.Fooled g m' then 1 else 0) + (if P ω then 1 else 0) +
          ((U.card - 1 : ℕ) : ℝ≥0∞) * (3 / 2 ^ 148)) :=
        Up.mean_mono _ fun ω _ => Up.mean_le _ fun r hr => potle ω r hr
    _ = (if ∃ m', z.Fooled g m' then 1 else 0) + avg (unif Omega) (fun ω => if P ω then 1 else 0) +
          ((U.card - 1 : ℕ) : ℝ≥0∞) * (3 / 2 ^ 148) := by
        rw [Up.mean_add, Up.mean_add, Up.mean_const, Up.mean_const]
    _ ≤ (if ∃ m', z.Fooled g m' then 1 else 0) + 3 / 2 ^ 148 + ((U.card - 1 : ℕ) : ℝ≥0∞) * (3 / 2 ^ 148) :=
        add_le_add (add_le_add le_rfl rareP) le_rfl
    _ = z.pot g G.maxKeys := by
        rw [Upst.pot]
        change _ = _ + (U.card : ℝ≥0∞) * _
        rw [hU]
        ring
end MoulinHelped
