import SpongeKem.CastWalk
import SpongeJoin.Box
import Moulin.JUnbox
/-! The store over Pt and the store over the other KEM: tables and keys. -/
namespace Threshold.Moulin.Ora.Cast
open Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AO Fields MM Classical
attribute [local irreducible] unifT Orc.octets keyGen
section
variable {L : Kem1} (Z : Alt L)
abbrev KT := RO.KSt Z.kem.toKem
def tB (t : BSt L) : BSt Z.kem := ⟨t.τ, t.ro.map fun x => (tC Z x.1, x.2), t.vals, t.hedges, t.cnt⟩
noncomputable def ks (nk : Nat) : Step (KT Z) (KemQ Z.kem.toKem) (RO.KemA Z.kem.toKem) := (kemSys Z.kem.toKem nk 0 true).step
noncomputable def stepS (cd : Codec) (nk cm : Nat) : Step (BSt Z.kem × KT Z) (AK.BQA Z.kem) (AK.BAA Z.kem) := (AK.boxRA Z.kem cd nk cm).step
variable {Z}
theorem ks_ek (nk k p) : ks Z nk k (.ek p) = withKey Z.kem.toKem nk k p fun s x => .pure (.ek x.1, s) := rfl
theorem ks_dec (nk) {k : KT Z} (h : k.made = []) (p ct) :
    ks Z nk k (.dec p ct) = withKey Z.kem.toKem nk k p fun s x => .pure (.key (Z.dec x.2 ct), s) := by
  obtain ⟨a, b, c, d⟩ := k
  subst h
  unfold ks kemSys withKey
  rfl
theorem tK_inj {a b : KCall L} (h : tK Z a = tK Z b) : a = b := by
  cases a <;> cases b <;> first | (cases h; rfl) | cases h
theorem tC_inj {a b : RO.Call L} (h : tC Z a = tC Z b) : a = b := by
  cases a <;> cases b
  · cases h; rfl
  · cases h
  · cases h
  · injection h with h1 h2; rw [h1, tK_inj h2]
theorem len_tK (c : KCall L) : (tK Z c).len = c.len := by cases c <;> rfl
theorem look_tB (t : BSt L) (c : RO.Call L) : look (tB Z t).ro (tC Z c) = look t.ro c := by
  show look (t.ro.map _) _ = _
  induction t.ro with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, look, look, ih]
    by_cases e : x.1 = c
    · rw [if_pos e, if_pos (congrArg _ e)]
    · rw [if_neg e, if_neg fun z => e (tC_inj z)]
end

variable [Kit] {Z : Alt K}
/-- Z has the functions of ML-KEM over its oracle. -/
def Suits (Z : Alt K) : Prop := Z.gen = (Orc.octets 64).map keyGen ∧ Z.enc = encI ∧ Z.dec = decK
/-- The tables of the store are those of the oracle, and k holds the same keys. -/
structure Tab (s : BK) (τ : Table Pt Big) (k : KT Z) : Prop where
  h : ∀ x, look s.1.τ x = (look τ (.h x)).map Big.y
  ro : ∀ c, look s.1.ro c = look τ (.ro c)
  hedge : ∀ p, look s.1.hedges p = (look τ (.hedge p)).map Big.y
  key : ∀ p, s.2.keys p = (look τ (.key p)).map keysOf
  key' : ∀ p, k.keys p = (look τ (.key p)).map keysOf
  nk : k.nk = s.2.nk
  made : k.made = []
theorem tab_nil : Tab (Z := Z) ({}, {}) [] {} := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
variable {s : BK} {τ : Table Pt Big} {k : KT Z}
theorem Tab.set (h : Tab s τ k) (v c) : Tab ({ s.1 with vals := v, cnt := c }, s.2) τ k := ⟨h.h, h.ro, h.hedge, h.key, h.key', h.nk, h.made⟩
theorem Tab.call (h : Tab s τ k) (c a) : Tab ({ s.1 with ro := (c, a) :: s.1.ro }, s.2) ((.ro c, a) :: τ) k :=
  ⟨fun x => by simpa [look] using h.h x, fun x => by simp only [look, Pt.ro.injEq, h.ro], fun x => by simpa [look] using h.hedge x,
    fun x => by simpa [look] using h.key x, fun x => by simpa [look] using h.key' x, h.nk, h.made⟩
theorem Tab.hash (h : Tab s τ k) (x) (a : Big) : Tab ({ s.1 with τ := (x, a.y) :: s.1.τ }, s.2) ((.h x, a) :: τ) k := by
  refine ⟨fun z => ?_, fun z => by simpa [look] using h.ro z, fun z => by simpa [look] using h.hedge z,
    fun z => by simpa [look] using h.key z, fun x => by simpa [look] using h.key' x, h.nk, h.made⟩
  by_cases c : x = z
  · subst c; simp [look]
  · simpa [look, c] using h.h z
theorem Tab.draw (h : Tab s τ k) (p) (a : Big) : Tab ({ s.1 with hedges := (p, a.y) :: s.1.hedges }, s.2) ((.hedge p, a) :: τ) k := by
  refine ⟨fun z => by simpa [look] using h.h z, fun z => by simpa [look] using h.ro z, fun z => ?_,
    fun z => by simpa [look] using h.key z, fun x => by simpa [look] using h.key' x, h.nk, h.made⟩
  by_cases c : p = z
  · subst c; simp [look]
  · simpa [look, c] using h.hedge z
theorem Tab.new (h : Tab s τ k) (p b) : Tab (s.1, { s.2 with keys := E2E.upd s.2.keys p (some (keysOf b)), nk := s.2.nk + 1 }) ((.key p, b) :: τ)
    { k with keys := E2E.upd k.keys p (some (keysOf b)), nk := k.nk + 1 } := by
  refine ⟨fun x => by simpa [look] using h.h x, fun x => by simpa [look] using h.ro x, fun x => by simpa [look] using h.hedge x,
    fun x => ?_, fun x => ?_, congrArg (· + 1) h.nk, h.made⟩ <;> by_cases c : x = p
  · subst c; simp [look, E2E.upd]
  · have c' : ¬ p = x := fun z => c z.symm
    simpa [look, E2E.upd, c, c'] using h.key x
  · subst c; simp [look, E2E.upd]
  · have c' : ¬ p = x := fun z => c z.symm
    simpa [look, E2E.upd, c, c'] using h.key' x
theorem key_sm (hZ : Suits Z) {nk : Nat} (h : Tab s τ k) (p : Party) {α β : Type} {F : BK → Bytes × Bytes → PP α} {f : α × Table Pt Big → Rat}
    {D : KT Z → Bytes × Bytes → Dist β} {g : β → Rat}
    (hF : ∀ u k' x τ', Tab (s.1, u) τ' k' → ((F (s.1, u) x).run (lazy (univ Big)) τ').E f = (D k' x).E g) :
    ((keyP nk s p F).run (lazy (univ Big)) τ).E f = (withKey Z.kem.toKem nk k p D).E g := by
  unfold keyP withKey
  have e1 := h.key p; have e2 := h.key' p
  cases n : look τ (.key p) with
  | some b => rw [n] at e1 e2; rw [e1, e2]; exact hF s.2 k _ τ h
  | none =>
    rw [n] at e1 e2; rw [e1, e2]
    dsimp only [Option.map]
    by_cases c : nk ≤ s.2.nk
    · rw [if_pos c, if_pos (h.nk ▸ c), E_run_fail, E_zero_dist]
    · rw [if_neg c, if_neg (h.nk ▸ c), run, E_bind, E_bind, E_lazy_none n]
      refine Eq.trans (E_congr _ fun b => hF _ _ _ _ (h.new p b)) (Eq.trans ?_ ((congrArg (Dist.E · _) hZ.1).trans (E_map ..)).symm)
      refine (E_bigY fun y => (D { k with keys := E2E.upd k.keys p (some (keyGen (bytesOf y))), nk := k.nk + 1 } (keyGen (bytesOf y))).E g).trans ?_
      rw [← y_unif]
      exact Orc.unifT_bytes 64 fun z => (D { k with keys := E2E.upd k.keys p (some (keyGen z)), nk := k.nk + 1 } (keyGen z)).E g
theorem budget_key {α : Type} {nk : Nat} {p : Party} {f : BK → Bytes × Bytes → PP α} {n : Nat}
    (h : ∀ s b, (f s b).Budget isRo n) : (keyP nk s p f).Budget isRo n := by
  unfold keyP
  split
  · exact h _ _
  · split
    · exact budget_fail _ _
    · exact ⟨Nat.zero_le _, fun _ => h _ _⟩
theorem budget_box (cd : Codec) (nk cm : Nat) (s : BK) (q : BQ K) : (boxP cd nk cm s q).Budget isRo q.isCall := by
  cases q with
  | ek p => unfold boxP; refine budget_key fun _ _ => ?_; trivial
  | dec p ct => unfold boxP; refine budget_key fun _ _ => ?_; trivial
  | enc sv tk i j p =>
    unfold boxP
    refine budget_key fun s x => ?_
    split
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · split
      · exact budget_fail _ _
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | encTo sv tk i j e => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | hash x => exact Moulin.budget_box cd nk cm s (.hash x)
  | hedge p => exact Moulin.budget_box cd nk cm s (.hedge p)
  | pair a b i j cx lo hi => exact Moulin.budget_box cd nk cm s (.pair a b i j cx lo hi)
  | vkey th i w l => exact Moulin.budget_box cd nk cm s (.vkey th i w l)
  | «seal» sk th i w m hs => exact Moulin.budget_box cd nk cm s (.seal sk th i w m hs)
  | sum sk b => trivial
  | mention y | tell y => trivial
  | _ => exact ⟨Nat.le_refl _, fun _ => trivial⟩
theorem budget_boxA (cd : Codec) (nk cm : Nat) (s : BK) (q : AK.BQA K) : (boxPA cd nk cm s q).Budget isRo (AK.BQA.cost BQ.isCall 1 q) := by
  cases q with
  | q x => exact Orc.budget_map (budget_box cd nk cm s x) _
  | adv c => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | corruption p => unfold boxPA; exact budget_key fun _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩
end Threshold.Moulin.Ora.Cast
