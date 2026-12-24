import GyreHelped.Engine.Proof.Carry.Key.Kept
import GyreHelped.Engine.Proof.Carry.Key.Procs
/-! # The fields of the key generation's link

With the keys' change set so that the helpers hold the drawn key of each honest holder on the game's table, each field of
`KeyLinked` follows from the moves (`Ctx.keyLinked`): the processes by what they send, the run's key by batch 1, the holders' own
keys and the levels by the forms, and the holders' shares by batch 2, the masks and the truth of the kept `σᵢ`. -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- A holder's share of the key from its values by coordinates. -/
def keyShare (sl : Key.Slots L) (N : ℕ) (w : ℕ → Fq) : Layer.KeyShare L N :=
  (fun v => w v.val, fun i' k => sl.elt fun c => w (5 * 256 + (i'.val * 256 + k.val) * sl.d + c.val))
theorem place_lt {N d : ℕ} (i : Fin N) (k : Fin 256) (c : Fin d) : (i.val * 256 + k.val) * d + c.val < N * 256 * d := by
  have h1 : i.val * 256 + k.val + 1 ≤ N * 256 := by have := i.2; have := k.2; omega
  have := Nat.mul_le_mul_right d h1
  have := c.2
  rw [Nat.succ_mul] at *; omega
theorem keyShare_add (sl : Key.Slots L) {N : ℕ} {w w' g : ℕ → Fq} {t : Fq} (h : ∀ v < heldCount N sl.d, w v = w' v + t * g v) :
    keyShare sl N w = keyShare sl N w' + t • keyShare sl N g := by
  refine Prod.ext (funext fun v => h v (by have := v.2; unfold heldCount; omega)) (funext₂ fun i k => ?_)
  show sl.elt _ = sl.elt _ + t • sl.elt _
  rw [Key.elt_smul, ← Key.elt_add]
  exact congrArg _ (funext fun c => h _ (by have := place_lt i k c; unfold heldCount; omega))
theorem keyShare_held (sl : Key.Slots L) {N ℓ : ℕ} (g : Key.Held Fq N ℓ sl.d) :
    keyShare sl N (heldValues g) = (g.s1, fun i k => sl.elt (g.sigma i k)) := by
  refine Prod.ext (funext fun v => dif_pos v.2) (funext₂ fun i k => congrArg sl.elt (funext fun c => ?_))
  have hlt := place_lt i k c
  simp only [heldValues]
  rw [dif_neg (by omega), show 5 * 256 + (i.val * 256 + k.val) * sl.d + c.val - 5 * 256 = (i.val * 256 + k.val) * sl.d + c.val by omega,
    Key.flat, dif_pos hlt]
  have e1 : finProdFinEquiv.symm (⟨_, hlt⟩ : Fin (N * 256 * sl.d)) = (finProdFinEquiv (i, k), c) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [finProdFinEquiv, mul_comm, add_comm]
  simp only [e1, Equiv.symm_apply_apply]

/-- A holder's key in setting B, from what each honest helper kept at the view on which the holder stored. -/
theorem holderKey_B {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} {i : Fin p.N} {r : Run p}
    (hB : p.settingA = false) {y : Fin p.N × Run p × Received p} (hy : s.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = some y)
    (z : Fin p.M → Proc p 1) (o : Fin p.M → KeyOut p L sl) (h : ∀ a ∉ p.Ch, s.keyProc (.inl a) r = some (z a) ∧
      (z a).keyAt E sl ω y.2.2.view = .echo (.pass (o a))) :
    holderKey E sl ω s i r = (p.J 1).toList.head?.map fun a => (keyShare sl p.N (Deal.holderShare
      (fun a => if a ∈ p.Ch then y.2.2.y a else Deal.masked (Deal.maskSeeds p.N p.T a.val) ((z a).maskStreams ω) (heldValues (o a)))
      fun a => if a ∈ p.Ch then Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => y.2.2.named a) i (y.2.2.got a) else
        Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) ((z a).maskStreams ω) i
          (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) ((z a).maskStreams ω) (heldCount p.N sl.d) i)), (o a).rho, (o a).t) := by
  obtain ⟨kept, hk, e⟩ : ∃ kept : Fin p.M → Option (Proc p 1 × KeyOut p L sl), (∀ a ∉ p.Ch, kept a = some (z a, o a)) ∧
      holderKey E sl ω s i r = ((p.J 1).toList.head?.bind kept).map fun w => (keyShare sl p.N (Deal.holderShare
        (fun a => if a ∈ p.Ch then y.2.2.y a else ((kept a).map fun z =>
          Deal.masked (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldValues z.2)).getD 0)
        fun a => if a ∈ p.Ch then Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => y.2.2.named a) i (y.2.2.got a) else
          ((kept a).map fun z => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) i
            (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldCount p.N sl.d) i)).getD 0),
          w.2.rho, w.2.t) := by
    unfold holderKey
    simp only [hB, Bool.false_eq_true, if_false, hy, Option.bind_some]
    refine ⟨_, fun a ha => ?_, rfl⟩
    rw [(h a ha).1, Option.bind_some, (h a ha).2]
  rw [e]
  cases e' : (p.J 1).toList.head? with
  | none => rfl
  | some a =>
    rw [Option.bind_some, hk a (mem_J_honest (Finset.mem_toList.1 (List.mem_of_head? e'))), Option.map_some, Option.map_some]
    refine congrArg (fun w => some (keyShare sl p.N w, (o a).rho, (o a).t)) (congrArg₂ Deal.holderShare ?_ ?_) <;> funext a' <;>
      by_cases ha' : a' ∈ p.Ch
    · rw [if_pos ha', if_pos ha']
    · rw [if_neg ha', if_neg ha', hk a' ha']; rfl
    · rw [if_pos ha', if_pos ha']
    · rw [if_neg ha', if_neg ha', hk a' ha']; rfl

namespace Ctx
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {π : State p L} {r : Run p} {U₁ : List (Input 1)}
  {pc : List Fq[X]} {δ : Ext Fq} {pf pr pt : List Fq[X]} {e₁ : Key.Tape} {eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq}
  {k : Gyre.Circuit.KeyDraw} {ω₂ ω₁ : Table p L} (C : Ctx H E sl π r U₁ pc δ pf pr pt e₁ eK k ω₂ ω₁)
include C

/-- The run's key on the game's table is the drawn key. -/
theorem keyIs : keyOf E ω₁ π r = ((k.2.2, E k.2.2), image (E k.2.2) k.key) := by
  have a : ∀ f : Key.Out1 Fq → Fq, (∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω₁ π j r).elim 0 f)) =
      through (p.J (p.h + 1)) 0 fun b => f (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b) := fun f =>
    sum_congr rfl fun b hb => by rw [C.batch1Out_eq ω₁ (mem_J_honest hb)]; rfl
  simp only [keyOf, a, C.atZero.1, C.atZero.2.1, C.atZero.2.2, Key.generates.2.1 k]
  rfl

/-- The holders' keys in setting A. -/
theorem holderA (hA : p.settingA = true) {s : State p L} (hs : Reached H E sl ω₁ s) (e : Extends s π) (i : Fin p.N) :
    (holderKey E sl ω₁ s i r).map (·.2) = (holderKey E sl ω₂ s i r).map (·.2) ∧
    (∀ k₁ k₂ pub₁ pub₂, holderKey E sl ω₁ s i r = some (k₁, pub₁) → holderKey E sl ω₂ s i r = some (k₂, pub₂) →
      pub₁ = (k.2.2, image (E k.2.2) k.key) ∧ k₁ = k₂ + Bare.vanishing p.Cs' (Layer.point i) • keyShare sl p.N
        (keptGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
          (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂))) := by
  unfold holderKey
  simp only [hA, if_true]
  split_ifs with hi
  swap
  · exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  refine ⟨by rw [Option.map_map, Option.map_map]; exact helperKey_pub E sl ω₁ ω₂ s ⟨i.val, hi⟩ r, fun k₁ k₂ pub₁ pub₂ h₁ h₂ => ?_⟩
  obtain ⟨o, ho, h₁⟩ := Option.map_eq_some_iff.1 h₁
  obtain ⟨o', ho', h₂⟩ := Option.map_eq_some_iff.1 h₂
  have hb : (⟨i.val, hi⟩ : Fin p.M) ∉ p.Ch := fun h => by
    rw [helperKey, hs.core.keyProc_none r h] at ho
    cases ho
  have K₁ := kept_of_helperKey C.reach hs e ω₁ ho
  have K₂ := kept_of_helperKey C.reach hs e ω₂ ho'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
  refine ⟨(C.last hb K₁ K₂).2.2.2.2, keyShare_add sl fun v _ => ?_⟩
  rw [C.last_values hb K₁ K₂ v, zAt, Key.offsetA p C.ok hA ⟨i.val, hi⟩ i rfl]
/-- The holders' keys in setting B. -/
theorem holderB (hA : p.settingA = false) {s : State p L} (hs : Reached H E sl ω₁ s) (e : Extends s π) (i : Fin p.N) :
    (holderKey E sl ω₁ s i r).map (·.2) = (holderKey E sl ω₂ s i r).map (·.2) ∧
    (∀ k₁ k₂ pub₁ pub₂, holderKey E sl ω₁ s i r = some (k₁, pub₁) → holderKey E sl ω₂ s i r = some (k₂, pub₂) →
      pub₁ = (k.2.2, image (E k.2.2) k.key) ∧ k₁ = k₂ + Bare.vanishing p.Cs' (Layer.point i) • keyShare sl p.N
        (keptGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
          (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂))) := by
  cases hy : s.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) with
  | none =>
    unfold holderKey
    simp only [hA, Bool.false_eq_true, if_false, hy, Option.bind_none]
    exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
  | some y =>
    obtain ⟨e1, e2⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
    have made : ∀ a, ∃ (z : Proc p 1) (o o' : KeyOut p L sl), a ∉ p.Ch → s.keyProc (.inl a) r = some z ∧ y.2.2.view <+: z.view ∧
        z.keyAt E sl ω₁ y.2.2.view = .echo (.pass o) ∧ z.keyAt E sl ω₂ y.2.2.view = .echo (.pass o') := fun a => by
      by_cases ha : a ∈ p.Ch
      · exact ⟨Proc.start (.inl a) r 0 (fun _ => 0, 0), ⟨0, 0, 0, fun _ => 0, 0⟩, ⟨0, 0, 0, fun _ => 0, 0⟩, fun h => absurd ha h⟩
      obtain ⟨z, hz, hW, o, ho⟩ := (hs.basic.said _ _ (hs.basic.accepted y.1 y.2.1 y.2.2 (List.mem_of_find?_eq_some hy) a ha)).2
      rw [e2] at hz
      have k0 := keyAt_skel E sl ω₁ (keyProc_mem hz).2.1 y.2.2.view
      rw [ho] at k0
      obtain ⟨o', ho'⟩ := keyAt_last E sl ω₂ (keyProc_mem hz).2.1 k0.symm
      exact ⟨z, o, o', fun _ => ⟨hz, hW, ho, ho'⟩⟩
    choose z o o' hz using made
    have K₁ : ∀ a ∉ p.Ch, Kept sl E π r ω₁ a (o a) := fun a ha =>
      kept_of_last C.reach hs e ω₁ (hz a ha).1 (hz a ha).2.1 (hz a ha).2.2.1
    have K₂ : ∀ a ∉ p.Ch, Kept sl E π r ω₂ a (o' a) := fun a ha =>
      kept_of_last C.reach hs e ω₂ (hz a ha).1 (hz a ha).2.1 (hz a ha).2.2.2
    rw [holderKey_B hA hy z o fun a ha => ⟨(hz a ha).1, (hz a ha).2.2.1⟩,
      holderKey_B hA hy z o' fun a ha => ⟨(hz a ha).1, (hz a ha).2.2.2⟩]
    have hd : ∀ a, (p.J 1).toList.head? = some a → a ∉ p.Ch := fun a eJ =>
      mem_J_honest (Finset.mem_toList.1 (List.mem_of_head? eJ))
    generalize (p.J 1).toList.head? = first at hd
    cases first with
    | none =>
      simp only [Option.map_none]
      exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
    | some a =>
      have ha := hd a rfl
      simp only [Option.map_some]
      refine ⟨by rw [(Kept.spec C.shape ha (K₁ a ha)).2.1, (Kept.spec C.shape ha (K₂ a ha)).2.1],
        fun k₁ k₂ pub₁ pub₂ h₁ h₂ => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h₂)
      refine ⟨(C.last ha (K₁ a ha) (K₂ a ha)).2.2.2.2, keyShare_add sl fun v hv => ?_⟩
      rw [← (Key.offsetB p C.ok).2]
      unfold Deal.holderShare
      refine sum_congr rfl fun a' _ => ?_
      by_cases ha' : a' ∈ p.Ch
      · have z0 : zeroOn (p := p) p.C' (helperPt a') = 0 :=
          Finset.prod_eq_zero (mem_union_left _ ha') (by rw [sub_self, zero_mul])
        simp only [if_pos ha', z0, zero_mul, add_zero]
      · obtain ⟨m1, m2, m3⟩ := C.moved.masks (z a') a' (keyProc_mem (hz a' ha').1).2.2 (keyProc_mem (hz a' ha').1).2.1 ha'
        simp only [if_neg ha']
        rw [m1 _ _ (fun v _ => C.last_values ha' (K₁ a' ha') (K₂ a' ha') v) v hv, m2, m3 i _ v hv]
        rfl

/-- A holder's key has the same public part on both tables, the drawn one, and its share moves by `Z` times the gap. -/
theorem holder {s : State p L} (hs : Reached H E sl ω₁ s) (e : Extends s π) (i : Fin p.N) :
    (holderKey E sl ω₁ s i r).map (·.2) = (holderKey E sl ω₂ s i r).map (·.2) ∧
    (∀ k₁ k₂ pub₁ pub₂, holderKey E sl ω₁ s i r = some (k₁, pub₁) → holderKey E sl ω₂ s i r = some (k₂, pub₂) →
      pub₁ = (k.2.2, image (E k.2.2) k.key) ∧ k₁ = k₂ + Bare.vanishing p.Cs' (Layer.point i) • keyShare sl p.N
        (keptGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
          (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂))) := by
  cases hA : p.settingA
  exacts [C.holderB hA hs e i, C.holderA hA hs e i]

variable {gp n : ℕ} {x : Draws p L n} (hx : x.1 = ω₂) (hk : k = (x.2.2.1.1, x.2.2.1.2, x.2.1))
  (hK : ∀ i ∈ p.Cs, eK i = 0) (hK' : ∀ i ∉ p.Cs, ∀ e c, eK i e c = sl.coords (x.2.2.2.1 i e) c - valKey sl π r ω₂ i e c)
include hx hK hK'
/-- The named keys are the keys that the helpers hold on the game's table, in the share form at 0. -/
theorem namedK_eq (hh : ∀ b ∉ p.Ch, (helperHeld E sl ω₂ π b r).isSome) {l : ℕ} (hl : l ∈ p.levels) (i : Fin p.N) :
    namedK E sl x π r i = fun e => sl.elt (valKey sl π r ω₂ i e + eK i e) := by
  unfold namedK
  split_ifs with hi
  · obtain ⟨l₀, ls, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hl)
    rw [hx, C.heldKey_sim hh (l := p.levels.headD p.κ) (by rw [e]; simp), hK i hi]
    simp
  · funext e
    rw [show valKey sl π r ω₂ i e + eK i e = sl.coords (x.2.2.2.1 i e) from funext fun c => by rw [Pi.add_apply, hK' i hi]; ring]
    exact (sl.basis.equivFun.symm_apply_apply _).symm

include hk in
/-- The gap of the kept values is the planted secret's less the simulator's own. -/
theorem gap_eq (h₁ : ∀ b ∉ p.Ch, (helperHeld E sl ω₁ π b r).isSome) (h₂ : ∀ b ∉ p.Ch, (helperHeld E sl ω₂ π b r).isSome)
    {l : ℕ} (hl : l ∈ p.levels) :
    keyShare sl p.N (keptGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
        (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂)) =
      (modq x.2.2.1.secret.1, fun i' => Layer.sigma L (E x.2.1) x.2.2.1.secret (namedK E sl x π r i')) - ownSecret E sl ω₂ π r := by
  have kept : ∀ b ∉ p.Ch, ∃ o o', helperHeld E sl ω₁ π b r = some o ∧ helperHeld E sl ω₂ π b r = some o' ∧
      Kept sl E π r ω₁ b o ∧ Kept sl E π r ω₂ b o' := fun b hb => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h₁ b hb)
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (h₂ b hb)
    exact ⟨o, o', ho, ho', kept_of_helperHeld C.reach C.reach (Extends.refl π) ω₁ ho,
      kept_of_helperHeld C.reach C.reach (Extends.refl π) ω₂ ho'⟩
  obtain ⟨a, ha⟩ := exists_honest C.ok
  obtain ⟨o, -, -, -, ko, -⟩ := kept a ha
  have hR := (Kept.spec C.shape ha ko).2.2
  have mv := (Key.secretMoves p L sl E ω₁ ω₂ π π r r (oneGap (U₁ ++ [.echoed]) e₁).s1 (oneGap (U₁ ++ [.echoed]) e₁).s2
    (oneGap (U₁ ++ [.echoed]) e₁).rho (fun i j => sl.elt (sigmaGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
      (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂) i j)) C.ok fun b hb =>
    ⟨_, _, C.batch1Out_eq ω₁ (mem_J_honest hb), C.batch1Out_eq ω₂ (mem_J_honest hb), by rw [C.one (mem_J_honest hb)]; rfl,
      by rw [C.one (mem_J_honest hb)]; rfl, by rw [C.one (mem_J_honest hb)]; rfl⟩).2.2 fun b hb => by
    obtain ⟨o, o', ho, ho', K₁, K₂⟩ := kept b (mem_J_honest hb)
    refine ⟨o, o', ho, ho', fun i j => ?_⟩
    rw [(C.last (mem_J_honest hb) K₁ K₂).2.1, Key.elt_smul, ← Key.elt_add]
    rfl
  have hs1 : keySecret ω₁ π r = modq x.2.2.1.secret.1 := funext fun i => by
    refine Eq.trans (sum_congr rfl fun b hb => ?_) ((C.atZero.1 i).trans (by rw [hk]; rfl))
    rw [C.batch1Out_eq ω₁ (mem_J_honest hb)]; rfl
  have own : ownSecret E sl ω₁ π r =
      (modq x.2.2.1.secret.1, fun i' => Layer.sigma L (E x.2.1) x.2.2.1.secret (namedK E sl x π r i')) := by
    refine Prod.ext ?_ (funext₂ fun i j => ?_)
    · rw [← hs1]
      funext i
      simp only [ownSecret, through, keySecret, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun b _ => by cases batch1Out ω₁ π b r <;> rfl
    · have := C.holds.sigma r h₁ i j
      rw [C.keyIs, hs1] at this
      simp only [C.share_zero hR, valKey_moved C.ok fun b hb => (C.moved.held b hb).1] at this
      show _ = Layer.sigma L (E x.2.1) x.2.2.1.secret (namedK E sl x π r i) j
      rw [sl.sigma_eq, C.namedK_eq hx hK hK' h₂ hl, show x.2.1 = k.2.2 by rw [hk]]
      refine Eq.trans ?_ this
      simp only [ownSecret, through, Finset.sum_apply, Pi.smul_apply]
      exact sum_congr rfl fun b _ => by cases helperHeld E sl ω₁ π b r <;> rfl
  rw [keptGap, keyShare_held, ← own, mv.1, add_sub_cancel_left]

include hk in
/-- **The key generation's link.** -/
theorem keyLinked (hg : π.born[gp]? = some r) : KeyLinked H E sl gp n π r ω₁ x := by
  have hpk : x.pk E = ((k.2.2, E k.2.2), image (E k.2.2) k.key) := by rw [hk]; rfl
  have taken : ∀ {s}, Reached H E sl ω₁ s → Later H E sl ω₁ s π → (∃ y ∈ s.takes, y.2.1.rid.run = r) →
      (∀ ω, ∀ b ∉ p.Ch, (helperHeld E sl ω π b r).isSome) ∧ ∃ l, l ∈ p.levels := fun {s} hs hl ht => by
    obtain ⟨y, hy, hr⟩ := ht
    refine ⟨fun ω b hb => ?_, y.2.1.req.level, (hs.basic.takes y.1 y.2.1 y.2.2 hy).2.1.2.2.2.1⟩
    rw [helperHeld_taken hs hl.extends ⟨y, hy, hr⟩ ω hb]
    exact helperHeld_of_holderKey hs (hr ▸ (hs.core.takes y.1 y.2.1 y.2.2 hy).2.2) ω hb
  subst hx
  refine ⟨fun s mv n' hs hl hm hn => ?_, fun s j _ _ => helperKey_pub E sl ω₁ x.1 s j r, fun s i hs hl => ?_,
    fun s i l hs hl hi hlv ht => ?_, fun l hl i => ?_, by rw [hpk, C.keyIs]⟩
  · rw [hpk]
    exact procs_of_cell hg C.reach C.shape C.cellSends s mv n' hs hl hm hn
  · obtain ⟨h1, h2⟩ := C.holder hs hl.extends i
    refine ⟨h1, fun ht k₁ k₂ pub₁ pub₂ e₁ e₂ => ?_⟩
    obtain ⟨hh, l, hlv⟩ := taken hs hl ht
    obtain ⟨p1, p2⟩ := h2 k₁ k₂ pub₁ pub₂ e₁ e₂
    refine ⟨by rw [hpk, p1], ?_⟩
    rw [p2, C.gap_eq rfl hk hK hK' (hh _) (hh _) hlv, namedK_stable x hs hl.extends ht, C.ownSecret_stable hs hl.extends ht]
  · obtain ⟨hh, -⟩ := taken hs hl ht
    rw [← heldKey_stable hs hl.extends ht, C.heldKey_sim (hh _) hlv, C.moved.key]
    funext e
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, show eK i e = sl.coords (x.2.2.2.1 i e) - valKey sl π r x.1 i e from
      funext (hK' i hi e), Key.Slots.elt, map_sub]
    simp only [Key.Slots.elt, Key.Slots.coords, LinearEquiv.symm_apply_apply]
    abel
  have hp := C.ok
  obtain ⟨⟨-, -, -, hM⟩, -, -, -, -, -, hlv, -⟩ := hp
  have hl2 : l ≤ 1024 := by have := (hlv l hl).2; omega
  have lift := fun v : Fq => Deal.lift_holds p.M l p.C' (fun _ => v) hM hl2
  have deg : ∀ v : Fq, (Deal.lift p.C' fun _ : Fin l => v).natDegree ≤ l + p.h - 1 := fun v =>
    (lift v).1.trans (by rw [Key.card_C' p C.ok]; omega)
  by_cases hb : ∃ b ∉ p.Ch, ∃ o, helperKey E sl ω₁ π b r = some o
  · obtain ⟨a, -, o, ho⟩ := hb
    have hh : ∀ b ∉ p.Ch, (helperHeld E sl x.1 π b r).isSome := fun b hb => held_of_helperKey C.reach x.1 ho hb
    refine ⟨fun e c => Deal.lift p.C' fun _ : Fin l => eK i e c, fun e c => deg _,
      fun e c b hb => (lift _).2.1 b (mem_union_left _ hb), fun s' e => ?_, fun b hb o₁ o₂ h₁ h₂ e c => ?_⟩
    · rw [C.namedK_eq rfl hK hK' hh hl, C.heldKey_sim hh hl]
      dsimp only
      rw [Key.elt_add, add_sub_cancel_left]
      exact congrArg _ (funext fun c => (lift _).2.2 s')
    · rw [(Kept.spec C.shape hb (kept_of_helperKey C.reach C.reach (Extends.refl π) ω₁ h₁)).1,
        (Kept.spec C.shape hb (kept_of_helperKey C.reach C.reach (Extends.refl π) x.1 h₂)).1, (C.moved.held b hb).2.1 l hl,
        lift_const]
      rfl
  · refine ⟨fun e c => Deal.lift p.C' fun _ : Fin l => sl.coords (namedK E sl x π r i e - heldKey E sl x.1 π r l i 0 e) c,
      fun e c => deg _, fun e c b hb => (lift _).2.1 b (mem_union_left _ hb), fun s' e => ?_,
      fun b hb' o₁ _ h₁ => absurd ⟨b, hb', o₁, h₁⟩ hb⟩
    rw [show (fun c => _) = sl.coords (namedK E sl x π r i e - heldKey E sl x.1 π r l i 0 e) from funext fun c => (lift _).2.2 s']
    exact sl.basis.equivFun.symm_apply_apply _
end Ctx
end GyreHelped.Engine.KeyLink
