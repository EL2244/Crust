import SpongeKem.ReadsCcaA
import SpongeKem.ReadsN
import Model.SK.CcaOf
import Model.AK.CcaDef
/-! The two wrappers for one challenge at the types of K, with other functions. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Dist Skel.Prog Classical E2E E2E.RO E2E.AK E2E.AK.Cca E2E.AO
open Lang (Oracle)
open Perm (worth)
variable {K : Kem1} {β β' σ : Type} (S : Dist Bytes)
abbrev CP (K : Kem1) := Prog K.CT AK.Ky

section
variable (gen : Bytes → K.EK × K.DK) (enc : K.EK → AK.Ky → K.CT × AK.Ky) (dec : K.DK → K.CT → AK.Ky) (nk cm u t : Nat) (ek : K.EK) (ct : K.CT)
def keyH (s : HSt K.toKem) (p : Party) (f : HSt K.toKem → K.EK × K.DK → CP K β) : CP K β :=
  match s.keys p with
  | some x => f s x
  | none => if nk ≤ s.nk then Prog.fail else .coin S fun z => f (s.add p (gen z)) (gen z)
noncomputable def sentH (s : HSt K.toKem) (p : Party) (r : K.CT × AK.Ky) : CP K (E2E.RO.KemA K.toKem × HSt K.toKem) :=
  if earlier u t (s.idx p) (s.cnt p) then .coin (unifT AK.Ky) fun k => .ret (.ct r.1 k, s.sent p (r.1, k, true))
  else .ret (.ct r.1 r.2, s.sent p (r.1, r.2, false))
noncomputable def stepH (k : AK.Ky) (s : HSt K.toKem) : KemQ K.toKem → CP K (E2E.RO.KemA K.toKem × HSt K.toKem)
  | .ek p => keyH S gen nk s p fun y x => .ret (.ek (if y.idx p = u then ek else x.1), y)
  | .enc p => keyH S gen nk s p fun y x => if cm ≤ y.cnt p then Prog.fail else
      if y.idx p = u ∧ y.cnt p = t then .ret (.ct ct k, y.sent p (ct, k, true))
      else .coin (unifT AK.Ky) fun m => sentH u t y p (enc (if y.idx p = u then ek else x.1) m)
  | .dec p c => keyH S gen nk s p fun y x => match y.find p c with
      | some e => .ret (.key e.2.2, y)
      | none => if y.idx p = u then .ask c fun a => .ret (.key a, y) else .ret (.key (dec x.2 c), y)
def keyC (s : KS K) (p : Party) (f : KS K → K.EK × K.DK → CP K β) : CP K β :=
  match s.1.keys p with
  | some x => f s x
  | none => if nk ≤ s.1.nk then Prog.fail else if s.2 = none ∧ s.1.nk = u then
      .coin S fun z => f (newKey s.1 p (ek, (gen z).2), some p) (ek, (gen z).2) else .coin S fun z => f (newKey s.1 p (gen z), s.2) (gen z)
def sentC (s : CS K) (y : KS K) (x : K.EK) (e : Made K) : OA K × CS K :=
  if e.p ∈ s.corrupted then (.ct x e.ct (some e), { s with k := (bump y.1 e.p, y.2) })
  else (.ct x e.ct none, { s with k := (bump y.1 e.p, y.2), shut := e :: s.shut })
noncomputable def stepC (s : CS K) : OQ K → CP K (OA K × CS K)
  | .ek p => keyC S gen nk u ek s.k p fun y x => .ret (.ek x.1, { s with k := y })
  | .enc p => keyC S gen nk u ek s.k p fun y x => if cm ≤ y.1.cnt p then Prog.fail else
      if y.2 = some p ∧ y.1.cnt p = t then .ret (.ct x.1 ct none, { s with k := (bump y.1 p, y.2), on := true })
      else .coin (unifT AK.Ky) fun m => .ret (sentC s y x.1 ⟨p, (enc x.1 m).1, m, (enc x.1 m).2⟩)
  | .dec p c => keyC S gen nk u ek s.k p fun y x =>
      if (s.on ∧ y.2 = some p ∧ c = ct) ∨ ∃ e ∈ s.shut, e.p = p ∧ e.ct = c then .ret (.ok, { s with k := y })
      else if y.2 = some p then .ask c fun k => .ret (.key k, { s with k := y }) else .ret (.key (dec x.2 c), { s with k := y })
  | .test .. => .ret (.ok, s)
  | .corruption p cs => keyC S gen nk u ek s.k p fun y x => let z := s.shut.partition fun e => e.p = p ∨ e.ct ∈ cs
      .ret (.opened x.1 x.2 z.1, { s with k := y, shut := z.2, corrupted := p :: s.corrupted })
end

section
variable (Z : Alt K)
def bH (s : HSt Z.kem.toKem) : HSt K.toKem := ⟨s.keys, s.idx, s.nk, s.cnt, s.made⟩
def bKS (s : KS Z.kem) : KS K := (⟨s.1.keys, s.1.nk, s.1.cnt, s.1.made⟩, s.2)
def bCS (s : CS Z.kem) : CS K := ⟨bKS Z s.k, s.shut.map (bM Z), s.corrupted, s.on⟩
variable {S Z} {gen : Bytes → K.EK × K.DK} (hZ : Z.gen = S.map gen) {nk cm u t : Nat} {ek : K.EK} {ct : K.CT}
  (a : K.CT → (AK.Ky → σ → Rat) → σ → Rat)
theorem worth_ite {v : β → σ → Rat} {v' : β' → σ → Rat} {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {x y x' y'} (e : c ↔ c')
    (h : worth v a x = worth v' a x') (h' : worth v a y = worth v' a y') : worth v a (@ite _ c i x y) = worth v' a (@ite _ c' i' x' y') := by
  by_cases m : c
  · rwa [if_pos m, if_pos (e.1 m)]
  · rwa [if_neg m, if_neg fun n => m (e.2 n)]
theorem worth_fail {v : β → σ → Rat} {v' : β' → σ → Rat} : worth v a Prog.fail = worth v' a Prog.fail := by
  funext s; simp only [Prog.fail, worth, E_zero_dist]
include hZ
theorem keyH_eq {v : β → σ → Rat} {v' : β' → σ → Rat} (s p) {f f'} (h : ∀ y x, worth v a (f (bH Z y) x) = worth v' a (f' (y, x))) :
    worth v a (keyH S gen nk (bH Z s) p f) = worth v' a (.coin (ensure (K := Z.kem.toKem) nk (fun _ => Z.gen) s p) f') := by
  funext w
  unfold keyH ensure
  rw [show (bH Z s).keys p = s.keys p from rfl, show (bH Z s).nk = s.nk from rfl, worth, hZ]
  cases s.keys p with
  | some x => simp only [E_pure, h]
  | none =>
    dsimp only
    split
    · simp only [Prog.fail, worth, E_zero_dist]
    · simp only [worth, E_map, ← h]; rfl
attribute [local irreducible] keyH ensure in
theorem stepH_eq (k s q v) : worth v a (stepH S gen Z.enc Z.dec nk cm u t ek ct k (bH Z s) q) =
    worth (fun y => v (bKA Z y.1, bH Z y.2)) a (ccaStep (K := Z.kem.toKem) nk cm u t ek ct k s (tKQ Z q)) := by
  cases q with
  | ek p => refine keyH_eq hZ a s p fun _ _ => ?_; rfl
  | enc p =>
    refine keyH_eq hZ a s p fun y x => ?_
    refine worth_ite a .rfl (worth_fail a) (funext fun w => ?_)
    rw [show (bH Z y).idx = y.idx from rfl, show (bH Z y).cnt = y.cnt from rfl]
    simp only [worth, lawC]
    split
    · simp only [worth, E_pure]; rfl
    · simp only [worth, RO.encM, sentH, E_bind, E_map]
      refine E_congr _ fun m => ?_
      rw [show (bH Z y).idx = y.idx from rfl, show (bH Z y).cnt = y.cnt from rfl]
      split
      · simp only [worth, E_map]; rfl
      · simp only [worth, E_pure]; rfl
  | dec p c =>
    refine keyH_eq hZ a s p fun y x => ?_
    rw [show (bH Z y).find p c = y.find p c from rfl]
    dsimp only
    cases y.find p c with
    | some e => rfl
    | none => exact worth_ite a .rfl (by rfl) (by rfl)
theorem keyC_eq {v : β → σ → Rat} {v' : β' → σ → Rat} (s p) {f f'} (h : ∀ y x, worth v a (f (bKS Z y) x) = worth v' a (f' (y, x))) :
    worth v a (keyC S gen nk u ek (bKS Z s) p f) = worth v' a (.coin (keyAt (K := Z.kem) (Z.gen.map fun x => (ek, x.2)) nk u s p) f') := by
  funext w
  unfold keyC keyAt
  rw [show (bKS Z s).1.keys p = s.1.keys p from rfl, show (bKS Z s).1.nk = s.1.nk from rfl, show (bKS Z s).2 = s.2 from rfl, worth]
  cases s.1.keys p with
  | some x => simp only [E_pure, h]
  | none =>
    dsimp only
    split
    · simp only [Prog.fail, worth, E_zero_dist]
    · split <;> (simp only [worth, hZ, E_map, ← h]; rfl)
attribute [local irreducible] keyC keyAt in
theorem stepC_eq (s q v) : worth v a (stepC S gen Z.enc Z.dec nk cm u t ek ct (bCS Z s) q) =
    worth (fun y => v (bOA Z y.1, bCS Z y.2)) a (serve (K := Z.kem) nk cm u t ek ct s (tOQ Z q)) := by
  cases q with
  | ek p => refine keyC_eq hZ a s.k p fun _ _ => ?_; rfl
  | test c k => rfl
  | enc p =>
    refine keyC_eq hZ a s.k p fun y x => ?_
    refine worth_ite a .rfl (worth_fail a) (worth_ite a .rfl (by rfl) ?_)
    by_cases e : p ∈ s.corrupted
    · simp only [worth, sentC, bCS, e, if_true]; rfl
    · simp only [worth, sentC, bCS, e, if_false]; rfl
  | dec p c =>
    refine keyC_eq hZ a s.k p fun y x => ?_
    refine worth_ite a (or_congr_right ?_) (by rfl) (worth_ite a .rfl (by rfl) (by rfl))
    exact ⟨fun ⟨_, m, e⟩ => by obtain ⟨z, n, rfl⟩ := List.mem_map.1 m; exact ⟨z, n, e⟩, fun ⟨z, m, e⟩ => ⟨_, List.mem_map_of_mem m, e⟩⟩
  | corruption p cs =>
    refine keyC_eq hZ a s.k p fun y x => ?_
    simp only [worth, bCS, bOA, List.partition_eq_filter_filter, List.filter_map]; rfl
end

/-- The value of F takes 250 points at most. -/
def Short {γ : Type} (F : Oracle → γ) : Prop := ∃ P : Orc γ, P.Budget (fun _ => 1) 250 ∧ ∀ O, Gives O P (F O)
theorem Short.rd {γ Q A : Type} {F : Oracle → γ} (h : Short F) {m : β → Nat} {j : Nat} {f : Oracle → γ → Prog Q A β} (k : ∀ x, Rd nil m j (f · x)) :
    Rd nil m (j + 250) fun O => f O (F O) := h.elim fun _ x => .peek x.1 x.2 k
variable {gen : Oracle → Bytes → K.EK × K.DK} {enc : Oracle → K.EK → AK.Ky → K.CT × AK.Ky} {dec : Oracle → K.DK → K.CT → AK.Ky}
  (hg : ∀ z, Short (gen · z)) (he : ∀ e m, Short (enc · e m)) (hd : ∀ d c, Short (dec · d c)) {nk cm u t j : Nat} {ek : K.EK} {ct : K.CT}
include hg
theorem keyH_rd {m : β → Nat} (s p) {f : Oracle → _ → _ → CP K β} (h : ∀ y x, Rd nil m (j + 250 * (nk - y.nk)) (f · y x)) :
    Rd nil m (j + 250 * (nk - s.nk)) fun O => keyH S (gen O) nk s p (f O) := by
  unfold keyH
  split
  · exact h ..
  · split
    · exact .fail
    · exact .coin _ fun z _ => .more ((hg z).rd (j := j + 250 * (nk - (s.nk + 1))) (f := fun O x => f O (s.add p x) x) fun x => h (s.add p x) x) (by omega)
theorem keyC_rd {m : β → Nat} (s p) {f : Oracle → _ → _ → CP K β} (h : ∀ y x, Rd nil m (j + 250 * (nk - y.1.nk)) (f · y x)) :
    Rd nil m (j + 250 * (nk - s.1.nk)) fun O => keyC S (gen O) nk u ek s p (f O) := by
  unfold keyC
  split
  · exact h ..
  · split
    · exact .fail
    · refine .ite (.coin _ fun z _ => ?_) (.coin _ fun z _ => ?_)
      · exact .more ((hg z).rd (j := j + 250 * (nk - (s.1.nk + 1))) (f := fun O x => f O (newKey s.1 p (ek, x.2), some p) (ek, x.2)) fun x =>
          h (newKey s.1 p (ek, x.2), some p) (ek, x.2)) (by omega)
      · exact .more ((hg z).rd (j := j + 250 * (nk - (s.1.nk + 1))) (f := fun O x => f O (newKey s.1 p x, s.2) x) fun x =>
          h (newKey s.1 p x, s.2) x) (by omega)
include he hd
attribute [local irreducible] keyH keyC
theorem stepH_rd (k s q) : Rd nil (fun y => 250 * (nk - y.2.nk)) (250 * (match q with | .ek _ => 0 | _ => 1) + 250 * (nk - s.nk))
    fun O => stepH S (gen O) (enc O) (dec O) nk cm u t ek ct k s q := by
  have l := fun n => Nat.le_add_left n (250 * 1)
  have e := fun n => Nat.le_of_eq (Nat.add_comm n 250)
  cases q <;> refine keyH_rd S hg s _ fun y x => ?_
  · exact .ret _ (Nat.le_add_left ..)
  · next p =>
    refine .ite .fail (.ite (.ret _ (l _)) (.coin _ fun m _ => .more ((he _ m).rd (f := fun _ => sentH u t y p) fun r => ?_) (e _)))
    exact .ite (.coin _ fun _ _ => .ret _ (Nat.le_refl _)) (.ret _ (Nat.le_refl _))
  · next p c =>
    dsimp only
    cases y.find p c with
    | some z => exact .ret _ (l _)
    | none =>
      refine .ite (.ask (c := nil) c fun _ => .ret _ (l _)) (.more ((hd x.2 c).rd (f := fun _ z => .ret (KemA.key z, y)) fun _ => ?_) (e _))
      exact .ret _ (Nat.le_refl _)
theorem stepC_rd (s q) : Rd nil (fun y => 250 * (nk - y.2.k.1.nk)) (250 * OQ.isUse q + 250 * (nk - s.k.1.nk))
    fun O => stepC S (gen O) (enc O) (dec O) nk cm u t ek ct s q := by
  have l := fun n => Nat.le_add_left n (250 * 1)
  have e := fun n => Nat.le_of_eq (Nat.add_comm n 250)
  cases q <;> first | refine keyC_rd S hg s.k _ fun y x => ?_ | exact .ret _ (Nat.le_add_left ..)
  · exact .ret _ (Nat.le_add_left ..)
  · next p =>
    refine .ite .fail (.ite (.ret _ (l _)) (.coin _ fun m _ => .more ((he _ m).rd (f := fun _ r => .ret (sentC s y x.1 ⟨p, r.1, m, r.2⟩))
      fun r => .ret _ ?_) (e _)))
    unfold sentC; split <;> exact Nat.le_refl _
  · next p c =>
    refine .ite (.ret _ (l _)) (.ite (.ask (c := nil) c fun _ => .ret _ (l _))
      (.more ((hd x.2 c).rd (f := fun _ z => .ret (OA.key z, { s with k := y })) fun _ => ?_) (e _)))
    exact .ret _ (Nat.le_refl _)
  · exact .ret _ (l _)
end Threshold.Moulin.Ora
