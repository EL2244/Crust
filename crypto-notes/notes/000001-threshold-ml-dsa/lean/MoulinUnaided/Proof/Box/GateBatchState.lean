import MoulinUnaided.Proof.Box.GateBatchRun
open Common Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {P : Finset (Party G)} {key : StoredShare} {nb : ℕ} {h : Party G} {o : Batch (Sh G)}

section
variable (row : Proof.Row) (A : Mat) (z : Batch Fp) (b : Fin 8 → Drawn) (d : Fin 8 → Fin 4 → Pair)
def shiftW (i : Tn) : Fin 256 → Fin 3 → Fp :=
  (z.attempts i).elim 0 fun y => maskW y (pack (enc' 14 (Common.image A (boxTries row z b d i.1 i.2).y)))
def ruled (m : KeyVec Fp) (u : Tn → Fin 256 → Fin 3 → Fp) (k : Tn → Keys) (i : Tn) (y : Attempt Fp) : Attempt Fp :=
  y.plus row m (Proof.slice (b i.1).1.nonce i.2) ((b i.1).2 i.2).1.gn ((b i.1).2 i.2).2 (shiftW row A z b d i - u i) (k i)
variable {z} {i : Tn} {y : Attempt Fp}
theorem third_ruled (hI : Inverts) (hy : z.attempts i = some y) (m u k) : (ruled row A z b d m u k i y).third row A (d i.1 i.2) =
    ⟨flat (u i), (boxTries row z b d i.1 i.2).e, modq (boxTries row z b d i.1 i.2).y.1⟩ := by
  simp only [ruled, shiftW, boxTries, boxTry, hy, Option.elim_some]
  exact third_plus y A (u i) hI row m _ _ _ _ _
end
theorem entered_lead (hI : Inverts) (K : Known) (n : Noise) (run : Run G) (z : Batch Fp) (A : Mat) (ks : Vec 5 Fq) (b d)
    (u : Tn → Fin 256 → Fin 3 → Fp) (hτ : ∀ i y, z.attempts i = some y → K.τ i = boxTries K.row z b d i.1 i.2)
    (hn : ∀ i y, z.attempts i = some y →
      K.note i = ⟨flat fun g => (y.digit g).tie - u i g - (y.digit g).mask, y.test.tie, 0, 0, 0⟩) :
    K.member n run ⟨[], .entered z.entry.key ⟨A, ks, fun i => ((z.attempts i).map fun (y : Attempt Fp) =>
      ({ y with digit := fun g => { y.digit g with mask := -u i g } } : Attempt Fp)).map fun y => ⟨y, 0⟩⟩⟩ =
    ⟨[], .entered (z.entry.plus K.masks n.β).key ⟨A, ks + modq K.s.1, fun i => ((z.attempts i).map
      (ruled K.row A z b d K.masks.v u (fun i => (n.try i).1) i)).map fun y => ⟨y, (y.third K.row A (d i.1 i.2)).y1⟩⟩⟩ := by
  refine congrArg (fun v => PartyRun.mk [] (.entered _ ⟨A, _, v⟩)) (funext fun i => ?_)
  dsimp only
  cases hy : z.attempts i with
  | none => rfl
  | some y =>
    simp only [Option.map_some]
    rw [ready_plus y A (u i) K n i _ (hn i y hy), third_ruled _ _ _ _ hI hy, ruled, shiftW, hy, Known.packed, hτ i y hy]
    rfl

variable (b : Fin 8 → Drawn) (d : Fin 8 → Fin 4 → Pair) (π : Pads G) (dth : Party G → Tn → Pair) (x : OwnB)
theorem holder_batch (hk : key.of < D.2.length) {r : ℕ} (hr : r < D.1.s.runs.length) (i : ℕ) :
    let D' := (bothBatch O D P key nb h o b d π dth x).2
    (D'.holder i).s = (D.holder i).s ∧ (D'.holder i).shown = (D.holder i).shown ∧
      ∀ t, (D'.holder i).tries.get (blockNo r t) t.2 = (D.holder i).tries.get (blockNo r t) t.2 := by
  intro D'
  by_cases hi : i = key.of
  · subst hi
    rw [show D'.holder key.of = _ from holder_set hk _]
    refine ⟨rfl, rfl, fun t => ?_⟩
    rw [Attempts.get, Attempts.get, addBlocks, List.lookup_append, lookup_none (L := blocksOf ..), Option.or_none]
    intro y hy
    obtain ⟨j, -, rfl⟩ := mem_blocksOf.1 hy
    have := t.1.2
    simp only [blockNo]
    omega
  · rw [show D'.holder i = D.holder i from holder_ne (m' := D.1) hi _]
    exact ⟨rfl, rfl, fun _ => rfl⟩
theorem grows_batch (f : D.Facts O) (hk : key.of < D.2.length) (n : Noises G) (y : Rest) :
    Grows O D n (bothBatch O D P key nb h o b d π dth x).2 (setRest n D.1.s.runs.length y) (.batch P key) where
  runs := rfl
  member _ hr := update_of_ne hr _ _
  waves := rfl
  held _ _ := rfl
  started := started_lt f
  known r u hu := by
    obtain ⟨h1, h2, h3⟩ := holder_batch (O := O) (P := P) (nb := nb) (h := h) (o := o) b d π dth x hk (lt_of_run hu) u.of
    exact known_ext h1 h2 h3 (setRest_tk _ _) (update_of_ne (lt_of_run hu).ne _ _) (update_of_ne (lt_of_run hu).ne _ _)
  rest _ hr := setRest_ne _ hr _
theorem lookup_blocksOf {n : ℕ} {c : Fin n → Prop} [DecidablePred c] {no : Fin n → ℕ} {τ : Fin n → Fin 4 → Proof.Box.Attempt}
    (hi : Injective no) {j : Fin n} (hj : c j) : (blocksOf c no τ).lookup (no j) = some (τ j) :=
  lookup_of_mem (mem_blocksOf.2 ⟨j, hj, rfl⟩) fun y hy => by
    obtain ⟨i, -, e⟩ := mem_blocksOf.1 hy
    obtain rfl : j = i := hi (congrArg Prod.fst e)
    exact congrArg Prod.snd e
theorem try_batch (f : D.Facts O) (hk : key.of < D.2.length) {i : Tn} (hi : i.1.val < nb) :
    (bothBatch O D P key nb h o b d π dth x).2.try key.of D.1.s.runs.length i =
      boxTries (G.cls key.home).row (o.map (stand P h)) b d i.1 i.2 := by
  obtain ⟨-, -, -, -, k1, -⟩ := f.keys _ (holder_mem D hk)
  rw [Duo.try, show (bothBatch O D P key nb h o b d π dth x).2.holder key.of = _ from holder_set hk _, Attempts.get, addBlocks,
    List.lookup_append, lookup_none fun y hy => by have := k1 y hy; unfold blockNo; omega, Option.none_or]
  exact congrArg (fun v : Option (Fin 4 → Proof.Box.Attempt) => (v.map (· i.2)).getD _)
    (lookup_blocksOf (c := fun j : Fin 8 => j.val < nb) (j := i.1) (blockNo_injective _) hi)
theorem known_batch (hk : key.of < D.2.length) (n n' : Noises G) (hn : (nth n' key.of).1 = (nth n key.of).1) :
    let K := (bothBatch O D P key nb h o b d π dth x).2.known O n' D.1.s.runs.length (.batch P key)
    K.s = (D.holder key.of).s ∧ K.masks = whole (G.cls key.home).row (D.holder key.of).s (nth n key.of).1 - x.1 ∧
    ∀ i y, (o.map (stand P h)).attempts i = some y →
      K.note i = ⟨flat fun g => (y.digit g).tie - x.2 i g - (y.digit g).mask, y.test.tie, 0, 0, 0⟩ := by
  intro K
  have h1 : K.s = (D.holder key.of).s := congrArg (·.s) (holder_set hk _)
  have h2 : K.t = _ := update_self _ _ _
  have h3 : K.tk = (nth n key.of).1 := hn
  refine ⟨h1, by rw [Known.masks, Known.key, h1, h2, h3]; rfl, fun i y hy => ?_⟩
  refine (congrFun (update_self _ _ _) i).trans ?_
  rw [hy]
  rfl
end MoulinUnaided.Box.Gate
