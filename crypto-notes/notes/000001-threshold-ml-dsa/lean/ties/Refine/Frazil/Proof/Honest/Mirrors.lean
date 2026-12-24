import Refine.Frazil.Proof.Honest.Each
import Refine.Frazil.Proof.Keygen.Engine
import Fips204.Proof.Ntt
/-! # The holders mirror the run in the clear -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Keygen Script
open Refine.SeedEngine hiding Fp pointP resP
open frazil.profile (Profile)
open seed_engine (Abort)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open seed_engine.program (Wire)
open seed_engine.store (Data)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp pointP resP)

namespace Mirror
variable {p : Profile}
theorem lt_of {j : ℕ} (h : j ∈ members (everyone p)) : j < p.n.val := members_all h
theorem mem_of (row : Listed p) {j : ℕ} (h : j < p.n.val) : j ∈ members (everyone p) :=
  mem_members.2 ⟨by have := row.sizes; omega, by simp [everyone, h]⟩
theorem atP_const (c : Fp) : AtP p (fun _ => c) c := Shares.const ..
theorem atP_get {y v} (h : OverP p y v) (i : ℕ) : AtP p (fun j => (y j)[i]!) v[i]! := h.get (Shares.local _ _ _ _) (atP_const _) i
theorem node_local : Local (AtNode p) (everyone p) := fun _ _ _ e h =>
  ⟨Shares.congr h.1 (fun j hj => by rw [e j hj]) rfl, Shares.congr h.2 (fun j hj => by rw [e j hj]) rfl⟩
theorem node_get {y v} (h : Each (AtNode p) (everyone p) y v) (i : ℕ) : AtNode p (fun j => (y j)[i]!) v[i]! :=
  h.get node_local ⟨atP_const _, atP_const _⟩ i
theorem overP_const (v : List Fp) : OverP p (fun _ => v) v := by
  simpa [OverP] using Each.ofList (ρ := AtP p) (S := everyone p) v (f := fun x _ => x) (g := id) fun x _ => atP_const x

/-! ## Comparisons -/
abbrev Rows (p : Profile) := Each (Each (AtNode p) (everyone p)) (everyone p)
def AtForm (p : Profile) (y : ℕ → Fp × Fp × Fp) (v : Fp × Fp × Fp) : Prop := AtP p (y · |>.1) v.1 ∧ AtP p (y · |>.2.1) v.2.1 ∧ AtP p (y · |>.2.2) v.2.2
theorem leaves_each {x X} (h : OverP p x X) (w y : ℕ) : Each (AtNode p) (everyone p) (fun j => leaves w (x j) y) (leaves w X y) := by
  refine Each.ofList (List.range w) (f := fun i j => if y.testBit i then (1 - (x j)[i]!, (x j)[i]!) else (0, 1 - (x j)[i]!)) fun i _ => ?_
  have a := atP_get h i
  have b : AtP p (fun j => 1 - (x j)[i]!) (1 - X[i]!) := (atP_const 1).sub a
  split
  · exact ⟨b, a⟩
  · exact ⟨atP_const 0, b⟩
theorem forms_each {v V} (h : Each (AtNode p) (everyone p) v V) : Each (AtForm p) (everyone p) (fun j => formsOf (v j)) (formsOf V) := by
  refine Each.congr (Each.flatMap (List.range (V.length / 2)) (f := fun i j => ((v j)[2 * i + 1]!.2, (v j)[2 * i]!.1, (v j)[2 * i + 1]!.1) ::
    if i = 0 then [] else [((v j)[2 * i + 1]!.2, (v j)[2 * i]!.2, 0)]) fun i _ => ?_) fun j hj => by rw [formsOf, h.length hj]
  have lo := node_get h (2 * i)
  have hi := node_get h (2 * i + 1)
  refine Each.cons ⟨hi.2, lo.1, hi.1⟩ ?_
  split
  · exact Each.nil
  · exact Each.single ⟨hi.2, lo.2, atP_const 0⟩
theorem joined_each {v V k K} (h : Each (AtNode p) (everyone p) v V) (hk : OverP p k K) :
    Each (AtNode p) (everyone p) (fun j => joinedOf (v j) (k j)) (joinedOf V K) := by
  refine Each.congr (Each.ofList (List.range ((V.length + 1) / 2)) (f := fun i j => if 2 * i + 1 = V.length then (v j)[2 * i]! else
    if i = 0 then ((k j)[0]!, 0) else ((k j)[2 * i - 1]!, (k j)[2 * i]!)) fun i _ => ?_) fun j hj => by rw [joinedOf, h.length hj]
  split
  · exact node_get h _
  · split
    · exact ⟨atP_get hk _, atP_const 0⟩
    · exact ⟨atP_get hk _, atP_get hk _⟩
/-- Levels of one width whose rows are shared. -/
def Levels (p : Profile) (T : ℕ → Level) (U : Level) : Prop := (∀ j < p.n.val, (T j).width = U.width) ∧ Rows p (T · |>.rows) U.rows
theorem Levels.add {T U x X} (h : Levels p T U) (hx : OverP p x X) (y : ℕ) : Levels p (fun j => (T j).add (x j) y) (U.add X y) :=
  ⟨h.1, (h.2.append (Each.single (leaves_each hx U.width y))).congr fun j hj => by simp only [Level.add, h.1 j (lt_of hj)]⟩
theorem Levels.forms {T U} (h : Levels p T U) : Each (AtForm p) (everyone p) (fun j => (T j).forms) U.forms :=
  h.2.bind fun _ _ => forms_each
theorem Levels.take {T U k K} (h : Levels p T U) (hk : OverP p k K) : Levels p (fun j => (T j).take (k j)) (U.take K) :=
  ⟨fun j hj => by simp only [Level.take, h.1 j hj],
    (h.2.mapIdx (f := fun j c row => joinedOf row ((k j).drop (c * products U.width))) fun _ _ _ hx => joined_each hx (hk.drop _)).congr
      fun j hj => by simp only [Level.take, h.1 j (lt_of hj)]⟩
theorem Levels.fold {ι : Type} (l : List ι) {f : ℕ → Level → ι → Level} {g : Level → ι → Level}
    (hf : ∀ i T U, Levels p T U → Levels p (fun j => f j (T j) i) (g U i)) : ∀ {T U}, Levels p T U →
    Levels p (fun j => l.foldl (f j) (T j)) (l.foldl g U) := by
  induction l with
  | nil => exact id
  | cons i l ih => exact fun h => ih (hf i _ _ h)

/-! ## Gifts -/
def Gift (p : Profile) (x : ℕ → Wire × Data) (g : Wire × Data) : Prop := (∀ j < p.n.val, (x j).1 = g.1) ∧
  OverP p (fun j => Keygen.residues (wideIn (some (x j).2))) (Keygen.residues (wideIn (some g.2))) ∧
  OverQ p (fun j => (residuesIn (some (x j).2)).map (·.val)) ((residuesIn (some g.2)).map (·.val))
theorem read_large (w : Wire) (l : List Fp) : Keygen.residues (wideIn (some (large w l).2)) = if l.length ≤ Usize.max then l else [] := by
  simp only [large, wideIn, Script.vec, List.length_map]
  split
  · rw [alloc.vec.Vec.from_val, Keygen.residues, List.map_map]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    have : x.val < 2 ^ 64 := (ZMod.val_lt x).trans (by norm_num [P, q])
    show ((x.val % 2 ^ 64 : ℕ) : Fp) = x
    rw [Nat.mod_eq_of_lt this, ZMod.natCast_zmod_val]
  · rfl
theorem read_small (w : Wire) (l : List Fq) : (residuesIn (some (small w l).2)).map (fun x => (x.val : Fq)) = if l.length ≤ Usize.max then l else [] := by
  simp only [small, residuesIn, Script.vec, List.length_map]
  split
  · rw [alloc.vec.Vec.from_val, List.map_map]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    have : x.val < 2 ^ 32 := (ZMod.val_lt x).trans (by norm_num [q])
    show ((x.val % 2 ^ 32 : ℕ) : Fq) = x
    rw [Nat.mod_eq_of_lt this, ZMod.natCast_zmod_val]
  · rfl
theorem capped {α : Type} {ρ : (ℕ → α) → α → Prop} {S y v} (h : Each ρ S y v) :
    Each ρ S (fun j => if (y j).length ≤ Usize.max then y j else []) (if v.length ≤ Usize.max then v else []) := by
  split
  · exact h.congr fun j hj => by rw [if_pos (by rwa [h.length hj])]
  · exact Each.nil.congr fun j hj => by rw [if_neg (by rwa [h.length hj])]
theorem gift_large {y v} (h : OverP p y v) (w : Wire) : Gift p (fun j => large w (y j)) (large w v) :=
  ⟨fun _ _ => rfl, by simp only [read_large]; exact capped h, Each.nil⟩
theorem gift_small {y v} (h : OverQ p y v) (w : Wire) : Gift p (fun j => small w (y j)) (small w v) :=
  ⟨fun _ _ => rfl, Each.nil, by simp only [read_small]; exact capped h⟩
theorem at_give (r : Run) (x : Wire × Data) (w : Wire) : (give r x).store.points.val[w.val]? =
    if x.1.val = w.val ∧ x.1.val < r.store.points.val.length then some x.2 else r.store.points.val[w.val]? := by
  simp only [give]
  rw [Keygen.Proof.vec_val (by simpa using r.store.points.property), List.getElem?_set]
  split <;> split <;> simp_all
theorem clear_congr {r r' c} (h : Clear p r c) (e : ∀ j < p.n.val, r j = r' j) : Clear p r' c :=
  ⟨fun j hj => e j hj ▸ h.view j hj, fun w => (h.large w).congr fun j hj => by rw [e j (lt_of hj)],
    fun w => (h.small w).congr fun j hj => by rw [e j (lt_of hj)]⟩
theorem clear_give {r c x g} (h : Clear p r c) (hx : Gift p x g) : Clear p (fun j => give (r j) (x j)) (give c g) := by
  have len : ∀ (r : Run) x, (give r x).store.points.val.length = r.store.points.val.length := fun r x => by
    simp only [give]; rw [Keygen.Proof.vec_val (by simpa using r.store.points.property), List.length_set]
  refine ⟨fun j hj => ⟨(h.view j hj).1, (h.view j hj).2.1, by rw [len, len, (h.view j hj).2.2]⟩, fun w => ?_, fun w => ?_⟩
  · simp only [points, at_give]
    split
    · exact hx.2.1.congr fun j hj => by rw [if_pos (by rwa [hx.1 j (lt_of hj), (h.view j (lt_of hj)).2.2])]
    · exact (h.large w).congr fun j hj => by rw [if_neg (by rwa [hx.1 j (lt_of hj), (h.view j (lt_of hj)).2.2])]; rfl
  · simp only [smalls, at_give]
    split
    · exact hx.2.2.congr fun j hj => by rw [if_pos (by rwa [hx.1 j (lt_of hj), (h.view j (lt_of hj)).2.2])]
    · exact (h.small w).congr fun j hj => by rw [if_neg (by rwa [hx.1 j (lt_of hj), (h.view j (lt_of hj)).2.2])]; rfl
theorem clear_fold (row : Listed p) {x g} (hx : Each (Gift p) (everyone p) x g) {r c} (h : Clear p r c) :
    Clear p (fun j => (x j).foldl give (r j)) (g.foldl give c) := by
  obtain ⟨cols, a, e⟩ := hx
  refine clear_congr (r := fun j => (cols.map (· j)).foldl give (r j)) ?_ fun j hj => by rw [e j (mem_of row hj)]
  clear e
  induction a generalizing r c with
  | nil => exact h
  | cons a _ ih => exact ih (clear_give h a)
theorem pieces_each {α : Type} {ρ : (ℕ → α) → α → Prop} {y v} (h : Each ρ (everyone p) y v) (n : ℕ) (parts : List (Wire × seed_engine.program.Public))
    {f : Wire → List α → Wire × Data} (hf : ∀ w y v, Each ρ (everyone p) y v → Gift p (fun j => f w (y j)) (f w v)) :
    Each (Gift p) (everyone p) (fun j => (inPieces p n parts (y j)).map fun x => f x.1 x.2) ((inPieces p n parts v).map fun x => f x.1 x.2) := by
  simp only [inPieces, List.mapIdx_eq_zipIdx_map, List.map_map]
  exact Each.ofList parts.zipIdx fun i _ => hf _ _ _ ((h.drop _).take _)

/-! ## Values -/
abbrev Out := Except Abort (Held × List (Wire × Data))
def Both (p : Profile) (x : ℕ → Out) : Out → Prop
  | .error e => ∀ j < p.n.val, x j = .error e
  | .ok y => ∃ h g, (∀ j < p.n.val, x j = .ok (h j, g j)) ∧ Keeping p h y.1 ∧ Each (Gift p) (everyone p) g y.2
theorem both_ok {h H g G} (a : Keeping p h H) (b : Each (Gift p) (everyone p) g G) : Both p (fun j => .ok (h j, g j)) (.ok (H, G)) :=
  ⟨h, g, fun _ _ => rfl, a, b⟩
theorem both_need {h H g G} (c : Prop) (a : Keeping p h H) (b : Each (Gift p) (everyone p) g G) :
    Both p (fun j => need c (h j, g j)) (need c (H, G)) := by
  unfold need; split
  · exact both_ok a b
  · exact fun _ _ => rfl
theorem Both.congr {x x' X} (h : Both p x X) (e : ∀ j < p.n.val, x j = x' j) : Both p x' X := by
  cases X with
  | error _ => exact fun j hj => (e j hj).symm.trans (h j hj)
  | ok y => obtain ⟨a, b, c, d⟩ := h; exact ⟨a, b, fun j hj => (e j hj).symm.trans (c j hj), d⟩
theorem number_at {y v} (h : OverP p y v) : AtP p (fun j => numberOf (y j)) (numberOf v) :=
  (h.mapIdx (τ := AtP p) (f := fun _ b x => x * 2 ^ b) (g := fun b x => x * 2 ^ b) fun _ _ _ hx => hx.mul_right _).sum
theorem mask_each {y v} (h : OverP p y v) (i n : ℕ) : OverP p (fun j => maskBits (y j) i n) (maskBits v i n) :=
  ((h.drop _).take _).append ((h.drop _).take _)
theorem image_eq (A : Vector (Vector Fips204.Rq 5) 6) (s : ℕ → Fq) : Keygen.image A s = List.ofFn fun i : Fin (6 * 256) =>
    (Fips204.toMat A).app (fun k => s k.val) i + s (1280 + i.val) := by
  refine List.ext_getElem (by rw [Keygen.image, List.length_map, List.length_range, List.length_ofFn]) fun i h1 h2 => ?_
  have hi : i < 6 * 256 := by rwa [List.length_ofFn] at h2
  have := congrFun (Fips204.applied A (polys 5 s)) ⟨i, hi⟩
  simp only [Keygen.image, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine congrArg (· + _) ?_
  rw [getElem!_pos _ (i / 256) (by omega), getElem!_pos (cont := Vector _ 256) _ (i % 256) (Nat.mod_lt _ (by norm_num))]
  refine this.trans ?_
  have e : Fips204.flat (polys 5 s) = fun k => s k.val := funext fun k => by
    simp only [Fips204.flat, polys, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod]
  rw [e, Common.Mat.app]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) ?_
  rw [← Fips204.intt_get]
  funext k
  simp only [Fips204.toMat, Fin.getElem_fin, Vector.get_eq_getElem]
theorem image_each (A : Vector (Vector Fips204.Rq 5) 6) {s : ℕ → ℕ → Fq} {v : ℕ → Fq}
    (h : ∀ i, Shares pointQ 0 p.f.val (everyone p) (s · i) (v i)) : OverQ p (fun j => Keygen.image A (s j)) (Keygen.image A v) := by
  simp only [image_eq, List.ofFn_eq_map]
  refine Each.ofList _ fun i _ => Shares.add ?_ (h _)
  exact Shares.sum _ fun a _ => Shares.sum _ fun b _ => (h _).mul_left _

theorem values_same {σ : ℕ → Source} {τ : Source} {l r c h H} (C : Clear p r c) (K : Keeping p h H) (d : ℕ)
    (pub : ∀ j, (r j).store.publics = c.store.publics) (op : ∀ j, (h j).opened = H.opened)
    (m2 : d = 2 → ∀ i, AtP p (fun j => (σ j).overM P 0 ((σ j).moving i)) (τ.overM P 0 (τ.moving i)))
    (m14 : d = 14 → ∀ i, Shares pointQ 0 p.f.val (everyone p) (fun j => (σ j).overQ 0 ((σ j).moving i)) (τ.overQ 0 (τ.moving i))) :
    Both p (fun j => values (σ j) p l (r j) (h j) d) (values τ p l c H d) := by
  have sh : ∀ j, shown (r j) = shown c := fun j => by funext u; rw [shown, shown, pub j]
  have L : Levels p (h · |>.level) H.level := ⟨fun j hj => (K.view j hj).2, K.rows⟩
  have keep : ∀ {o b B T U}, OverP p b B → Levels p T U → Keeping p (fun j => ⟨o, b j, T j⟩) ⟨o, B, U⟩ :=
    fun a b => ⟨fun j hj => ⟨rfl, b.1 j hj⟩, a, b.2⟩
  unfold values
  split <;> (try simp only [sh, pub, op])
  · have b : OverP p (fun j => bitPoints (points (r j) l.bits.1) (shown c l.bits.2)) (bitPoints (points c l.bits.1) (shown c l.bits.2)) :=
      (C.large _).zipWith _ fun _ _ _ a => ((a.mul_right _).add (atP_const 1)).mul_right _
    exact both_need _ (keep b (Levels.fold _ (fun i _ _ a => a.add (b.drop _) 460) L)) Each.nil
  · have y : OverP p (fun j => l.trits.val.flatMap fun x => tritPoints (points (r j) x.1) (points (r j) x.2.1) (shown c x.2.2))
        (l.trits.val.flatMap fun x => tritPoints (points c x.1) (points c x.2.1) (shown c x.2.2)) :=
      Each.flatMap _ fun x _ => Each.ofList _ fun i _ =>
        (((atP_get (C.large _) i).mul_right _).sub ((atP_get (C.large _) i).mul_right _)).mul_right _
    have s : OverP p (fun j => coefficients _) (coefficients _) := Each.ofList _ fun i _ => ((atP_get y i).mul_left 3).add (atP_get y _)
    have w : OverP p (fun j => weighted _) (weighted _) := s.mapIdx (f := fun _ i x => x * if i < 1280 then 1 else 12)
      (g := fun i x => x * if i < 1280 then 1 else 12) fun _ _ _ a => a.mul_right _
    have e := s.mapIdx (τ := AtP p) (f := fun j i x => x + (σ j).overM P 0 ((σ j).moving i)) (g := fun i x => x + τ.overM P 0 (τ.moving i))
      fun i _ _ a => a.add (m2 rfl i)
    exact both_need _ K ((pieces_each e 2816 l.moved.val fun w _ _ a => gift_large a w).append
      (.cons (gift_large w _) (.cons (gift_large s _) (.single (gift_large (overP_const _) _)))))
  · exact both_ok (keep K.bits L) (.cons (gift_large ((Each.cons (atP_const 0) (C.large _).tail).append (overP_const _)) _)
      (.single (gift_large (overP_const _) _)))
  · generalize Keygen.chosen _ = x
    rcases x with _ | ⟨i, j⟩
    · exact fun _ _ => rfl
    · exact both_ok (keep ((K.bits.append (mask_each K.bits _ _)).append (mask_each K.bits _ _)) L) (.single (gift_large
        (.cons ((atP_get (C.large _) 0).add (number_at (mask_each K.bits _ _))) (.single ((atP_get (C.large _) 0).add (number_at (mask_each K.bits _ _))))) _))
  · exact both_ok (keep K.bits (Levels.fold _ (fun i _ _ a => (a.add (K.bits.drop _) _).add (K.bits.drop _) _)
      (T := fun _ => ⟨49, []⟩) ⟨fun _ _ => rfl, Each.nil⟩)) Each.nil
  · exact both_ok K (Each.ofList _ fun i _ => gift_large (.single (((atP_get (C.large _) _).sub (atP_get (C.large _) _)).add (atP_const _))) _)
  · exact both_need _ K Each.nil
  · generalize Fips204.expandA _ _ _ _ = x
    rcases x with _ | A
    · exact fun _ _ => rfl
    · exact both_ok K (pieces_each (image_each _ fun i => (Shares.const _ _ _ _ _).sub (m14 rfl i)) 1536 l.t.val fun w _ _ a => gift_small a w)
  · exact both_ok K Each.nil
theorem values_both {σ : ℕ → Source} {τ : Source} {l r c h H} (C : Clear p r c) (K : Keeping p h H) (d : ℕ)
    (m2 : d = 2 → ∀ i, AtP p (fun j => (σ j).overM P 0 ((σ j).moving i)) (τ.overM P 0 (τ.moving i)))
    (m14 : d = 14 → ∀ i, Shares pointQ 0 p.f.val (everyone p) (fun j => (σ j).overQ 0 ((σ j).moving i)) (τ.overQ 0 (τ.moving i))) :
    Both p (fun j => values (σ j) p l (r j) (h j) d) (values τ p l c H d) := by
  have er : ∀ j < p.n.val, ({ r j with store.publics := c.store.publics } : Run) = r j := fun j hj => by rw [← (C.view j hj).1]
  have eh : ∀ j < p.n.val, ({ h j with opened := H.opened } : Held) = h j := fun j hj => by rw [← (K.view j hj).1]
  exact (values_same (r := fun j => { r j with store.publics := c.store.publics }) (h := fun j => { h j with opened := H.opened })
    (clear_congr C fun j hj => (er j hj).symm) ⟨fun j hj => ⟨rfl, (K.view j hj).2⟩, K.bits, K.rows⟩ d (fun _ => rfl) (fun _ => rfl) m2 m14).congr
    fun j hj => by rw [er j hj, eh j hj]

/-- At the point 0 a form on all seeds is the sum of the pieces. -/
theorem form_zero {R : Type} [CommRing R] {all k} (D : Dealt all k) (σ : Source) (hσ : σ.keys.sets = all.sets) {π : ℕ → R} {z : R}
    (hx : Apart π z all.terms.n.val) (h0 : π σ.me = z) (x : ℕ → R) : σ.form π z 0 x = ∑ a ∈ σ.giving 0, x a := by
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha : a < (nats all.sets.val).length := by
    have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    rwa [hσ, ← nats_length] at this
  have m : σ.set a ∈ sets all.terms.n.val all.terms.f.val 0 := by
    rw [Source.set, hσ, getElem!_pos _ a ha, ← D.sets]; exact List.getElem_mem _
  rw [phi, h0, SeedEngine.Interp.prod_self _ _ _ fun u hu => (hx u (member_lt (mem_sets.1 m).1 hu)).1, mul_one]
end Mirror
open Mirror

theorem mirrors_holds : Mirrors := by
  intro W aes all k p rid D row fit τ
  have n : all.terms.n.val = p.n.val := by rw [fit.1]
  have f : all.terms.f.val = p.f.val := by rw [fit.2.1]
  have me : ∀ m, m < 2 ^ 64 → (atZero τ m).me = m - 1 := fun m hm => by
    show (m - 1) % 2 ^ System.Platform.numBits = m - 1
    rw [show System.Platform.numBits = 64 from W]
    exact Nat.mod_eq_of_lt (by omega)
  have zero : ∀ i, let r := ∑ a ∈ τ.giving 0, τ.moving i a; (atZero τ P).overM P 0 (τ.moving i) = r ∧ (atZero τ q).overQ 0 (τ.moving i) = r := fun i => by
    constructor
    · rw [Nat.cast_sum]
      exact form_zero D (atZero τ P) rfl (π := pointP) (n ▸ apartP row) (by rw [me P (by norm_num [P, q])]; exact ZMod.natCast_self P) _
    · rw [Source.overQ, form_zero D _ rfl (n ▸ apartQ row (s := 0) (by omega)) (by
        rw [me q (by norm_num [q]), Nat.cast_zero, neg_zero]; exact ZMod.natCast_self q), Nat.cast_sum]; rfl
  refine ⟨zero, fun l r c h H C K => ?_⟩
  intro σ
  have key : ∀ {R : Type} [CommRing R] {π : ℕ → R} {z : R} i, Apart π z p.n.val →
      Shares π z p.f.val (everyone p) (fun j => (σ j).form π z 0 fun a => (σ j).moving i a) ((∑ a ∈ τ.giving 0, τ.moving i a : ℕ) : R) := fun i hx => by
    have := mask_shares D aes rid i (n ▸ hx)
    rwa [n, f] at this
  have B := values_both (σ := σ) (τ := atZero τ (if c.done.val = 14 then q else P)) (l := l) C K c.done.val
    (fun e i => by rw [if_neg (by omega)]; exact (key i (apartP row)).congr (fun _ _ => rfl) (zero i).1.symm)
    (fun e i => by
      rw [if_pos e]
      have := (key i (apartQ row (s := 0) (by omega))).congr (fun _ _ => rfl) (zero i).2.symm
      rwa [Nat.cast_zero, neg_zero] at this)
  have dn : ∀ j < p.n.val, (r j).done = c.done := fun j hj => (C.view j hj).2.1
  unfold between
  dsimp only
  generalize values (atZero τ _) p l c H c.done.val = V at B
  cases V with
  | error e => exact fun j hj => by rw [dn j hj, show values (σ j) p l (r j) (h j) c.done.val = _ from B j hj]; rfl
  | ok y =>
    obtain ⟨h', g, e, K', G⟩ := B
    have L : Mirror.Levels p (h' · |>.level) y.1.level := ⟨fun j hj => (K'.view j hj).2, K'.rows⟩
    have T : Mirror.Levels p (fun j => (keptAt l c.done.val).elim (h' j).level fun w => (h' j).level.take (points (r j) w))
        ((keptAt l c.done.val).elim y.1.level fun w => y.1.level.take (points c w)) := by
      cases keptAt l c.done.val with
      | none => exact L
      | some w => exact L.take (C.large w)
    set U : ℕ → Level := fun j => (keptAt l c.done.val).elim (h' j).level fun w => (h' j).level.take (points (r j) w) with hU
    have F := T.forms
    refine ⟨fun j => ⟨(h' j).opened, (h' j).bits, U j⟩, fun j => (g j ++ (factorsAt l c.done.val).elim [] fun a =>
      [large a.val[0] ((U j).forms.map (·.1)), large a.val[1] ((U j).forms.map (·.2.1)), large a.val[2] ((U j).forms.map (·.2.2))]).foldl give (r j),
      fun j hj => by rw [dn j hj, show values (σ j) p l (r j) (h j) c.done.val = _ from e j hj]; rfl,
      ⟨fun j hj => ⟨(K'.view j hj).1, T.1 j hj⟩, K'.bits, T.2⟩, clear_fold row (G.append ?_) C⟩
    cases factorsAt l c.done.val with
    | none => exact Each.nil
    | some a =>
      exact .cons (gift_large (F.map (f := fun _ x => x.1) (g := (·.1)) fun _ _ x => x.1) _)
        (.cons (gift_large (F.map (f := fun _ x => x.2.1) (g := (·.2.1)) fun _ _ x => x.2.1) _)
        (.single (gift_large (F.map (f := fun _ x => x.2.2) (g := (·.2.2)) fun _ _ x => x.2.2) _)))

end Refine.Frazil.Honest
