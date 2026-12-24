import Frm.SigKo
import Frm.SigGhost
namespace Frm.Sig
open Skel Skel.Dist Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

theorem phi_add (a b : X) : S.φ (a + b) = S.φ a + S.φ b := by
  have := S.lin a b 1; rwa [Mod.one_smul, Mod.one_smul] at this
theorem add_neg (a y : Y) (c : K) : a + smul c y + smul (-c) y = a := by
  rw [Mod.add_assoc (K := K), ← Mod.add_smul, show c + -c = 0 by grind, Mod.zero_smul, Mod.add_comm (K := K), Mod.zero_add (K := K)]
theorem cancel {a b d : Y} (h : a + b = a + d) : b = d := by
  have k : ∀ z : Y, a + z + smul (-1 : K) a = z := fun z => by
    have := add_neg (K := K) z a 1; rwa [Mod.one_smul, Mod.add_comm (K := K) z a] at this
  rw [← k b, h, k]
theorem phi_zero : S.φ 0 = 0 := cancel (K := K) (a := S.φ 0) (by
  rw [← phi_add, Mod.zero_add (K := K), Mod.add_comm (K := K), Mod.zero_add (K := K)])
theorem phi_smul (r : K) (a : X) : S.φ (smul r a) = smul r (S.φ a) := by
  have := S.lin 0 a r; rwa [Mod.zero_add (K := K), phi_zero, Mod.zero_add (K := K)] at this
theorem com_eq (x k : X) (h : HY) : com S (S.φ x) (h, k + smul (S.chal h) x) = S.φ k := by
  show S.φ _ + _ = _; rw [S.lin, add_neg]
theorem swap3 (a b c : X) : a + b + c = a + c + b := by
  rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) b c, ← Mod.add_assoc (K := K)]

def over {α : Type} (kn : Nat → Option α) (l : List α) : List α := l.mapIdx fun g v => (kn g).getD v
theorem over_get {α : Type} {kn : Nat → Option α} {l : List α} {g : Nat} {k : α} (z : α) (h : kn g = some k) (hl : g < l.length) :
    (over kn l).getD g z = k := by simp [over, List.getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hl, h]
theorem over_set {α : Type} {kn : Nat → Option α} (l : List α) {g : Nat} (k : α) (h : kn g = none) :
    over kn (l.set g k) = over (put kn g (some k)) l := by
  refine List.ext_getElem? fun j => ?_
  simp only [over, List.getElem?_mapIdx, List.getElem?_set]
  by_cases c : g = j
  · subst c; rw [put_self, h]; by_cases d : g < l.length <;> simp [d]
  · rw [if_neg c, put_ne _ _ (Ne.symm c)]
theorem resample {α : Type} {d : Dist α} (hd : d.mass = 1) {n g : Nat} (hg : g < n) {kn : Nat → Option α} (h : kn g = none)
    (F : List α → Rat) : (iid d n).E (fun l => F (over kn l)) = d.E fun k => (iid d n).E fun l => F (over (put kn g (some k)) l) := by
  rw [iid_resample hd n g hg fun l => F (over kn l)]
  exact E_congr _ fun k => E_congr _ fun l => by rw [over_set l k h]

structure PP (Pt X Y In HX HY : Type) where
  x : X
  b : BSt Pt X Y In HX HY
  fl : Nat → Bool
  kn : Nat → Option X
  hk : Nat → Option HY
  τe : Table HX HY
variable (p : PP Pt X Y In HX HY)
def pubL (ks : List X) : Nat → Pub Pt Y
  | 0 => .key (S.φ p.x)
  | g + 1 => .slot ((p.b.sets g).getD []) (shown S even ks g)
def valL (ks : List X) : Nat → X | 0 => p.x | g + 1 => ks.getD g 0
def cacheL (ks : List X) : Cache (Pub Pt Y) X := fun g => if p.fl g then some (pubL S p ks g, valL (K := K) p ks g) else none
abbrev LSt (Pt X Y In HX HY : Type) := ESt Pt (Pub Pt Y) In Nat X (Y × X) × (SSt Pt X × Table HX HY)
def mkL (ks : List X) : LSt Pt X Y In HX HY :=
  (⟨cacheL S p ks, p.b.appr, p.b.held, p.b.ph⟩, (⟨p.x, ks, p.b.given, p.b.sets, p.b.hand⟩, p.b.τ))
def kR (h0 : HY) (hs : List HY) (a : Nat) : Option (HY × X) :=
  (p.kn (2 * a)).map fun k => (hs.getD a h0, k + smul (S.chal (hs.getD a h0)) p.x)
def mkR (h0 : HY) (hs : List HY) : BSt Pt X Y In HX HY × Table HX HY := ({ p.b with k := kR S p h0 hs }, p.τe)

structure Inv (n : Nat) : Prop where
  lt : ∀ g, p.b.sets g ≠ none → g < n
  hand : ∀ g i, (g, i) ∈ p.b.hand → p.b.sets g ≠ none
  fl : ∀ g, p.fl (g + 1) = true → p.b.sets g ≠ none
  held : ∀ i g, (i, g) ∈ p.b.held → p.fl g = true
  kn : ∀ a, p.kn (2 * a) = none ↔ p.b.sets (2 * a) = none
  idle : ∀ a, (∀ m d r, p.b.ph (a, none) ≠ some (m, d :: r)) → p.kn (2 * a + 1) = none ∧ p.hk a = none
  ph : ∀ a m vs, p.b.ph (a, none) = some (m, vs) → p.fl 0 = true ∧ p.fl (2 * a + 1) = true ∧ p.fl (2 * a + 2) = true ∧
    ∀ d r, vs = d :: r → ∃ k h, p.kn (2 * a) = some k ∧ p.kn (2 * a + 1) = some d.2 ∧ p.hk a = some h ∧
      look p.b.τ (S.enc (S.φ p.x) (S.φ k + S.φ d.2) m) = some h
  ext : ∀ x, look p.b.τ x = none → look p.τe x = none

variable {S p}
theorem keep_eq (ks : List X) (g : Nat) : (cacheL S p ks).keep g (pubL S p ks g, valL (K := K) p ks g) =
    cacheL S { p with fl := put p.fl g true } ks := by
  funext j
  by_cases c : j = g
  · subst c; unfold Cache.keep; split
    · next h => simp only [cacheL, put_self] at h ⊢; split at h <;> simp_all; cases j <;> simp [pubL, valL]
    · simp only [put_self, cacheL]; cases j <;> simp [pubL, valL]
  · have : cacheL S { p with fl := put p.fl g true } ks j = cacheL S p ks j := by
      simp only [cacheL, put_ne _ _ c]; cases j <;> rfl
    rw [this]; unfold Cache.keep; split
    · rfl
    · exact put_ne _ _ c
theorem pub_eq {n : Nat} (I : Inv S p n) {l : List X} (hl : l.length = n) (h0 : HY) (hs : List HY) (g : Nat)
    (hg : ∀ j, g = j + 1 → p.b.sets j ≠ none) : pubL S p (over p.kn l) g = (mkR S p h0 hs).1.pub S (S.φ p.x) g := by
  cases g with
  | zero => rfl
  | succ j =>
    show Pub.slot _ (shown S even _ j) = Pub.slot _ (if even j then (kR S p h0 hs (j / 2)).map _ else none)
    congr 1; unfold shown; split
    · next e =>
      have e2 : 2 * (j / 2) = j := by simp [even] at e; omega
      cases hk : p.kn j with
      | none => exact absurd ((I.kn (j / 2)).1 (e2.symm ▸ hk)) (e2.symm ▸ hg j rfl)
      | some k => rw [over_get 0 hk (hl ▸ I.lt j (hg j rfl)), kR, e2, hk]; simp [com_eq]
    · rfl
theorem ready_iff {n : Nat} (I : Inv S p n) (P : Pol Pt) (ks : List X) (b : BSt Pt X Y In HX HY) (h1 : b.sets = p.b.sets)
    (h2 : b.appr = p.b.appr) (h3 : b.held = p.b.held) (a : Nat) (m : In) :
    (mkL S p ks).1.Ready (seeded S) P a m ↔ b.Ready P a m := by
  unfold BSt.Ready; rw [h1, h2, h3]
  have key : ∀ i, (∀ g ∈ [0, 2 * a + 1, 2 * a + 2], (i, g) ∈ p.b.held) → ∃ W W', p.b.sets (2 * a) = some W ∧
      p.b.sets (2 * a + 1) = some W' ∧ ∃ r r', pubs (cacheL S p ks) [0, 2 * a + 1, 2 * a + 2] =
        some [.key (S.φ p.x), .slot W r, .slot W' r'] := fun i h => by
    have f0 := I.held i _ (h 0 (by simp)); have f1 := I.held i _ (h (2 * a + 1) (by simp)); have f2 := I.held i _ (h (2 * a + 2) (by simp))
    obtain ⟨W, e⟩ := Option.ne_none_iff_exists'.1 (I.fl _ f1); obtain ⟨W', e'⟩ := Option.ne_none_iff_exists'.1 (I.fl _ f2)
    exact ⟨W, W', e, e', _, _, by simp [pubs, cacheL, f0, f1, f2, pubL, e, e']; exact ⟨rfl, rfl⟩⟩
  constructor
  · rintro ⟨q, W, e, w, sg, i, hi, h⟩
    obtain ⟨W1, W2, e1, e2, r, r', e3⟩ := key i h
    obtain rfl : q = _ := Option.some.inj (e.symm.trans e3)
    by_cases c : W1 = W2
    · exact ⟨W1, e1, c ▸ e2, sg, i, hi, h⟩
    · simp [seeded, c] at w
  · rintro ⟨W, e, e', sg, i, hi, h⟩
    obtain ⟨W1, W2, e1, e2, r, r', e3⟩ := key i h
    obtain rfl : W1 = W := Option.some.inj (e1.symm.trans e); obtain rfl : W2 = W1 := Option.some.inj (e2.symm.trans e')
    exact ⟨_, W2, e3, by simp [seeded], sg, i, hi, h⟩

end Frm.Sig
