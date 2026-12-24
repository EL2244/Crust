import Frm.AdWallAllMain
import Frm.AdEngInst
import Frm.AdPlainMain
namespace Frm.Ad.Eng
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Lss (ksum weights msum_congr)
open Frm.Ad.Mut (told SgT told_fixed)
section
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {pt inv : Pt → K} {g f m : Nat}
/-- Degree g and at most f adaptive corruptions. -/
def shamirLe (X O : Type) [Mod K X] [Mod K O] (pt inv : Pt → K) (g f m : Nat) : Sch K Pt X O :=
  { shamir X O pt inv g m with fit := fun c => c.length ≤ f }
theorem split_len (c : List Pt) : ∀ W : List Pt, (W.filter (· ∈ c)).length + (W.filter (· ∉ c)).length = W.length
  | [] => rfl
  | a :: W => by have := split_len c W; by_cases ha : a ∈ c <;> simp [ha] at this ⊢ <;> omega
theorem shamirLe_ok (hf : f ≤ g) (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {B : BoxPar Pt X O}
    (ha : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ x ∈ G, x < m) (hq : ∀ W, B.Q W → W.Nodup ∧ g + f + 1 ≤ W.length) :
    (shamirLe X O pt inv g f m).Ok B := by
  have k := shamir_ok (d := g) (B := { B with Q := fun _ => False }) hu hd ha fun _ q => q.elim
  have le : ∀ {c : List Pt}, c.length ≤ f → c.length ≤ g := fun h => Nat.le_trans h hf
  refine ⟨Nat.zero_le _, ha, fun c h => k.hid c (le h), fun c c' h h' => k.move c c' (le h) (le h'), fun c h => k.push c (le h),
    fun c h W q e y e' y' ⟨ρ, s⟩ ⟨ρ', s'⟩ ee => ?_⟩
  obtain ⟨hn, hl⟩ := hq W q
  have h1 : (W.filter (· ∈ c)).length ≤ c.length :=
    List.Nodup.length_le_of_subset (hn.filter _) fun j hj => by simpa using (List.mem_filter.1 hj).2
  have h3 : c.length ≤ f := h
  have h4 := split_len c W
  obtain ⟨a, w⟩ := weights pt 0 (W.filter (· ∉ c)) (hn.filter _) fun i _ j _ => hd i j
  rw [← read0 (d := g) w (by omega) y ρ, ← read0 (d := g) w (by omega) y' ρ']
  exact msum_congr fun i hi => by
    rw [← s, ← s', ee i (List.mem_filter.1 hi).1 (by simpa using (List.mem_filter.1 hi).2)]
theorem uniform_fairLe (hf : f ≤ g) {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) :
    (shamirLe X O pt inv g f m).Fair (uniform xs pt g m) :=
  have k := uniform_fair (O := O) (pt := pt) (inv := inv) (d := g) (m := m) hn hx
  ⟨k.zero, fun c c' h h' => k.move c c' (Nat.le_trans h hf) (Nat.le_trans h' hf)⟩
/-- **Shamir openings of degree g among g + f + 1 parties realize F_open under f ≤ g adaptive corruptions**, given a solver. -/
theorem shamirLe_falls (hf : f ≤ g) (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {B : BoxPar Pt X O}
    (ha : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ x ∈ G, x < m) (hq : ∀ W, B.Q W → W.Nodup ∧ g + f + 1 ≤ W.length)
    {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) {solve} (hs : Solves B solve) (R : Src Pt Pb X A C) :
    Realizes 0 (engine (L := L) (shamirLe X O pt inv g f m) B (uniform xs pt g m) R)
      (sim (shamirLe X O pt inv g f m) solve (uniform xs pt g m) A C) (boxA (·.length ≤ f) B R) :=
  falls_realizes _ B (shamirLe_ok hf hu hd ha hq) (uniform_fairLe hf hn hx) hs R
/-- **The same on an ordinary dealer.** -/
theorem shamirLe_plain (hf : f ≤ g) (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {B : BoxPar Pt X O}
    (ha : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ x ∈ G, x < m) (hq : ∀ W, B.Q W → W.Nodup ∧ g + f + 1 ≤ W.length)
    {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) {solve} (hs : Solves B solve) {R : Src Pt Pb X A C} {val} (hR : Fixed R val) :
    Realizes 0 (plain (L := L) (shamirLe X O pt inv g f m) B (uniform xs pt g m) R val)
      (sim (shamirLe X O pt inv g f m) solve (uniform xs pt g m) A C) (boxA (·.length ≤ f) B R) :=
  plain_realizes _ B (shamirLe_ok hf hu hd ha hq) (uniform_fairLe hf hn hx) hs hR
end

namespace All
variable {K Pt L X O Y : Type} [Field K] [Mod K X] [Mod K O] {pt : Pt → K} {g f m : Nat} {φ : X → O}
theorem chain_len : ∀ {J : List Pt}, J.length ≤ f → Chain (·.length ≤ f) J
  | [], _ => trivial
  | _ :: _, h => ⟨h, chain_len (Nat.le_of_succ_le h)⟩
theorem lag_weights {I : List Pt} (hI : Arith.Distinct pt I) (n : Nat) (hn : n < I.length) :
    ksum I (fun b => Arith.lag pt I b 0 * pt b ^ n) = 0 ^ n :=
  (Lss.ksum_lsum _ _).trans (Arith.interp_poly hI (Arith.IsPoly.pow n) hn 0)
/-- Distinct nonzero points. -/
structure Points (pt : Pt → K) : Prop where
  nz : ∀ i, pt i ≠ 0
  inj : ∀ i j, i ≠ j → pt i ≠ pt j
theorem Points.hu (h : Points pt) (i : Pt) : (pt i)⁻¹ * pt i = 1 := by have := h.nz i; grind
theorem Points.hd (h : Points pt) (i j : Pt) (n : i ≠ j) : ∃ u, u * (pt i - pt j) = 1 :=
  ⟨(pt i - pt j)⁻¹, by have := h.inj i j n; have : pt i - pt j ≠ 0 := by grind
                       grind⟩
/-- Sets of g + f + 1 or more, and all linear maps on the records below m. -/
def linBox (K : Type) [Field K] [Mod K X] [Mod K O] (g f m : Nat) : BoxPar Pt X O :=
  ⟨fun _ => false, fun W => W.Nodup ∧ g + f + 1 ≤ W.length, fun G φ => Lin K G φ ∧ ∀ x ∈ G, x < m, 0⟩
abbrev sch (X O : Type) [Mod K X] [Mod K O] (pt : Pt → K) (g f m : Nat) : Sch K Pt X O := shamirLe X O pt (fun i => (pt i)⁻¹) g f m
theorem sch_ok (hp : Points pt) (hf : f ≤ g) : (sch X O pt g f m).Ok (linBox K g f m) :=
  shamirLe_ok hf hp.hu hp.hd (fun _ _ a => a) fun _ q => q
/-- g + 1 or more members of W, in blocks of at most f. -/
structure Blocks (g f : Nat) (W : List Pt) (Js : List (List Pt)) : Prop where
  set : W.Nodup ∧ g + f + 1 ≤ W.length
  sub : Js.flatten ⊆ W
  nodup : Js.flatten.Nodup
  many : g + 1 ≤ Js.flatten.length
  small : ∀ J ∈ Js, J.length ≤ f
theorem Blocks.out {W : List Pt} {Js} (h : Blocks g f W Js) {J} (hJ : J ∈ Js) : ∃ i ∈ W, i ∉ J :=
  Classical.byContradiction fun n => by
    have := h.set.1.length_le_of_subset (l₂ := J) fun i m => Classical.byContradiction fun k => n ⟨i, m, k⟩
    have := h.set.2; have := h.small J hJ; omega
theorem shamir_setup (hp : Points pt) (hm : 0 < m) (hφ : Lin K [0] fun v => φ (v 0)) (l : L) {W Js} (h : Blocks g f W Js) :
    Setup (sch X O pt g f m) (linBox K g f m) φ ⟨l, W, [0], fun v => φ (v 0)⟩ Js fun i => Arith.lag pt Js.flatten i 0 := by
  refine ⟨fun e => (by have := h.many; rw [e] at this; cases this), rfl, rfl, h.sub, fun _ => h.out, h.set,
    ⟨hφ, fun x hx => (by cases List.mem_singleton.1 hx; exact hm)⟩, fun J hJ => chain_len (h.small J hJ), fun e y ⟨ρ, s⟩ => ?_⟩
  have d : Arith.Distinct pt Js.flatten := List.pairwise_map.2 (h.nodup.imp fun n => hp.inj _ _ n)
  rw [← read0 (d := g) (lag_weights d) h.many y ρ]
  exact msum_congr fun i _ => by rw [s]

variable (hp : Points pt) (hf : f ≤ g) (hm : 0 < m) (hφ : Lin K [0] fun v => φ (v 0)) {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs)
  {μ : Dist X} (mμ : μ.mass = 1) (l : L) {W : List Pt} {Js : List (List Pt)} (h : Blocks g f W Js)
include hp hf hm hφ hn hx mμ h
/-- **Shamir openings of degree g on an ordinary dealer under f corruptions, 1 ≤ f ≤ g**, of a value x with any public data ψ x, which
the adversary reads: a simulator with error δ inverts φ, from ψ x and φ x alone, with probability at least 1 − δ times the number of
blocks, the blocks holding g + 1 or more parties, at most f each. -/
theorem shamir_wall_plain {ψ : X → Y} {δ : Rat} (σ : SgT Pt L X O Y)
    (hσ : Realizes δ (plain (sch X O pt g f m) (linBox K g f m) (uniform xs pt g m) (told Pt ψ μ) fun x _ => x) σ
      (boxA (·.length ≤ f) (linBox K g f m) (told Pt ψ μ))) :
    1 - Js.length * δ ≤ μ.E fun x => (inverter σ ⟨l, W, [0], fun v => φ (v 0)⟩ Js (fun i => Arith.lag pt Js.flatten i 0) (ψ x) (φ x)).E
      fun s => ind (decide (φ s = φ x)) :=
  wall_plain (sch_ok hp hf) (uniform_fairLe hf hn hx) (uniform_mass (List.ne_nil_of_mem (hx 0)) g) mμ (shamir_setup hp hm hφ l h) σ hσ
omit hm hφ mμ h in
/-- The hypothesis has an instance: the simulator that solves by choice has error 0 on this source. -/
theorem wall_met (ψ : X → Y) (x0 : X) : Realizes 0 (plain (L := L) (sch X O pt g f m) (linBox K g f m) (uniform xs pt g m) (told Pt ψ μ) fun x _ => x)
    (sim (sch X O pt g f m) (byChoice x0) (uniform xs pt g m) Unit Y) (boxA (·.length ≤ f) (linBox K g f m) (told Pt ψ μ)) :=
  plain_realizes _ _ (sch_ok hp hf) (uniform_fairLe hf hn hx) (byChoice_solves _ x0) told_fixed
end All

namespace All
variable {Pt : Type} {f : Nat} {W : List Pt}
/-- With f = g: two blocks. -/
theorem blocks_two (hW : W.Nodup ∧ f + f + 1 ≤ W.length) (h1 : 1 ≤ f) : Blocks f f W [W.take f, (W.drop f).take f] := by
  have e : [W.take f, (W.drop f).take f].flatten = W.take (f + f) := by simp [List.take_add]
  refine ⟨hW, by rw [e]; exact List.take_subset _ _, by rw [e]; exact hW.1.sublist (List.take_sublist _ _),
    by rw [e, List.length_take]; omega, fun J hJ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl <;> exact List.length_take_le _ _
theorem smul_inj {K O : Type} [Field K] [Mod K O] {P : O} (hP : P ≠ 0) {s x : K} (h : s ⋆ P = x ⋆ P) : s = x :=
  Classical.byContradiction fun n => hP (by
    have z : (s - x) ⋆ P = 0 := by rw [show s - x = s + -1 * x by grind, Mod.add_smul, Mod.mul_smul, h, Lss.add_neg]
    have z' := congrArg ((s - x)⁻¹ ⋆ ·) z
    have : s - x ≠ 0 := by grind
    simp only [← Mod.mul_smul, show (s - x)⁻¹ * (s - x) = 1 by grind, Mod.one_smul, Lss.smul_zero] at z'
    exact z')
section
variable {K L X O Y : Type} [Field K] [Mod K X] [Mod K O] {pt : Pt → K} (hp : Points pt) (h1 : 1 ≤ f) {P : O} (hP : P ≠ 0) (l : L)
  (hW : W.Nodup ∧ f + f + 1 ≤ W.length) {δ : Rat}
/-- The inverter for the opening of κ(x) P in two blocks, with κ applied to its result. -/
noncomputable def logOf (σ : SgT Pt L X O Y) (pt : Pt → K) (f : Nat) (l : L) (W : List Pt) (κ : X → K) (P : O) (p : Y) (y : O) : Dist K :=
  let Js := [W.take f, (W.drop f).take f]
  (inverter σ ⟨l, W, [0], fun v => κ (v 0) ⋆ P⟩ Js (fun i => Arith.lag pt Js.flatten i 0) p y).map κ
include hp h1 hP hW
/-- **Openings in a group.** For a stored value x with any public data ψ x and a linear coordinate κ, degree f and f corruptions, on an
ordinary dealer: a simulator with error δ gives κ x from ψ x and κ(x) P with probability 1 − 2δ. -/
theorem dlog_wall {xs : List X} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) {μ : Dist X} (mμ : μ.mass = 1) {κ : X → K}
    (hκ : ∀ a b (r : K), κ (a + r ⋆ b) = κ a + r * κ b) {ψ : X → Y} (σ : SgT Pt L X O Y)
    (hσ : Realizes δ (plain (sch X O pt f f 1) (linBox K f f 1) (uniform xs pt f 1) (told Pt ψ μ) fun x _ => x) σ
      (boxA (·.length ≤ f) (linBox K f f 1) (told Pt ψ μ))) :
    1 - 2 * δ ≤ μ.E fun x => (logOf σ pt f l W κ P (ψ x) (κ x ⋆ P)).E fun s => ind (decide (s = κ x)) := by
  refine Rat.le_trans (shamir_wall_plain (φ := fun x => κ x ⋆ P) hp (Nat.le_refl f) Nat.one_pos
    ⟨fun a b r => by rw [hκ, Mod.add_smul, Mod.mul_smul], fun a b h => by rw [h 0 List.mem_cons_self]⟩ hn hx
    mμ l (blocks_two hW h1) σ hσ) (le_of_eq' (E_congr _ fun x => Eq.trans (E_congr _ fun s => ?_) (E_map _ _ _).symm))
  exact congrArg ind (decide_eq_decide.2 ⟨smul_inj hP, fun e => by rw [e]⟩)
/-- **The opening k P of a nonce with no public image**, stored beside a key x with any public data: an algorithm that draws the key
itself gives k from k P alone. -/
theorem nonce_wall {xs : List (X × K)} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) {gen : Dist X} (mg : gen.mass = 1) {d : Dist K}
    (md : d.mass = 1) (pub : X → Y) (σ : SgT Pt L (X × K) O Y) :
    let src := told Pt (fun z : X × K => pub z.1) (d.bind fun k => gen.map (·, k))
    Realizes δ (plain (sch (X × K) O pt f f 1) (linBox K f f 1) (uniform xs pt f 1) src fun x _ => x) σ
      (boxA (·.length ≤ f) (linBox K f f 1) src) →
    1 - 2 * δ ≤ d.E fun k => (gen.bind fun x => logOf σ pt f l W Prod.snd P (pub x) (k ⋆ P)).E fun s => ind (decide (s = k)) := by
  intro src hσ
  have := dlog_wall hp h1 hP l hW hn hx (mass_bind_supp md fun _ _ => (Unif.map_mass _ _).trans mg) (κ := Prod.snd)
    (fun _ _ _ => rfl) σ hσ
  simpa only [E_bind, E_map] using this
end
/-- **The opening x h of a key with the public value x g**, for h = ρ g: an algorithm gives x from x g alone. -/
theorem point_wall {K L O : Type} [Field K] [Mod K O] {pt : Pt → K} (hp : Points pt) (h1 : 1 ≤ f) {g : O} (hg : g ≠ 0) {ρ : K}
    (hρ : ρ ≠ 0) (l : L) (hW : W.Nodup ∧ f + f + 1 ≤ W.length) {δ : Rat} {xs : List K} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs)
    {gen : Dist K} (mg : gen.mass = 1) (σ : SgT Pt L K O O)
    (hσ : Realizes δ (plain (sch K O pt f f 1) (linBox K f f 1) (uniform xs pt f 1) (told Pt (· ⋆ g) gen) fun x _ => x) σ
      (boxA (·.length ≤ f) (linBox K f f 1) (told Pt (· ⋆ g) gen))) :
    1 - 2 * δ ≤ gen.E fun x => (logOf σ pt f l W id (ρ ⋆ g) (x ⋆ g) (ρ ⋆ x ⋆ g)).E fun s => ind (decide (s = x)) := by
  have := dlog_wall hp h1 (P := ρ ⋆ g) (fun e => hρ (smul_inj hg (e.trans (Mod.zero_smul g).symm))) l hW hn hx mg (κ := id)
    (fun _ _ _ => rfl) σ hσ
  refine Rat.le_trans this (le_of_eq' (E_congr _ fun x => ?_))
  rw [show id x ⋆ ρ ⋆ g = ρ ⋆ x ⋆ g by rw [← Mod.mul_smul, ← Mod.mul_smul]; congr 1; exact CommSemiring.mul_comm _ _]; rfl
end All
end Frm.Ad.Eng
