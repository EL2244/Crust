import Frm.SelRun
import Frm.SelBad
namespace Frm.Pre
open Skel Skel.Dist Comp Classical
variable {Pt Pk Pp In I V Ch HX HY : Type}

/-- **Selection, key by key**, with one simulator. -/
theorem sel_realizes_key (S : Sel Pk Pp In I V Ch HX HY) (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) {k : I → V}
    (hk : S.gen.Supp k) :
    Realizes 0 (ideal (S.prg Pt) P (fun _ => S.v0) uY (preSrc ((S.two Pt).at k) mkS n)) (simPre (S.prg Pt) P mkS n selSim)
      (preRes ((S.two Pt).at k) P uY) :=
  (pre_realizes_key P _ n hY Rat.le_refl (sel_shape S) (sel_sim S uY) hk).mono (le_of_eq' (Rat.mul_zero _))

/-- On one-time slots, one simulator serves the four keys of once_needed with no error. -/
theorem Twice.once_enough (k : Bool × Bool) :
    Realizes 0 (ideal { Twice.many with once := true } Twice.pol (fun _ => false) [false, true] ((Twice.toy k).src Unit 1))
      (simPre { Twice.many with once := true } Twice.pol mkS 1 selSim) (preRes ((Twice.toy k).two Unit) Twice.pol [false, true]) :=
  sel_realizes (Twice.toy k) Twice.pol 1 nofun

/-- The checksum of u digits in base w + 1. -/
def cksm {u w : Nat} (a : Fin u → Fin (w + 1)) : Nat := ((List.finRange u).map fun i => w - a i).sum
/-- The digits of RFC 8554 (4.4) and RFC 8391 (3.1.5): u digits of the digest, then v digits of the checksum, the highest first. -/
def winternitz {u w : Nat} (v : Nat) (a : Fin u → Fin (w + 1)) (i : Fin (u + v)) : Fin (w + 1) :=
  if e : i < u then a ⟨i, e⟩ else Fin.ofNat _ (cksm a / (w + 1) ^ (u + v - 1 - i))

theorem sum_le {ι : Type} {f g : ι → Nat} (h : ∀ i, f i ≤ g i) : ∀ l : List ι, (l.map f).sum ≤ (l.map g).sum
  | [] => Nat.le_refl _
  | i :: l => by simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h i) (sum_le h l)
theorem sum_tight {ι : Type} {f g : ι → Nat} (h : ∀ i, f i ≤ g i) : ∀ l : List ι, (l.map g).sum ≤ (l.map f).sum → ∀ i ∈ l, f i = g i
  | [], _, _, e => nomatch e
  | j :: l, z, i, e => by
    simp only [List.map_cons, List.sum_cons] at z
    have a := sum_le h l
    have b := h j
    rcases List.mem_cons.1 e with rfl | e
    · omega
    · exact sum_tight h l (by omega) i e
theorem digits_le {b c c' : Nat} : ∀ k, (∀ t, t < k → c / b ^ t % b ≤ c' / b ^ t % b) → c % b ^ k ≤ c' % b ^ k
  | 0, _ => by simp only [Nat.pow_zero, Nat.mod_one, Nat.le_refl]
  | k + 1, h => by
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
    exact Nat.add_le_add (digits_le k fun t e => h t (by omega)) (Nat.mul_le_mul_left _ (h k (by omega)))
theorem cksm_le {u w : Nat} (a : Fin u → Fin (w + 1)) : cksm a ≤ u * w := by
  refine Nat.le_trans (sum_le (g := fun _ => w) (fun i => Nat.sub_le _ _) _) ?_
  rw [List.map_const', List.sum_replicate_nat, List.length_finRange]; exact Nat.le_refl _
/-- **With the checksum, one signature covers only its own digits**, if v digits hold the checksum. -/
theorem winternitz_free {u w v : Nat} (hv : u * w < (w + 1) ^ v) {a b : Fin u → Fin (w + 1)}
    (h : ∀ i, winternitz v a i ≤ winternitz v b i) : a = b := by
  have m : ∀ i, a i ≤ b i := fun i => by
    have := h ⟨i, by omega⟩
    simpa only [winternitz, i.isLt, dif_pos] using this
  have c : cksm a ≤ cksm b := by
    have := digits_le (b := w + 1) (c := cksm a) (c' := cksm b) v fun t e => by
      have := h ⟨u + v - 1 - t, by omega⟩
      have n : ¬ u + v - 1 - t < u := by omega
      simp only [winternitz, n, dif_neg, not_false_eq_true, show u + v - 1 - (u + v - 1 - t) = t by omega] at this
      exact this
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cksm_le a) hv), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cksm_le b) hv)] at this
  refine funext fun i => Fin.ext ?_
  have := sum_tight (f := fun i => w - (b i : Nat)) (g := fun i => w - (a i : Nat))
    (fun i => Nat.sub_le_sub_left (m i) _) _ c i (List.mem_finRange i)
  have := (a i).isLt; have := (b i).isLt
  have : (a i : Nat) ≤ b i := m i
  omega

namespace Lms
variable {h u v w : Nat}
/-- With the checksum, going up the chains from one signature reaches only digests with the same digits. -/
theorem cover_one (L : Lms h (u + v) w V In HX HY) (hv : u * w < (w + 1) ^ v) {a : HY → Fin u → Fin (w + 1)}
    (e : ∀ y, L.dig y = winternitz v (a y)) (y₁ y : HY) : L.Covers y₁ y₁ y ↔ a y₁ = a y :=
  ⟨fun c => winternitz_free hv fun i => by have := (c i).elim id id; rwa [e, e] at this,
    fun z i => .inl (by rw [e, e, z]; exact Fin.le_refl _)⟩
theorem cover_mid (L : Lms h (1 + 1) w V In HX (Fin (w + 1))) (e : ∀ y, L.dig y = winternitz 1 fun _ => y)
    {y₁ y₂ y : Fin (w + 1)} (c : (y₁ ≤ y ∧ y ≤ y₂) ∨ (y₂ ≤ y ∧ y ≤ y₁)) : L.Covers y₁ y₂ y := fun i => by
  have d : ∀ z : Fin (w + 1), (L.dig z i : Nat) = if i = 0 then z.1 else w - z := fun z => by
    have := z.isLt
    match i with
    | ⟨0, _⟩ => simp [e, winternitz]
    | ⟨1, _⟩ => simp [e, winternitz, cksm, List.finRange, Nat.mod_eq_of_lt (show w - z < w + 1 by omega)]
  simp only [Fin.le_def, d] at c ⊢
  split <;> omega
/-- **Reuse defeats the checksum.** With one uniform digit in base w + 1 and its checksum, two signatures on a leaf give a forgery
with probability at least 1/3, for every w. One signature covers only its own digit (cover_one). -/
theorem reuse_third (L : Lms h (1 + 1) w V In HX (Fin (w + 1))) (e : ∀ y, L.dig y = winternitz 1 fun _ => y) {j n : Nat}
    (hj : j < 2 ^ h) (hn : j < n) {m₁ m₂ m : In} (h12 : m₂ ≠ m₁) (h1 : m ≠ m₁) (h2 : m ≠ m₂)
    (hp : ∀ pk q r a b, L.pt pk q r a = L.pt pk q r b → a = b) (hs : L.seeds.mass = 1) (hr : L.rand.mass = 1) :
    1 / 3 ≤ forge Sec.pair false (vf L.verify) (L.real false n (List.finRange (w + 1))) (L.twice j m₁ m₂ m) := by
  refine Rat.le_trans ?_ (L.reuse hj hn h12 h1 h2 hp _ hs hr)
  generalize hd : unif (List.finRange (w + 1)) = d
  have m1 : d.mass = 1 := hd ▸ mass_unif (List.ne_nil_of_mem (List.mem_finRange 0))
  let c := fun a b z => ind (decide (L.Covers a b z))
  have r1 : (d.E fun a => d.E fun b => d.E fun z => c b z a) = d.E fun a => d.E fun b => d.E fun z => c a b z :=
    (E_comm ..).trans (E_congr _ fun b => E_comm ..)
  have r2 : (d.E fun a => d.E fun b => d.E fun z => c z a b) = d.E fun a => d.E fun b => d.E fun z => c a b z :=
    ((E_comm ..).trans (E_congr _ fun b => E_comm ..)).symm
  have s : (d.E fun _ => d.E fun _ => d.E fun _ => 1) ≤ d.E fun a => d.E fun b => d.E fun z => c a b z + (c b z a + c z a b) :=
    E_mono _ fun a => E_mono _ fun b => E_mono _ fun z => by
      have n := fun a b z => ind_nonneg (decide (L.Covers a b z))
      have t := fun a b z (x : (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)) => (show c a b z = 1 by simp [c, L.cover_mid e x])
      have := n a b z; have := n b z a; have := n z a b
      have : ((a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)) ∨ ((b ≤ a ∧ a ≤ z) ∨ (z ≤ a ∧ a ≤ b)) ∨ ((z ≤ b ∧ b ≤ a) ∨ (a ≤ b ∧ b ≤ z)) := by
        simp only [Fin.le_def]; omega
      rcases this with x | x | x <;> have := t _ _ _ x <;> simp only [c] at * <;> grind
  simp only [E_add, E_const, m1, r1, r2] at s
  show 1 / 3 ≤ d.E fun a => d.E fun b => d.E fun z => c a b z
  grind

variable {p : Nat} (L : Lms h p w V In HX HY)
/-- **LMS and XMSS, key by key**, with one simulator. -/
theorem realizes_key (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) {k : Pl h p w → V} (hk : L.sel.gen.Supp k) :
    Realizes 0 (ideal (L.sel.prg Pt) P (fun _ => L.v0) uY (preSrc ((L.sel.two Pt).at k) mkS n)) (simPre (L.sel.prg Pt) P mkS n selSim)
      (preRes ((L.sel.two Pt).at k) P uY) := sel_realizes_key L.sel P n hY hk
/-- The node above two values at height l on the way up from leaf j: a on the way, b beside it. -/
def join (j l : Nat) (a b : V) : V := if j / 2 ^ l % 2 = 0 then L.node l (j / 2 ^ (l + 1)) a b else L.node l (j / 2 ^ (l + 1)) b a
/-- A value that the verifier hashes for σ and y differs from the signer's value at the same place of a chain, the leaf or the
tree, and has the same hash. Values are compared in V, so two values that spell one byte string count as well. -/
def Clash (x : Fin (2 ^ h) → Fin p → V) (σ : LSig h p V) (y : HY) : Prop :=
  let ends := fun i => L.chain σ.j i (L.dig y i) (w - L.dig y i) (σ.ys i)
  let path := fun l => if e : l < h then σ.path ⟨l, e⟩ else L.v0
  (∃ i s, L.dig y i + s < w ∧ L.chain σ.j i (L.dig y i) s (σ.ys i) ≠ L.link x σ.j i (L.dig y i + s) ∧
    L.step σ.j i (L.dig y i + s) (L.chain σ.j i (L.dig y i) s (σ.ys i)) =
      L.step σ.j i (L.dig y i + s) (L.link x σ.j i (L.dig y i + s))) ∨
  (ends ≠ (fun i => L.link x σ.j i w) ∧ L.leaf σ.j ends = L.leaf σ.j fun i => L.link x σ.j i w) ∨
  ∃ l, l < h ∧ (L.climb σ.j path (L.leaf σ.j ends) l, path l) ≠ (L.tree x l (σ.j / 2 ^ l), L.auth x σ.j l) ∧
    L.join σ.j l (L.climb σ.j path (L.leaf σ.j ends) l) (path l) = L.join σ.j l (L.tree x l (σ.j / 2 ^ l)) (L.auth x σ.j l)
theorem chain_succ (j i s n y) : L.chain j i s (n + 1) y = L.step j i (s + n) (L.chain j i s n y) := L.chain_add j i n 1 s y
theorem link_succ (x : Fin (2 ^ h) → Fin p → V) (j i s) : L.link x j i (s + 1) = L.step j i s (L.link x j i s) := by
  rw [link, chain_succ, Nat.zero_add]; rfl
theorem chain_link (x : Fin (2 ^ h) → Fin p → V) (j i d s) : L.chain j i d s (L.link x j i d) = L.link x j i (d + s) := by
  have := L.link_up x j i (Nat.le_add_right d s)
  rwa [Nat.add_sub_cancel_left] at this
theorem chain_back (x : Fin (2 ^ h) → Fin p → V) (j i d) (z : V) : ∀ n,
    (∀ s, s < n → L.step j i (d + s) (L.chain j i d s z) = L.step j i (d + s) (L.link x j i (d + s)) →
      L.chain j i d s z = L.link x j i (d + s)) → L.chain j i d n z = L.link x j i (d + n) → z = L.link x j i d
  | 0, _, e => e
  | n + 1, f, e => chain_back x j i d z n (fun s hs => f s (by omega))
    (f n (by omega) (by rwa [chain_succ, ← Nat.add_assoc, link_succ] at e))
theorem join_tree (x : Fin (2 ^ h) → Fin p → V) (j l) :
    L.join j l (L.tree x l (j / 2 ^ l)) (L.auth x j l) = L.tree x (l + 1) (j / 2 ^ (l + 1)) := by
  have := L.climb_tree x j (a := L.auth x j) (l + 1) fun _ _ => rfl
  rwa [climb, L.climb_tree x j l fun _ _ => rfl] at this
theorem climb_back (x : Fin (2 ^ h) → Fin p → V) (j : Nat) {a : Nat → V} {z : V} : ∀ n,
    (∀ l, l < n → L.join j l (L.climb j a z l) (a l) = L.join j l (L.tree x l (j / 2 ^ l)) (L.auth x j l) →
      (L.climb j a z l, a l) = (L.tree x l (j / 2 ^ l), L.auth x j l)) →
    L.climb j a z n = L.tree x n (j / 2 ^ n) → z = L.tree x 0 j ∧ ∀ t, t < n → a t = L.auth x j t
  | 0, _, e => ⟨by simpa only [climb, Nat.pow_zero, Nat.div_one] using e, nofun⟩
  | n + 1, f, e => by
    obtain ⟨b1, b2⟩ := Prod.mk.inj (f n (by omega) (e.trans (L.join_tree x j n).symm))
    obtain ⟨a1, a2⟩ := climb_back x j n (fun l hl => f l (by omega)) b1
    exact ⟨a1, fun t ht => if c : t = n then c ▸ b2 else a2 t (by omega)⟩
/-- **The verifier accepts nothing else.** For all hash functions, the test passes without a collision with the signer's values
only for the signature of the signer on this leaf, randomizer and digest. -/
theorem accepts_only (x : Fin (2 ^ h) → Fin p → V) (σ : LSig h p V) (y : HY) :
    (σ.j < 2 ^ h ∧ L.top σ y = L.root x ∧ ¬ L.Clash x σ y) ↔ (σ.j < 2 ^ h ∧ σ = L.sig x σ.j σ.α y) := by
  have dw : ∀ i, (L.dig y i : Nat) + (w - L.dig y i) = w := fun i => by have := (L.dig y i).isLt; omega
  refine and_congr_right fun hj => ⟨fun ⟨e, c⟩ => ?_, fun e => ⟨e ▸ L.top_sig x hj _ y, ?_⟩⟩
  · obtain ⟨a1, a2⟩ := L.climb_back x σ.j h (fun l hl q => byContradiction fun n => c (.inr (.inr ⟨l, hl, n, q⟩)))
      (e.trans (by rw [Nat.div_eq_of_lt hj]; rfl))
    have a3 := byContradiction fun n => c (.inr (.inl ⟨n, a1⟩))
    have b1 : σ.ys = fun i => L.link x σ.j i (L.dig y i) := funext fun i => L.chain_back x σ.j i _ _ (w - L.dig y i)
      (fun s hs q => byContradiction fun n => c (.inl ⟨i, s, by omega, n, q⟩)) ((congrFun a3 i).trans (by rw [dw]))
    have b2 : σ.path = fun l : Fin h => L.auth x σ.j l := funext fun l => by
      have := a2 l l.isLt
      rwa [dif_pos l.isLt] at this
    cases σ; simp only [sig] at *; rw [b1, b2]
  · generalize σ.j = j, σ.α = α at e
    subst e
    have en : (fun i => L.chain j i (L.dig y i) (w - L.dig y i) (L.link x j i (L.dig y i))) = fun i => L.link x j i w :=
      funext fun i => by rw [chain_link, dw]
    rintro (⟨i, s, _, n, _⟩ | ⟨n, _⟩ | ⟨l, hl, n, _⟩)
    · exact n (L.chain_link ..)
    · exact n en
    · refine n (Prod.ext ?_ (dif_pos hl))
      show L.climb j _ (L.leaf j fun i => L.chain j i (L.dig y i) (w - L.dig y i) (L.link x j i (L.dig y i))) l = _
      rw [en]
      exact L.climb_tree x j l fun t ht => dif_pos (Nat.lt_trans ht hl)
/-- The two verifiers differ in the test of the index only. -/
theorem verify_eq (pk : V) (m : In) (σ : LSig h p V) :
    L.verify pk m σ = (L.verifyAny pk m σ).map fun b => decide (σ.j < 2 ^ h) && b := by
  simp only [verify, verifyAny, Prog.map, Prog.bind, Bool.decide_and]
/-- Hash values as terms. -/
inductive Tm (p : Nat) | atom | step (a : Tm p) | leaf (a : Fin p → Tm p) | node (a b : Tm p)
/-- With terms as hash values there is no collision, for each key, signature and digest. -/
theorem free_terms (L : Lms h p w (Tm p) In HX HY) (x σ y) :
    ¬ Clash { L with step := fun _ _ _ => .step, leaf := fun _ => .leaf, node := fun _ _ => .node } x σ y := by
  rintro (⟨i, s, _, n, e⟩ | ⟨n, e⟩ | ⟨l, _, n, e⟩)
  · exact n (Tm.step.inj e)
  · exact n (Tm.leaf.inj e)
  · unfold join at e
    split at e <;> have := Tm.node.inj e
    · exact n (Prod.ext this.1 this.2)
    · exact n (Prod.ext this.2 this.1)
end Lms
end Frm.Pre
