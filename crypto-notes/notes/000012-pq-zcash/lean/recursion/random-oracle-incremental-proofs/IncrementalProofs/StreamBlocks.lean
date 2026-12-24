import IncrementalProofs.StreamDepthSize
import IncrementalProofs.TrueTables
import IncrementalProofs.BatchCounts
/-! Stream forms with depth and size, on blocks: undoing io, selectors, tensor and syndrome weights. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2] {lam : ℕ}

def bR (K : Type) [Field K] {lam : ℕ} (n : ℕ) (y : Row lam n) : Fin (bits lam n) → K := toB n (bvn n y)
theorem pf_tw {T A : Type} [AddCommGroup A] [Module K A] {inp : T → A} {a : T → Fin lam → K}
    (h : Nx K inp 0 0 a) (θ : Ten K lam) : PF K inp 0 0 lam fun t => ext (tw θ) (a t) := by
  have := PF.prod univ fun i _ => ((h.app i).smul (θ i true - θ i false)).add (Nx.const (s := 0) (θ i false))
  simp only [card_univ, Fintype.card_fin] at this
  refine this.of_eq fun t => ?_
  have := prod_univ_sum (fun _ : Fin lam => (univ : Finset Bool))
    (fun i b => (if b then a t i else 1 - a t i) * θ i b)
  simp only [Fintype.piFinset_univ] at this
  simp only [ext, eqw, tw, smul_eq_mul, ← prod_mul_distrib, ← this]
  exact prod_congr rfl fun i _ => by simp; ring
theorem pf_mle : ∀ {n} {W : Row lam n → K}, Tens n W → PF K (toB n) 0 0 (bits lam n) (mle W)
  | 0, W, _ => PF.const (mle W ())
  | n+1, W, ⟨θ, W', h, e⟩ => ((pf_tw nx_fst θ).mul
      ((pf_mle h).comp (fun p : Pt K lam (n+1) => p.2) nx_snd)).of_eq fun p => by
        simp only [mle]
        rw [ip_succ]
        simp only [ip, ext, smul_eq_mul, mul_sum, sum_mul]
        exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by rw [e (j, y)]; ring
theorem pf_tens {n} {W : Row lam n → K} (h : Tens n W) : PF K (bR K n) 0 0 (bits lam n) W :=
  ((pf_mle h).comp (bvn n) Nx.refl).of_eq (mle_bvn W)
theorem tens_eqn : ∀ n (r : Pt K lam n), Tens n (eqn n r)
  | 0, _ => trivial
  | n+1, r => ⟨fun i => ln (r.1 i), _, tens_eqn n r.2, fun _ => rfl⟩
theorem tens_zero : ∀ n, Tens n (0 : Row lam n → K)
  | 0 => trivial
  | n+1 => ⟨0, 0, tens_zero n, fun _ => by simp⟩
theorem bR_fst {n} : Nx K (bR K (n+1)) 0 0 fun p : Row lam (n+1) => (bv p.1 : _ → K) := nx_fst.pull (bvn (n+1))
theorem bR_snd {n} : Nx K (bR K (n+1)) 0 0 fun p : Row lam (n+1) => bR K n p.2 := nx_snd.pull (bvn (n+1))
theorem pf_eqw {n} (r : Fin lam → K) : PF K (bR K (n+1)) 0 0 lam fun p : Row lam (n+1) => eqw r p.1 :=
  (pf_tw bR_fst fun i => ln (r i)).of_eq fun _ => ext_bv _ _
theorem PM.X.bool {dx n' n d s : ℕ} {f : Row lam n' → Row lam n} {φ : PM K dx f} (h : φ.X d s) :
    Nx K (bR K n') d s fun y => bR K n (f y) := (Nx.pull (bvn n') h).of_eq fun y => by rw [φ.agree]; rfl
theorem nx_lc {a : ℕ} {T : Type} (inp : T → Fin a → K) (g : Fin a → K) (c : ℕ) :
    Nx K inp 0 0 fun t => lc g c (inp t) :=
  (Nx.sum univ fun i _ => ((Nx.refl (d := 0) (s := 0)).app i).smul (g i ^ 2 ^ c)).of_eq fun t => by
    simp [lc, mul_comm]
theorem pow_num : ∀ {a : ℕ} (t : Fin a → Bool) (x : K),
    x ^ num t = ∏ i : Fin a, if t i then x ^ 2 ^ (i : ℕ) else 1
  | 0, _, _ => by simp [num]
  | a+1, t, x => by
      rw [num, pow_add, pow_mul, pow_num, Fin.prod_univ_succ]
      congr 1
      · split_ifs <;> simp
      · simp only [Fin.tail, Fin.val_succ, ← pow_mul, ← pow_succ']

variable {dk sk : ℕ}
def OpR (K : Type) [Field K] (dk sk v : ℕ) {n n'} (g : Row lam n → Row lam n') (fac : Row lam n → K) : Prop :=
  ∃ k, k + bits lam n' ≤ bits lam n ∧ Op K (bR K n) (bR K n') (v * dk) (v * sk) k g fac
/-- ph is undone by a map g and a flag -/
def Undo (K : Type) [Field K] (dk sk v : ℕ) {n n'} (ph : Row lam n' → Row lam n) : Prop :=
  ∃ g fac, OpR K dk sk v g fac ∧ ∀ y y', (if g y = y' then fac y else 0) = if y = ph y' then 1 else 0
theorem Undo.up {v n n'} {ph : Row lam n' → Row lam n} : Undo K dk sk v ph →
    Undo K dk sk v (n := n+1) (n' := n'+1) fun p => (p.1, ph p.2)
  | ⟨g, fac, ⟨k, hk, a, b⟩, e⟩ => ⟨fun p => (p.1, g p.2), fun p => fac p.2, ⟨k, by simp only [bits]; omega,
      (nx_cons (b := fun p : Row lam (n+1) => bvn n' (g p.2)) (bR_fst.mono (Nat.zero_le _) le_rfl)
        (bR_snd.comp0 (a.pull fun p : Row lam (n+1) => p.2))).mono le_rfl (by omega),
      (b.comp (fun p : Row lam (n+1) => p.2) bR_snd).mono (by omega) (by omega) le_rfl⟩,
      fun y y' => by
        have h1 : @Eq (Row lam (n'+1)) (y.1, g y.2) y' ↔ y.1 = y'.1 ∧ g y.2 = y'.2 := Prod.ext_iff
        have h2 : y = ((y'.1, ph y'.2) : Row lam (n+1)) ↔ y.1 = y'.1 ∧ y.2 = ph y'.2 := Prod.ext_iff
        have := e y.2 y'.2
        rw [if_congr (Iff.trans Iff.rfl h1) rfl rfl, if_congr h2 rfl rfl, ite_and, ite_and, this]⟩
theorem undo_perm {dx n} (κ : Equiv.Perm (Row lam n)) {φ : PM K dx κ} (h : φ.X dk sk) :
    Undo K dk sk 1 κ.symm :=
  ⟨κ, fun _ => 1, ⟨0, by omega, h.bool.mono (by omega) (by omega), PF.const 1⟩, fun y y' => by
    simp [κ.eq_symm_apply]⟩
theorem undo_aux {n v} (h : Row lam n → Blk lam) (fac : Row lam (n+1) → K)
    (hf : PF K (bR K (n+1)) (v * dk) (v * sk) lam fac) (e : ∀ p, fac p = if p.1 = h p.2 then 1 else 0) :
    Undo K dk sk v (n := n+1) fun y => (h y, y) :=
  ⟨fun p => p.2, fac, ⟨lam, le_rfl, bR_snd.mono (Nat.zero_le _) (Nat.zero_le _), hf⟩, fun y y' => by
    have h2 : y = ((h y', y') : Row lam (n+1)) ↔ y.1 = h y' ∧ y.2 = y' := Prod.ext_iff
    simp only [h2, e]
    by_cases a : y.2 = y' <;> simp [a]⟩
theorem undo_blk {n} (d : Blk lam) : Undo K dk sk 0 (n := n+1) fun y => (d, y) :=
  undo_aux (fun _ => d) _ ((pf_eqw (bv d)).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl) fun p => by
    rw [eqw_bv]
theorem undo_graph {dx n} {h : Row lam n → Blk lam} {φ : PH K dx h} (x : φ.X dk sk) :
    Undo K dk sk 1 (n := n+1) fun y => (h y, y) :=
  undo_aux h _ (((pf_eqw 0).comp _ x.shear.bool).mono (by omega) (by omega) le_rfl) fun p =>
    Sys.eqw_xor _ _

variable {I W M M' : Type} [AddCommGroup W] [Module K W] [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M'] {m : ℕ} {row : I → (Fin m → Bool) → W} {N v v' : ℕ}
/-- a table after v maps undone; the factors number at most the bits dropped -/
def RT (K : Type) [Field K] [Module K W] [Module K M] (row : I → (Fin m → Bool) → W) (dk sk N v : ℕ) {n}
    (u : I → Row lam n → M) : Prop :=
  bits lam n ≤ m ∧ Rep K row N (bR K n) (v * dk) (v * sk) (m - bits lam n) u
theorem RT.op {n n'} {u : I → Row lam n → M} {u' : I → Row lam n' → M} {g fac} (h : RT K row dk sk N v u)
    (o : OpR K dk sk v' g fac) (hu : ∀ i y', u' i y' = ∑ y, (if g y = y' then fac y else 0) • u i y) :
    RT K row dk sk N (v + v') u' := by
  obtain ⟨k, hk, o⟩ := o
  have := h.1
  exact ⟨by omega, (h.2.op o (by convert hu)).mono le_rfl (add_mul ..).ge (add_mul ..).ge (by omega)⟩
theorem RT.undo {n n'} {u : I → Row lam n → M} {ph : Row lam n' → Row lam n} (h : RT K row dk sk N v u) :
    Undo K dk sk v' ph → RT K row dk sk N (v + v') fun i y => u i (ph y)
  | ⟨_, _, o, e⟩ => h.op o fun i y => by simp [e]
theorem RT.map {n} {u : I → Row lam n → M} (h : RT K row dk sk N v u) (φ : M →ₗ[K] M') :
    RT K row dk sk N v fun i y => φ (u i y) := ⟨h.1, h.2.map φ⟩
theorem RT.of_eq {n} {u u' : I → Row lam n → M} (h : RT K row dk sk N v u) (e : ∀ i y, u i y = u' i y) :
    RT K row dk sk N v u' := ⟨h.1, h.2.of_eq e⟩
theorem rt_base {n} {row : I → (Fin (bits lam n) → Bool) → W} :
    RT K row dk sk 1 0 fun i (y : Row lam n) => row i (toB n y) :=
  ⟨le_rfl, (Rep.base (eB Bool lam n).symm (Nx.refl.of_eq fun t => by
    rw [bR, toB_bvn]; exact congrArg bv (to_of n t).symm)).mono le_rfl (by omega) (by omega) (by omega)⟩

def Ch.X (dk sk : ℕ) {dx t : ℕ} : ∀ {n}, Ch K dx lam t n → Prop
  | _, .nil => True
  | _, .snoc c _ ph φ => c.X dk sk ∧ φ.X dk sk ∧ Undo K dk sk 1 ph
theorem Ch.X.plus {dx t : ℕ} : ∀ {n} {c : Ch K dx lam t n}, c.X dk sk → c.plus.X dk sk
  | _, .nil, _ => trivial
  | _, .snoc _ _ _ _, h => ⟨h.1.plus, h.2.1.up, h.2.2.up⟩
theorem RT.chain {dx t : ℕ} {u : I → Row lam t → M} (h : RT K row dk sk N 0 u) :
    ∀ {n} {c : Ch K dx lam t n}, c.X dk sk → RT K row dk sk N c.len fun i y => u i (c.io y)
  | _, .nil, _ => h
  | _, .snoc _ _ _ _, x => (RT.chain h x.1).undo x.2.2

theorem linR_famX {Cq : Type} [AddCommGroup Cq] [Module K Cq] {q : W → Cq} [Module.Finite K M] [MsgSpace K M] {B : Bd m}
    {D dV sV n k : ℕ} (hK : D + 2 ≤ Fintype.card K) (hD : D + 2 ≤ B.NK) (h1 : dV + 1 ≤ B.dw)
    (h2 : sV + 1 ≤ B.sw) {V : Pt K lam n → K} {V' : Row lam n → K}
    (h : Deg D V ∧ ∀ y, V (bvn n y) = V' y) (hV : Nx K (toB n) dV sV V) {u : I → Row lam n → M}
    (hu : Rep K row B.N (bR K n) B.d B.s k u) (hk : k + bits lam n ≤ B.km) {z : I → M}
    (hz : ∀ i, ip V' (u i) = z i) : Fam (B.C K q row) (PostEq u) (fun i => linR D n V (z i)) := by
  refine Fam.bind (lin_famX hK hD h1 h2 _ _ h.1.indDeg
    (Nx.comp0 (Nx.refl.of_eq fun x => (to_of n x).symm) (hV.pull (ofB n))) k (fun i y => u i (ofB n y))
    (hu.op (dg := 0) (sg := 0) (kg := 0) (g := toB n) ⟨Nx.refl.of_eq (toB_bvn n), PF.const 1⟩
      fun i y => ?_) hk z fun i => ?_) ?_
  · have : ∀ x, toB n x = y ↔ x = ofB n y := fun x => (eB Bool lam n).eq_symm_apply.symm
    simp [this]
  · rw [← hz]; unfold ip wsum; rw [← (eB Bool lam n).sum_comp]
    exact sum_congr rfl fun y _ => by simp only [eB, Equiv.coe_fn_mk, of_to, ofB_bv, h.2]
  · rintro _ ⟨r, rfl⟩
    exact .ret _ ⟨ofB n r, funext fun i => by rw [ip_eqn, to_of]⟩
#print axioms linR_famX
#print axioms RT.chain
end IncrementalProofs
