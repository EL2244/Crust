import Refine.Serac.Proof.Honest.First.Tables
import Refine.Serac.Proof.Terms.Give
/-! # Deposits, hands and the weights of Open as tables -/
noncomputable section
namespace Refine.Serac.Proof.Honest.One
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.Serac.Terms.Proof (tab tab_self tab_congr zeros_eq shift_eq shift_tab range_get zip_range rep rep_run)
open Refine.NunatakCores (Pads Ident deg)
open Refine.NunatakCores.Proof.Honest (cancel sum_listed mem_listed mapM_map sum_upTo sign_K fold_residues many_len)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.Serac.Terms.Proof (atPool_get atKit_get map_get neg_K)

variable {n : ℕ × ℕ} {sh : key.Share} {layer : List Bytes} {S : ℕ} {pool : Bytes} {y : Lot}
/-- The hand pads of helper h and signer l. -/
def hand (kid : Option Bytes) (n : ℕ × ℕ) (key pool : Bytes) (y : Lot) (h l : ℕ) : Both :=
  pads n (handTapes kid key pool y h l).1 (handTapes kid key pool y h l).2
/-- The values of a deposit. -/
def givenP (n : ℕ × ℕ) (sh : key.Share) (layer : List Bytes) (S : ℕ) (pool : Bytes) (y : Lot) (x : Both) (i : ℕ) : Six :=
  x.p[i]! * inSix (weights sh (everyone sh.group.profile)).1 + ((listed S).map fun l => (hand (sealedKid sh.group) n layer[l]! pool y sh.me.val l).p[i]!).sum
def givenK (n : ℕ × ℕ) (sh : key.Share) (layer : List Bytes) (S : ℕ) (pool : Bytes) (y : Lot) (x : Both) (i : ℕ) : K :=
  x.k[i]! * (weights sh (everyone sh.group.profile)).2 + ((listed S).map fun l => (hand (sealedKid sh.group) n layer[l]! pool y sh.me.val l).k[i]!).sum

theorem deposit_tab {x : Both} {b} (hp : x.p.length = n.1) (hk : x.k.length = n.2) (e : deposit sh layer S pool y x = some b) :
    b = (tab n (givenP n sh layer S pool y x) (givenK n sh layer S pool y x)).write := by
  obtain ⟨w, ew, rfl⟩ := Option.map_eq_some_iff.1 e
  have : x.scale (weights sh (everyone sh.group.profile)) = tab n (fun i => x.p[i]! * inSix (weights sh (everyone sh.group.profile)).1)
      fun i => x.k[i]! * (weights sh (everyone sh.group.profile)).2 := by
    rw [tab_self (x.scale _) (n := n) (by simp [Both.scale, hp]) (by simp [Both.scale, hk])]
    exact tab_congr (fun i hi => map_get _ _ (by omega)) fun i hi => map_get _ _ (by omega)
  rw [this] at ew
  rw [fold_some _ _ (fun _ => 1) _ ew]
  simp only [one_smul]
  rfl
theorem hands_tab {x : Both} (e : hands sh layer S pool y = some x) : let n := y.sizes (T sh.group.profile)
    x = tab n (fun i => ((helpers sh.group.profile S).map fun h => (hand (sealedKid sh.group) n layer[h]! pool y h sh.me.val).p[i]!).sum)
      fun i => ((helpers sh.group.profile S).map fun h => (hand (sealedKid sh.group) n layer[h]! pool y h sh.me.val).k[i]!).sum := by
  rw [hands, zeros_eq] at e
  rw [fold_some _ _ (fun _ => 1) _ e]
  simp only [one_smul, Pi.zero_apply, zero_add]
  rfl

theorem mapM_eq {α β : Type} {f : α → Option β} (g : α → β) : ∀ {l : List α} {r}, l.mapM f = some r → (∀ x ∈ l, ∀ b, f x = some b → b = g x) → r = l.map g
  | [], _, e, _ => by cases e; rfl
  | a :: l, _, e, h => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r, er, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rw [List.map_cons, ← h a (by simp) b eb, ← mapM_eq g er fun x hx => h x (by simp [hx])]
theorem kit_sizes {p} (β : Twin) {κ : items.Kit} (h : FitKit p κ) (k : p.kind = .First) :
    (atKit sh β κ).p.length = 1 + T p ∧ (atKit sh β κ).k.length = 63 + T p := by
  have := h.factors.1
  simp only [tagging, k, if_true] at this
  simp [atKit, this]; omega
theorem pool_message {β kits b} (κ₀ : items.Kit) (fit : FitShare sh) (k : sh.group.profile.kind = .First) (hk : ∀ κ ∈ kits, FitKit sh.group.profile κ)
    (e : poolDeposits sh layer S pool β kits = some b) : let t := T sh.group.profile
    b = ((((129, 1) :: List.replicate kits.length (1 + t, 63 + t)).zipIdx).map fun x => (tab x.1
      (if x.2 = 0 then givenP (129, 1) sh layer S pool .pool (atPool sh β)
        else givenP (1 + t, 63 + t) sh layer S pool (.kit (x.2 - 1)) (atKit sh β (kits.getD (x.2 - 1) κ₀)))
      (if x.2 = 0 then givenK (129, 1) sh layer S pool .pool (atPool sh β)
        else givenK (1 + t, 63 + t) sh layer S pool (.kit (x.2 - 1)) (atKit sh β (kits.getD (x.2 - 1) κ₀)))).write).flatten := by
  intro t
  obtain ⟨a, ea, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r, er, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have e1 := deposit_tab (n := (129, 1)) (by simp [atPool, resPs, fit.gamma.1]) (by simp [atPool]) ea
  have e2 := mapM_eq (fun x : items.Kit × ℕ => (tab (1 + t, 63 + t) (givenP (1 + t, 63 + t) sh layer S pool (.kit x.2) (atKit sh β x.1))
      (givenK (1 + t, 63 + t) sh layer S pool (.kit x.2) (atKit sh β x.1))).write) er fun x hx b eb => by
    have s := kit_sizes (sh := sh) β (hk x.1 (List.fst_mem_of_mem_zipIdx hx)) k
    exact deposit_tab (n := (1 + t, 63 + t)) (y := .kit x.2) (x := atKit sh β x.1) s.1 s.2 eb
  rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, if_pos rfl, if_pos rfl, ← e1, e2]
  refine congrArg (a ++ List.flatten ·) ?_
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have hi : i < kits.length := by simpa using h1
  simp [hi]
theorem nonce_message {β g nonces b j} (y₀ : items.Nonce) (hy : ∀ y ∈ nonces, FitNonce sh.group.profile j y)
    (e : nonceDeposits sh layer S pool β g nonces = some b) :
    b = (((List.replicate nonces.length (256, 0)).zipIdx).map fun x => (tab x.1
      (givenP (256, 0) sh layer S pool (.nonce g x.2) (atNonce β (nonces.getD x.2 y₀)))
      (givenK (256, 0) sh layer S pool (.nonce g x.2) (atNonce β (nonces.getD x.2 y₀)))).write).flatten := by
  obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
  have e2 := mapM_eq (fun x : items.Nonce × ℕ => (tab (256, 0) (givenP (256, 0) sh layer S pool (.nonce g x.2) (atNonce β x.1))
      (givenK (256, 0) sh layer S pool (.nonce g x.2) (atNonce β x.1))).write) er fun x hx b eb => by
    have s := (hy x.1 (List.fst_mem_of_mem_zipIdx hx)).u.1
    exact deposit_tab (n := (256, 0)) (y := .nonce g x.2) (x := atNonce β x.1) (by simp [atNonce, resPs, s]) (by simp [atNonce]) eb
  rw [e2]
  refine congrArg List.flatten ?_
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have hi : i < nonces.length := by simpa using h1
  simp [hi]

/-! ## The weights of Open are linear -/
section
variable (k : ℕ) (c : MoulinCores.Chal) (D : ℕ)
def onP (a b e : ℕ → Six) : Six := b 0 - a 128 * inSix D + ∑ i ∈ Finset.range 256, e i * inSix (onU c)[i]! +
  ∑ i ∈ Finset.range 128, a i * inSix (onGamma k c)[i]!
def onK (a b : ℕ → K) : K := ∑ i ∈ Finset.range 64 with (verdict D ^^^ 1).testBit i, if i = 0 then a 0 else b (i - 1)
theorem dot_range {R : Type} [CommRing R] [Inhabited R] (a b : List R) {m : ℕ} (h : min a.length b.length = m) :
    dot a b = ∑ i ∈ Finset.range m, a[i]! * b[i]! := by
  rw [dot, ← sum_upTo]
  congr 1
  refine List.ext_getElem (by simp [h]) fun i h1 _ => ?_
  have : i < a.length ∧ i < b.length := by simpa using h1
  simp [this.1, this.2]
theorem weigh_tab (t : ℕ) (a b e : ℕ → Six) (a' b' e' : ℕ → K) :
    weigh k c D (tab (129, 1) a a') (tab (1 + t, 63 + t) b b') (tab (256, 0) e e') = (onP k c D a b e, onK D a' b') := by
  have lu : (onU c).length = 256 := List.length_ofFn
  have lg : (onGamma k c).length = 128 := List.length_ofFn
  have l1 : (tab (256, 0) e e').p.length = 256 := by rw [tab, List.length_map, List.length_range]
  have l2 : (tab (129, 1) a a').p.length = 129 := by rw [tab, List.length_map, List.length_range]
  have d1 : dot (tab (256, 0) e e').p ((onU c).map inSix) = ∑ i ∈ Finset.range 256, e i * inSix (onU c)[i]! := by
    rw [dot_range _ _ (m := 256) (by rw [l1, List.length_map, lu, min_self])]
    exact Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi; rw [tab_p (n := (256, 0)) this, map_get _ _ (by omega)]
  have d2 : dot (tab (129, 1) a a').p ((onGamma k c).map inSix) = ∑ i ∈ Finset.range 128, a i * inSix (onGamma k c)[i]! := by
    rw [dot_range _ _ (m := 128) (by rw [l2, List.length_map, lg]; rfl)]
    exact Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi; rw [tab_p (n := (129, 1)) (show i < 129 by omega), map_get _ _ (by omega)]
  rw [weigh, onP, onK, d1, d2, tab_p (n := (1 + t, 63 + t)) (show 0 < 1 + t by omega), tab_p (n := (129, 1)) (show 128 < 129 by omega)]
  refine congrArg (Prod.mk _) (Finset.sum_congr rfl fun i hi => ?_)
  have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  cases i with
  | zero => rw [List.getElem!_cons_zero, tab_k (n := (129, 1)) (show 0 < 1 by omega), if_pos rfl]
  | succ i => rw [List.getElem!_cons_succ, tab_k (n := (1 + t, 63 + t)) (show i < 63 + t by omega), if_neg (by omega), Nat.add_sub_cancel]
theorem onP_add (a b e a' b' e' : ℕ → Six) :
    onP k c D (fun i => a i + a' i) (fun i => b i + b' i) (fun i => e i + e' i) = onP k c D a b e + onP k c D a' b' e' := by
  simp only [onP, add_mul, Finset.sum_add_distrib]; ring
theorem onP_sum {ι : Type} (a b e : ι → ℕ → Six) : ∀ L : List ι, onP k c D (fun i => (L.map (a · i)).sum) (fun i => (L.map (b · i)).sum)
    (fun i => (L.map (e · i)).sum) = (L.map fun j => onP k c D (a j) (b j) (e j)).sum
  | [] => by simp [onP]
  | j :: L => by simp only [List.map_cons, List.sum_cons]; rw [onP_add, onP_sum a b e L]
theorem onK_add (a b a' b' : ℕ → K) : onK D (fun i => a i + a' i) (fun i => b i + b' i) = onK D a b + onK D a' b' := by
  rw [onK, onK, onK, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
theorem onK_sum {ι : Type} (a b : ι → ℕ → K) : ∀ L : List ι,
    onK D (fun i => (L.map (a · i)).sum) (fun i => (L.map (b · i)).sum) = (L.map fun j => onK D (a j) (b j)).sum
  | [] => by simp [onK]
  | j :: L => by simp only [List.map_cons, List.sum_cons]; rw [onK_add, onK_sum a b L]
/-- On the weighted products of one holder, the weights give the blinded differences. -/
theorem onP_products (fit : FitShare sh) (β : Twin) (κ : items.Kit) (y : items.Nonce) (hy : y.u.val.length = 256) (L : Six) :
    onP k c D (fun i => (atPool sh β).p[i]! * L) (fun i => (atKit sh β κ).p[i]! * L) (fun i => (atNonce β y).p[i]! * L) =
      L * (β.1 * inSix (statistic k c (resPs y.u.val) (resPs sh.gamma.val) + resP κ.mask - D)) := by
  have lu : (onU c).length = 256 := List.length_ofFn
  have lg : (onGamma k c).length = 128 := List.length_ofFn
  have l1 : (resPs sh.gamma.val).length = 128 := by simp [resPs, fit.gamma.1]
  have l2 : (resPs y.u.val).length = 256 := by simp [resPs, hy]
  have g := atPool_get (sh := sh) (β := β) l1
  have φ : ∀ x, inSix x = AdjoinRoot.of _ x := fun _ => rfl
  rw [onP, g.2, show (atKit sh β κ).p[0]! = β.1 * inSix (resP κ.mask) from rfl, statistic, dot_range _ _ (m := 256) (by simp [lu, l2]),
    dot_range _ _ (m := 128) (by simp [lg, l1]),
    Finset.sum_congr rfl fun i hi => show (atNonce β y).p[i]! * L * inSix (onU c)[i]! = L * β.1 * inSix ((onU c)[i]! * (resPs y.u.val)[i]!) by
      rw [atNonce, map_get _ _ (by have := Finset.mem_range.1 hi; omega), φ (_ * _), map_mul, ← φ, ← φ]; ring,
    Finset.sum_congr rfl fun i hi => show (atPool sh β).p[i]! * L * inSix (onGamma k c)[i]! =
        L * β.1 * inSix ((onGamma k c)[i]! * (resPs sh.gamma.val)[i]!) by
      rw [g.1 i (Finset.mem_range.1 hi), φ (_ * _), map_mul, ← φ, ← φ]; ring, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [φ, map_sub, map_add, map_sum]
  ring
theorem onK_products {p} (β : Twin) {κ : items.Kit} (h : FitKit p κ) (L : K) :
    onK D (fun i => (atPool sh β).k[i]! * L) (fun i => (atKit sh β κ).k[i]! * L) = L * (β.2 * failing (deg sh.group.profile.cores) κ D) := by
  rw [onK, failing, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  split_ifs with z
  · rw [z, h.one, show (atPool sh β).k[0]! = β.2 from rfl, show inE (deg sh.group.profile.cores) 1 = 1 from SeedEngine.Proof.digits_one ..]; ring
  · rw [(atKit_get κ).1 _ (by omega), show i - 1 + 1 = i by omega]; ring
end

/-- All holders are the signers and the helpers. -/
theorem sum_all {p} {M : Type} [AddCommMonoid M] (hp : Row p) (hS : Chosen p S) (g : ℕ → M) :
    ∑ j ∈ members (everyone p), g j = ∑ j ∈ members S, g j + ((helpers p S).map g).sum := by
  have hN := hp.sizes
  rw [helpers, ← List.sum_toFinset g (List.nodup_range.filter _), ← Finset.sum_union (Finset.disjoint_left.2 fun j a b => by
    simp [members] at a b; simp [a.2] at b)]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  have lt : j ∈ members S → j < N p := hS.lt
  simp only [members, everyone, Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow_sub_one, Finset.mem_union, List.mem_toFinset,
    List.mem_filter, List.mem_range, decide_eq_true_eq, Bool.not_eq_true'] at lt ⊢
  cases e : S.testBit j <;> simp [e] at lt ⊢ <;> omega
theorem card_all {p} (hp : Row p) : (members (everyone p)).card = N p := by
  have hN := hp.sizes
  rw [show members (everyone p) = Finset.range (N p) from Finset.ext fun j => by
    simp only [members, everyone, Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega, Finset.card_range]

end Refine.Serac.Proof.Honest.One
