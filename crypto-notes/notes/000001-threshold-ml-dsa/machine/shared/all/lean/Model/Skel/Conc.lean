import Model.Skel.Prog
namespace Skel
open Dist Prog

abbrev Hist (Q A : Type) := List (Q × A)

/-- The bound of one system pair, for all adaptive strategies that output their history. -/
def HistRenyi {Q A : Type} (b : Nat) (P S : Sys Q A) (R : Rat) : Prop :=
  ∀ T : Prog Q A (Hist Q A), RenyiLe b (T.out P) (T.out S) R

/-- The bound of one system pair, for all adaptive programs with any output. -/
def SysRenyi {Q A : Type} (b : Nat) (P S : Sys Q A) (R : Rat) : Prop :=
  ∀ (α : Type) (T : Prog Q A α), RenyiLe b (T.out P) (T.out S) R

section
variable {Q A α : Type} [DecidableEq A]

def post (S : Sys Q A) : Hist Q A → Dist S.σ
  | [] => S.init
  | (q, a) :: h => (post S h).bind (fun s =>
      (S.step s q).bind (fun r => if r.1 = a then Dist.pure r.2 else Dist.zero))

def beh (S : Sys Q A) (h : Hist Q A) : Rat := (post S h).mass

theorem beh_nonneg (S : Sys Q A) (h : Hist Q A) : 0 ≤ beh S h := (post S h).mass_nonneg

theorem E_post_cons (S : Sys Q A) (q : Q) (a : A) (h : Hist Q A) (G : S.σ → Rat) :
    (post S ((q, a) :: h)).E G
      = (post S h).E (fun s => (S.step s q).E (fun r => if r.1 = a then G r.2 else 0)) := by
  simp only [post, E_bind]
  exact E_congr _ (fun s => E_congr _ (fun r => by split <;> simp))

def treeE (uA : List A) (p : Hist Q A → Rat) : Prog Q A α → Hist Q A → (α → Rat) → Rat
  | .ret x, h, f => p h * f x
  | .ask q k, h, f => lsum uA (fun a => treeE uA p (k a) ((q, a) :: h) f)
  | .coin d k, h, f => d.E (fun b => treeE uA p (k b) h f)

theorem E_run_post {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA) (S : Sys Q A)
    (T : Prog Q A α) (h : Hist Q A) (f : α → Rat) :
    (post S h).E (fun s => (T.run S.step s).E (fun r => f r.1)) = treeE uA (beh S) T h f := by
  induction T generalizing h with
  | ret x => simp only [run, E_pure, treeE, beh]; exact E_const _ _
  | ask q k ih =>
    simp only [run, E_bind, treeE]
    have h1 : ∀ a, treeE uA (beh S) (k a) ((q, a) :: h) f
        = (post S h).E (fun s => (S.step s q).E (fun r =>
            if r.1 = a then ((k a).run S.step r.2).E (fun r => f r.1) else 0)) :=
      fun a => by rw [← ih a, E_post_cons]
    rw [lsum_congr (fun a _ => h1 a), ← E_lsum]
    apply E_congr; intro s
    rw [← E_lsum]
    apply E_congr; intro r
    exact (lsum_ite_eq hn (hA r.1) (fun a => ((k a).run S.step r.2).E (fun r => f r.1))).symm
  | coin d k ih =>
    simp only [run, E_bind, treeE]
    rw [E_comm]; exact E_congr _ (fun b => ih b h)

theorem E_out {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA) (S : Sys Q A)
    (T : Prog Q A α) (f : α → Rat) : (T.out S).E f = treeE uA (beh S) T [] f := by
  rw [← E_run_post hn hA]; simp [out, post]

end

structure Pot {Q A : Type} (b : Nat) (uA : List A) (p s : Hist Q A → Rat) (R : Rat)
    (V : Nat → Hist Q A → Rat) : Prop where
  pnn : ∀ h, 0 ≤ p h
  snn : ∀ h, 0 ≤ s h
  ac : ∀ h, s h = 0 → p h = 0
  leaf : ∀ n h, atom b (p h) (s h) ≤ V n h
  step : ∀ n h q, lsum uA (fun a => V n ((q, a) :: h)) ≤ V (n+1) h
  mono : ∀ n h, V n h ≤ V (n+1) h
  root : ∀ n, V n [] ≤ R

theorem Pot.nonneg {Q A : Type} {b : Nat} {uA : List A} {p s : Hist Q A → Rat} {R : Rat}
    {V : Nat → Hist Q A → Rat} (H : Pot b uA p s R V) (n : Nat) (h : Hist Q A) : 0 ≤ V n h :=
  Rat.le_trans (atom_nonneg b (H.pnn h) (H.snn h)) (H.leaf n h)

section fromPot
variable {Q A α : Type}

def treePair (uA : List A) (p s : Hist Q A → Rat)
    (ok : ∀ h, 0 ≤ p h ∧ 0 ≤ s h ∧ (s h = 0 → p h = 0)) : Prog Q A α → Hist Q A → Pairing α
  | .ret x, h => ⟨[(x, p h, s h)], by intro t ht; simp at ht; subst ht; exact ok h⟩
  | .ask q k, h => Pairing.bind ⟨uA.map (fun a => (a, 1, 1)), by
        intro t ht; obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht; simp⟩
      (fun a => treePair uA p s ok (k a) ((q, a) :: h))
  | .coin d k, h => (Pairing.diag d).bind (fun b => treePair uA p s ok (k b) h)

theorem treePair_EP (uA : List A) (p s : Hist Q A → Rat) (ok) (T : Prog Q A α) (h : Hist Q A)
    (f : α → Rat) : (treePair uA p s ok T h).EP f = treeE uA p T h f := by
  induction T generalizing h with
  | ret x => simp [treePair, Pairing.EP, treeE]
  | ask q k ih =>
    simp only [treePair, Pairing.EP_bind, treeE, ih]
    unfold Pairing.EP; rw [lsum_map]; simp
  | coin d k ih => simp only [treePair, Pairing.EP_bind, treeE, ih, Pairing.EP_diag]

theorem treePair_EQ (uA : List A) (p s : Hist Q A → Rat) (ok) (T : Prog Q A α) (h : Hist Q A)
    (f : α → Rat) : (treePair uA p s ok T h).EQ f = treeE uA s T h f := by
  induction T generalizing h with
  | ret x => simp [treePair, Pairing.EQ, treeE]
  | ask q k ih =>
    simp only [treePair, Pairing.EQ_bind, treeE, ih]
    unfold Pairing.EQ; rw [lsum_map]; simp
  | coin d k ih => simp only [treePair, Pairing.EQ_bind, treeE, ih, Pairing.EQ_diag]

theorem exists_bound {ι : Type} (u : List ι) (Pr : ι → Nat → Prop)
    (hm : ∀ i n m, Pr i n → n ≤ m → Pr i m) (h : ∀ i, ∃ n, Pr i n) :
    ∃ n, ∀ i ∈ u, Pr i n := by
  induction u with
  | nil => exact ⟨0, by simp⟩
  | cons x u ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm'⟩ := h x
    refine ⟨max n m, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hm _ _ _ hm' (Nat.le_max_right ..)
    · exact hm _ _ _ (hn i hi) (Nat.le_max_left ..)

theorem exists_depth {uA : List A} (hA : ∀ a, a ∈ uA) (T : Prog Q A α) :
    ∃ n, Budget (fun _ => 1) T n := by
  induction T with
  | ret x => exact ⟨0, trivial⟩
  | ask q k ih =>
    obtain ⟨n, hn⟩ := exists_bound uA (fun a n => Budget (fun _ => 1) (k a) n)
      (fun _ _ _ h hnm => h.mono hnm) ih
    exact ⟨n + 1, by simp, fun a => by simpa using hn a (hA a)⟩
  | coin d k ih =>
    obtain ⟨n, hn⟩ := exists_bound (d.atoms.map Prod.fst) (fun a n => Budget (fun _ => 1) (k a) n)
      (fun _ _ _ h hnm => h.mono hnm) ih
    exact ⟨n, fun b ⟨w, hw, _⟩ => hn b (List.mem_map.mpr ⟨_, hw, rfl⟩)⟩

theorem treePair_S_le {b : Nat} {uA : List A} {p s : Hist Q A → Rat} {R : Rat}
    {V : Nat → Hist Q A → Rat} (H : Pot b uA p s R V) (ok) (T : Prog Q A α) (n : Nat)
    (hT : Budget (fun _ => 1) T n) (h : Hist Q A) : (treePair uA p s ok T h).S b ≤ V n h := by
  induction T generalizing n h with
  | ret x => simpa [treePair, Pairing.S, Pairing.SV] using H.leaf n h
  | ask q k ih =>
    obtain ⟨h1, h2⟩ := hT
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h1; omega⟩
    refine Rat.le_trans ?_ (H.step m h q)
    simp only [treePair, Pairing.S, Pairing.SV_bind]
    unfold Pairing.SV; rw [lsum_map]
    apply lsum_le; intro a _
    have := ih a m (by simpa using h2 a) ((q, a) :: h)
    simp only [atom_self, Rat.one_mul]
    exact this
  | coin d k ih =>
    simp only [treePair, Pairing.S, Pairing.SV_bind, Pairing.SV_diag]
    exact d.E_le_const (H.nonneg n h) (fun x hx => ih x n (hT x hx) h)

theorem sysRenyi_of_pot [DecidableEq A] {b : Nat} {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA)
    {P S : Sys Q A} {R : Rat} {V : Nat → Hist Q A → Rat} (H : Pot b uA (beh P) (beh S) R V) :
    SysRenyi b P S R := by
  intro α T
  have ok : ∀ h, 0 ≤ beh P h ∧ 0 ≤ beh S h ∧ (beh S h = 0 → beh P h = 0) :=
    fun h => ⟨H.pnn h, H.snn h, H.ac h⟩
  obtain ⟨n, hT⟩ := exists_depth hA T
  refine ⟨treePair uA _ _ ok T [], fun f => ?_, fun f => ?_, ?_⟩
  · rw [treePair_EP, E_out hn hA]
  · rw [treePair_EQ, E_out hn hA]
  · exact Rat.le_trans (treePair_S_le H ok T n hT []) (H.root n)

end fromPot

section toPot
variable {Q A : Type}

def lmax {ι : Type} : List ι → Rat → (ι → Rat) → Rat
  | [], c, _ => c
  | x :: u, c, f => if lmax u c f ≤ f x then f x else lmax u c f

theorem le_lmax_base {ι : Type} (u : List ι) (c : Rat) (f : ι → Rat) : c ≤ lmax u c f := by
  induction u with
  | nil => exact Rat.le_refl
  | cons x u ih => simp only [lmax]; split <;> grind

theorem le_lmax {ι : Type} (u : List ι) (c : Rat) (f : ι → Rat) {y : ι} (hy : y ∈ u) :
    f y ≤ lmax u c f := by
  induction u with
  | nil => simp at hy
  | cons x u ih =>
    simp only [lmax]
    rcases List.mem_cons.mp hy with rfl | hy
    · split <;> grind
    · have := ih hy; split <;> grind

theorem lmax_attained {ι : Type} (u : List ι) (c : Rat) (f : ι → Rat) :
    lmax u c f = c ∨ ∃ y, lmax u c f = f y := by
  induction u with
  | nil => exact Or.inl rfl
  | cons x u ih =>
    simp only [lmax]; split
    · exact Or.inr ⟨x, rfl⟩
    · exact ih

theorem lmax_le {ι : Type} (u : List ι) {c m : Rat} {f : ι → Rat} (hc : c ≤ m)
    (hf : ∀ y ∈ u, f y ≤ m) : lmax u c f ≤ m := by
  induction u with
  | nil => exact hc
  | cons x u ih =>
    simp only [lmax]; split
    · exact hf x (by simp)
    · exact ih (fun y hy => hf y (by simp [hy]))

def value (uQ : List Q) (uA : List A) (φ : Hist Q A → Rat) : Nat → Hist Q A → Rat
  | 0, h => φ h
  | n + 1, h => lmax uQ (φ h) (fun q => lsum uA (fun a => value uQ uA φ n ((q, a) :: h)))

def Records : Prog Q A (Hist Q A) → Hist Q A → Prop
  | .ret x, h => x = h
  | .ask q k, h => ∀ a, Records (k a) ((q, a) :: h)
  | .coin _ _, _ => False

theorem value_attained (uQ : List Q) (uA : List A) (φ : Hist Q A → Rat) (n : Nat) (h : Hist Q A) :
    ∃ T : Prog Q A (Hist Q A), Records T h ∧ treeE uA φ T h (fun _ => 1) = value uQ uA φ n h := by
  induction n generalizing h with
  | zero => exact ⟨.ret h, rfl, by simp [treeE, value]⟩
  | succ n ih =>
    rcases lmax_attained uQ (φ h)
      (fun q => lsum uA (fun a => value uQ uA φ n ((q, a) :: h))) with e | ⟨q, e⟩
    · exact ⟨.ret h, rfl, by simp [treeE, value, e]⟩
    · obtain ⟨k, hk⟩ := Classical.axiomOfChoice (fun a => ih ((q, a) :: h))
      refine ⟨.ask q k, fun a => (hk a).1, ?_⟩
      simp only [treeE, value]; rw [e]
      exact lsum_congr (fun a _ => (hk a).2)

theorem treeE_records (uA : List A) (p s φ : Hist Q A → Rat) (c d : Rat) (f g : Hist Q A → Rat)
    (e : ∀ h, c * (p h * f h) - d * (s h * g h) = φ h)
    (T : Prog Q A (Hist Q A)) (h : Hist Q A) (hT : Records T h) :
    c * treeE uA p T h f - d * treeE uA s T h g = treeE uA φ T h (fun _ => 1) := by
  induction T generalizing h with
  | ret x => cases hT; simp only [treeE]; rw [e]; simp
  | ask q k ih =>
    simp only [treeE]
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_sub]
    exact lsum_congr (fun a _ => ih a _ (hT a))
  | coin d k ih => exact absurd hT id

def follow [DecidableEq A] : List (Q × A) → Prog Q A (Hist Q A)
  | [] => .ret []
  | (q, a) :: l => .ask q (fun a' => if a' = a then follow l else .ret [(q, a')])

theorem treeE_follow [DecidableEq A] {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA)
    (p : Hist Q A → Rat) (l : List (Q × A)) (h : Hist Q A) :
    treeE uA p (follow l) h (fun x => ind x.isEmpty) = p (l.reverse ++ h) := by
  induction l generalizing h with
  | nil => simp [follow, treeE]
  | cons x l ih =>
    obtain ⟨q, a⟩ := x
    simp only [follow, treeE]
    have : ∀ a', treeE uA p (if a' = a then follow l else .ret [(q, a')]) ((q, a') :: h)
        (fun x => ind x.isEmpty) = if a = a' then p (l.reverse ++ ((q, a') :: h)) else 0 := by
      intro a'
      by_cases e : a' = a
      · subst e; simp [ih]
      · have e' : ¬ a = a' := fun x => e x.symm
        simp [e, e', treeE]
    rw [lsum_congr (fun a' _ => this a'), lsum_ite_eq hn (hA a)]
    simp

theorem pot_of_histRenyi [DecidableEq A] {b : Nat} {uQ : List Q} (hQ : ∀ q, q ∈ uQ)
    {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA) {P S : Sys Q A} {R : Rat}
    (H : HistRenyi b P S R) :
    Pot b uA (beh P) (beh S) R (value uQ uA (fun h => atom b (beh P h) (beh S h))) := by
  have hac : ∀ h, beh S h = 0 → beh P h = 0 := by
    intro h h0
    have := (H (follow h.reverse)).ac (g := fun x => ind x.isEmpty) (fun _ => ind_nonneg _)
      (by rw [E_out hn hA, treeE_follow hn hA]; simp [h0])
    rw [E_out hn hA, treeE_follow hn hA] at this
    simpa using this
  have hleaf : ∀ n h, atom b (beh P h) (beh S h)
      ≤ value uQ uA (fun h => atom b (beh P h) (beh S h)) n h := by
    intro n h
    cases n with
    | zero => exact Rat.le_refl
    | succ n => exact le_lmax_base ..
  refine ⟨beh_nonneg P, beh_nonneg S, hac, hleaf, fun n h q => le_lmax uQ _ _ (hQ q), ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact fun h => le_lmax_base ..
    | succ n ih =>
      intro h
      exact lmax_le uQ (le_lmax_base ..) (fun q hq =>
        Rat.le_trans (lsum_le (fun a _ => ih _))
          (le_lmax uQ _ (fun q => lsum uA (fun a => value uQ uA _ (n+1) ((q, a) :: h))) hq))
  · intro n
    obtain ⟨T, hT, e⟩ := value_attained uQ uA (fun h => atom b (beh P h) (beh S h)) n []
    have hy := (H T).young (g := fun _ => 1) (k := fun h => beh P h / beh S h) test_one
      (fun h => div_nonneg' (beh_nonneg P h) (beh_nonneg S h))
    rw [E_out hn hA, E_out hn hA, treeE_records uA _ _ (fun h => atom b (beh P h) (beh S h))
      _ _ _ _ (fun h => by rw [← atom_young_eq b (hac h)]; simp) T [] hT, e] at hy
    exact hy

end toPot
end Skel
