import LcModel
set_option linter.unusedSectionVars false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable (S : Setting H D K R) (o : Opts)

structure Inv (s : St H D K R) : Prop where
  sh1 : ∀ h c r, s.share h c = some r → S.tgt r = c ∧ 3 ≤ s.npc h r ∧ s.recd h c = some (S.key r)
  lz : o.lose = false → ∀ h r, s.lost h r = false
  nrec : ∀ h r, S.src r ≠ none → s.nal h r = true → s.recd h (S.tgt r) = some (S.key r)
  arec : ∀ h r, S.src r ≠ none → s.apN h r = true → s.recd h (S.tgt r) = some (S.key r)
  ob : ∀ h c q, s.batch h c = some q → S.tgt q = c ∧ 3 ≤ s.npc h q ∧ s.recd h c = some (S.key q) ∧
        (s.share h c = some q ∨ s.lost h q = true)
  oo : ∀ h r q, S.src r = some q → s.oal h r = true → 3 ≤ s.npc h q ∧ s.recd h (S.tgt q) = some (S.key q) ∧
        (s.share h (S.tgt q) = some q ∨ s.lost h q = true)
  oa : ∀ h r q, S.src r = some q → s.apO h r = true → 3 ≤ s.npc h q
  ko : ∀ h r q, S.src r = some q → 1 ≤ s.opc h r → 3 ≤ s.npc h q
  rs1 : ∀ h c r, s.res h c = some r → S.tgt r = c ∧ (S.src r ≠ none → s.recd h c = some (S.key r))
  fl : ∀ h r, s.file h r = true → s.kf r = true
  rk : ∀ h c k, s.recd h c = some k → ∃ r0, S.tgt r0 = c ∧ S.key r0 = k ∧ (S.src r0 = none → 3 ≤ s.npc h r0)
  kr : ∀ h r, 3 ≤ s.npc h r → s.keys h (S.tgt r) = true → s.recd h (S.tgt r) = some (S.key r)
  kn : ∀ h r, S.src r ≠ none → 1 ≤ s.npc h r → s.keys h (S.tgt r) = true → s.recd h (S.tgt r) = some (S.key r)
  u2 : ∀ h r r', 3 ≤ s.npc h r → 3 ≤ s.npc h r' → S.tgt r = S.tgt r' → S.key r = S.key r'
  u1 : ∀ h r r', 3 ≤ s.npc h r → 3 ≤ s.npc h r' → S.tgt r = S.tgt r' → s.lost h r = false →
        s.lost h r' = false → r = r'
  r0 : ∀ h c, 1 ≤ s.rpc h c → ∃ r' r0, s.rf h c = some r' ∧ s.file h r' = true ∧ S.ord c < S.ord (S.tgt r') ∧
        S.tgt r0 = c ∧ S.key r0 = S.key r' ∧ (S.src r0 = none → 3 ≤ s.npc h r0)
  rqb : ∀ h c, 1 ≤ s.rpc h c → s.batch h c = none
  rqo : ∀ h r q, S.src r = some q → 1 ≤ s.rpc h (S.tgt q) → s.oal h r = false
  rqn : ∀ h r, S.src r ≠ none → 1 ≤ s.rpc h (S.tgt r) → s.nal h r = false ∧ s.apN h r = false
  rqg : o.lose = false → ∀ h r, 1 ≤ s.rpc h (S.tgt r) → s.nal h r = false
  rqh : ∀ h r, 2 ≤ s.rpc h (S.tgt r) → s.nal h r = false
  r2 : ∀ h c, 2 ≤ s.rpc h c → s.keys h c = false
  r3 : ∀ h c, 3 ≤ s.rpc h c → s.share h c = none ∧ s.res h c = none
  g0 : ∀ c, s.gu c = true → isRS S c
  g1 : ∀ h c, 1 ≤ s.gpc h c → isRS S c
  g2 : ∀ h c, s.gpc h c = 2 → s.keys h c = false ∧ s.share h c = none ∧ s.res h c = none ∧ s.batch h c = none
  g2n : ∀ h r, s.gpc h (S.tgt r) = 2 → s.nal h r = false ∧ s.apN h r = false
  g2o : ∀ h r q, S.src r = some q → s.gpc h (S.tgt q) = 2 → s.oal h r = false
  e1 : ∀ h r, 3 ≤ s.npc h r → s.lost h r = false → s.share h (S.tgt r) = some r ∨
        (s.keys h (S.tgt r) = false ∧ s.share h (S.tgt r) = none ∧ s.res h (S.tgt r) = none)
  e2 : ∀ h r, 3 ≤ s.npc h r → s.lost h r = false → s.share h (S.tgt r) = some r ∨
        ∃ r'', s.kf r'' = true ∧ S.key r'' = S.key r ∧ S.ord (S.tgt r) < S.ord (S.tgt r'')
  er : ∀ h c, s.erased h c = true → s.keys h c = false ∧ s.share h c = none ∧ s.res h c = none ∧ s.batch h c = none
  ern : ∀ h r, s.erased h (S.tgt r) = true → s.nal h r = false
  ero : ∀ h r q, S.src r = some q → s.erased h (S.tgt q) = true → s.oal h r = false
  akf : ∀ h r q, S.src r = some q → s.apN h r = true → s.kf q = true
  nkf : ∀ h r q, S.src r = some q → 1 ≤ s.npc h r → s.kf q = true
  f4 : ∀ h r, S.prot (S.key r) = true → 3 ≤ s.npc h r → S.fit (S.tgt r) = true
  m1 : ∀ h c r, s.mark h c = some r → allNew S s r 4
  m2 : ∀ h r, 5 ≤ s.npc h r → allNew S s r 4
  k1 : ∀ r, S.prot (S.key r) = true → s.kf r = true → allNew S s r 4
  k2 : ∀ r, S.prot (S.key r) = true → s.kf r = true → S.fit (S.tgt r) = true
  f1 : ∀ r, S.prot (S.key r) = true → s.made r = true → S.fit (S.tgt r) = true
  f2 : ∀ h r, S.prot (S.key r) = true → 1 ≤ s.opc h r → S.fit (S.tgt r) = true
  f3 : ∀ h r, S.prot (S.key r) = true → s.apO h r = true → S.fit (S.tgt r) = true
  c1 : ∀ h c, s.cap h c = true → s.cnt h c = true
  c2 : ∀ h c, s.cnt h c = true → s.adv h c = true
  c3 : ∀ c, S.fit c = true → (S.mem c).countP (fun j => s.cnt j c) ≤ S.f c
  c4 : ∀ h c, s.adv h c = true → s.share h c ≠ none → s.cap h c = true
  bd : ∃ n, ∀ r, s.kf r = true → S.ord (S.tgt r) ≤ n

theorem inv_init : Inv S o (init : St H D K R) := by
  constructor <;> simp [init]

theorem keyIs_some (q : R) (k : K) : keyIs S (some q) k = decide (S.key q = k) := rfl
theorem keyIs_none (k : K) : keyIs S none k = false := rfl
theorem ordLt_some (c : D) (n : Nat) : ordLt S (some c) n = decide (S.ord c < n) := rfl

theorem nodup_len_le {A : Type} [DecidableEq A] : ∀ (W L : List A), W.Nodup → (∀ w ∈ W, w ∈ L) → W.length ≤ L.length
  | [], _, _, _ => by simp
  | a :: W, L, hn, hs => by
    have ha : a ∈ L := hs a (by simp)
    have hn' := List.nodup_cons.mp hn
    have := nodup_len_le W (L.erase a) hn'.2 (fun w hw => by
      have hne : w ≠ a := fun e => hn'.1 (e ▸ hw)
      exact (List.mem_erase_of_ne hne).mpr (hs w (by simp [hw])))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < L.length := List.length_pos_of_mem ha
    simp; omega

theorem exists_not_of_count {A : Type} [DecidableEq A] (W L : List A) (p : A → Bool) (n : Nat) (hn : W.Nodup)
    (hs : ∀ w ∈ W, w ∈ L) (hc : L.countP p ≤ n) (hl : n < W.length) : ∃ w ∈ W, p w = false := by
  apply Classical.byContradiction; intro hno
  have h1 : ∀ w ∈ W, w ∈ L.filter p := fun w hw => by
    rw [List.mem_filter]; refine ⟨hs w hw, ?_⟩
    cases hp : p w with
    | true => rfl
    | false => exact absurd ⟨w, hw, hp⟩ hno
  have := nodup_len_le W _ hn h1
  rw [← List.countP_eq_length_filter] at this; omega

theorem countP_upd {A : Type} [DecidableEq A] (L : List A) (p : A → Bool) (a : A) (b : Bool) (hn : L.Nodup) :
    L.countP (fun j => if j = a then b else p j) ≤ L.countP p + (if b then 1 else 0) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hx : x = a
    · subst hx
      have : L.countP (fun j => if j = x then b else p j) = L.countP p := by
        apply List.countP_congr; intro j hj
        have : j ≠ x := fun e => hn'.1 (e ▸ hj)
        simp [this]
      simp only [List.countP_cons, this]; cases b <;> simp <;> split <;> omega
    · have := ih hn'.2
      simp only [List.countP_cons, hx, if_false]; omega

end Lc
