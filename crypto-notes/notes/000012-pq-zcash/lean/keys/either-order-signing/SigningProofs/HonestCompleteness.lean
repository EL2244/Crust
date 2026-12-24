import SigningProofs.RuleMutants
import SigningProofs.ClassDefinitions
/-! Honest hosts and devices pass (all c, T, th, both forms); a call's rows repeat all or none. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
section
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
/-- Authorise(plan, range, quorum): places pl hold the keys key 0, .. -/
structure Job (E : Env W) where
  b : Head W
  lo : Nat
  cs : List (Open W)
  a : Acct W
  pl : List Nat
  key : Nat → E.I
def Job.hi (J : Job E) : Nat := J.lo + J.cs.length
structure Job.Ok (J : Job E) : Prop where
  hi : J.hi E < 2 ^ 16 ∧ 0 < G.C
  cell : ∀ k c, J.cs[k]? = some c → J.b.As[J.lo + k]? = some (c.word E) ∧ c.al = hs E (alC E G c.z J.lo (J.hi E)) ∧
    c.os = c.on E (J.a.au E G) ∧ c.os.length = G.C
  th : 1 ≤ J.a.th ∧ J.a.th ≤ G.T ∧ J.a.th < 2 ^ 16 ∧ J.pl.length = J.a.th
  rise : J.pl.Pairwise (· < ·)
  place : ∀ n p, J.pl[n]? = some p → p < 2 ^ G.d ∧ J.a.ks[p]? = some (pw E G (J.key n))
def hostRow (a : Acct W) (i : E.I) (p : Nat) (x : E.X) : LRow E :=
  ⟨kap E G (E.kap0 i) (E.t i), E.top (E.t i), x, E.uw i, AppendTrees.path (nd E.o TermJoins.pn) (z E) G.d a.ks p⟩
/-- the host's witness for cell j; ky n = the key of row n (a dummy's too), xs n = (r, -e') -/
def Job.wit (J : Job E) (j : Nat) (ky : Nat → E.I) (xs : Nat → E.X) : LWit E :=
  let c := J.cs.getD (j - J.lo) ⟨z E, z E, z E, [], []⟩; let p := J.cs.getD (j - J.lo - 1) c
  ⟨J.b.As.getD ((if j = 0 then J.b.As.length else j) - 1) (z E), J.b.As.getD j (z E), J.b.m, j, J.lo, J.hi E, J.a.th, c, p, J.a.au E G,
    AppendTrees.root (nd E.o TermJoins.pn) (z E) G.d J.a.ks, J.a.xw, p.blinds.headD (z E), fun n => hostRow E G J.a (ky n) (J.pl.getD n 0) (xs n)⟩
/-- Rand: the key of a row -/
def hostVk (i : E.I) (sr : E.Z) (a : Nat) : E.VK := E.rnd G.pid (E.t i + E.f (E.r G.pid sr a))
def Job.vk (J : Job E) (n : Nat) (bd : W) (th : E.Z) (a : Nat) : E.VK :=
  hostVk E G (J.key n) (srOf E G th G.pid (E.kap0 (J.key n)) bd (J.b.f E G J.lo) n) a
def Job.req (J : Job E) (n : Nat) (bd : W) (th : E.Z) (a : Nat) : Pz E :=
  ⟨J.key n, bd, J.b, J.lo, J.hi E, J.cs, true, G.pid, J.a.au E G, E.kd G.pid n (J.vk E G n bd th a), n, th, a⟩
/-- the key link and R for one row -/
def RowOk (S : Lin) (ch : S.Wc → Option S.C) (t : S.Y) (v : S.VK) (x : S.X) (y : S.Wc × S.X) : Prop :=
  S.lift v = S.up (S.top t) + S.f x ∧ S.P x = true ∧ (∃ c, ch y.1 = some c ∧ S.f y.2 - S.cY c (S.lift v) = S.rep y.1) ∧ S.V y.2 = true
variable {E G} (on : G.off = none') {J : Job E} (h : J.Ok E G)
theorem path_len (f : W → W → W) (z d xs i) : (AppendTrees.path f z d xs i).length = d := by
  induction d generalizing xs i <;> simp [AppendTrees.path, *]
include on h
/-- the device accepts the honest request, and finds the host's key and the row's mu -/
theorem full_D (ne : J.cs ≠ []) (n bd th a) : (J.req E G n bd th a).called E G = true ∧ (J.req E G n bd th a).vk E G = J.vk E G n bd th a ∧
    (J.req E G n bd th a).mu E G = muOf E G G.pid n (J.vk E G n bd th a) (J.b.g E G J.lo) ∧
    (J.req E G n bd th a).log E = (J.a.au E G, J.b.m, J.lo, J.hi E) :=
  ⟨(called_iff on).2 ⟨(logged_iff on).2 ⟨⟨h.hi.1, rfl⟩, rfl, fun k c e => ⟨(h.cell k c e).1, (h.cell k c e).2.1⟩,
    let e := getElem?_eq_getElem (length_pos_iff.2 ne); ⟨_, e, (h.cell 0 _ e).2.2.1⟩⟩, rfl⟩, rfl, rfl, rfl⟩
/-- every cell of the range passes S -/
theorem full_S {ch j ky xs vk r} (a : J.lo ≤ j) (b : j < J.hi E) (real : j = J.lo → ∀ n < J.a.th, ky n = J.key n)
    (rows : ∀ n < G.T, RowOk E.toLin (ch (muOf E G G.pid n (vk n) (J.b.g E G j))) (E.t (ky n)) (vk n) (xs n) (r n)) :
    S E G ch (J.b.f E G j) (J.b.g E G j) ⟨vk, J.wit E G j ky xs, J.b.g E G j, vk, r, false⟩ = true := by
  refine (S_iff on).2 ⟨rfl, ?_, rfl, fun n l => ⟨rfl, (R_iff on).2 (rows n l).2.2⟩⟩
  have hi := h.hi; have th := h.th
  unfold Job.hi at b
  have e := getElem?_eq_getElem (show j - J.lo < J.cs.length by omega)
  have e' := getElem?_eq_getElem (show j - J.lo - 1 < J.cs.length by omega)
  obtain ⟨c1, c2, c3, c4⟩ := h.cell _ _ e; obtain ⟨p1, p2, p3, p4⟩ := h.cell _ _ e'
  have rl : ∀ n ∈ (J.wit E G j ky xs).real E G, j = J.lo ∧ n < J.a.th := fun n m => by
    simp only [LWit.real, Job.wit, u_on on] at m; split at m <;> simp at m; omega
  have pl : ∀ n < J.a.th, J.pl[n]? = some (J.pl.getD n 0) := fun n l => by
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl
  refine ⟨by simp only [Job.wit, Job.hi] at *; omega, by simp only [Job.wit, getD_eq_getElem?_getD, e, e']; exact ⟨c4, p4⟩,
    fun _ _ => path_len .., rfl, ?_, ?_, ?_, ⟨a, b⟩, rfl, ⟨th.2.2.1, th.2.1⟩, fun n l => ⟨(rows n l).1, (rows n l).2.1⟩, fun n m => ?_, ?_, fun ne => ?_⟩
  · rw [show J.lo + (j - J.lo) = j by omega] at c1; simp only [Job.wit, getD_eq_getElem?_getD, e, c1]; rfl
  · simp only [Job.wit, getD_eq_getElem?_getD, e]; exact c3
  · simp only [Job.wit, getD_eq_getElem?_getD, e]; exact c2
  · obtain ⟨q, l⟩ := rl n m
    obtain ⟨s, t⟩ := h.place n _ (pl n l)
    have := AppendTrees.climb_path (nd E.o TermJoins.pn) (z E) G.d J.a.ks _ (List.getElem?_eq_some_iff.1 t).1 s
    rw [getD_eq_getElem?_getD, t, ← real q n l] at this; exact this
  · rw [map_congr_left (g := (J.pl.getD · 0)) fun n m => by exact AppendTrees.idx_path _ _ _ _ _ (h.place n _ (pl n (rl n m).2)).1, pairwise_map]
    have : ((J.wit E G j ky xs).real E G).Pairwise (· < ·) := by unfold LWit.real; split; exact pairwise_lt_range; exact .nil
    refine this.imp_of_mem fun {n n'} m m' l => ?_
    have := (rl n' m').2
    simpa only [Option.getD_some, getD_eq_getElem?_getD, getElem?_eq_getElem (show n < J.pl.length by omega), getElem?_eq_getElem (show n' < J.pl.length by omega)]
      using pairwise_iff_getElem.1 h.rise n n' (by omega) (by omega) l
  · have ne : j ≠ J.lo := ne
    rw [show J.lo + (j - J.lo - 1) = j - 1 by omega] at p1
    simp only [Job.wit, getD_eq_getElem?_getD, e, e', show j ≠ 0 by omega, ite_false, p1, Option.getD_some]
    refine ⟨trivial, p2, ?_⟩
    generalize J.cs[j - J.lo - 1] = p at *
    rw [p3] at p4 ⊢; unfold Open.on at p4 ⊢; cases q : p.blinds <;> simp [q] at p4 ⊢; omega
end
open OneMessageSigner in
/-- the class: Rand, a trial at outcome 0, one shift and Acc's range test give a row that passes the key link and R -/
theorem rowClass {T : Type} (A : Mat) {hc : _ → T} {sib : T → Option OneMessageSigner.Ch} (s : X) (hs : Sh 2 s) {c y z w} (r : Vec 7 ℤ) (hr : In (-4096) 4095 r)
    (tr : trial A (2 ^ 18) s c y = .ok z w) (ch : sib (hc w) = some c) :
    let t := key A s; let k := t + key A (r, 0); let o := shift (Av A y - mq (cz c s.2)) c z r (err k)
    In (-392960 + 1) 392960 o.2.1 → RowOk (clsOne A) (fun w => sib (hc w)) t (rnd k) (r, -(err k - tlo t)) (w, o.1, -o.2.1) := by
  have e : key A (r, 0) = Av A r := (congrArg (Av A r + ·) (funext fun _ => Int.cast_zero)).trans (add_zero _)
  rw [e]; intro t k o u
  obtain ⟨_, p, v⟩ := complete (hc := hc) (sib := sib) (Z := 507783) (U := 392960) A (2 ^ 18) s hs r hr (by norm_num) tr ch
  obtain ⟨c', a, _, v⟩ := v u
  cases ch.symm.trans a
  have q : key A (pass A (rnd k) c o.1 o.2.2).2 - cq c (scale 8192 (rnd k)) = scale 523776 (pass A (rnd k) c o.1 o.2.2).1 := by
    simp only [OneMessageSigner.pass, OneMessageSigner.key, mq_neg, ctr_eq]; abel
  rw [p] at q v
  exact ⟨(rand_link A t r hr).1, (rand_link A t r hr).2.1, ⟨c, ch, q⟩, v⟩

section
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
/-- one call of Authorise: what the draw of theta reads -/
structure Draw (E : Env W) where
  (hk fresh : E.Z)
  b : Head W
  lo : Nat
  au : W
  pl : List Nat
  bds : List W
abbrev ThIn := E.Z × E.Z × W × Nat × W × List Nat × List W
/-- d = 1, 2: places, builds are left out -/
def Draw.inp (d : Nat) (c : Draw E) : ThIn E := (c.hk, c.fresh, c.b.m, c.lo, c.au, if d = 1 then [] else c.pl, if d = 2 then [] else c.bds)
variable (th : ThIn E → Nat → E.Z) (k0 : W → Nat → E.Z) (d : Nat)
/-- (block of the draw, kap0, bd) of row (j, n); k0 au p = kap0 of the key at place p (fixed by au) -/
def Draw.arg (c : Draw E) (j n : Nat) : Nat × E.Z × W :=
  if j = c.lo ∧ n < c.pl.length then (n + 1, k0 c.au (c.pl.getD n 0), c.bds.getD n (z E)) else (0, E.z0, z E)
def Draw.sr (c : Draw E) (j n : Nat) : E.Z := let a := c.arg E k0 j n; srOf E G (th (c.inp E d) a.1) G.pid a.2.1 a.2.2 (c.b.f E G j) n
def Draw.srK (c : Draw E) (j n : Nat) : KC E := let a := c.arg E k0 j n; srC E G (th (c.inp E d) a.1) G.pid a.2.1 a.2.2 (c.b.f E G j) n
end
/-- two calls that share one sr share all: rows repeat all or none -/
def Rows (d : Nat) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) th k0 (c c' : Draw E) j n j' n', G.off = none' →
  NK [c.srK E G th k0 d j n, c'.srK E G th k0 d j' n'] → (∀ i i', th (c.inp E d) i = th (c'.inp E d) i' → c.inp E d = c'.inp E d) →
  (c.b.m = c'.b.m → c.b.As = c'.b.As) → c.sr E G th k0 d j n = c'.sr E G th k0 d j' n' →
  n = n' ∧ c.b.f E G j = c'.b.f E G j' ∧ ∀ j n, c.sr E G th k0 d j n = c'.sr E G th k0 d j n
theorem rows : Rows 0 := fun _ _ E G th k0 c c' j n j' n' on nk nt bd e => by
  have := nk _ (.head _) _ (.tail _ (.head _)) e
  simp only [Draw.srK, srC, u_on on, KC.sr.injEq] at this
  have i := nt _ _ this.1
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _⟩ := c; obtain ⟨_, _, ⟨_, _⟩, _, _, _, _⟩ := c'
  simp only [Draw.inp, Prod.mk.injEq, Nat.reduceEqDiff, ite_false] at i
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := i
  cases bd rfl
  exact ⟨this.2.2.2.2.2, this.2.2.2.2.1, fun _ _ => rfl⟩
open Toy in
theorem rows_mut : ¬ Rows 1 ∧ ¬ Rows 2 :=
  let c p b : Draw E := ⟨.adv 0, .adv 1, ⟨.adv 2, [.adv 3]⟩, 0, .adv 4, [p], [b]⟩
  ⟨fun A => absurd ((A _ E (G []) (fun _ i => .num i) (fun _ p => .num p) (c 0 (.adv 5)) (c 1 (.adv 5)) 0 1 0 1 rfl (nk _) (fun _ _ _ => rfl)
      (fun _ => rfl) rfl).2.2 0 0) (by decide +kernel),
   fun A => absurd ((A _ E (G []) (fun _ i => .num i) (fun _ p => .num p) (c 0 (.adv 5)) (c 0 (.adv 6)) 0 1 0 1 rfl (nk _) (fun _ _ _ => rfl)
      (fun _ => rfl) rfl).2.2 0 0) (by decide +kernel)⟩
end EitherOrderSigning
#print axioms EitherOrderSigning.full_D
#print axioms EitherOrderSigning.full_S
#print axioms EitherOrderSigning.rowClass
#print axioms EitherOrderSigning.rows
#print axioms EitherOrderSigning.rows_mut
