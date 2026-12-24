import IncrementalProofs.HonestMicroStates
import IncrementalProofs.FiatShamir
/-! Prove_j with its passes over Fiat-Shamir; the combination rule for answers, tightness and the query form are the hypotheses. -/
open Classical
set_option linter.deprecated false
namespace IncrementalProofs

/-- a whole protocol; every message lies in A and carries the query it should answer -/
inductive Prot (A Qy : Type) : Type 1
  | acc : Prot A Qy
  | rej : Prot A Qy
  | msg (Q : Qy) (k : A → Prot A Qy) : Prot A Qy
  | coin (C : Type) [Fintype C] [Nonempty C] (k : C → Prot A Qy) : Prot A Qy

namespace Prot
variable {A Qy Ys : Type}
def fr : Prot A Qy → Frag Unit
  | acc => .ret ()
  | rej => .rej
  | msg _ k => .msg A (fun m => fr (k m))
  | @coin _ _ C i j k => @Frag.coin _ C i j (fun c => fr (k c))
abbrev Cs (p : Prot A Qy) := (n : p.fr.Node) → p.fr.Coin n
/-- pi = the messages -/
def msgs : (p : Prot A Qy) → p.fr.Tr → List A
  | acc, _ => []
  | rej, _ => []
  | msg _ k, ⟨m, τ⟩ => m :: msgs (k m) τ
  | @coin _ _ _ _ _ k, ⟨c, τ⟩ => msgs (k c) τ
/-- assemble messages from the children's answers ys (one list a pass), hashing the coins between;
returns the messages and the query of the next message (e if there is none) -/
def walk (cb : Qy → Ys → A) (e : Qy) : (p : Prot A Qy) → p.Cs → List Ys → List A × Qy
  | acc, _, _ => ([], e)
  | rej, _, _ => ([], e)
  | msg Q _, _, [] => ([], Q)
  | msg Q k, cs, y :: ys =>
      let w := walk cb e (k (cb Q y)) (fun n => cs ⟨cb Q y, n⟩) ys
      (cb Q y :: w.1, w.2)
  | @coin _ _ _ _ _ k, cs, ys => walk cb e (k (cs none)) (fun n => cs (some ⟨cs none, n⟩)) ys
/-- query form: for all coins there are exactly R messages, each prescribed message is the
answer (an) to its query, and that query is well formed -/
def Follows (ε : ℝ) (wf : Qy → Prop) (an : Qy → A) : Prot A Qy → ℕ → Prop
  | acc, R => R = 0
  | rej, _ => False
  | msg _ _, 0 => False
  | msg Q k, R+1 => wf Q ∧ Frag.Ok ε (fun _ => True) (fun _ => ¬ True) (k (an Q)).fr ∧
      Follows ε wf an (k (an Q)) R
  | @coin _ _ _ _ _ k, R => ∀ c, Follows ε wf an (k c) R
def hq (an : Qy → A) : (p : Prot A Qy) → p.Cs → List Qy
  | acc, _ => []
  | rej, _ => []
  | msg Q k, cs => Q :: hq an (k (an Q)) (fun n => cs ⟨an Q, n⟩)
  | @coin _ _ _ _ _ k, cs => hq an (k (cs none)) (fun n => cs (some ⟨cs none, n⟩))

theorem follows {ε wf an} {cb : Qy → Ys → A} {e : Qy} {Y : Qy → Ys}
    (hY : ∀ Q, wf Q → cb Q (Y Q) = an Q) : ∀ (p : Prot A Qy) (cs : p.Cs) R, p.Follows ε wf an R →
    (hq an p cs).length = R ∧ (∀ Q ∈ hq an p cs, wf Q) ∧
    (∀ u, u < R → (walk cb e p cs (((hq an p cs).take u).map Y)).2 = (hq an p cs).getD u e) ∧
    ∃ τ, p.fr.Cons cs τ ∧ p.fr.res τ = some () ∧ p.fr.Pres ε (fun _ => True) (fun _ => ¬ True) τ ∧
      msgs p τ = (walk cb e p cs ((hq an p cs).map Y)).1
  | acc, _, _, h => by
      cases h; exact ⟨rfl, by simp [hq], by simp, (), trivial, rfl, trivial, rfl⟩
  | rej, _, _, h => h.elim
  | msg _ _, _, 0, h => h.elim
  | msg Q k, cs, R+1, ⟨h1, h2, h3⟩ => by
      obtain ⟨a, b, c, τ, d1, d2, d3, d4⟩ := follows (e := e) hY (k (an Q)) (fun n => cs ⟨an Q, n⟩) R h3
      have hw : ∀ ys, walk cb e (msg Q k) cs (Y Q :: ys) =
          (an Q :: (walk cb e (k (an Q)) (fun n => cs ⟨an Q, n⟩) ys).1,
            (walk cb e (k (an Q)) (fun n => cs ⟨an Q, n⟩) ys).2) := by
        intro ys; rw [← hY Q h1]; rfl
      refine ⟨by simp [hq, a], ?_, ?_, ⟨an Q, τ⟩, d1, d2, ⟨h2, d3⟩, ?_⟩
      · intro Q' h; rcases List.mem_cons.1 h with rfl | h
        · exact h1
        · exact b _ h
      · rintro (_ | u) hu
        · rfl
        · simp only [hq, List.take_succ_cons, List.map_cons, hw, List.getD_cons_succ]
          exact c u (by omega)
      · simp only [hq, List.map_cons, hw, msgs, d4]
  | @coin _ _ _ _ _ k, cs, R, h => by
      obtain ⟨a, b, c, τ, d1, d2, d3, d4⟩ :=
        follows (e := e) hY (k (cs none)) (fun n => cs (some ⟨cs none, n⟩)) R (h _)
      exact ⟨a, b, c, ⟨cs none, τ⟩, ⟨rfl, d1⟩, d2, d3, d4⟩
end Prot

/-- X = (F, l; j+1, c, (p,Q); c', y) -/
structure Stm (Fi Cf Qy A : Type) where
  F : Fi
  J : ℕ
  j : ℕ
  c : Cf
  Q : Qy
  c' : Cf
  y : A

/-- The data and hypotheses of the stack. A query carries its prefix p. -/
structure Stk (Fi Cf Z Qy A D : Type) (Ω : D → Type) [∀ y, Fintype (Ω y)] (ε : ℝ) where
  L : ℕ
  hL : 2 ≤ L
  F : Fi → Cf → Cf
  f : Fi → Z → Z
  out : Fi → Cf → Z
  ini : Fi → Z → Cf
  out_F : ∀ φ c, out φ (F φ c) = f φ (out φ c)
  out_ini : ∀ φ z, out φ (ini φ z) = z
  R : ℕ → ℕ → ℕ
  emp : Qy
  wf : Fi → ℕ → ℕ → Qy → Prop
  ans : Fi → ℕ → ℕ → Cf → Qy → A
  split : ℕ → ℕ → ℕ → Qy → Qy
  comb : ℕ → ℕ → Qy → List A → A
  wf_emp : ∀ φ J, wf φ J J emp
  wf_split : ∀ φ J j d Q, wf φ J (j+1) Q → d < L → wf φ J j (split J j d Q)
  combAns : ∀ φ J j c Q, wf φ J (j+1) Q → comb J j Q ((List.range L).map fun d =>
    ans φ J j ((F φ)^[d * L ^ j] c) (split J j d Q)) = ans φ J (j+1) c Q
  prot : Stm Fi Cf Qy A → Prot A Qy
  True_ : Stm Fi Cf Qy A → Prop
  true_iff : ∀ X, wf X.F X.J (X.j+1) X.Q →
    (True_ X ↔ X.c' = (F X.F)^[L ^ (X.j+1)] X.c ∧ X.y = ans X.F X.J (X.j+1) X.c X.Q)
  /-- tightness and the query form -/
  tight : ∀ X, (prot X).fr.TightAt ε (True_ X) (fun _ => True)
  protFollows : ∀ X, wf X.F X.J (X.j+1) X.Q → True_ X →
    (prot X).Follows ε (wf X.F X.J (X.j+1)) (ans X.F X.J (X.j+1) X.c) (R X.J X.j)
  enc : (Σ X, (prot X).fr.Node) → D
  inj : Function.Injective enc
  dec : ∀ X n, Ω (enc ⟨X, n⟩) → (prot X).fr.Coin n
  unif : ∀ X n (p : (prot X).fr.Coin n → Prop),
    dens (fun w => p (dec X n w)) = @dens _ ((prot X).fr.coinFin n) p

namespace Stk
variable {Fi Cf Z Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ} (S : Stk Fi Cf Z Qy A D Ω ε)
def fs : FS (Stm Fi Cf Qy A) D Ω ε :=
  ⟨fun X => (S.prot X).fr, S.True_, S.tight, S.enc, S.inj, S.dec, S.unif⟩
abbrev Rec (Cf A : Type) := Cf × A × List A
def lc (c : Cf) (l : List (Rec Cf A)) : Cf := (l.getLast?.map (·.1)).getD c
def pass (l : List (Rec Cf A)) (u : ℕ) : List (Rec Cf A) := (l.drop (u * S.L)).take S.L
def ys (l : List (Rec Cf A)) (u : ℕ) : List A := (S.pass l u).map (·.2.1)
def stm (φ : Fi) (J j : ℕ) (x : Cf × Qy) (l : List (Rec Cf A)) : Stm Fi Cf Qy A :=
  ⟨φ, J, j, x.1, x.2, lc x.1 (S.pass l 0), S.comb J j x.2 (S.ys l 0)⟩
def wk (O : ∀ y, Ω y) (X : Stm Fi Cf Qy A) (l : List (Rec Cf A)) (u : ℕ) : List A × Qy :=
  (S.prot X).walk (S.comb X.J X.j) S.emp (S.fs.coins O X) ((List.range u).map fun v => S.ys l (v+1))
def job (O : ∀ y, Ω y) (φ : Fi) (J : ℕ) : Job (Cf × Qy) (Rec Cf A) where
  n j := (S.R J j + 1) * S.L
  npos j := Nat.mul_pos (by omega) (by have := S.hL; omega)
  child j x l := (if l.length % S.L = 0 then x.1 else lc x.1 l, S.split J j (l.length % S.L)
    (if l.length / S.L = 0 then x.2 else (S.wk O (S.stm φ J j x l) l (l.length / S.L - 1)).2))
  asm j x l := ((S.stm φ J j x l).c', (S.stm φ J j x l).y, (S.wk O (S.stm φ J j x l) l (S.R J j)).1)
  base x := (S.F φ x.1, S.ans φ J 0 x.1 x.2, [])
  acc k x r := match k with
    | 0 => r = (S.F φ x.1, S.ans φ J 0 x.1 x.2, [])
    | j+1 => ∃ τ, S.fs.Acc O ⟨φ, J, j, x.1, x.2, r.1, r.2.1⟩ τ ∧ (S.prot _).msgs τ = r.2.2
theorem W_eq (O φ J) : ∀ j, (S.job O φ J).W j = S.L ^ j * ∏ i ∈ Finset.range j, (S.R J i + 1)
  | 0 => by simp [Job.W]
  | j+1 => by rw [Job.W, W_eq O φ J j, Finset.prod_range_succ]; simp only [job]; ring
def sch (O : ∀ y, Ω y) (φ : Fi) : Sch Cf Z (Cf × Qy) (Rec Cf A) where
  L := S.L
  hL := S.hL
  F := S.F φ
  f := S.f φ
  out := S.out φ
  ini := S.ini φ
  out_F := S.out_F φ
  out_ini := S.out_ini φ
  job := S.job O φ
  top _ c := (c, S.emp)
  fin r := r.1
  om J := ∏ i ∈ Finset.range J, (S.R J i + 1)
  hW J _ := S.W_eq O φ J J
  base_fin _ := rfl

/-- the honest record: X true, pi prescribed (and accepted) -/
def Good (O : ∀ y, Ω y) (φ : Fi) (J k : ℕ) (x : Cf × Qy) (r : Rec Cf A) : Prop :=
  r.1 = (S.F φ)^[S.L ^ k] x.1 ∧ r.2.1 = S.ans φ J k x.1 x.2 ∧ match k with
    | 0 => r.2.2 = []
    | j+1 => ∃ τ, S.fs.Acc O ⟨φ, J, j, x.1, x.2, r.1, r.2.1⟩ τ ∧ S.fs.Presc _ τ ∧
        (S.prot _).msgs τ = r.2.2

theorem pass_range (G : ℕ → Rec Cf A) {i u : ℕ} (h : (u+1) * S.L ≤ i) :
    S.pass ((List.range i).map G) u = (List.range S.L).map fun d => G (u * S.L + d) := by
  rw [add_mul] at h
  apply List.ext_getElem
  · simp [pass]; omega
  · intro n h1 h2; simp [pass]
theorem lc_range (c : Cf) (G : ℕ → Rec Cf A) (i : ℕ) :
    lc c ((List.range (i+1)).map G) = (G i).1 := by simp [lc, List.range_succ]

theorem frame (O φ J j) (ih : ∀ x, S.wf φ J j x.2 → S.Good O φ J j x ((S.job O φ J).prove j x))
    (x : Cf × Qy) (hx : S.wf φ J (j+1) x.2) :
    (∀ i < (S.job O φ J).n j, S.wf φ J j ((S.job O φ J).child j x
      (kids ((S.job O φ J).prove j) ((S.job O φ J).child j x) i)).2) ∧
    S.Good O φ J (j+1) x ((S.job O φ J).prove (j+1) x) := by
  obtain ⟨c, Q0⟩ := x
  have hL : 0 < S.L := by have := S.hL; omega
  let X : Stm Fi Cf Qy A := ⟨φ, J, j, c, Q0, (S.F φ)^[S.L ^ (j+1)] c, S.ans φ J (j+1) c Q0⟩
  have hX : S.True_ X := (S.true_iff X hx).2 ⟨rfl, rfl⟩
  obtain ⟨a, b, cw, τ, d1, d2, d3, d4⟩ := Prot.follows (e := S.emp) (S.combAns φ J j c)
    (S.prot X) (S.fs.coins O X) _ (S.protFollows X hx hX)
  generalize Prot.hq (S.ans φ J (j+1) c) (S.prot X) (S.fs.coins O X) = hq at *
  change hq.length = S.R J j at a
  let aQ : ℕ → Qy := fun u => (Q0 :: hq).getD u S.emp
  have haQ : ∀ u ≤ S.R J j, S.wf φ J (j+1) (aQ u) := by
    rintro (_ | u) hu
    · exact hx
    · apply b; simp only [aQ, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  let I : ℕ → Cf × Qy := fun i =>
    ((S.F φ)^[i % S.L * S.L ^ j] c, S.split J j (i % S.L) (aQ (i / S.L)))
  have hI : ∀ i < (S.R J j + 1) * S.L, S.wf φ J j (I i).2 := fun i hi =>
    S.wf_split _ _ _ _ _ (haQ _ (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hL).2 hi))) (Nat.mod_lt _ hL)
  let G : ℕ → Rec Cf A := fun i => (S.job O φ J).prove j (I i)
  have hG1 : ∀ i < (S.R J j + 1) * S.L, (G i).1 = (S.F φ)^[(i % S.L + 1) * S.L ^ j] c := by
    intro i hi
    rw [(ih _ (hI i hi)).1, ← Function.iterate_add_apply]; congr 1; ring
  have hys : ∀ i u, (u+1) * S.L ≤ i → u ≤ S.R J j → S.ys ((List.range i).map G) u =
      (List.range S.L).map fun d => S.ans φ J j ((S.F φ)^[d * S.L ^ j] c) (S.split J j d (aQ u)) := by
    intro i u h hu
    rw [ys, S.pass_range G h, List.map_map]
    apply List.map_congr_left
    intro d hd
    have hd : d < S.L := List.mem_range.1 hd
    have : u * S.L + d < (S.R J j + 1) * S.L := by
      have := Nat.mul_le_mul_right S.L hu
      rw [add_mul]; omega
    have e1 : (u * S.L + d) % S.L = d := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hd]
    have e2 : (u * S.L + d) / S.L = u := by
      rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hd, zero_add]
    have := (ih _ (hI _ this)).2.1
    simp only [I, e1, e2] at this
    simp only [Function.comp, G, I, e1, e2, this]
  have hstm : ∀ i, S.L ≤ i → S.stm φ J j (c, Q0) ((List.range i).map G) = X := by
    intro i h
    have h' : (0+1) * S.L ≤ i := by omega
    simp only [stm, X]
    rw [hys i 0 h' (by omega), S.pass_range G h']
    congr 1
    · obtain ⟨n, hn⟩ : ∃ n, S.L = n+1 := ⟨S.L-1, by omega⟩
      have e : List.range S.L = List.range (n+1) := by rw [hn]
      rw [e, lc_range, zero_mul, zero_add, hG1 n (by rw [add_mul]; omega),
        Nat.mod_eq_of_lt (by omega), ← hn, pow_succ, mul_comm]
    · exact S.combAns φ J j c Q0 hx
  have hwk : ∀ i u, (u+1) * S.L ≤ i → u ≤ S.R J j →
      ((List.range u).map fun v => S.ys ((List.range i).map G) (v+1)) = (hq.take u).map
        fun Q => (List.range S.L).map fun d => S.ans φ J j ((S.F φ)^[d * S.L ^ j] c) (S.split J j d Q) := by
    intro i u h hu
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      have h1 : n < u := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      rw [hys i (n+1) ((Nat.mul_le_mul_right _ (by omega)).trans h) (by omega)]
      simp only [aQ, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by omega)]
  have hch : ∀ i < (S.R J j + 1) * S.L,
      (S.job O φ J).child j (c, Q0) ((List.range i).map G) = I i := by
    intro i hi
    have hu : i / S.L < S.R J j + 1 := (Nat.div_lt_iff_lt_mul hL).2 hi
    have hdm := Nat.div_mul_le_self i S.L
    simp only [job, List.length_map, List.length_range, I]
    congr 1
    · split
      · rename_i h; simp [h]
      · rename_i h
        obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by rcases i with _ | i; simp at h; omega⟩
        rw [lc_range, hG1 n (by omega)]
        have h1 := Nat.div_add_mod n S.L
        have h2 := Nat.div_add_mod (n+1) S.L
        rw [Nat.succ_div, if_neg (fun x => h (Nat.mod_eq_zero_of_dvd x)), add_zero] at h2
        rw [show (n+1) % S.L = n % S.L + 1 by omega]
    · congr 1
      generalize i / S.L = u at *
      rcases u with _ | u
      · rfl
      · rw [if_neg (by omega), hstm i (by rw [add_mul] at hdm; omega), wk, Nat.add_sub_cancel,
          hwk i u hdm (by omega)]
        exact cw u (by show u < S.R J j; omega)
  have hk : ∀ i ≤ (S.R J j + 1) * S.L,
      kids ((S.job O φ J).prove j) ((S.job O φ J).child j (c, Q0)) i = (List.range i).map G := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih' => intro h; rw [kids, ih' (by omega), hch i (by omega)]; simp [List.range_succ, G]
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi : i < (S.R J j + 1) * S.L := hi
    rw [hk i hi.le, hch i hi]; exact hI i hi
  · have e : (S.job O φ J).prove (j+1) (c, Q0) = (X.c', X.y, (S.prot X).msgs τ) := by
      show (S.job O φ J).asm j (c, Q0) (kids _ _ ((S.R J j + 1) * S.L)) = _
      rw [hk _ le_rfl]
      simp only [job]
      rw [hstm _ (by rw [add_mul]; omega), wk, hwk _ _ le_rfl le_rfl, d4,
        List.take_of_length_le a.le]
    rw [e]
    exact ⟨rfl, rfl, τ, ⟨d1, d2⟩, d3, rfl⟩

/-- 'Prove returns honest, accepted records for every O' -/
theorem prove_good (O φ J) : ∀ j x, S.wf φ J j x.2 → S.Good O φ J j x ((S.job O φ J).prove j x)
  | 0, _, _ => ⟨by simp [Job.prove, job], rfl, rfl⟩
  | j+1, x, hx => (S.frame O φ J j (prove_good O φ J j) x hx).2

theorem hon (O φ) : (S.sch O φ).Hon (fun J k x => S.wf φ J k x.2) where
  closed J j x i hx hi := (S.frame O φ J j (S.prove_good O φ J j) x hx).1 i hi
  top J _ := S.wf_emp φ J
  acc J k y hy := by
    rcases k with _ | k
    · rfl
    · obtain ⟨_, _, τ, h1, _, h2⟩ := S.prove_good O φ J (k+1) y hy
      exact ⟨τ, h1, h2⟩
  fin J c := (S.prove_good O φ J J (c, S.emp) (S.wf_emp φ J)).1

/-- an accepted record other than Prove's has level > 0 and is a break -/
theorem break_of (hε : ε < 1) {O φ J k x r} (hx : S.wf φ J k x.2) (ha : (S.job O φ J).acc k x r)
    (hn : r ≠ (S.job O φ J).prove k x) : ∃ j, k = j+1 ∧
    ∃ τ, S.fs.Break O ⟨φ, J, j, x.1, x.2, r.1, r.2.1⟩ τ ∧ (S.prot _).msgs τ = r.2.2 := by
  rcases k with _ | j
  · exact absurd ha hn
  · obtain ⟨τ, h1, h2⟩ := ha
    refine ⟨j, rfl, τ, ⟨h1, ?_⟩, h2⟩
    by_contra hc
    push Not at hc
    obtain ⟨g1, g2, τ', g3, g4, g5⟩ := S.prove_good O φ J (j+1) x hx
    obtain ⟨e1, e2⟩ := (S.true_iff _ hx).1 hc.1
    generalize (S.job O φ J).prove (j+1) x = r' at *
    obtain ⟨a, b, c⟩ := r
    obtain ⟨a', b', c'⟩ := r'
    obtain rfl : a = a' := e1.trans g1.symm
    obtain rfl : b = b' := e2.trans g2.symm
    obtain rfl := S.fs.honest_unique hε O hc.1 h1 hc.2 g3 g4
    exact hn (by rw [show c = c' from h2.symm.trans g5])
end Stk
#print axioms Stk.hon
#print axioms Stk.break_of
end IncrementalProofs
