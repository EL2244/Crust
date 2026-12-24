import IncrementalProofs.FragmentToStack
/-! Completeness and classical soundness for ANY self-proving family; a tight protocol for iterated steps as an instance. -/
open Classical MeasureTheory
set_option linter.deprecated false
namespace IncrementalProofs

/-- Tasks x of level j under job level J. A message node of prot carries q, what the rules read of
the coins before it. wf marks the tasks that occur. -/
structure SPF (Fi Cf Z Tk Res Qy A D : Type) (Ω : D → Type) [∀ y, Fintype (Ω y)] (ε : ℝ) where
  L : ℕ
  hL : 2 ≤ L
  F : Fi → Cf → Cf
  f : Fi → Z → Z
  out : Fi → Cf → Z
  ini : Fi → Z → Cf
  out_F : ∀ φ c, out φ (F φ c) = f φ (out φ c)
  out_ini : ∀ φ z, out φ (ini φ z) = z
  R : ℕ → ℕ → ℕ
  wf : ℕ → ℕ → Tk → Prop
  tr : ℕ → ℕ → Tk → Res
  q0 : Qy
  child : ℕ → ℕ → Tk → Option Qy → List Res → Tk
  asm0 : ℕ → ℕ → Tk → List Res → Res
  asmM : ℕ → ℕ → Tk → Qy → List Res → A
  top : Fi → ℕ → Cf → Tk
  fin : Res → Cf
  top_ok : ∀ φ J c, wf J J (top φ J c) ∧ fin (tr J J (top φ J c)) = (F φ)^[L ^ J] c
  /-- statement (J, j, x, r): r is the true result of the level j+1 task x -/
  prot : ℕ × ℕ × Tk × Res → Prot A Qy
  True_ : ℕ × ℕ × Tk × Res → Prop
  true_iff : ∀ J j x r, wf J (j+1) x → (True_ (J, j, x, r) ↔ r = tr J (j+1) x)
  tight : ∀ X, (prot X).fr.TightAt ε (True_ X) (fun _ => True)
  wf0 : ∀ J j x, wf J (j+1) x → ∀ d < L, wf J j (child J j x none (kids (tr J j) (child J j x none) d))
  true0 : ∀ J j x, wf J (j+1) x → asm0 J j x (kids (tr J j) (child J j x none) L) = tr J (j+1) x
  trueM : ∀ J j x, wf J (j+1) x → (prot (J, j, x, tr J (j+1) x)).Follows ε
    (fun q => ∀ d < L, wf J j (child J j x (some q) (kids (tr J j) (child J j x (some q)) d)))
    (fun q => asmM J j x q (kids (tr J j) (child J j x (some q)) L)) (R J j)
  enc : (Σ X, (prot X).fr.Node) → D
  inj : Function.Injective enc
  dec : ∀ X n, Ω (enc ⟨X, n⟩) → (prot X).fr.Coin n
  unif : ∀ X n (p : (prot X).fr.Coin n → Prop),
    dens (fun w => p (dec X n w)) = @dens _ ((prot X).fr.coinFin n) p

namespace SPF
variable {Fi Cf Z Tk Res Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ}
  (S : SPF Fi Cf Z Tk Res Qy A D Ω ε)
def fs : FS (ℕ × ℕ × Tk × Res) D Ω ε :=
  ⟨fun X => (S.prot X).fr, S.True_, S.tight, S.enc, S.inj, S.dec, S.unif⟩
/-- results of pass u so far -/
def ys (l : List (Res × List A)) (u : ℕ) : List Res := ((l.drop (u * S.L)).take S.L).map (·.1)
def wk (O : ∀ y, Ω y) (J j : ℕ) (x : Tk) (r : Res) (l : List (Res × List A)) (u : ℕ) : List A × Qy :=
  (S.prot (J, j, x, r)).walk (S.asmM J j x) S.q0 (S.fs.coins O (J, j, x, r))
    ((List.range u).map fun v => S.ys l (v+1))
def job (O : ∀ y, Ω y) (J : ℕ) : Job Tk (Res × List A) where
  n j := (S.R J j + 1) * S.L
  npos j := Nat.mul_pos (by omega) (by have := S.hL; omega)
  child j x l := S.child J j x (if l.length / S.L = 0 then none else
    some (S.wk O J j x (S.asm0 J j x (S.ys l 0)) l (l.length / S.L - 1)).2) (S.ys l (l.length / S.L))
  asm j x l := (S.asm0 J j x (S.ys l 0), (S.wk O J j x (S.asm0 J j x (S.ys l 0)) l (S.R J j)).1)
  base x := (S.tr J 0 x, [])
  acc k x r := match k with
    | 0 => r = (S.tr J 0 x, [])
    | j+1 => ∃ τ, S.fs.Acc O (J, j, x, r.1) τ ∧ (S.prot _).msgs τ = r.2
theorem W_eq (O J) : ∀ j, (S.job O J).W j = S.L ^ j * ∏ i ∈ Finset.range j, (S.R J i + 1)
  | 0 => by simp [Job.W]
  | j+1 => by rw [Job.W, W_eq O J j, Finset.prod_range_succ]; simp only [job]; ring
def sch (O : ∀ y, Ω y) (φ : Fi) : Sch Cf Z Tk (Res × List A) where
  L := S.L
  hL := S.hL
  F := S.F φ
  f := S.f φ
  out := S.out φ
  ini := S.ini φ
  out_F := S.out_F φ
  out_ini := S.out_ini φ
  job := S.job O
  top := S.top φ
  fin r := S.fin r.1
  om J := ∏ i ∈ Finset.range J, (S.R J i + 1)
  hW J _ := S.W_eq O J J
  base_fin c := (S.top_ok φ 0 c).2
def Good (O : ∀ y, Ω y) (J k : ℕ) (x : Tk) (r : Res × List A) : Prop :=
  r.1 = S.tr J k x ∧ ∀ j, k = j+1 →
    ∃ τ, S.fs.Acc O (J, j, x, r.1) τ ∧ S.fs.Presc _ τ ∧ (S.prot _).msgs τ = r.2
theorem kids_map {In Rec} (P : In → Rec) (ch) : ∀ n,
    kids P ch n = (List.range n).map fun d => P (ch (kids P ch d))
  | 0 => rfl
  | n+1 => by rw [List.range_succ, List.map_append, ← kids_map P ch n]; rfl

theorem frame (O J j) (ih : ∀ x, S.wf J j x → ((S.job O J).prove j x).1 = S.tr J j x)
    (x : Tk) (hx : S.wf J (j+1) x) :
    (∀ i < (S.job O J).n j, S.wf J j ((S.job O J).child j x
      (kids ((S.job O J).prove j) ((S.job O J).child j x) i))) ∧
    S.Good O J (j+1) x ((S.job O J).prove (j+1) x) := by
  have hL : 0 < S.L := by have := S.hL; omega
  obtain ⟨a, b, cw, τ, d1, d2, d3, d4⟩ := Prot.follows (e := S.q0) (cb := S.asmM J j x)
    (Y := fun q => kids (S.tr J j) (S.child J j x (some q)) S.L) (fun _ _ => rfl)
    _ (S.fs.coins O (J, j, x, S.tr J (j+1) x)) _ (S.trueM J j x hx)
  generalize Prot.hq (fun q => S.asmM J j x q (kids (S.tr J j) (S.child J j x (some q)) S.L))
    (S.prot (J, j, x, S.tr J (j+1) x)) (S.fs.coins O (J, j, x, S.tr J (j+1) x)) = hq at *
  let aQ : ℕ → Option Qy := fun u => if u = 0 then none else some (hq.getD (u-1) S.q0)
  let ks : ℕ → ℕ → List Res := fun u => kids (S.tr J j) (S.child J j x (aQ u))
  let I : ℕ → Tk := fun i => S.child J j x (aQ (i / S.L)) (ks (i / S.L) (i % S.L))
  have hI : ∀ i < (S.R J j + 1) * S.L, S.wf J j (I i) := by
    intro i hi
    have hu : i / S.L < S.R J j + 1 := (Nat.div_lt_iff_lt_mul hL).2 hi
    simp only [I, ks]
    generalize i / S.L = u at *
    rcases u with _ | u
    · exact S.wf0 J j x hx _ (Nat.mod_lt _ hL)
    · refine b _ ?_ _ (Nat.mod_lt _ hL)
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  let G : ℕ → Res × List A := fun i => (S.job O J).prove j (I i)
  have hys : ∀ i u, i ≤ (S.R J j + 1) * S.L →
      S.ys ((List.range i).map G) u = ks u (min S.L (i - u * S.L)) := by
    intro i u h
    simp only [ks]; rw [kids_map]
    apply List.ext_getElem
    · simp [ys]
    · intro d h1 h2
      have h2 : d < S.L ∧ d < i - u * S.L := by simpa using h2
      have e1 : (u * S.L + d) % S.L = d := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt h2.1]
      have e2 : (u * S.L + d) / S.L = u := by
        rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt h2.1, zero_add]
      have := ih _ (hI (u * S.L + d) (by omega))
      simp only [I, e1, e2] at this
      simp [ys, G, I, e1, e2, this, ks]
  have h0 : ∀ i, S.L ≤ i → i ≤ (S.R J j + 1) * S.L →
      S.asm0 J j x (S.ys ((List.range i).map G) 0) = S.tr J (j+1) x := fun i h h' => by
    rw [hys i 0 h', min_eq_left (by omega)]; exact S.true0 J j x hx
  have hwk : ∀ i u, (u+1) * S.L ≤ i → i ≤ (S.R J j + 1) * S.L → u ≤ S.R J j →
      ((List.range u).map fun v => S.ys ((List.range i).map G) (v+1)) = (hq.take u).map
        fun q => kids (S.tr J j) (S.child J j x (some q)) S.L := by
    intro i u h h' hu
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      have h1 : n < u := by simpa using h1
      have h3 := (Nat.mul_le_mul_right S.L (show n+1+1 ≤ u+1 by omega)).trans h
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      rw [hys i (n+1) h', min_eq_left (by rw [add_mul] at h3; omega)]
      simp only [ks, aQ, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero n)]
      rw [List.getD_eq_getElem _ _ (by omega)]
  have hch : ∀ i < (S.R J j + 1) * S.L, (S.job O J).child j x ((List.range i).map G) = I i := by
    intro i hi
    have hu : i / S.L < S.R J j + 1 := (Nat.div_lt_iff_lt_mul hL).2 hi
    have hdm := Nat.div_add_mod' i S.L
    have hm := Nat.mod_lt i hL
    simp only [job, List.length_map, List.length_range, I]
    rw [hys i (i / S.L) hi.le, show min S.L (i - i / S.L * S.L) = i % S.L by omega]
    congr 1
    generalize i / S.L = u at *
    rcases u with _ | u
    · rfl
    · rw [if_neg (by omega), h0 i (by rw [add_mul] at hdm; omega) hi.le, wk, Nat.add_sub_cancel,
        hwk i u (by omega) hi.le (by omega), cw u (by omega)]
      rfl
  have hk : ∀ i ≤ (S.R J j + 1) * S.L,
      kids ((S.job O J).prove j) ((S.job O J).child j x) i = (List.range i).map G := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih' => intro h; rw [kids, ih' (by omega), hch i (by omega)]; simp [List.range_succ, G]
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi : i < (S.R J j + 1) * S.L := hi
    rw [hk i hi.le, hch i hi]; exact hI i hi
  · have e : (S.job O J).prove (j+1) x = (S.tr J (j+1) x, (S.prot _).msgs τ) := by
      show (S.job O J).asm j x (kids _ _ ((S.R J j + 1) * S.L)) = _
      rw [hk _ le_rfl]
      simp only [job]
      rw [h0 _ (by rw [add_mul]; omega) le_rfl, wk, hwk _ _ le_rfl le_rfl le_rfl, d4,
        List.take_of_length_le a.le]
    rw [e]
    exact ⟨rfl, fun _ h => by cases h; exact ⟨τ, ⟨d1, d2⟩, d3, rfl⟩⟩
theorem prove_good (O J) : ∀ j x, S.wf J j x → S.Good O J j x ((S.job O J).prove j x)
  | 0, _, _ => ⟨rfl, fun _ h => by cases h⟩
  | j+1, x, hx => (S.frame O J j (fun x h => (prove_good O J j x h).1) x hx).2
theorem hon (O φ) : (S.sch O φ).Hon S.wf where
  closed J j x i hx hi := (S.frame O J j (fun x h => (S.prove_good O J j x h).1) x hx).1 i hi
  top J c := (S.top_ok φ J c).1
  acc J k y hy := by
    rcases k with _ | k
    · rfl
    · obtain ⟨τ, h1, _, h2⟩ := (S.prove_good O J (k+1) y hy).2 k rfl
      exact ⟨τ, h1, h2⟩
  fin J c := (congrArg S.fin (S.prove_good O J J _ (S.top_ok φ J c).1).1).trans (S.top_ok φ J c).2
def Pt (J k : ℕ) (x : Tk) (r : Res × List A) (O : ∀ y, Ω y) (y : D) : Prop :=
  ∃ j, k = j+1 ∧ ∃ τ, S.fs.Acc O (J, j, x, r.1) τ ∧ (S.prot _).msgs τ = r.2 ∧ y ∈ S.fs.points _ τ
theorem break_of (hε : ε < 1) {O J k x r} (hx : S.wf J k x) (ha : (S.job O J).acc k x r)
    (hn : r ≠ (S.job O J).prove k x) : ∃ y, S.Pt J k x r O y ∧ S.fs.BadPt y (O y) := by
  rcases k with _ | j
  · exact absurd ha hn
  · obtain ⟨τ, h1, h2⟩ := ha
    have : S.fs.Break O (J, j, x, r.1) τ := by
      refine ⟨h1, ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨g1, g⟩ := S.prove_good O J (j+1) x hx
      obtain ⟨τ', g3, g4, g5⟩ := g j rfl
      have e1 := (S.true_iff _ _ _ _ hx).1 hc.1
      generalize (S.job O J).prove (j+1) x = r' at *
      obtain ⟨a, c⟩ := r
      obtain ⟨a', c'⟩ := r'
      obtain rfl : a = a' := e1.trans g1.symm
      obtain rfl := S.fs.honest_unique hε O hc.1 h1 hc.2 g3 g4
      exact hn (by rw [show c = c' from h2.symm.trans g5])
    obtain ⟨y, g7, g8⟩ := S.fs.break_hit this
    exact ⟨y, ⟨j, rfl, τ, h1, h2, g7⟩, g8⟩
variable {S} {l κ R : ℕ}
theorem pt_cov (hκ : ∀ X : ℕ × ℕ × Tk × Res, X.2.1 < X.1 → X.1 < l → (S.prot X).CoinLe κ) {J k} (hk : k ≤ J) (hJ : J < l)
    (x r) : Cov κ (S.Pt J k x r) := by
  rcases k with _ | j
  · exact Cov.none (by rintro _ _ ⟨_, h, _⟩; cases h)
  · refine (Prot.ver_cov (S.prot (J, j, x, r.1)) (fun n => S.enc ⟨_, n⟩) (S.dec _) κ
      r.2 (hκ _ hk hJ)).mono le_rfl ?_
    rintro O y ⟨_, h, τ, h1, h2, h3⟩
    cases h
    exact ⟨τ, h1.1, h2, h3⟩
theorem child_comp (hκ : ∀ X : ℕ × ℕ × Tk × Res, X.2.1 < X.1 → X.1 < l → (S.prot X).CoinLe κ) {J j} (hk : j < J)
    (hJ : J < l) (x rs) : Comp (fun O => (S.job O J).child j x rs) κ :=
  (Prot.walk_comp (S.asmM J j x) S.q0 (S.prot (J, j, x, S.asm0 J j x (S.ys rs 0)))
    (fun n => S.enc ⟨_, n⟩) (S.dec _) κ
    ((List.range (rs.length / S.L - 1)).map fun v => S.ys rs (v+1)) (hκ _ hk hJ)).map
    (fun w => S.child J j x (if rs.length / S.L = 0 then none else some w.2) (S.ys rs (rs.length / S.L)))
theorem jr_cov (hκ : ∀ X : ℕ × ℕ × Tk × Res, X.2.1 < X.1 → X.1 < l → (S.prot X).CoinLe κ) {J n} (hJ : J < l) :
    ∀ j x st, j ≤ J → (∀ rs ∈ st, List.length rs ≤ n) → Cov (j * ((2*n+1) * κ))
      (fun O y => ∃ k x' r, (S.job O J).JR j x st k x' r ∧ S.Pt J k x' r O y)
  | 0, _, _, _, _ => Cov.none (by rintro _ _ ⟨_, _, _, h, _⟩; cases h)
  | _+1, _, [], _, _ => Cov.none (by rintro _ _ ⟨_, _, _, h, _⟩; cases h)
  | j+1, x, rs :: st, hj, hn => by
      refine ((Cov.reads (hn rs List.mem_cons_self) (child_comp hκ hj hJ x)
        (pt_cov hκ (k := j) (by omega) hJ)).or
        (Cov.dep (child_comp hκ hj hJ x rs) fun x' => jr_cov hκ hJ j x' st (by omega)
          fun a h => hn a (List.mem_cons_of_mem _ h))).mono (le_of_eq (by ring)) ?_
      rintro O y ⟨k, x', r, ⟨rfl, h⟩ | h, hp⟩
      · exact Or.inl ⟨x', r, h, hp⟩
      · exact Or.inr ⟨k, x', r, h, hp⟩
theorem shape_len (hR : ∀ J j, j < J → J < l → S.R J j ≤ R) {O J} (hJ : J < l) : ∀ j N st, j ≤ J →
    N < (S.job O J).W j → (S.job O J).Shape j N st → ∀ rs ∈ st, rs.length ≤ (R+1) * S.L
  | 0, _, _, _, _, h => by cases h; simp
  | _+1, _, [], _, _, h => h.elim
  | j+1, N, rs :: st, hj, hN, ⟨h1, h2⟩ => by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · have : N / (S.job O J).W j < (S.R J j + 1) * S.L :=
          (Nat.div_lt_iff_lt_mul (Job.W_pos _ j)).2 hN
        have := Nat.mul_le_mul_right S.L (Nat.succ_le_succ (hR J j hj hJ))
        simp only [Nat.succ_eq_add_one] at this; omega
      · exact shape_len hR hJ j _ st (by omega) (Nat.mod_lt _ (Job.W_pos _ j)) h2 a ha
theorem above_O (O O' φ z0 tl) : ∀ d j, (S.sch O φ).above z0 tl j d = (S.sch O' φ).above z0 tl j d
  | 0, _ => rfl
  | d+1, j => by rw [Sch.above, Sch.above, above_O O O' φ z0 tl d]; rfl

theorem rd_cov [∀ y, Nonempty (Ω y)] (hκ : ∀ X : ℕ × ℕ × Tk × Res, X.2.1 < X.1 → X.1 < l → (S.prot X).CoinLe κ)
    (hR : ∀ J j, j < J → J < l → S.R J j ≤ R) (φ z0 t i σ) (ht : t < S.L ^ l) :
    Cov (Stk.vB l S.L R κ) (fun O y => (S.sch O φ).Shape t i σ ∧
      ∃ J k x r, (S.sch O φ).Rd z0 t σ J k x r ∧ S.Pt J k x r O y) := by
  let O0 : ∀ y, Ω y := fun _ => Classical.arbitrary _
  have hlt : ∀ J, S.L ^ J ≤ t → J < l := fun J h =>
    (Nat.pow_lt_pow_iff_right (by have := S.hL; omega)).1 (h.trans_lt ht)
  refine (Cov.ex (v := (2 * S.L + l * (2 * ((R+1) * S.L) + 1) + 1) * κ)
    (P := fun J O y => ((σ.tiles J).length ≤ 2 * S.L ∧ ∃ x r, Reads (fun rs =>
        S.top φ J ((S.sch O0 φ).lastc ((S.sch O0 φ).cfg z0 t σ.tiles (J+1)) rs)) (σ.tiles J) x r ∧
        S.Pt J J x r O y) ∨
      ((∀ st, σ.jobs J = .inl st → ∀ rs ∈ st, rs.length ≤ (R+1) * S.L) ∧ ∃ k x r,
        (S.job O J).JRS J (S.top φ J ((S.sch O0 φ).cfg z0 t σ.tiles J)) (σ.jobs J) k x r ∧
        S.Pt J k x r O y)) l fun J hJ => ?_).mono le_rfl ?_
  · refine (Cov.or (a := 2 * S.L * (0 + κ)) (v := l * ((2 * ((R+1) * S.L) + 1) * κ) + κ)
      (Cov.cond fun h => Cov.reads h (fun _ => ⟨.ret _, trivial, fun _ => rfl⟩)
        (pt_cov hκ le_rfl hJ)) (Cov.cond fun h => ?_)).mono (le_of_eq (by ring)) fun _ _ => id
    cases e : σ.jobs J with
    | inl st => exact (jr_cov hκ hJ J _ st le_rfl (h st e)).mono
                  ((Nat.mul_le_mul_right _ hJ.le).trans (Nat.le_add_right _ _)) fun _ _ => id
    | inr r =>
      refine (pt_cov hκ le_rfl hJ (S.top φ J ((S.sch O0 φ).cfg z0 t σ.tiles J)) r).mono
        (Nat.le_add_left _ _) ?_
      rintro O y ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩; exact h
  · rintro O y ⟨hs, J, k, x, r, ⟨rfl, h⟩ | ⟨ha, h⟩, hp⟩
    · have h1 := (hs k).1
      refine ⟨k, ?_, Or.inl ⟨h1 ▸ (S.sch O φ).count_le t i k, x, r, ?_, hp⟩⟩
      · obtain ⟨j, rfl, _⟩ := hp
        obtain ⟨n, hn, _⟩ := h
        apply hlt
        by_contra hc
        rw [Sch.hi, if_neg (by omega), Nat.div_eq_of_lt (show t < (S.sch O φ).L ^ (j+1) from not_le.1 hc)] at h1
        omega
      · rw [Sch.cfg, above_O O O0] at h; exact h
    · refine ⟨J, hlt J ha.2, Or.inr ⟨fun st e => ?_, k, x, r, ?_, hp⟩⟩
      · have := (hs J).2.1 ha
        rw [e] at this
        exact shape_len hR (hlt J ha.2) J _ st le_rfl this.1 this.2
      · rw [Sch.cfg, above_O O O0] at h; exact h

variable (S)
/-- completeness, for EVERY O, F, z0, z, t, Pi -/
theorem family_complete (O : ∀ y, Ω y) (φ : Fi) (z0 : Z) : (S.sch O φ).V z0 z0 0 (.st Sch.empty) ∧
    ∀ z t π, (S.sch O φ).V z0 z t π → (S.sch O φ).V z0 (S.f φ z) (t+1) ((S.sch O φ).U z0 t π) :=
  ⟨Sch.V_zero _ z0, fun z t => (S.sch O φ).ivc_complete z0 z t⟩

/-- soundness, classical queries only: a q-query algorithm outputs an accepted (F,z0,z,t,Pi), t < L^l, with
(z,Pi) ≠ (F^t z0, Pi_t) with probability ≤ (q+v) ε -/
theorem family_sound [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
  [∀ y, DiscreteMeasurableSpace (Ω y)] (h0 : 0 ≤ ε) (h1 : ε < 1)
    (hκ : ∀ X : ℕ × ℕ × Tk × Res, X.2.1 < X.1 → X.1 < l → (S.prot X).CoinLe κ) (hR : ∀ J j, j < J → J < l → S.R J j ≤ R)
    (q : ℕ) (Adv : Alg D Ω (Fi × Z × Z × ℕ × Pf (Res × List A))) (hA : Adv.Depth q) :
    (rom D Ω).real {O | ∃ φ z0 z t π, Adv.run O = (φ, z0, z, t, π) ∧ t < S.L ^ l ∧
      (S.sch O φ).V z0 z t π ∧ (z, π) ≠ ((S.f φ)^[t] z0, (S.sch O φ).Pi z0 t)}
      ≤ (q + Stk.vB l S.L R κ : ℕ) * ε := by
  have hc : ∀ o : Fi × Z × Z × ℕ × Pf (Res × List A), Cov (Stk.vB l S.L R κ) (fun O y => o.2.2.2.1 < S.L ^ l ∧
      (S.sch O o.1).V o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 ∧ ∃ J k x r,
      (S.sch O o.1).VRd o.2.1 o.2.2.2.1 o.2.2.2.2 J k x r ∧ S.Pt J k x r O y) := by
    rintro ⟨φ, z0, z, t, σ | ⟨t', i, σ⟩⟩ <;> refine Cov.cond fun ht => ?_
    · exact (rd_cov hκ hR φ z0 t 0 σ ht).mono le_rfl fun O y h => ⟨h.1.1.1, h.2⟩
    · exact (Cov.cond fun h : t' < t => rd_cov hκ hR φ z0 t' i σ (h.trans ht)).mono le_rfl
        fun O y h => ⟨h.1.1, h.1.2.2.1.1, h.2⟩
  obtain ⟨B, hB, hB'⟩ := Cov.dep ⟨Adv, hA, fun _ => rfl⟩ hc
  refine (measureReal_mono ?_).trans (hit_rom h0 S.fs.BadPt (S.fs.badPt_le h0) B _ hB)
  rintro O ⟨φ, z0, z, t, π, e, ht, hv, hn⟩
  obtain ⟨J, k, x, r, g1, g2, g3, g4⟩ := Sch.ivc_unique_core (S.hon O φ) π hv hn
  obtain ⟨y, g7, g8⟩ := S.break_of h1 g2 g3 g4
  refine ⟨y, hB' O y ?_, g8⟩
  simp only [e]
  exact ⟨ht, hv, J, _, x, r, g1, g7⟩
end SPF

theorem kids_chain {Fi Cf : Type} (F : Fi → Cf → Cf) (N : ℕ) (ψ c) : ∀ d,
    (kids (fun x : Fi × Cf => (F x.1)^[N] x.2) (fun rs => (ψ, rs.getLastD c)) d).getLastD c
      = (F ψ)^[d * N] c
  | 0 => by simp [kids]
  | d+1 => by
      rw [kids, List.getLastD_concat, kids_chain F N ψ c d, ← Function.iterate_add_apply]
      congr 1; ring
/-- completeness and soundness by family_complete, family_sound: a tight protocol for 'F^N c = c'' whose message is read off (rd) the run of another step ψ from st ψ c is a self-proving family -/
def self_proving_family {Fi Cf A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ} (L : ℕ) (hL : 2 ≤ L)
    (F : Fi → Cf → Cf) (φ0 : Fi) (st : Fi → Cf → Cf) (rd : Fi → Cf → A) (R : ℕ → ℕ → ℕ)
    (prot : ℕ × ℕ × (Fi × Cf) × Cf → Prot A Fi)
    (tight : ∀ X, (prot X).fr.TightAt ε (X.2.2.2 = (F X.2.2.1.1)^[L ^ (X.2.1+1)] X.2.2.1.2) fun _ => True)
    (hm : ∀ J j x, (prot (J, j, x, (F x.1)^[L ^ (j+1)] x.2)).Follows ε (fun _ => True)
      (fun ψ => rd ψ ((F ψ)^[L ^ (j+1)] (st ψ x.2))) (R J j))
    (enc : (Σ X, (prot X).fr.Node) → D) (inj : Function.Injective enc)
    (dec : ∀ X n, Ω (enc ⟨X, n⟩) → (prot X).fr.Coin n)
    (unif : ∀ X n (p : (prot X).fr.Coin n → Prop),
      dens (fun w => p (dec X n w)) = @dens _ ((prot X).fr.coinFin n) p) :
    SPF Fi Cf Cf (Fi × Cf) Cf Fi A D Ω ε where
  L := L
  hL := hL
  F := F
  f := F
  out _ := id
  ini _ := id
  out_F _ _ := rfl
  out_ini _ _ := rfl
  R := R
  wf _ _ _ := True
  tr _ j x := (F x.1)^[L ^ j] x.2
  q0 := φ0
  child _ _ x q rs := match q with
    | none => (x.1, rs.getLastD x.2)
    | some ψ => (ψ, rs.getLastD (st ψ x.2))
  asm0 _ _ x rs := rs.getLastD x.2
  asmM _ _ x ψ rs := rd ψ (rs.getLastD (st ψ x.2))
  top φ _ c := (φ, c)
  fin := id
  top_ok _ _ _ := ⟨trivial, rfl⟩
  prot := prot
  True_ X := X.2.2.2 = (F X.2.2.1.1)^[L ^ (X.2.1+1)] X.2.2.1.2
  true_iff _ _ _ _ _ := Iff.rfl
  tight := tight
  wf0 _ _ _ _ _ _ := trivial
  true0 _ j x _ := by rw [kids_chain, pow_succ']
  trueM J j x _ := by simpa only [kids_chain, ← pow_succ', implies_true] using hm J j x
  enc := enc
  inj := inj
  dec := dec
  unif := unif
/-- non-vacuity: add φ each step; the one message is the end of the run of the step 'add φ+1' -/
noncomputable def exAddStep (X : ℕ × ℕ × (ℕ × ℕ) × ℕ) : Prot ℕ ℕ := .msg (X.2.2.1.1 + 1) fun m =>
  if X.2.2.2 = (· + X.2.2.1.1)^[2 ^ (X.2.1+1)] X.2.2.1.2 ∧
    m = (· + (X.2.2.1.1 + 1))^[2 ^ (X.2.1+1)] X.2.2.1.2 then .acc else .rej
noncomputable example := @self_proving_family ℕ ℕ ℕ _ (fun y : Σ X, (exAddStep X).fr.Node => (exAddStep y.1).fr.Coin y.2)
  (fun _ => Frag.coinFin _ _) 0 2 le_rfl (fun φ c => c + φ) 0 (fun _ => id) (fun _ => id) (fun _ _ => 1) exAddStep
  (fun X => ⟨fun h => ⟨_, by dsimp only; rw [if_pos ⟨h, rfl⟩]; trivial,
      fun m hm => by dsimp only; rw [if_neg fun x => hm x.2]; trivial⟩,
    fun h m => by dsimp only; rw [if_neg fun x => h x.1]; trivial⟩)
  (fun J j x => ⟨trivial, by dsimp only; rw [if_pos ⟨rfl, rfl⟩]; exact ⟨trivial, rfl⟩⟩)
  id Function.injective_id (fun _ _ => id) fun _ _ _ => rfl
#print axioms SPF.family_complete
#print axioms SPF.family_sound
#print axioms self_proving_family
end IncrementalProofs
