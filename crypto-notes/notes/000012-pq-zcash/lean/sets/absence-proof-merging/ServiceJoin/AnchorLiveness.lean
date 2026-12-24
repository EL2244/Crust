import RecursiveNode.AnyChainIdEnds
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe
/-- R is in neither the premise on honest parties, nor the clear calls, nor the conclusion of EndH -/
theorem ok_R {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) (R) (hon : Hon W4) :
  hon.Ok a (famQ net chid pk Kp a (v := fun t => { v t with R := R }) ⟨k.base, k.each⟩) ↔ hon.Ok a (famQ net chid pk Kp a k) := Iff.rfl
theorem calls_R {net chid pk Kp P a J} {v : Nat → Dial} (k : DialOk P v) (R) (hon : Hon W4) :
  hon.calls a (famQ net chid pk Kp a (v := fun t => { v t with R := R }) ⟨k.base, k.each⟩) J = hon.calls a (famQ net chid pk Kp a k) J := rfl
theorem safe_R {o : Ops W4} {P a V J ch} (x : Dial) (R) (hon : Hon W4) :
  hon.Safe o P (({ x with R := R } : Dial).h P) a V J ch → hon.Safe o P (x.h P) a V J ch := fun ⟨w, h⟩ => ⟨{ w with }, h⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace LedgerRules.ChainCircuits.CachedHistory
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (cv : Bool) (d dp : Nat) (D : List (Safe.Call W)) (K L : Nat)
/-- Der with the circuits' sizes: exactly K rows and 8 ports a child, at most L lifts a step, no service; the index counts steps -/
inductive DerB : Nat → W → Prop
  | hs {e rt hr sp a0} {ports rs : Rows W} {ls f} : ports.length = 8 → rs.length = K → P.ok (innerQuad (val o) P cv d hr ports rs) = true → rowsC o d rs ⊆ D → ChainCircuits.ancC o e rt hr sp ∈ D →
      ls.length ≤ L → liftC o ls ⊆ D → unlift o P (ancOf (val o) P e rt hr sp) ls = some a0 →
      (∀ j < 8, ∃ r, ports[j]? = some r ∧ (port o e false r).c o ∈ D ∧ f j = if r.b (val o) 0 then hc o ((port o e false r).c o) else zero o) → Page o dp D f →
      cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp) ∈ D → DerB 1 (hc o (cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp)))
  | up {i j n0 n1 tn o0 t t'} {u v} {p : Path W Bool} : DerB i (hc o (cr n0 n1 tn)) → DerB j (hc o (cr o0 n0 t)) → cr n0 n1 tn ∈ D → cr o0 n0 t ∈ D →
      (∀ i < 8, Slot o dp D tn (u i) (v i)) → Full o D u 3 0 → Full o D v 3 0 → p.length = dp →
      Up o D (full o u 3 0) p t → Up o D (full o v 3 0) p t' → cr o0 n1 t' ∈ D → DerB (i + j + 1) (hc o (cr o0 n1 t'))
variable {o P cv d dp D K L}
theorem DerB.der {i r} (h : DerB o P cv d dp D K L i r) : Der o P cv d dp D r := by
  induction h with
  | hs _ _ a b c _ e f g p q => exact .hs (sv := false) ⟨_, a, b⟩ c ⟨_, e, f⟩ (fun j l => let ⟨r, m, x⟩ := g j l; ⟨r, List.mem_of_getElem? m, x⟩) p q
  | up _ _ a b c e f g x y z i j => exact .up (same := false) (start := false) i j a b rfl c e f g x y z
def Evt (p : List (Safe.Call W) → Prop) : Prop := ∃ D0, ∀ D, D0 ⊆ D → p D
theorem Evt.and {p q : List (Safe.Call W) → Prop} : Evt p → Evt q → Evt fun D => p D ∧ q D := fun ⟨a, x⟩ ⟨b, y⟩ =>
  ⟨a ++ b, fun D s => ⟨x D (List.append_subset.1 s).1, y D (List.append_subset.1 s).2⟩⟩
theorem Evt.mp {p q : List (Safe.Call W) → Prop} (h : Evt p) (f : ∀ D, p D → q D) : Evt q := let ⟨a, x⟩ := h; ⟨a, fun D s => f D (x D s)⟩
theorem Evt.sub (l : List (Safe.Call W)) : Evt (l ⊆ ·) := ⟨l, fun _ s => s⟩
theorem Evt.mem (c : Safe.Call W) : Evt (c ∈ ·) := ⟨[c], fun _ s => s (.head _)⟩
theorem Evt.all {p : Nat → List (Safe.Call W) → Prop} : ∀ n, (∀ j < n, Evt (p j)) → Evt fun D => ∀ j < n, p j D
  | 0, _ => ⟨[], fun _ _ _ l => nomatch l⟩
  | n+1, h => ((Evt.all n fun j l => h j (by omega)).and (h n (by omega))).mp fun D a j l => if e : j = n then e ▸ a.2 else a.1 j (by omega)
theorem Evt.full (f : Nat → W) : ∀ k i, Evt (Full o · f k i)
  | 0, _ => ⟨[], fun _ _ => trivial⟩
  | k+1, _ => (Evt.mem _).and ((Evt.full f k _).and (Evt.full f k _))
theorem Evt.page (f : Nat → W) : Evt (Page o dp · f) := (Evt.full f 3 0).and (Evt.all dp fun _ _ => Evt.mem _)
theorem Up.app : ∀ (p : Path W Bool) {x y z q}, Up o D x p y → Up o D y q z → Up o D x (p ++ q) z
  | [], _, _, _, _, e, h => e ▸ h
  | _ :: p, _, _, _, _, e, h => ⟨e.1, Up.app p e.2 h⟩
def spine (o : Ops W) (n : Nat) : Path W Bool := (List.range n).map fun l => (false, emp o (3 + l))
theorem up_pad {t} : ∀ n, (∀ l < n, ca (pad o t l) (emp o (3+l)) ∈ D) → Up o D t (spine o n) (pad o t n)
  | 0, _ => rfl
  | n+1, h => by
    rw [spine, List.range_succ, List.map_append]
    exact Up.app _ (up_pad n fun l a => h l (by omega)) ⟨h n (by omega), rfl⟩
theorem up_full {f} : ∀ k i j, Full o D f k i → i * 2^k ≤ j → j < (i+1) * 2^k → ∃ p : Path W Bool, p.length = k ∧ Up o D (f j) p (full o f k i)
  | 0, i, j, _, a, b => ⟨[], rfl, by obtain rfl : j = i := by omega
                                     rfl⟩
  | k+1, i, j, e, a, b => by
    have p : i * 2^(k+1) = 2*i * 2^k := by rw [Nat.pow_succ]; ac_rfl
    have q : (i+1) * 2^(k+1) = (2*i+1+1) * 2^k := by rw [Nat.pow_succ, show 2*i+1+1 = (i+1)*2 by omega]; ac_rfl
    rw [p] at a; rw [q] at b
    obtain z | z := Nat.lt_or_ge j ((2*i+1) * 2^k)
    · obtain ⟨r, l, u⟩ := up_full k _ j e.2.1 a z
      exact ⟨r ++ [(false, full o f k (2*i+1))], by simp [l], Up.app _ u ⟨e.1, rfl⟩⟩
    · obtain ⟨r, l, u⟩ := up_full k _ j e.2.2 z b
      exact ⟨r ++ [(true, full o f k (2*i))], by simp [l], Up.app _ u ⟨e.1, rfl⟩⟩
theorem under8 {f j} {y : Un W} (p : Page o dp D f) (l : j < 8) (m : y.c o ∈ D) (e : f j = hc o (y.c o)) : Under o dp D y (pad o (full o f 3 0) dp) :=
  let ⟨r, a, u⟩ := up_full 3 0 j p.1 (by omega) (by omega)
  ⟨m, r ++ spine o dp, by simp [a, spine], e ▸ Up.app _ u (up_pad dp p.2)⟩
theorem run_len {m files ka b j} : ∀ n go rs, runQuad o P false cv d m files ka b j go n = some rs → rs.length ≤ n - b
  | 0, _, _, h => by rw [runQuad] at h; cases h; simp
  | w+1, go, rs, h => by
    rw [runQuad] at h; split at h
    · cases h; simp
    · simp only at h; split at h
      · obtain ⟨t, a, rfl⟩ := Option.map_eq_some_iff.1 h
        have := run_len w true t a; simp; omega
      · cases h
def owe (n : Nat) (p : Bool × W × U) : Nat := if p.1 then n - p.2.2.toNat else 0
theorem pool_len {m files n} : ∀ (l : List ((Bool × W × U) × Nat)) rs, poolQuad o P false cv d m files n l = some rs → rs.length ≤ (l.map (owe n ·.1)).sum
  | [], _, h => by cases h; simp
  | p :: l, rs, h => by
    rw [poolQuad] at h
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    have := pool_len l y h3
    have : x.length ≤ owe n p.1 := by
      unfold owe; split at h1
      · next t => rw [if_pos t]; exact run_len _ _ _ h1
      · cases h1; simp
    rw [← h4]; simp only [List.length_append, List.map_cons, List.sum_cons]; omega
theorem owe_le {n s} : ∀ (l : Ps W), (∀ p ∈ l, p.1 = true → n - p.2.2.toNat ≤ s) → (l.map (owe n)).sum ≤ l.length * s
  | [], _ => by simp
  | p :: l, a => by
    have := owe_le l fun q m => a q (.tail _ m)
    have : owe n p ≤ s := by unfold owe; split; exact a p (.head _) ‹_›; omega
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul]; omega
def msk (f : Nat → Bool) (ps : Ps W) (k := 0) : Ps W := (ps.zipIdx k).map fun y => (y.1.1 && f y.2, y.1.2)
theorem owe_one {n s j} : ∀ (l : Ps W) k, (∀ p ∈ l, p.1 = true → n - p.2.2.toNat ≤ s) → ((msk (· == j) l k).map (owe n)).sum ≤ if k ≤ j then s else 0
  | [], _, _ => by simp [msk]
  | p :: l, k, a => by
    have i := owe_one (j := j) l (k+1) fun q m => a q (.tail _ m)
    have := a p (.head _)
    simp only [msk, List.zipIdx_cons, List.map_cons, List.sum_cons] at i ⊢
    have : owe n (p.1 && k == j, p.2) ≤ if k = j then s else 0 := by
      unfold owe; by_cases e : k = j <;> cases t : p.1 <;> simp_all
    split at i <;> split at this <;> split <;> omega
variable (o cv) in
/-- leaf j of the honest page at index x -/
def lf (ps : Ps W) (x j : Nat) : W := let r := portQuad o false cv x ps j; if r.b (val o) 0 then hc o ((port o (.ofNat x) false r).c o) else zero o
def cutP (x : Nat) (ps : Ps W) : Ps W := ps.map fun p => (p.1, p.2.1, if p.2.2.toNat < x then .ofNat x else p.2.2)
variable (hP : P.Ok) (ho : Gap.Ord o.lt) {K0 vs s X} {A : Arch W X} (rn : Run o P (hQuad P false cv d 8 K0) vs s) (an : Ancs o P (hQuad P false cv d 8 K0) vs A.ancs)
  (fit : ∀ y, (setOf P false vs y).length / 3 < 4^(d+1)) (hm : P.C ≤ 8) (hw : P.dH - P.lgE ≤ 24)
include hP rn an hw in
theorem hr_at {n y} (a : A.ancs[n]? = some y) : y.n = n ∧ P.x n < 2^24 ∧ y.hr = chQuad o false (setOf P false vs) (P.x n) := by
  obtain ⟨rfl, _, ⟨sn, r, e⟩, _⟩ := an.opn n y a
  have le : y.n ≤ vs.length := by have := (List.getElem?_eq_some_iff.1 a).1; have := an.len; omega
  obtain ⟨w, r0, _, _⟩ := runQuad_hist o (two := false) hP nofun rn
  have i := run_inv o false hP r0
  obtain ⟨_, _, _, j⟩ := runQuad_hist o (two := false) hP nofun r
  have xm : P.x y.n ≤ P.x vs.length := P.x_mono le
  refine ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt xm (x_lt hP i.len)) (Nat.pow_le_pow_right (by omega) hw), (e.trans (j.cur.trans ?_))⟩
  rw [List.length_take, Nat.min_eq_left le]
  exact chQuad_congr o _ fun z l => set_stable false hP i.fit le (Nat.lt_of_lt_of_le l (x_shut false _))
include hP ho rn an fit hm hw
theorem hs_live {n y a0 ls} {ps : Ps W} (a : A.ancs[n]? = some y) (l : ps.length = P.C) (ll : ls.length ≤ L) (u : unlift o P (y.word o P) ls = some a0) (k : (ps.map (owe (P.x n))).sum ≤ K)
    (h : ∀ p ∈ ps, p.1 = true → Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x n)) :
    Evt (DerB o P cv d dp · K L 1 (hc o (cr a0 (y.word o P) (pad o (full o (lf o cv ps (P.x n)) 3 0) dp)))) := by
  obtain ⟨rfl, x24, e⟩ := hr_at hP rn an hw a
  obtain ⟨rs, q⟩ := pool_some ho (d := d) (m := 8) (n := P.x y.n) (files := setOf P false vs) (cv := cv) (P := P) ps.zipIdx fun p m t => h p.1 (List.fst_mem_of_mem_zipIdx m) t
  have le := pool_len _ _ q
  rw [show ps.zipIdx.map (owe (P.x y.n) ·.1) = ps.map (owe (P.x y.n)) by rw [← List.zipIdx_map_fst (l := ps) 0, List.map_map, List.zipIdx_map_fst]; rfl] at le
  obtain ⟨rows, b⟩ : ∃ r, buildQuad o P false cv d 8 K (setOf P false vs) (P.x y.n) ps = some r := ⟨_, by simp only [buildQuad, q, Option.bind_some]; exact if_pos (by omega)⟩
  have c := (buildQuad_ok o false cv d 8 hP fit (Nat.le_of_lt x24) l hm b).2
  simp only [buildQuad, q, Option.bind_some] at b; rw [if_pos (by omega)] at b; cases b
  rw [chkQuad, ok_appQ, Bool.and_eq_true, List.take_left' (by simp), ← List.append_assoc, List.drop_left' (i := 8 + P.C) (by simp [l])] at c
  refine ((Evt.sub _).and ((Evt.mem _).and ((Evt.sub _).and ((Evt.all 8 fun j _ => Evt.mem ((port o (.ofNat (P.x y.n)) false (portQuad o false cv (P.x y.n) ps j)).c o)).and ((Evt.page _).and (Evt.mem _)))))).mp
    fun D ⟨c1, c2, c3, c4, c5, c6⟩ => .hs (by simp) (by simp; omega) (e ▸ c.2) c1 c2 ll c3 u (fun j z => ⟨_, by simp [z], c4 j z, rfl⟩) c5 c6
omit hP ho rn an fit hm hw in
theorem slot_live {x x' j} {ps : Ps W} (l : x ≤ x') (x24 : x' < 2^24) (j8 : j < 8) :
    Evt fun D => Page o dp D (lf o cv (cutP x ps) x') → Slot o dp D (pad o (full o (lf o cv (cutP x ps) x') 3 0) dp) (lf o cv ps x j) (lf o cv ps x' j) := by
  have tx : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
  have cb : (val o).cB false = false := rfl
  cases e : ps[j]? with
  | none => exact (Evt.mem (Un.c o ⟨0, 0, zero o, false⟩)).mp fun D m _ => ⟨false, false, ⟨0, 0, zero o, false⟩, 0, 0, m, m, nofun, nofun, nofun, nofun, by simp [lf, portQuad, e, Row.b]⟩
  | some p =>
    obtain ⟨on, mk, b⟩ := p
    let ka := kaOf (val o) cv mk
    refine ((Evt.mem (Un.c o ⟨b, .ofNat x, ka, false⟩)).and ((Evt.mem (Un.c o ⟨b, .ofNat x', ka, false⟩)).and (Evt.mem (Un.c o ⟨.ofNat x, .ofNat x', ka, false⟩)))).mp fun D ⟨m1, m2, m3⟩ pg => ?_
    cases on
    · exact ⟨false, false, ⟨b, .ofNat x, ka, false⟩, 0, 0, m1, m1, nofun, nofun, nofun, nofun, by simp [lf, portQuad, e, Row.b, owesQuad]⟩
    by_cases c : b.toNat < x
    · by_cases z : x = x'
      · subst z
        exact ⟨true, false, ⟨b, .ofNat x, ka, false⟩, 0, 0, m1, m1, fun _ => by simp [lf, portQuad, e, Row.b, Row.n, Row.w, owesQuad, c, port, nxt, ka], nofun, fun _ => nofun, nofun, by simp [lf, portQuad, e, Row.b, Row.n, Row.w, owesQuad, c, port, nxt, ka]⟩
      · have c' : b.toNat < x' := by omega
        have c2 : x < x' := by omega
        exact ⟨true, true, ⟨b, .ofNat x, ka, false⟩, .ofNat x, .ofNat x', m1, m2, fun _ => by simp [lf, portQuad, e, Row.b, Row.n, Row.w, owesQuad, c, port, nxt, ka],
          fun _ => under8 pg j8 m3 (by simp only [lf, portQuad, cutP, List.getElem?_map, e, Option.map_some, owesQuad, c, tx, c2, ite_true]; simp [Row.b, Row.n, Row.w, port, nxt, ka]),
          fun _ _ => ⟨UInt64.le_refl _, rfl⟩, nofun, by simp [lf, portQuad, e, Row.b, Row.n, Row.w, owesQuad, c', port, nxt, ka]⟩
    by_cases c' : b.toNat < x'
    · exact ⟨false, true, ⟨b, .ofNat x, ka, false⟩, b, .ofNat x', m1, m2, nofun,
          fun _ => under8 pg j8 m2 (by simp only [lf, portQuad, cutP, List.getElem?_map, e, Option.map_some, owesQuad, c, c', ite_false]; simp [Row.b, Row.n, Row.w, port, nxt, ka]),
          nofun, fun _ _ => rfl, by simp [lf, portQuad, e, Row.b, Row.n, Row.w, owesQuad, c', port, nxt, ka]⟩
    · exact ⟨false, false, ⟨b, .ofNat x, ka, false⟩, 0, 0, m1, m1, nofun, nofun, nofun, nofun, by simp [lf, portQuad, e, Row.b, owesQuad, c']⟩
omit ho rn fit hm hw in
theorem first (x) : P.x (x * P.E + P.lag + 1) = x := by
  unfold Par.x; rw [show x * P.E + P.lag + 1 - 1 - P.lag = x * P.E by omega]; exact Nat.mul_div_cancel _ P.E_pos
omit ho rn fit hm hw in
/-- k + 1 lifts reach the first anchor k + 1 indices down -/
theorem lifts_live : ∀ k n y, A.ancs[n]? = some y → k + 1 ≤ P.x n → ∃ ls z, ls.length = k + 1 ∧ A.ancs[(P.x n - (k+1)) * P.E + P.lag + 1]? = some z ∧ unlift o P (y.word o P) ls = some (z.word o P) := by
  have one : ∀ n y, A.ancs[n]? = some y → 1 ≤ P.x n → ∃ w z, A.ancs[(P.x n - 1) * P.E + P.lag + 1]? = some z ∧ ∀ r, unlift o P (y.word o P) (w :: r) = unlift o P (z.word o P) r := fun n y a l => by
    have le : n ≤ vs.length := by have := (List.getElem?_eq_some_iff.1 a).1; have := an.len; omega
    have f := first hP an (P.x n - 1)
    have lt : (P.x n - 1) * P.E + P.lag + 1 < n := Nat.lt_of_not_le fun q => by have := P.x_mono q; omega
    obtain ⟨w, g⟩ := Option.isSome_iff_exists.1 (lift_some an lt le (by omega))
    obtain ⟨z, y', a1, a2, _, _, r⟩ := lift_valid hP an g
    rw [a] at a2; cases a2; exact ⟨w, z, a1, r⟩
  intro k; induction k with
  | zero => intro n y a l; obtain ⟨w, z, b, r⟩ := one n y a l; exact ⟨[w], z, rfl, b, by rw [r]; rfl⟩
  | succ k ih =>
    intro n y a l; obtain ⟨w, z, b, r⟩ := one n y a (by omega)
    have f := first hP an (P.x n - 1)
    obtain ⟨ls, z', q, b', r'⟩ := ih _ z b (by omega)
    rw [f, show P.x n - 1 - (k+1) = P.x n - (k+1+1) by omega] at b'
    exact ⟨w :: ls, z', by simp [q], b', by rw [r, r']⟩
/-- Completeness of the chain, as relations: notes unspent from birth, any age; pages of sz epochs, C sz <= K rows, sz <= L lifts; 2 t + 1 steps if every birth is >= x - (t+1) sz -/
theorem chain_live {sz} (s0 : 0 < sz) (k : P.C * sz ≤ K) (kl : sz ≤ L) {ps : Ps W} (l : ps.length = P.C) : ∀ t n y, A.ancs[n]? = some y →
    (∀ p ∈ ps, p.1 = true → P.x n - p.2.2.toNat ≤ (t+1) * sz ∧ Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x n)) →
    ∃ a0, ∃ i ≤ 2 * t + 1, Evt (DerB o P cv d dp · K L i (hc o (cr a0 (y.word o P) (pad o (full o (lf o cv ps (P.x n)) 3 0) dp)))) := by
  intro t; induction t with
  | zero => exact fun n y a h => ⟨_, 1, by omega, hs_live hP ho rn an fit hm hw (ls := []) a l (Nat.zero_le _) rfl (Nat.le_trans (owe_le _ fun p m q => by simpa using (h p m q).1) (l ▸ k)) fun p m q => (h p m q).2⟩
  | succ t ih =>
    intro n y a h
    by_cases c : P.x n ≤ sz
    · exact ⟨_, 1, by omega, hs_live hP ho rn an fit hm hw (ls := []) a l (Nat.zero_le _) rfl (Nat.le_trans (owe_le (s := sz) _ fun p m q => by omega) (l ▸ k)) fun p m q => (h p m q).2⟩
    obtain ⟨r, rfl⟩ : ∃ r, sz = r + 1 := ⟨sz - 1, by omega⟩
    obtain ⟨ls, z, q, b, u⟩ := lifts_live hP an r n y a (by omega)
    have f := first hP an (P.x n - (r+1))
    have x24 := (hr_at hP rn an hw a).2.1
    obtain ⟨a0, i, li, e⟩ := ih _ z b fun p m q => by
      rw [f]; have := h p m q
      exact ⟨by rw [Nat.add_mul (t+1)] at this; omega, fun w a b => this.2 w a (by omega)⟩
    rw [f] at e
    have tx : (UInt64.ofNat (P.x n - (r+1))).toNat = P.x n - (r+1) := by rw [UInt64.toNat_ofNat']; omega
    have g0 : ∀ p ∈ cutP (P.x n - (r+1)) ps, p.1 = true → P.x n - p.2.2.toNat ≤ r + 1 ∧ Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x n) := fun p m q => by
      obtain ⟨p', m', rfl⟩ := List.mem_map.1 m
      have := (h p' m' q).2
      simp only; split
      · rw [tx]; exact ⟨by omega, fun w a b => this w (by omega) b⟩
      · exact ⟨by omega, this⟩
    have lc : (cutP (P.x n - (r+1)) ps).length = P.C := by simp [cutP, l]
    have g := hs_live hP ho rn an fit hm hw (dp := dp) (K := K) (L := L) a lc (by omega) u (Nat.le_trans (owe_le _ fun p m q => (g0 p m q).1) (lc ▸ k)) fun p m q => (g0 p m q).2
    refine ⟨a0, 1 + i + 1, by omega, (g.and (e.and ((Evt.mem _).and ((Evt.mem _).and ((Evt.all 8 fun j z => slot_live (dp := dp) (o := o) (cv := cv) (ps := ps) (Nat.sub_le _ (r+1)) x24 z).and
      ((Evt.page (o := o) (dp := dp) (lf o cv (cutP (P.x n - (r+1)) ps) (P.x n))).and ((Evt.page (o := o) (dp := dp) (lf o cv ps (P.x n - (r+1)))).and ((Evt.page (o := o) (dp := dp) (lf o cv ps (P.x n))).and (Evt.mem _))))))))).mp
      fun D ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ => .up c1 c2 c3 c4 (fun j z => c5 j z c6) c7.1 c8.1 (p := spine o dp) (by simp [spine]) (up_pad dp c7.2) (up_pad dp c8.2) c9⟩
/-- and val passes on the honest ports -/
theorem val_live {sz} (s0 : 0 < sz) (k : P.C * sz ≤ K) (kl : sz ≤ L) {ps : Ps W} (l : ps.length = P.C) {n y} (a : A.ancs[n]? = some y)
    (h : ∀ p ∈ ps, p.1 = true → Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x n)) :
    Evt fun D => ∃ a0 t i, DerB o P cv d dp D K L i (hc o (cr a0 (y.word o P) t)) ∧ cr a0 (y.word o P) t ∈ D ∧
      ∀ r ∈ (List.range 8).map (portQuad o false cv (P.x n) ps), r.b (val o) 0 = true → Under o dp D ⟨r.n (val o) 0, .ofNat (P.x n), r.w (val o) 0, false⟩ t := by
  obtain ⟨a0, i, -, e⟩ := chain_live hP ho rn an fit hm hw (dp := dp) s0 k kl l (P.x n) n y a fun p m q => ⟨Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ s0), h p m q⟩
  refine (e.and ((Evt.mem _).and ((Evt.page (o := o) (dp := dp) (lf o cv ps (P.x n))).and (Evt.all 8 fun j _ => Evt.mem ((port o (.ofNat (P.x n)) false (portQuad o false cv (P.x n) ps j)).c o))))).mp
    fun D ⟨c1, c2, c3, c4⟩ => ⟨_, _, _, c1, c2, fun r m t => ?_⟩
  obtain ⟨j, m', rfl⟩ := List.mem_map.1 m
  have m := List.mem_range.1 m'
  exact under8 c3 m (c4 j m) (by simp only [lf, t, ite_true]; rfl)
theorem val_Val {sz} (s0 : 0 < sz) {ps : Ps W} (l : ps.length = P.C) {n y} (a : A.ancs[n]? = some y)
    (h : ∀ p ∈ ps, p.1 = true → Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x n)) :
    Evt (Val o P cv d dp · (y.word o P) (.ofNat (P.x n)) ((List.range 8).map (portQuad o false cv (P.x n) ps))) :=
  (val_live hP ho rn an fit hm hw s0 (Nat.le_refl _) (Nat.le_refl _) l a h).mp fun D ⟨_, _, _, a, b, c⟩ => ⟨_, _, _, a.der, b, ⟨[], nofun, rfl⟩, fun r m t => ⟨_, UInt64.le_refl _, c r m t⟩⟩
/-- Split by keys at one anchor: no lift (L = 0), no old opening, while each note is at most K epochs old -/
theorem split_live {ps : Ps W} (l : ps.length = P.C) {n y} (a : A.ancs[n]? = some y)
    (h : ∀ p ∈ ps, p.1 = true → P.x n - p.2.2.toNat ≤ K ∧ Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x n)) : ∀ j,
    Evt (DerB o P cv d dp · K 0 (2 * j + 1) (hc o (cr (y.word o P) (y.word o P) (pad o (full o (lf o cv (msk (· ≤ j) ps) (P.x n)) 3 0) dp)))) := by
  have one := fun j => hs_live hP ho rn an fit hm hw (dp := dp) (K := K) (L := 0) (ls := []) (ps := msk (· == j) ps) a (by simp [msk, l]) (Nat.le_refl _) rfl
    (by simpa using owe_one (j := j) ps 0 fun p m q => (h p m q).1) fun p m q => by
      obtain ⟨p', m', rfl⟩ := List.mem_map.1 m
      exact (h p'.1 (List.fst_mem_of_mem_zipIdx m') (by simp at q; exact q.1)).2
  intro j; induction j with
  | zero => have := one 0; rwa [show (fun x : Nat => x == 0) = fun x => decide (x ≤ 0) by funext x; cases x <;> simp] at this
  | succ j ih =>
    have sl : ∀ i < 8, Evt fun D => Page o dp D (lf o cv (msk (· == j+1) ps) (P.x n)) → Slot o dp D (pad o (full o (lf o cv (msk (· == j+1) ps) (P.x n)) 3 0) dp) (lf o cv (msk (· ≤ j) ps) (P.x n) i) (lf o cv (msk (· ≤ j+1) ps) (P.x n) i) := fun i i8 => by
      cases e : ps[i]? with
      | none => exact (Evt.mem (Un.c o ⟨0, 0, zero o, false⟩)).mp fun D m _ => ⟨false, false, ⟨0, 0, zero o, false⟩, 0, 0, m, m, nofun, nofun, nofun, nofun, by simp [lf, portQuad, msk, e, Row.b]⟩
      | some p =>
        obtain ⟨on, mk, b⟩ := p
        refine (Evt.mem (Un.c o ⟨b, .ofNat (P.x n), kaOf (val o) cv mk, false⟩)).mp fun D m pg => ?_
        by_cases c : on = true ∧ b.toNat < P.x n ∧ i ≤ j + 1
        · obtain ⟨rfl, c, z⟩ := c
          by_cases z' : i ≤ j
          · exact ⟨true, false, _, 0, 0, m, m, fun _ => by simp [lf, portQuad, msk, e, Row.b, Row.n, Row.w, owesQuad, c, z', port, nxt], nofun, fun _ => nofun, nofun, by simp [lf, portQuad, msk, e, Row.b, Row.n, Row.w, owesQuad, c, z, port, nxt]⟩
          · obtain rfl : i = j + 1 := by omega
            exact ⟨false, true, ⟨b, .ofNat (P.x n), kaOf (val o) cv mk, false⟩, b, .ofNat (P.x n), m, m, nofun, fun _ => under8 pg i8 m (by simp [lf, portQuad, msk, e, Row.b, Row.n, Row.w, owesQuad, c, port, nxt]), nofun, fun _ _ => rfl, by simp [lf, portQuad, msk, e, Row.b, Row.n, Row.w, owesQuad, c, port, nxt]⟩
        · refine ⟨false, false, _, 0, 0, m, m, nofun, nofun, nofun, nofun, ?_⟩
          have : owesQuad (P.x n) (on && decide (i ≤ j + 1), mk, b) = false := by
            simp only [owesQuad]; cases on <;> simp_all; omega
          simp [lf, portQuad, msk, e, Row.b, this]
    refine ((one (j+1)).and (ih.and ((Evt.mem _).and ((Evt.mem _).and ((Evt.all 8 sl).and ((Evt.page (o := o) (dp := dp) (lf o cv (msk (· == j+1) ps) (P.x n))).and ((Evt.page (o := o) (dp := dp) (lf o cv (msk (· ≤ j) ps) (P.x n))).and ((Evt.page (o := o) (dp := dp) (lf o cv (msk (· ≤ j+1) ps) (P.x n))).and (Evt.mem _))))))))).mp
      fun D ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ => (show 1 + (2 * j + 1) + 1 = 2 * (j+1) + 1 by omega) ▸ DerB.up c1 c2 c3 c4 (fun j z => c5 j z c6) c7.1 c8.1 (p := spine o dp) (by simp [spine]) (up_pad dp c7.2) (up_pad dp c8.2) c9
omit rn an fit hm hw ho hP in
/-- control: the direct builder refuses once the owed rows pass R -/
theorem direct_none {R files n rs} {ps : Ps W} (e : poolQuad o P false cv d 8 files n ps.zipIdx = some rs) (l : R < rs.length) : buildQuad o P false cv d 8 R files n ps = none := by
  simp only [buildQuad, e, Option.bind_some]; exact if_neg (by omega)
end LedgerRules.ChainCircuits.CachedHistory
#print axioms LedgerRules.ChainCircuits.CachedHistory.chain_live
#print axioms LedgerRules.ChainCircuits.CachedHistory.val_live
#print axioms LedgerRules.ChainCircuits.CachedHistory.DerB.der
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.safe_R
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ends_A
#print axioms LedgerRules.ChainCircuits.CachedHistory.split_live
#print axioms LedgerRules.ChainCircuits.CachedHistory.val_Val
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.calls_R
