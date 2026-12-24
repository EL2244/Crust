import Proof.Sample.Ball.Check
import Proof.Sample.Sound
/-! # What the parts of the check mean -/
namespace PQ.Sample.Ball
open Isa Isa.Core X86 Sym
variable {σ : Nat → W}

theorem nf_bit (l : List Slice) (w j : Nat) : (catEval σ (nf l w)).getLsbD j = (decide (j < 64) && (decide (j < w) && bit σ l j)) := by
  have : catEval σ (nf l w) = catEval σ (fit l w) := by
    unfold nf
    split
    · rename_i v e; rw [catEval_whole, ← catEval_norm, const?_sound e]; rfl
    · exact catEval_norm _
  rw [this, catEval_bit, bit_fit]

theorem nf_64 (l : List Slice) : catEval σ (nf l 64) = catEval σ l :=
  BitVec.eq_of_getLsbD_eq fun j hj => by rw [nf_bit, catEval_bit]; simp [hj]

theorem nf_low (l : List Slice) {w : Nat} (hw : w ≤ 64) : (catEval σ (nf l w)).toNat = (catEval σ l).toNat % 2 ^ w :=
  Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat, nf_bit, catEval_bit]
    by_cases c : j < w <;> simp [c]

def Fact.Ok (σ : Nat → W) (f : Fact) : Prop :=
  f.holds = bif f.eq then decide (catEval σ f.x = catEval σ f.y) else decide ((catEval σ f.x).toNat < (catEval σ f.y).toNat)

theorem findFact_ok {eq x y b} : ∀ {fs : List Fact}, (∀ f ∈ fs, f.Ok σ) → findFact eq x y fs = some b → Fact.Ok σ ⟨x, y, eq, b⟩
  | [], _, h => nomatch h
  | f :: r, H, h => by
    unfold findFact at h
    cases c : (f.eq == eq && sameSlices f.x x && sameSlices f.y y) <;> rw [c] at h
    · exact findFact_ok (fun g hg => H g (List.mem_cons_of_mem _ hg)) h
    · simp only [Bool.and_eq_true, beq_iff_eq] at c
      cases h
      rw [← c.1.1, ← eq_of_sameSlices c.1.2, ← eq_of_sameSlices c.2]
      exact H f (List.mem_cons_self ..)

theorem findEq_ok {fs : List Fact} (H : ∀ f ∈ fs, f.Ok σ) {x y b} (h : findEq fs x y = some b) :
    b = decide (catEval σ x = catEval σ y) := by
  unfold findEq at h
  cases e : findFact true x y fs with
  | some c => rw [e] at h; cases h; exact findFact_ok H e
  | none =>
    rw [e] at h
    have := findFact_ok H (show findFact true y x fs = some b from h)
    simp only [Fact.Ok, Bool.cond_true] at this
    rw [this]; exact decide_eq_decide.2 eq_comm

theorem byFact_ok {x : Text} {β m0} (X : x.Ok β m0 σ) {fs : List Fact} (H : ∀ f ∈ fs, f.Ok σ) {v : Vals} (h : v.Ok σ) {i s b}
    (hs : s.Sat (reads β m0) σ i) (e : byFact x fs v s = some b) : σ i = W.ofBool b := by
  unfold byFact at e
  split at e
  · have := findFact_ok H e
    simp only [Fact.Ok, Bool.cond_false, nf_64, look_sound h] at this
    rw [hs, this]; rfl
  · rename_i w a c z
    cases k : (Nat.beq z.toNat 0 && Nat.ble w 64) <;> rw [k] at e
    · cases e
    simp only [Bool.and_eq_true, Nat.ble_eq] at k
    have := findFact_ok H e
    simp only [Fact.Ok, Bool.cond_false, nf_low _ k.2, look_sound h] at this
    rw [hs, this, toNat_zero k.1]
    show Op.eval _ (a.eval σ) (c.eval σ) 0 = _
    simp [Op.eval]
  · rename_i k _ _
    split at e
    · rename_i a c _ ek
      have := findEq_ok H e
      rw [nf_64, nf_64, look_sound h, look_sound h] at this
      rw [hs, this]
      have sk : σ k = a.eval σ ^^^ c.eval σ := X.sat _ _ ek
      show W.ofBool (decide (σ k = 0)) = _
      congr 1
      exact decide_eq_decide.2 (by rw [sk]; exact BitVec.xor_eq_zero_iff)
    · rename_i a c _ ek
      have := findEq_ok H e
      rw [nf_64, nf_64, look_sound h, look_sound h] at this
      rw [hs, this]
      have sk : σ k = a.eval σ - c.eval σ := X.sat _ _ ek
      show W.ofBool (decide (σ k = 0)) = _
      congr 1
      refine decide_eq_decide.2 ?_
      rw [sk]
      exact ⟨fun q => by have := BitVec.sub_eq_iff_eq_add.1 q; simpa using this, fun q => by rw [q]; simp⟩
    · cases e
  · cases e

theorem evalF_ok {x : Text} {β m0} (X : x.Ok β m0 σ) {fs : List Fact} (H : ∀ f ∈ fs, f.Ok σ) : ∀ (l : List Nat) {v : Vals}, v.Ok σ →
    (evalF x fs l v).Ok σ
  | [], _, h => h
  | i :: r, v, h => by
    unfold evalF
    split
    · rename_i b e
      obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.1 e
      exact evalF_ok X H r (h.set (by rw [catEval_whole, byFact_ok X H h (X.sat i s hs) e]; rfl))
    · exact evalF_ok X H r (evalNode_ok X h i)

theorem around_ok {i lo l} (hl : lo ≤ 56) (h : ∀ j, j < 8 → bit σ l j = (σ i).getLsbD (lo + j)) : catEval σ (around i lo l) = σ i := by
  rw [around, catEval_norm]
  refine catEval_ext fun j hj => ?_
  simp only [bit, bit_append, total_fit, bit_fit, Atom.eval, Nat.zero_add]
  split
  · rfl
  split
  · rename_i c; rw [decide_eq_true c, Bool.true_and, h _ c]; congr 1; omega
  · rw [ite_eq_left (by omega)]; congr 1; omega

theorem evalByte_ok {x : Text} {β m0} (X : x.Ok β m0 σ) {lo} (hl : lo ≤ 56) {v : Vals} (h : v.Ok σ) (i : Nat) : (evalByte x lo v i).Ok σ := by
  unfold evalByte
  simp only []
  split
  · rename_i o a b c e
    split
    · rename_i imm hb
      refine h.set (around_ok hl fun j hj => ternOwn_bit 9 lo _ _ _ (fun k hk => ?_) j (by omega))
      rw [X.sat _ _ e, bitwise_bit hb _ _ _ _ hk, bit_skip, bit_skip, bit_skip, look_bit h, look_bit h, look_bit h]
    · exact h
  · rename_i l e
    refine h.set (around_ok hl fun j hj => ?_)
    rw [through_bit h, bit_fit, bit_skip, X.sat _ _ e, catEval_bit, decide_eq_true hj, decide_eq_true (by omega)]
  · exact h

theorem evalLane_ok {x : Text} {β m0} (X : x.Ok β m0 σ) {fs : List Fact} (H : ∀ f ∈ fs, f.Ok σ) {lo} (hl : lo ≤ 56) :
    ∀ (l : List Nat) {v : Vals}, v.Ok σ → (evalLane x fs lo l v).Ok σ
  | [], _, h => h
  | k :: r, _, h => evalLane_ok X H hl r (by
      cases Nat.beq (k % 2) 0
      · exact evalByte_ok X hl h _
      · exact evalF_ok X H _ h)

def BasedOk (σ : Nat → W) (T : Trie (Nat × W)) : Prop := ∀ k, σ k = σ (basedAtom T k).1 + (basedAtom T k).2

theorem BasedOk.set {T} (h : BasedOk σ T) {i a : Nat} {w : W} (e : σ i = σ a + w) : BasedOk σ (T.set i (a, w)) := fun k => by
  by_cases c : k = i
  · simp [basedAtom, Trie.get_set, c, e]
  · have := h k
    simpa [basedAtom, Trie.get_set, c] using this

theorem based_ok {x : Text} {β m0} (X : x.Ok β m0 σ) : ∀ (l : List Nat) {T}, BasedOk σ T → BasedOk σ (based x l T)
  | [], _, h => h
  | i :: r, T, h => by
    unfold based
    split
    · rename_i a w _ e
      exact based_ok X r (h.set (by rw [X.sat _ _ e, ← BitVec.add_assoc, ← h a]; rfl))
    · rename_i a w _ e
      refine based_ok X r (h.set ?_)
      rw [X.sat _ _ e, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, ← h a]
      simp [Op.eval, Atom.eval, BitVec.sub_eq_add_neg]
    · exact based_ok X r h

/-- A way and the values of its nodes. -/
structure Sem (env : Env) (m0 : Mem) (w : At) (σ : Nat → W) : Prop where
  text : w.x.Ok (betaOf env) m0 σ
  based : BasedOk σ w.T
  asm : Assumed σ w.R

variable {env : Env} {m0 : Mem} {w : At} {r0 : Loc → W} {m1 : Mem} {s' : State}

theorem Sem.atom (S : Sem env m0 w σ) {a i o} (h : w.atom a i o = true) : a.eval σ = σ i + BitVec.ofNat 64 o := by
  unfold At.atom at h
  split at h
  · rename_i k
    have := S.based k
    rw [beq_iff_eq.1 h] at this
    exact this
  · cases h

theorem Sem.sv (S : Sem env m0 w σ) {v i o y} (h : w.sv v i o = true) (hv : SV.Is ⟨env, betaOf env, σ, σ⟩ v y) :
    y = σ i + BitVec.ofNat 64 o := by
  unfold At.sv at h
  split at h
  · exact hv.trans (S.atom h)
  · cases h

abbrev Now (env : Env) (σ : Nat → W) (r0 : Loc → W) (m1 : Mem) (w : At) (s' : State) : Prop := Rel ⟨env, betaOf env, σ, σ⟩ r0 m1 w.R s'

theorem Sem.reg (S : Sem env m0 w σ) (N : Now env σ r0 m1 w s') {l i o} (h : w.reg l i o = true) :
    s'.reg l = σ i + BitVec.ofNat 64 o := by
  obtain ⟨v, e, h⟩ := (Option.any_eq_true _ _).1 h
  exact S.sv h (N.regs.some l v e).1

theorem bits_sound (N : Now env σ r0 m1 w s') {v : Vals} (ok : v.Ok σ) {l lo len x} (h : w.bits v l lo len = some x) (j : Nat) :
    (catEval σ x).getLsbD j = (decide (j < 64) && (decide (j < len) && (s'.reg l).getLsbD (lo + j))) := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨y, hy, hs⟩ := Option.bind_eq_some_iff.1 hs
  have is := (N.regs.some l y hy).1
  have : catEval σ s = s'.reg l := by
    cases y <;> cases hs
    · exact (catEval_whole _).trans is.symm
    · exact (catEval_whole _).trans is.symm
    · exact is.symm
  rw [nf_bit, through_bit ok, bit_skip, bit_fit, ← catEval_bit, this]

theorem regIs_sound (N : Now env σ r0 m1 w s') {v : Vals} (ok : v.Ok σ) {l n} (h : w.regIs v l n = true) :
    s'.reg l = BitVec.ofNat 64 n := by
  obtain ⟨x, e, h⟩ := (Option.any_eq_true _ _).1 h
  have : catEval σ x = s'.reg l := BitVec.eq_of_getLsbD_eq fun j hj => by rw [bits_sound N ok e]; simp [hj]
  unfold constIs at h
  split at h
  case h_2 => cases h
  rename_i u eu
  have q := const?_sound (σ := σ) eu
  rw [catEval_norm, this] at q
  rw [q, ← Nat.eq_of_beq_eq_true h]; simp

theorem load_val (X : w.x.Ok (betaOf env) m0 σ) {l : Load} (h : w.load l = true) :
    l.tab = none ∧ (0 < l.size → σ l.first = m0.word (l.addr.eval σ) l.size 0) := by
  simp only [At.load, Bool.and_eq_true, Option.isNone_iff_eq_none, Nat.blt_eq] at h
  obtain ⟨s, hs, e⟩ := (Option.any_eq_true _ _).1 h.2
  refine ⟨h.1.1, fun z => ?_⟩
  have := X.sat _ _ hs
  rw [Stmt.eq_of_same e] at this
  have := this 0 (by omega)
  simp only [List.map_cons, List.map_nil, reads_word _ _ h.1.2] at this
  simpa [List.getD_eq_getElem?_getD, show 0 < (l.size + 7) / 8 by omega] using this

theorem Sem.load (S : Sem env m0 w σ) {l : Load} (h : w.load l = true) :
    l.tab = none ∧ (0 < l.size → σ l.first = m0.word (l.addr.eval σ) l.size 0) := load_val S.text h

theorem Sem.refuted (S : Sem env m0 w σ) {v : Vals} (ok : v.Ok σ) : w.refuted v ≠ true := fun h => by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  exact refutes_sound ok h (S.asm a ha)

theorem zipAll_at {α : Type} {f : α → Nat → Bool} : ∀ {l : List α} {i}, zipAll f l i = true → ∀ k a, l[k]? = some a → f a (i + k) = true
  | [], _, _, _, _, e => nomatch e
  | b :: r, i, h, k, a, e => by
    simp only [zipAll, Bool.and_eq_true] at h
    cases k with
    | zero => cases e; exact h.1
    | succ k => rw [show i + (k + 1) = i + 1 + k by omega]; exact zipAll_at h.2 k a e

/-! ### One way from a cut -/

def world (g : Call) (s0 : State) : World := ⟨g.out s0, 128, g.Readable s0, s0.mem⟩

variable {p : Program} {g : Call} {entry : Nat} {s0 s : State}

theorem world_ok {code} (hl : g.len ≤ 1000) (P : g.Pre env p entry s0) : (world g s0).Ok env (cfgOf p code) (betaOf env) := by
  have low := P.low
  refine ⟨by simp only [world]; omega, fun a n h => ?_, ⟨fun j d hd => ⟨rfl, (P.data j d hd).1⟩, fun r hr => ?_, nofun, fun r hr _ _ hw => ?_⟩,
    fun j d hd => (P.data j d hd).2.2.1, fun j d hd => (P.data j d hd).2.2.2⟩
  · have a1 := P.apart.1
    rcases h with h | ⟨h, rfl, rfl⟩
    · simp only [world, Apart] at *; omega
    · exact ⟨by omega, P.apart.2 h⟩
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem (show r ∈ dataRegions 0 p.data by simpa [cfgOf, Contract.all, bare] using hr)
    simpa [betaOf] using (P.data j d hd).2.1
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem (show r ∈ dataRegions 0 p.data by simpa [cfgOf, Contract.all, bare] using hr)
    cases hw

theorem safe_of {code e} (P : g.Pre env p entry s0) (h : (world g s0).Safe (cfgOf p code) (betaOf env) e) : g.Safe env p s0 e := by
  rcases h with h | h | ⟨h, k | k | ⟨r, hr, o, h1, h2, h3, _⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, Or.inl k⟩)
  · exact Or.inl k
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem (show r ∈ dataRegions 0 p.data by simpa [cfgOf, Contract.all, bare] using hr)
    by_cases z : e.size = 0
    · exact Or.inl z
    have := (P.data j d hd).2.1
    simp only [Nat.zero_add] at h2 h3
    have v : e.addr.toNat = (env.sym (.data j)).toNat + o := by rw [h3]; exact addr_val (β := betaOf env) (by simp only [betaOf]; omega)
    exact Or.inr (Or.inr ⟨h, Or.inr ⟨j, d, hd, by omega, by omega⟩⟩)

/-- The state at a cut. -/
structure Stands (env : Env) (g : Call) (s0 : State) (c : Cut) (s : State) : Prop where
  rip : s.rip = env.sym (.code c.pc)
  fixed : ∀ e ∈ c.fixed, ∀ σ, (valSV e.2).Is ⟨env, betaOf env, σ, σ⟩ (s.reg e.1)
  kept : ∀ l, l ∈ g.sig.saved ++ g.sig.fixed ∨ Loc.count ≤ l → s.reg l = s0.reg l
  mem : s.mem = s0.mem

def Runs (env : Env) (p : Program) (g : Call) (s0 s : State) (tr : List Event) (Q : State → Prop) : Prop :=
  ∀ u, ∃ n s', run env n u s = some (s', tr) ∧ Q s' ∧ ∀ e ∈ tr, g.Safe env p s0 e

theorem Runs.trans {Q Q' : State → Prop} {tr tr'} (h : Runs env p g s0 s tr Q) (k : ∀ t, Q t → Runs env p g s0 t tr' Q') :
    Runs env p g s0 s (tr ++ tr') Q' := fun u => by
  obtain ⟨n, t, r1, q, a1⟩ := h u
  obtain ⟨m, t', r2, q', a2⟩ := k t q fun x => u (x + n)
  exact ⟨m + n, t', run_append env n m u s t t' _ _ r1 r2, q', fun e he => (List.mem_append.1 he).elim (a1 e) (a2 e)⟩

abbrev Ways (p : Program) (a64 : Bool) := ways a64 (cfgOf p (Trie.ofList p.code)) (SMem.init p.data)

/-- What an argument about one way may assume; several checks of one cut refer to the same way. -/
structure Given (env : Env) (p : Program) (g : Call) (c : Cut) (ins : List Loc) (pl : Plan) (s0 s : State) (w : At) (σ : Nat → W) : Prop where
  a64 : w.a64 = g.a64
  checks : ∀ f, Ways p g.a64 c ins pl f = true → f w = true
  sem : Sem env s0.mem w σ
  ins : ∀ i l, ins[i]? = some l → σ i = s.reg l

abbrev Good (env : Env) (p : Program) (g : Call) (s0 s : State) (w : At) (σ : Nat → W) (Q : State → Prop) : Prop :=
  Fine (world g s0) (cfgOf p (Trie.ofList p.code)) σ w.R ∧ ∀ s', Now env σ s.reg s.mem w s' → Q s'

theorem shown_parts {t0 : State} (h : g.shown t0 = g.shown s0) : g.out t0 = g.out s0 ∧ g.inp t0 = g.inp s0 ∧
    t0.reg g.sig.sp = s0.reg g.sig.sp ∧ g.back t0 = g.back s0 ∧ g.bytes t0 = g.bytes s0 := by
  simpa [Call.shown, and_assoc] using h

theorem word_same {t0 : State} (hl : g.len ≤ 1000) (P : g.Pre env p entry s0) (h : g.shown t0 = g.shown s0) {a n} (rd : g.Readable s0 a n) :
    t0.mem.word a n 0 = s0.mem.word a n 0 := by
  obtain ⟨_, h2, h3, h4, h5⟩ := shown_parts h
  rcases rd with rd | ⟨x, rfl, rfl⟩
  · have low := P.low
    unfold Mem.word
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [readNat_bit, readNat_bit]
    by_cases c : i < 8 * min 8 (n - 8 * 0)
    · have := congrArg (·[a.toNat - (g.inp s0).toNat + i / 8]?) h5
      simp only [Call.bytes, Mem.bytes, List.getElem?_map, List.getElem?_range (show a.toNat - (g.inp s0).toNat + i / 8 < g.len by omega),
        Option.map_some, Option.some.injEq, h2] at this
      rw [show a + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (i / 8) = g.inp s0 + BitVec.ofNat 64 (a.toNat - (g.inp s0).toNat + i / 8) from
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), this]
    · simp only [c, decide_false, Bool.false_and]
  · simpa only [Call.back, x, h3, Bool.false_eq_true, ite_false] using h4

theorem svPub_eq {t τ β v y z} (A : Agree t σ τ) (h : svPub t v = true) (a : SV.Is ⟨env, β, σ, σ⟩ v y) (b : SV.Is ⟨env, β, τ, τ⟩ v z) : y = z := by
  cases v <;> try cases h
  · exact a.trans b.symm
  · exact a.trans ((A _ h).trans b.symm)
  · rename_i l
    refine a.trans (Eq.trans ?_ b.symm)
    exact congrArg (BitVec.ofNat 64) (catNat_congr l fun s hs => A.atom (List.all_eq_true.1 h s hs))

def valOf (σ : Nat → W) : Option SV → W
  | some (.c v) => v
  | some (.n i) => σ i
  | some (.cat l) => catEval σ l
  | _ => 0

/-- One way from a cut, the same for all calls with the same leakage and the same inputs. -/
theorem one_way (L : Loaded env p) (hl : g.len ≤ 1000) {c : Cut} {ins pl ids outs} (e : Ways p g.a64 c ins pl (opens ins.length ids outs) = true)
    (sh) (vals : Loc → W) (A Q : State → State → Prop) (need : Prop)
    (hA : ∀ s0 s, A s0 s → Stands env g s0 c s ∧ ∀ l ∈ ins, s.reg l = vals l)
    (an : ∀ s0 s w σ, g.Pre env p entry s0 → g.shown s0 = sh → A s0 s → Given env p g c ins pl s0 s w σ →
      Good env p g s0 s w σ (Q s0) ∧ (need → isCode w.R.rip = true)) :
    ∃ (tr : List Event) (val : Loc → W), ∀ s0 s, g.Pre env p entry s0 → g.shown s0 = sh → A s0 s →
      Runs env p g s0 s tr fun s' => Q s0 s' ∧ (need → ∀ l ∈ outs, s'.reg l = val l) := by
  by_cases ex0 : ∃ s0 s, g.Pre env p entry s0 ∧ g.shown s0 = sh ∧ A s0 s
  case neg => exact ⟨[], vals, fun s0 s a b c => absurd ⟨s0, s, a, b, c⟩ ex0⟩
  obtain ⟨s0, s, P, rfl, a0⟩ := ex0
  have e0 := e
  unfold Ways ways at e
  split at e
  case h_2 => cases e
  rename_i Rs B ex
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at e
  obtain ⟨⟨⟨⟨pb, wf⟩, t1⟩, t2⟩, _⟩ := e
  obtain ⟨le, fol, cover⟩ := explore_sound (cfg_wf (F := reads (betaOf env) s0.mem) L) ex
  let h : Head := { (default : Head) with lin := ins.map (·, []) }
  have len : h.lin.length = ins.length := by simp [h]
  have holds : ∀ t0 t, B.Holds (reads (betaOf env) t0.mem) (sigOf env t0 t h B) := fun _ _ => sig_holds (le.1.trans len.symm) pb (len ▸ wf)
  have sin : ∀ t0 t i l, ins[i]? = some l → sigOf env t0 t h B i = t.reg l := fun t0 t i l e => sig_in (e := (l, [])) (by simp [h, e])
  obtain ⟨R, hR, asm⟩ := cover (sigOf env s0 s h B) nofun
  obtain ⟨gr, Tr, only, fol⟩ := fol R hR
  let x : Text := ⟨cfgOf p (Trie.ofList p.code), SMem.init p.data, defsOf B.rev⟩
  let w : At := ⟨g.a64, x, based x (B.rev.reverse.map (·.1)) .nil, R⟩
  have tx : ∀ t0 t, g.Pre env p entry t0 → x.Ok (betaOf env) t0.mem (sigOf env t0 t h B) := fun t0 t P =>
    ⟨fun _ _ e => (holds t0 t _ (defsOf_mem e)).1, fun _ hc => SMem.init_sound (c := bare) rfl (hc ▸ (world_ok (code := .nil) hl P).data)⟩
  have bs : ∀ t0 t, g.Pre env p entry t0 → BasedOk (sigOf env t0 t h B) w.T := fun t0 t P => based_ok (tx t0 t P) _ fun k => by simp [basedAtom]
  have hf : ∀ f, Ways p g.a64 c ins pl f = true → f w = true := fun f hf => by
    unfold Ways ways at hf
    rw [ex] at hf
    simp only [Bool.and_eq_true, List.all_eq_true] at hf
    exact hf.2 R hR
  have S0 : Sem env s0.mem w (sigOf env s0 s h B) := ⟨tx _ _ P, bs _ _ P, asm⟩
  obtain ⟨⟨f0, _⟩, _⟩ := an s0 s w _ P rfl a0 ⟨rfl, hf, S0, sin s0 s⟩
  have op := hf _ e0
  simp only [opens, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at op
  obtain ⟨⟨o1, o2⟩, o3⟩ := op
  refine ⟨Tr (betaOf env) (sigOf env s0 s h B), fun l => valOf (sigOf env s0 s h B) (R.regs.get l), fun t0 t P1 e1 a1 u => ?_⟩
  have inp : ∀ i, i < ins.length → sigOf env t0 t h B i = sigOf env s0 s h B i := fun i hi => by
    have m := List.getElem?_eq_getElem hi
    rw [sin _ _ _ _ m, sin _ _ _ _ m, (hA _ _ a1).2 _ (List.getElem_mem hi), (hA _ _ a0).2 _ (List.getElem_mem hi)]
  have ag : Agree (taint x ids (marks (List.range ins.length ++ R.loads.map (·.first)))) (sigOf env t0 t h B) (sigOf env s0 s h B) :=
    taint_agree (tx _ _ P1) (tx _ _ P) ids fun i hi => by
      rcases List.mem_append.1 (marks_get hi) with hi | hi
      · exact inp i (List.mem_range.1 hi)
      · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hi
        have k := o1 l hl'
        unfold plainLoad at k
        split at k
        case h_2 => cases k
        rename_i n en
        simp only [Bool.and_eq_true, Nat.blt_eq] at k
        have fine := f0.1 l hl'
        simp only [Load.Fine, (S0.load k.1.1).1] at fine
        have ad : l.addr.eval (sigOf env t0 t h B) = l.addr.eval (sigOf env s0 s h B) := by
          rw [en]; show sigOf _ _ _ _ _ n = sigOf _ _ _ _ _ n
          rw [bs _ _ P1 n, bs _ _ P n, inp _ k.2]
        rw [(load_val (tx _ _ P1) k.1.1).2 k.1.2, (S0.load k.1.1).2 k.1.2, ad]
        exact word_same hl P e1 fine
  have lk : ∀ a ∈ R.leaks, a.eval (sigOf env t0 t h B) = a.eval (sigOf env s0 s h B) := fun a ha => ag.atom (o2 a ha)
  have asm1 : Assumed (sigOf env t0 t h B) R := fun a ha => by
    rw [← asm a ha, lk a.1 ((gr.seen a ha).resolve_left List.not_mem_nil)]
  obtain ⟨⟨f1, q1⟩, cd⟩ := an t0 t w _ P1 e1 a1 ⟨rfl, hf, ⟨tx _ _ P1, bs _ _ P1, asm1⟩, sin t0 t⟩
  have I := (hA _ _ a1).1
  obtain ⟨n, s', r, RR, sf⟩ := fol (world g t0) ⟨env, betaOf env, sigOf env t0 t h B, sigOf env t0 t h B⟩ t.reg t.mem t u rfl (world_ok hl P1)
    (fun a _ => by rw [I.mem]; rfl) (holds t0 t) f1 asm1
    ⟨I.rip, ⟨fun l v e => by
      rcases inputs_get e with e | ⟨j, x, h1, rfl, rfl⟩
      · obtain ⟨x, hx, rfl, rfl⟩ := fixedRegs_get e
        exact ⟨I.fixed x hx _, t2 x hx⟩
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ h1)
        exact ⟨by rw [Nat.zero_add]; exact (sin _ _ j y hy).symm, t1 y (List.mem_of_getElem? hy)⟩, fun _ _ => rfl⟩, rfl⟩
  simp only [only _ _ _ lk] at r sf
  refine ⟨n, s', r, ⟨q1 s' RR, fun nd l hl' => ?_⟩, fun e he => safe_of P1 (sf e he)⟩
  obtain ⟨v, ev, pv⟩ := (Option.any_eq_true _ _).1 (o3.resolve_left (by simp [cd nd]) l hl')
  refine svPub_eq (env := env) ag pv (RR.regs.some l v ev).1 ?_
  simp only [show R.regs.get l = some v from ev]
  cases v <;> first | rfl | cases pv

theorem kept_sound {c} (ha : w.a64 = g.a64) (I : Stands env g s0 c s) (N : Now env σ s.reg s.mem w s') (h : w.kept = true) :
    ∀ l, l ∈ g.sig.saved ++ g.sig.fixed ∨ Loc.count ≤ l → s'.reg l = s0.reg l := fun x hx => by
  rw [← I.kept x hx]
  refine N.regs.none x ?_
  rcases hx with hx | hx
  · have := List.all_eq_true.1 h x (by rw [ha]; exact hx)
    simpa using this
  · cases e : w.R.regs.get x with
    | none => rfl
    | some v => have := (N.regs.some x v e).2; omega

theorem goes_sound {c c'} (ha : w.a64 = g.a64) (I : Stands env g s0 c s) (N : Now env σ s.reg s.mem w s') (h : w.goes c' = true) :
    Stands env g s0 c' s' := by
  simp only [At.goes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  refine ⟨?_, fun e he _ => valSV_any (N.regs.some _ _ (h.2 e he)).1, kept_sound ha I N h.1.1.1, ?_⟩
  · have := N.rip; rwa [h.1.2] at this
  · rw [N.mem, h.1.1.2, ← I.mem]; rfl

theorem back_fine (ha : w.a64 = g.a64) (S : Sem env s0.mem w σ) {sp l cf} (hsp : σ sp = s0.reg g.sig.sp) (h : w.isBack sp l = true) :
    l.Fine (world g s0) cf σ ∧ σ l.first = g.back s0 := by
  simp only [At.isBack, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  have ad := S.atom h.2
  rw [hsp] at ad
  have ld := S.load h.1.1.2
  have a : g.a64 = false := ha ▸ h.1.1.1
  refine ⟨?_, ?_⟩
  · simp only [Load.Fine, ld.1]; exact Or.inr ⟨a, by simpa using ad, h.1.2⟩
  · rw [ld.2 (by omega), ad, h.1.2, Call.back, a]; simp

theorem returns_sound {c} (ha : w.a64 = g.a64) (P : g.Pre env p entry s0) (I : Stands env g s0 c s) (S : Sem env s0.mem w σ)
    (N : Now env σ s.reg s.mem w s') {v : Vals} (ok : v.Ok σ) {sp lk n} (hsp : σ sp = s0.reg g.sig.sp) (hlk : g.a64 = true → σ lk = g.back s0)
    (h : w.returns v sp lk n = true) :
    s'.rip = g.back s0 ∧ s'.reg g.sig.sp = s0.reg g.sig.sp + (if g.a64 then 0 else 8) ∧
    (∀ l, l ∈ g.sig.saved ++ g.sig.fixed ∨ Loc.count ≤ l ∨ (g.a64 = false ∧ l = Loc.mxcsr) → s'.reg l = s0.reg l) ∧
    s'.reg g.sig.value = BitVec.ofNat 64 n := by
  simp only [At.returns, Bool.and_eq_true, ha] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have kp := kept_sound ha I N h1
  refine ⟨?_, ?_, fun l hl => ?_, regIs_sound N ok h2⟩
  · cases a : g.a64 <;> simp only [a, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h4
    · obtain ⟨l, _, k⟩ := List.any_eq_true.1 h4.2
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      have := N.rip
      rw [k.2] at this
      exact this.trans (back_fine (cf := w.x.g) ha S hsp k.1).2
    · rw [S.sv h4 N.rip, hlk a]; simp
  · rw [show s'.reg g.sig.sp = _ from S.reg N h3, hsp]; cases g.a64 <;> rfl
  · rcases hl with hl | hl | ⟨a, rfl⟩
    · exact kp l (Or.inl hl)
    · exact kp l (Or.inr hl)
    · simp only [a, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h4
      rw [P.control a]; exact (N.regs.some _ _ h4.1).1

end PQ.Sample.Ball
