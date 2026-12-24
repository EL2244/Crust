import Proof.Lanes.ZeroSound
/-! # Soundness of the application of lemmas -/
namespace PQ.Lanes
open Isa

variable {α ν : Nat → Int} {σ : Nat → W} {env : Nat → Val}

theorem termsV_eq (h : ∀ i, (env i).Eq α (ν i)) (c : Int) : ∀ l, (termsV env c l).Eq α (c + sumTerms ν l)
  | [] => by simpa [sumTerms, termsV, Val.Eq] using (Val.const_at (α := α) c).eq
  | t :: r => by
    have := ((h t.2).scale t.1).add (termsV_eq h c r)
    rwa [show t.1 * ν t.2 + (c + sumTerms ν r) = c + sumTerms ν (t :: r) by rw [sumTerms]; ring] at this

theorem termsV_at (h : ∀ i, (env i).At α (ν i)) (c : Int) : ∀ l, (termsV env c l).At α (c + sumTerms ν l)
  | [] => by simpa [sumTerms, termsV] using Val.const_at (α := α) c
  | t :: r => by
    have := ((h t.2).scale t.1).add (termsV_at h c r)
    rwa [show t.1 * ν t.2 + (c + sumTerms ν r) = c + sumTerms ν (t :: r) by rw [sumTerms]; ring] at this

theorem Opd.fits_eval (h : ∀ i, (env i).Eq α (ν i)) {o : Opd} {a : Val} {A : Int} (ha : a.At α A) (e : o.fits env a = true) :
    o.eval ν = A := by
  have := Val.same_eq (Val.Eq.scale (p2 o.s) ha.eq) (termsV_eq h o.a.c o.a.terms) e
  unfold Opd.eval Lin.eval
  rw [← this]
  cases z : Nat.beq o.s 0
  · exact Int.mul_ediv_cancel_left _ (p2_pos _).ne'
  · rw [beq_true z]; exact one_mul A

theorem wrap_bits {x lo len : Nat} {V : Int} (sg : Bool) (h0 : 0 < len) (d : (2 : Int) ^ len ∣ (sl x lo len : Nat) - V) :
    wrap V len sg = bits x lo len sg := by
  cases sg
  · rw [bits_u, wrap, Bool.cond_false, p2_eq, ← mod_cong d (le_refl _), Nat.mod_eq_of_lt (sl_lt ..)]
  · have p : (2 : Int) ^ len = 2 * 2 ^ (len - 1) := by rw [← pow_succ']; congr 1; omega
    have q := two_pos len
    have a := Int.emod_nonneg (V + 2 ^ (len - 1)) q.ne'
    have b := Int.emod_lt_of_pos (V + 2 ^ (len - 1)) q
    rw [wrap, Bool.cond_true, p2_eq, p2_eq]
    refine (signed_eq h0 ?_ (by omega) (by omega)).symm
    have := d.sub (dvd_mod_sub (V + 2 ^ (len - 1)) len)
    convert this using 1; ring

theorem low_cong {x len k : Nat} {V : Int} (d : (2 : Int) ^ k ∣ x - V) (h : len ≤ k) : (2 : Int) ^ len ∣ (sl x 0 len : Nat) - V := by
  rw [sl_zero, mod_cong d h]; exact dvd_mod_sub V len

theorem high_cong {x lo len : Nat} {V : Int} (d : (2 : Int) ^ (lo + len) ∣ (sl x 0 (lo + len) : Nat) - V) :
    (2 : Int) ^ len ∣ (sl x lo len : Nat) - V / (Nat.pow 2 lo : Nat) := by
  obtain ⟨c, hc⟩ := d
  have e : sl x lo len = sl x 0 (lo + len) / 2 ^ lo := by
    rw [sl_zero, sl, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_right_div_self]
  refine ⟨c, ?_⟩
  rw [e, show V = (sl x 0 (lo + len) : Nat) + (-(2 ^ len * c)) * 2 ^ lo by rw [pow_add] at hc; linarith]
  show ((_ / 2 ^ lo : Nat) : Int) - _ / ((2 ^ lo : Nat) : Int) = _
  push_cast
  rw [Int.add_mul_ediv_right _ _ (by positivity)]; ring

def AllOk (α : Nat → Int) (l : List Ts) : Prop := ∀ t ∈ l, t.Ok α

theorem fitsDef_is (h : ∀ i, (env i).Eq α (ν i)) {len x : Nat} {o : ROp} {d : How} {l : List Ts} (hd : d.Is α x)
    (e : fitsDef env len o d = some l) : AllOk α l ∧ (2 : Int) ^ len ∣ (sl x 0 len : Nat) - o.eval ν := by
  have exact : ∀ {V : Int}, (x : Int) = V → (2 : Int) ^ len ∣ (sl x 0 len : Nat) - V := fun e =>
    low_cong (k := len) (by rw [e, sub_self]; exact dvd_zero _) (le_refl _)
  have k := fun {o a A} => Opd.fits_eval (o := o) (a := a) (A := A) h
  unfold fitsDef at e
  split at e <;> simp only [Bool.cond_eq_ite, Bool.and_eq_true, Option.ite_none_right_eq_some, Option.some.injEq, Nat.ble_eq,
    decide_eq_true_eq, reduceCtorEq] at e
  all_goals obtain ⟨c, rfl⟩ := e
  all_goals simp only [ROp.eval, AllOk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · obtain ⟨A, hA, d⟩ := hd
    rw [k hA c.2]; exact ⟨hA.ok, low_cong d c.1⟩
  · obtain ⟨A, B, hA, hB, d⟩ := hd
    rw [k hA c.1, k hB c.2]
    refine ⟨⟨hA.ok, hB.ok⟩, exact (d.trans ?_)⟩
    cases f : ile B A
    · exact ite_eq_left (ile_false.1 f)
    · exact ite_eq_right (by have := ile_iff.1 f; omega)
  · obtain ⟨A, hA, d⟩ := hd
    rw [k hA c]
    refine ⟨hA.ok, exact (d.trans ?_)⟩
    cases f : izero A
    · exact ite_eq_right (izero_false'.1 f)
    · exact ite_eq_left (izero_iff.1 f)
  · obtain ⟨C, A, B, hC, hA, hB, d⟩ := hd
    rw [k hC c.1.1.2, k hA c.1.2, k hB c.2]
    refine ⟨⟨hC.ok, hA.ok, hB.ok⟩, low_cong ?_ c.1.1.1⟩
    cases f : izero C
    · rwa [ite_eq_right (izero_false'.1 f)] at d
    · rwa [ite_eq_left (izero_iff.1 f)] at d
  · obtain ⟨A, B, hA, hB, d⟩ := hd
    rw [k hA c.1.2, k hB c.2]; exact ⟨⟨hA.ok, hB.ok⟩, low_cong d c.1.1⟩
  · obtain ⟨A, hA, p, d⟩ := hd
    rw [k hA c.2, pickI, ineg_false.2 p, c.1]; exact ⟨hA.ok, exact (congrArg _ d)⟩
  · obtain ⟨A, B, hA, hB, _, d⟩ := hd
    rw [k hA c.1, k hB c.2, p2_eq]; exact ⟨⟨hA.ok, hB.ok⟩, exact d⟩

theorem ternI_sl {imm u v w lo len : Nat} {A B C : Int} (hl : lo + len ≤ 64) (ha : (sl u lo len : Nat) = A % 2 ^ len)
    (hb : (sl v lo len : Nat) = B % 2 ^ len) (hc : (sl w lo len : Nat) = C % 2 ^ len) :
    ternI imm len A B C = (sl (tern imm u v w) lo len : Nat) := by
  have bit : ∀ {u : Nat} {A : Int} {i : Nat}, (sl u lo len : Nat) = A % 2 ^ len → i < len →
      (BitVec.ofInt 64 A).getLsbD i = u.testBit (lo + i) := fun {u A i} h hi => by
    have := ofInt_low A (show len ≤ 64 by omega)
    rw [p2_eq, ← h] at this
    rw [low_bit hi, Int.natCast_inj.1 this, sl_bit]; simp [hi]
  unfold ternI
  congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [sl_bit]
  by_cases hi : i < len
  · rw [← low_bit hi, tern_lsb _ _ _ _ (by omega), tern_nat _ _ _ _ (by omega), bit ha hi, bit hb hi, bit hc hi]; simp [hi]
  · rw [Nat.testBit_mod_two_pow]; simp [hi]

theorem RStep.eval_wrap {s : RStep} (h : 0 < s.len) : s.eval ν = wrap (s.op.eval ν) s.len s.sg := by
  rw [RStep.eval, nbeq_false.2 (by omega)]; rfl

theorem fitsStep_is (h : ∀ i, (env i).Eq (anchor σ) (ν i)) {s : RStep} {r : Ref} {byDef : Bool} {e : Ent} {l : List Ts}
    (ok : r.ok = true) (he : e.Is σ (σ r.id).toNat) (f : fitsStep env s r byDef e = some l) :
    AllOk (anchor σ) l ∧ s.eval ν = anchor σ r.key := by
  simp only [Ref.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at ok
  rw [Ref.key, anchor_key _ _ _ ok.2]
  have named : s.len = r.len → s.sg = r.sg → (2 : Int) ^ r.len ∣ (sl (σ r.id).toNat r.lo r.len : Nat) - s.op.eval ν →
      s.eval ν = bits (σ r.id).toNat r.lo r.len r.sg := fun a b d => by
    rw [RStep.eval_wrap (by omega), a, b]; exact wrap_bits _ ok.1 d
  have k := fun {o a A} => Opd.fits_eval (o := o) (a := a) (A := A) h
  unfold fitsStep at f
  cases byDef
  · dsimp only [Bool.cond_false] at f
    split at f <;> simp only [Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Option.ite_none_right_eq_some, Option.some.injEq,
      Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, beq_iff_eq, Bool.not_eq_true', reduceCtorEq] at f
    · rename_i a eo
      obtain ⟨⟨c, c'⟩, rfl⟩ := f
      obtain ⟨lt, V, hV, d⟩ := (Ent.slice_good r.lo r.len false he ok.2).is
      have ev : s.op.eval ν = V := by rw [eo]; exact k hV c'
      refine ⟨fun t ht => by rw [List.mem_singleton.1 ht]; exact hV.ok, ?_⟩
      rcases c with c | ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩
      · exact named c.1.1 c.1.2 (ev ▸ (pow_dvd_pow 2 c.2).trans d)
      · rw [RStep.eval_wrap c2, c3, ev, c1, wrap, Bool.cond_false, p2_eq, ← mod_cong d c4, Nat.mod_eq_of_lt lt]
        have : 2 * sl (σ r.id).toNat r.lo r.len < 2 ^ r.len := by
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_of_lt c5)
          rw [Nat.pow_succ] at this; omega
        unfold bits
        rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le]; exact fun _ => this)]
    · rename_i a n eo
      obtain ⟨⟨⟨⟨c1, rfl⟩, c2⟩, c'⟩, rfl⟩ := f
      obtain ⟨-, V, hV, d⟩ := (Ent.slice_good 0 (r.lo + r.len) false he (by omega)).is
      refine ⟨fun t ht => by rw [List.mem_singleton.1 ht]; exact hV.ok, named c1.1 c1.2 ?_⟩
      rw [eo, ROp.eval, k hV c']
      exact high_cong ((pow_dvd_pow 2 c2).trans d)
    · rename_i eo
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, rfl⟩, rfl⟩, ka⟩, kb⟩, kc⟩, fa⟩, fb⟩, fc⟩, rfl⟩ := f
      obtain ⟨ex, u, v, w, hu, hv, hw, et⟩ := he
      obtain ⟨A, hA, ea⟩ := (Ent.slice_good r.lo r.len false hu ok.2).is.low (sl_lt ..) (Nat.ble_eq_true_of_le ka)
      obtain ⟨B, hB, eb⟩ := (Ent.slice_good r.lo r.len false hv ok.2).is.low (sl_lt ..) (Nat.ble_eq_true_of_le kb)
      obtain ⟨C, hC, ec⟩ := (Ent.slice_good r.lo r.len false hw ok.2).is.low (sl_lt ..) (Nat.ble_eq_true_of_le kc)
      refine ⟨by simp [AllOk, hA.ok, hB.ok, hC.ok], named c1.1 c1.2 ?_⟩
      rw [eo, ROp.eval, k hA fa, k hB fb, k hC fc, ternI_sl ok.2 ea eb ec, ← et, sub_self]
      exact dvd_zero _
  · dsimp only [Bool.cond_true] at f
    split at f
    · simp only [Bool.cond_eq_ite, Bool.and_eq_true, Option.ite_none_right_eq_some, Nat.beq_eq, beq_iff_eq] at f
      obtain ⟨a, b⟩ := fitsDef_is h he.2.2.2.1 f.2
      exact ⟨a, named f.1.1.1 f.1.1.2 (f.1.2 ▸ b)⟩
    · cases f

theorem fitsSteps_is {t : Slots} (ht : t.Is σ) : ∀ (l : List RStep) (xs : List (Ref × Bool)) (n : Nat) {env : Nat → Val}
    {ν : Nat → Int} {last : Option Ref} {seen : List Ts} {V : Int} {r seen'}, (∀ i, (env i).Eq (anchor σ) (ν i)) →
    AllOk (anchor σ) seen → (∀ q, last = some q → q.ok = true ∧ V = anchor σ q.key) →
    fitsSteps t l xs n env last seen = some (r, seen') →
    r.ok = true ∧ AllOk (anchor σ) seen' ∧ rrun l n ν V = anchor σ r.key
  | [], [], _, _, _, some q, _, _, _, _, _, hs, hl, e => by cases e; exact ⟨(hl _ rfl).1, hs, (hl _ rfl).2⟩
  | [], [], _, _, _, none, _, _, _, _, _, _, _, e | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, e
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, e => by simp [fitsSteps] at e
  | s :: l, x :: xs, n, env, ν, last, seen, V, r, seen', h, hs, _, e => by
    rw [fitsSteps] at e
    cases ok : x.1.ok <;> rw [ok] at e
    · cases e
    · dsimp only [Bool.cond_true] at e
      split at e
      · rename_i m em
        obtain ⟨a, b⟩ := fitsStep_is h ok (Path.get_is ht) em
        rw [rrun, force_eq]
        refine fitsSteps_is ht l xs _ (fun i => ?_) (fun t ht => (List.mem_append.1 ht).elim (a t) (hs t))
          (fun q eq => by cases eq; exact ⟨ok, b⟩) e
        rw [push_eq, push_eq]; split
        · rw [b]; simp [Val.Eq, Val.one, Ts.sum]
        · exact h i
      · cases e

def leafNames (α : Nat → Int) (ls : List Leaf) (j i : Nat) : Int := if j ≤ i then (ls.map fun l => α l.name).getD (i - j) 0 else 0

theorem leafNames_cons (l : Leaf) (ls : List Leaf) (j i : Nat) :
    leafNames α (l :: ls) j i = if i = j then α l.name else leafNames α ls (j + 1) i := by
  unfold leafNames
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases c : j ≤ i
    · rw [ite_eq_left c, ite_eq_left (by omega), show i - j = i - (j + 1) + 1 by omega]; rfl
    · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem Ref.val_at {t : Slots} (ht : t.Is σ) {r : Ref} (ok : r.ok = true) : (r.val t).At (anchor σ) (anchor σ r.key) := by
  simp only [Ref.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at ok
  rw [Ref.key, anchor_key _ _ _ ok.2]
  exact (Ent.field_at r.sg (Path.get_is ht) ok.2 ok.1).tight

theorem Ts.covers_ok {k : Nat} {lo hi : Int} : ∀ {t : Ts}, t.Ok α → t.covers k lo hi = true → lo ≤ α k ∧ α k ≤ hi
  | .cons _ k' l h r, ok, e => by
    simp only [Ts.covers, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ile_iff] at e
    rcases e with e | e
    · have := ok.1; rw [← e.1.1] at this; omega
    · exact Ts.covers_ok ok.2 e

/-- What holds of the leaves before their linear forms are evaluated. -/
theorem leaves_eq {t : Slots} (ht : t.Is σ) {seen} : ∀ (ls : List Leaf) (b : Box) (j : Nat), leavesOk t seen ls b = true →
    ls.length = b.length ∧ (∀ out small, (∀ f ∈ out, Found.Holds small (anchor σ) f) → ∀ f ∈ report t ls out, f.Holds small (anchor σ)) ∧
      ∀ i, (leafVals t ls b j i).Eq (anchor σ) (leafNames (anchor σ) ls j i)
  | [], [], _, _ => ⟨rfl, fun _ _ h => h, fun i => by simp [leafVals, leafNames, Val.Eq, Val.const, Ts.sum]⟩
  | [], _ :: _, _, e | .key _ :: _, [], _, e | .field _ :: _, [], _, e => by simp [leavesOk] at e
  | .key k :: r, b :: bs, j, e => by
    rw [leavesOk, Bool.and_eq_true] at e
    obtain ⟨a, c, d⟩ := leaves_eq ht r bs (j + 1) e.2
    refine ⟨congrArg (· + 1) a, c, fun i => ?_⟩
    rw [leafVals, push_eq, leafNames_cons]; split
    · simp [Val.Eq, Val.one, Ts.sum, Leaf.name]
    · exact d i
  | .field f :: r, b :: bs, j, e => by
    simp only [leavesOk, Bool.and_eq_true] at e
    obtain ⟨a, c, d⟩ := leaves_eq ht r bs (j + 1) e.2
    have v := Ref.val_at ht e.1.1.1
    refine ⟨congrArg (· + 1) a, fun out small h => c _ small (List.forall_mem_cons.2 ⟨v, h⟩), fun i => ?_⟩
    rw [leafVals, push_eq, leafNames_cons]; split
    · exact v.eq
    · exact d i

theorem InBox.congr {μ : Nat → Int} : ∀ {b : Box} {j : Nat}, InBox ν j b → (∀ i, j ≤ i → μ i = ν i) → InBox μ j b
  | [], _, _, _ => trivial
  | _ :: _, j, h, e => ⟨e j (le_refl _) ▸ h.1, h.2.congr fun i hi => e i (by omega)⟩

theorem leaves_at {t : Slots} (ht : t.Is σ) {seen} (hs : AllOk (anchor σ) seen) : ∀ (ls : List Leaf) (b : Box) (j : Nat),
    leavesOk t seen ls b = true → InBox (leafNames (anchor σ) ls j) j b ∧
      ∀ i, (leafVals t ls b j i).At (anchor σ) (leafNames (anchor σ) ls j i)
  | [], [], _, _ => ⟨trivial, fun i => by simpa [leafVals, leafNames] using Val.const_at 0⟩
  | [], _ :: _, _, e | .key _ :: _, [], _, e | .field _ :: _, [], _, e => by simp [leavesOk] at e
  | .key k :: r, b :: bs, j, e => by
    simp only [leavesOk, Bool.and_eq_true, List.any_eq_true] at e
    obtain ⟨⟨u, hu, c⟩, e⟩ := e
    have c := Ts.covers_ok (hs u hu) c
    obtain ⟨a, d⟩ := leaves_at ht hs r bs (j + 1) e
    refine ⟨⟨by rw [leafNames_cons, ite_eq_left rfl]; exact c,
      a.congr fun i hi => by rw [leafNames_cons, ite_eq_right (by omega)]⟩, fun i => ?_⟩
    rw [leafVals, push_eq, leafNames_cons]; split
    · exact Val.one_at c.1 c.2
    · exact d i
  | .field f :: r, b :: bs, j, e => by
    simp only [leavesOk, Bool.and_eq_true, ile_iff] at e
    obtain ⟨a, d⟩ := leaves_at ht hs r bs (j + 1) e.2
    have v := Ref.val_at ht e.1.1.1
    refine ⟨⟨by rw [leafNames_cons, ite_eq_left rfl]; exact ⟨e.1.1.2.trans v.lo, v.hi.trans e.1.2⟩,
      a.congr fun i hi => by rw [leafNames_cons, ite_eq_right (by omega)]⟩, fun i => ?_⟩
    rw [leafVals, push_eq, leafNames_cons]; split
    · exact v
    · exact d i

theorem leafKeys_at {α : Nat → Int} : ∀ (ls : List Leaf) (b : Box) (j : Nat), ls.length = b.length → InBox (leafNames α ls j) j b →
    ∀ i, (leafKeys ls b j i).At α (leafNames α ls j i)
  | [], [], j, _, _, i => by simpa [leafNames, leafKeys] using Val.const_at (α := α) 0
  | l :: r, b :: bs, j, e, h, i => by
    have c := h.1
    rw [leafNames_cons, ite_eq_left rfl] at c
    rw [leafKeys, push_eq, leafNames_cons]; split
    · exact Val.one_at c.1 c.2
    · exact leafKeys_at r bs (j + 1) (by simpa using e) (h.2.congr fun i hi => by rw [leafNames_cons, ite_eq_right (by omega)]) i

structure Applied (σ : Nat → W) (L : Lemma) (t : Slots) (ls : List Leaf) (r : Ref) : Prop where
  ok : r.ok = true
  env : ∀ i, (leafVals t ls L.box 0 i).At (anchor σ) (leafNames (anchor σ) ls 0 i)
  names : ∀ i, (leafKeys ls L.box 0 i).At (anchor σ) (leafNames (anchor σ) ls 0 i)
  range : L.lo ≤ anchor σ r.key ∧ anchor σ r.key ≤ L.hi
  value : (L.m : Int) ∣ anchor σ r.key - L.target.eval (leafNames (anchor σ) ls 0)
  told : ∀ out small, (∀ f ∈ out, Found.Holds small (anchor σ) f) → ∀ f ∈ report t ls out, f.Holds small (anchor σ)

theorem applied {L : Lemma} (hL : L.Holds) {t : Slots} (ht : t.Is σ) {ls steps r seen}
    (e : fitsSteps t L.steps steps L.box.length (leafVals t ls L.box 0) none [] = some (r, seen))
    (k : leavesOk t seen ls L.box = true) : Applied σ L t ls r := by
  obtain ⟨len, told, eq⟩ := leaves_eq ht ls L.box 0 k
  obtain ⟨ok, hs, res⟩ := fitsSteps_is (V := 0) ht _ _ _ eq (fun _ h => by cases h) (fun _ h => by cases h) e
  obtain ⟨box, env⟩ := leaves_at ht hs ls L.box 0 k
  have := hL _ (fun i hi => by simp [leafNames, List.getD_eq_getElem?_getD, List.getElem?_eq_none (len ▸ hi)]) box
  rw [Lemma.result, res] at this
  exact ⟨ok, env, leafKeys_at ls L.box 0 len box, this.1, this.2, told⟩

theorem args_at {α ν : Nat → Int} {env : Nat → Val} (h : ∀ i, (env i).At α (ν i)) :
    ∀ l : List (Lin × Nat), Args α (l.map fun a => (termsV env a.1.c a.1.terms, a.2)) (l.map (argVal ν))
  | [] => trivial
  | a :: r => ⟨⟨_, termsV_at h _ _, by
      unfold argVal
      cases z : Nat.beq a.2 0
      · rw [ite_eq_right (Nat.ne_of_beq_eq_false z)]; rfl
      · rw [ite_eq_left (Nat.eq_of_beq_eq_true z)]; rfl⟩, args_at h r⟩

theorem conclude_is {small L g ls t r out v out'} (A : Applied σ L t ls r) (ho : ∀ f ∈ out, Found.Holds small (anchor σ) f)
    (e : conclude small L g (leafKeys ls L.box 0) (leafVals t ls L.box 0) r.key out = some (v, out')) :
    v.At (anchor σ) (anchor σ r.key) ∧ ∀ f ∈ out', f.Holds small (anchor σ) := by
  have one := Val.one_at A.range.1 A.range.2
  have val := A.value
  unfold conclude at e
  split at e <;> rename_i et <;> rw [et] at val
  · rename_i c d f args
    simp only [Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨one, List.forall_mem_cons.2 ⟨⟨_, args_at A.names args, val⟩, ho⟩⟩
  · rename_i a
    have tv := termsV_at A.env a.c a.terms
    dsimp only at e
    cases z : Nat.beq L.m 0 <;> rw [z] at e <;> cases e
    · exact ⟨one, List.forall_mem_cons.2 ⟨⟨_, tv, val⟩, ho⟩⟩
    · rw [beq_true z, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at val
      exact ⟨⟨tv.ok, val ▸ tv.eq, A.range.1, A.range.2⟩, ho⟩

theorem replaced_is {r : Ref} {e : Ent} {v : Val} (ok : r.ok = true) (lo : r.lo = 0) (he : e.Is σ (σ r.id).toNat)
    (hv : v.At (anchor σ) (anchor σ r.key)) : (replaced r e v).Is σ (σ r.id).toNat := by
  simp only [Ref.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at ok
  rw [Ref.key, anchor_key _ _ _ ok.2, lo] at hv
  obtain ⟨lt, V, hV, d⟩ := Ent.word_is he
  have lin : (How.lin (e.slice 0 64 false).v (e.slice 0 64 false).k).Is (anchor σ) (σ r.id).toNat := ⟨V, hV, d⟩
  refine ⟨rfl, ⟨lt, _, hv, ?_⟩, by rw [anchor_zero]; simp [Nat.mod_one], ?_, trivial⟩
  · dsimp only
    cases c1 : !r.sg && Nat.ble (e.slice 0 64 false).top r.len
    · cases c2 : Nat.ble r.len (e.slice 0 64 false).k &&
          bif r.sg then (e.slice 0 64 false).v.fitsS r.len else (e.slice 0 64 false).v.fitsU r.len
      · have a := bits_cong (σ r.id).toNat 0 r.len r.sg
        have b := low_cong (x := (σ r.id).toNat) (k := r.len) (V := (σ r.id).toNat) (by simp) (le_refl _)
        have := a.sub b
        rwa [sub_sub_sub_cancel_left] at this
      · rw [Bool.and_eq_true] at c2
        have b := low_cong d (ble_true c2.1)
        have : bits (σ r.id).toNat 0 r.len r.sg = V := by
          have f := c2.2
          cases s : r.sg <;> rw [s] at f
          · rw [bits_u, sl_zero, mod_cong d (ble_true c2.1)]; exact hV.modU f
          · have := fitsS_iff.1 f
            exact signed_eq ok.1 b (this.1.trans hV.lo) (lt_of_le_of_lt hV.hi this.2)
        rw [this]; exact d
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at c1
      rw [c1.1, bits_u, sl_zero, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) c1.2)), sub_self]
      exact dvd_zero _
  · split
    · exact lin
    · exact he.2.2.2.1
    · exact lin

theorem outside_eval (lo hi x : Int) : Small.eval (outside lo hi) [x] = (if x < lo then 1 else 0) + if hi < x then 1 else 0 := by
  simp [Small.eval, outside, runSteps, Step.eval, Lin.eval, sumTerms]

theorem tested_is {L t ls r lo hi e e'} (A : Applied σ L t ls r) (he : Ent.Is σ e (σ r.id).toNat)
    (h : tested L (leafVals t ls L.box 0) r lo hi e = some e') : e'.Is σ (σ r.id).toNat := by
  have ok := A.ok
  have val := A.value
  simp only [Ref.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at ok
  unfold tested at h
  split at h
  · rename_i id s j k d z
    split at h
    · rename_i c u f args et
      simp only [Bool.cond_eq_ite, Bool.and_eq_true, Option.ite_none_right_eq_some, decide_eq_true_eq, Nat.beq_eq,
        Nat.ble_eq, Bool.not_eq_true', izero_iff, ieq_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, m⟩, l0⟩, sg⟩, t1⟩, t2⟩, h⟩ := h
      have lt := he.2.1.1
      have lt2 : (σ r.id).toNat < 2 ^ 1 := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) t2)
      rw [et, m, Nat.cast_zero, zero_dvd_iff, Ref.key, anchor_key _ _ _ ok.2, l0, sg, bits_u, sl_zero,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) t1)), Target.eval, List.map_singleton,
        outside_eval, show ∀ ν, argVal ν (⟨0, [(1, 0)]⟩, 0) = ν 0 from fun ν => by simp [argVal, Lin.eval, sumTerms]] at val
      split at h
      · rename_i cu
        cases h
        rw [cu.1, cu.2] at val
        exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, Iff'.single (A.env 0) (by split at val <;> split at val <;> omega)⟩
      · rw [Option.ite_none_right_eq_some] at h
        obtain ⟨cu, h⟩ := h
        cases h
        rw [cu.1, cu.2] at val
        exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, by omega, by decide,
          Iff'.single (A.env 0) (by split at val <;> split at val <;> omega)⟩
    · cases h
  · cases h

theorem weighted_at {e : Ent} {x : Nat} (he : e.Is σ x) (lo : Nat) : ∀ n, lo + n ≤ 64 → (weighted e lo n).At (anchor σ) (sl x lo n : Nat)
  | 0, _ => by simpa [sl, Nat.mod_one, weighted] using Val.const_at (α := anchor σ) 0
  | n + 1, h => by
    have := (weighted_at he lo n (by omega)).add ((Ent.slice_exact he (lo := lo + n) (len := 1) h).scale (p2 n))
    have e : sl x lo (n + 1) = sl x lo n + 2 ^ n * (x >>> (lo + n) % 2 ^ 1) := by
      rw [sl, sl, Nat.pow_succ, Nat.mod_mul, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ n, Nat.pow_one]
    rw [e, p2_eq] at *
    exact_mod_cast this

theorem Ext.run_sound {σ small lemmas t out c t' out'} (hl : ∀ L ∈ lemmas, Lemma.Holds L)
    (e : Ext.run small lemmas t out c = some (t', out')) (ht : Slots.Is σ t)
    (ho : ∀ f ∈ out, Found.Holds small (anchor σ) f) : t'.Is σ ∧ ∀ f ∈ out', f.Holds small (anchor σ) := by
  cases c with
  | apply j g ls steps replace =>
    simp only [Ext.run] at e
    split at e
    · cases e
    · rename_i L eL
      split at e
      · cases e
      · rename_i r seen er
        cases k : leavesOk t seen ls L.box <;> rw [k] at e
        · cases e
        · have A := applied (hl L (List.mem_of_getElem? eL)) ht er k
          dsimp only [Bool.cond_true] at e
          split at e
          · cases e
          · rename_i v o ec
            obtain ⟨hv, ho⟩ := conclude_is A (A.told _ _ ho) ec
            cases replace
            · cases e; exact ⟨ht, List.forall_mem_cons.2 ⟨hv, ho⟩⟩
            · cases z : Nat.beq r.lo 0 <;> rw [z] at e <;> cases e
              exact ⟨Path.set_is (replaced_is A.ok (beq_true z) (Path.get_is ht) hv) ht, ho⟩
  | test j ls steps lo hi =>
    simp only [Ext.run] at e
    split at e
    · cases e
    · rename_i L eL
      split at e
      · cases e
      · rename_i r seen er
        cases k : leavesOk t seen ls L.box <;> rw [k] at e
        · cases e
        · have A := applied (hl L (List.mem_of_getElem? eL)) ht er k
          dsimp only [Bool.cond_true] at e
          split at e <;> cases e
          rename_i e' ee
          exact ⟨Path.set_is (tested_is A (Path.get_is ht) ee) ht, ho⟩
  | spread r =>
    simp only [Ext.run] at e
    cases k : r.ok && !r.sg <;> rw [k] at e <;> cases e
    simp only [Ref.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq, Bool.not_eq_true'] at k
    refine ⟨ht, List.forall_mem_cons.2 ⟨?_, ho⟩⟩
    show Val.At _ _ (anchor σ r.key)
    rw [Ref.key, anchor_key _ _ _ k.1.2, k.2, bits_u]
    exact weighted_at (Path.get_is ht) _ _ k.1.2
  | zero r =>
    simp only [Ext.run] at e
    cases k : r.ok && !r.sg <;> rw [k] at e <;> cases e
    simp only [Ref.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq, Bool.not_eq_true'] at k
    refine ⟨ht, List.forall_mem_cons.2 ⟨(Ent.when_is (Path.get_is ht) 0 false k.1.2).congr ?_, ho⟩⟩
    rw [Ref.key, anchor_key _ _ _ k.1.2, k.2, bits_u]
    show _ ↔ sl _ _ _ ≤ 0
    omega
  | one p id lo =>
    simp only [Ext.run] at e
    cases k : Nat.blt lo 64 <;> rw [k] at e <;> cases e
    have k : lo + 1 ≤ 64 := Nat.blt_eq.mp k
    have := sl_lt (σ id).toNat lo 1
    refine ⟨ht, List.forall_mem_cons.2 ⟨⟨?_, (Ent.when_is (Path.get_is ht) 0 true k).congr ?_⟩, ho⟩⟩
    · rw [anchor_key _ _ _ k, bits_u]; omega
    · rw [anchor_key _ _ _ k, bits_u]
      show _ ↔ sl _ _ _ + 1 = 2 ^ 1
      omega

end PQ.Lanes
