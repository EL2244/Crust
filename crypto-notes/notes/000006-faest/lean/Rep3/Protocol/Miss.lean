import Rep3.Protocol.MissToss
import Rep3.Protocol.Tape
import Rep3.Protocol.Paths
/-! Misses are rare (Step 5 of the paper). -/
namespace Faest.Rep3.Three
namespace Misses
open Paths

/-- Change the hidden share of the toss, and its pad so that the tag stays the same. -/
theorem redraws (I : Inst) (out r) : ∃ pat, Redraws I out r pat := by
  have hB := I.path_reads out (I.c + 2)
  let d (δ : BitVec I.B) := block (I.path out) (I.c + 2) δ.getLsbD r .main
  let keys := block (I.path out) (I.c + 1) (I.known (I.c + 1)) r .keys
  let Δ (δ : BitVec I.B) (s : Nat) (u : Use) : Bits := if s = r then (if u = .main then d δ else elements [hash keys (d δ)]) else []
  refine ⟨fun δ => pattern I.B (I.path out) (I.c + 2) (Δ δ), fun p k e σ => ?_⟩
  have hid (τ) : blk I out τ (I.c + 2) = block (I.path out) (I.c + 2) τ.getLsbD := congrArg (block _ _) (ite_eq_left rfl)
  have known (τ) {j} (h : ¬ j = I.c + 2) : blk I out τ j = block (I.path out) j (I.known j) := congrArg (block _ _) (ite_eq_right h)
  have need (j) : (opAt (I.path out) r).need j .main = 128 * p.tossed k := by rw [e]; rfl
  have needPad : (opAt (I.path out) r).need (I.c + 2) .pad = 128 := by rw [e]; rfl
  have main (δ) : block (I.path out) (I.c + 2) (pattern I.B (I.path out) (I.c + 2) (Δ δ)).getLsbD r .main = d δ := by
    rw [block_pattern hB]; simp only [Δ, ite_true]; exact fit_self (length_block ..)
  have pad (δ) : block (I.path out) (I.c + 2) (pattern I.B (I.path out) (I.c + 2) (Δ δ)).getLsbD r .pad = elements [hash keys (d δ)] := by
    rw [block_pattern hB, needPad]; simp only [Δ, ite_true, reduceCtorEq, ite_false]; exact fit_self (length_elements _)
  refine ⟨fun δ => ⟨fun j s hs => ?_, ?_⟩, fun g => ?_⟩
  · by_cases h : j = I.c + 2
    · subst h; funext u; rw [hid, hid]
      exact block_patch_nil hB σ (δ := Δ δ) (ite_eq_right (Nat.ne_of_lt hs))
    · rw [known _ h, known _ h]
  · simp only [hid, known _ (ne12 _), block_xor]
    rw [element_xor (by simp only [length_block]), hash_xor (by simp only [length_block]), main, pad, element_elements]
    exact (by clear hid known main pad; grind : ∀ a b c : K, a + b + (c + b) = a + c) _ _ _
  · simp only [hid, known _ (ne12 _), known _ (ne02 _), block_xor, main, ← xorBits_assoc]
    generalize hx : block (I.path out) I.c _ r .main ⊻ _ ⊻ block (I.path out) (I.c + 2) σ.getLsbD r .main = x
    have len : x.length = 128 * p.tossed k := by simp only [← hx, length_xor, length_block, need, Nat.min_self]
    refine (avg_block hB (need _) fun y => g (x ⊻ y)).trans (.trans (avg_congr fun v => congrArg g ?_)
      (Reg.xor_left (ofBits (128 * p.tossed k) x) fun v => g (toBits v)))
    conv => lhs; rw [← toBits_ofBits len]
    simp only [toBits, map_xor, ← BitVec.getLsbD_xor]

/-! ## The errors of products -/
variable {F G : Full} {inputs : Party → Nat} {r s b : Nat} {p : Plan} {q : Product}

theorem slips_succ (n) : (F.slips (r + 1)).1 n = (F.slips r).1 n + unpack (productsOf (F.op r)) (F.errors r) n := by
  simp only [Full.slips]
  cases F.op r <;> first | exact (K.add_zero _).symm | rfl

theorem slips_unmade {n} (h : n ∉ (made (F.path.take r)).map (·.name)) : (F.slips r).1 n = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [made_succ, List.map_append, List.mem_append, not_or] at h
    rw [slips_succ, ih h.1, unpack_of_not_mem h.2, K.add_zero]

theorem slips_made (sh : Shape F.path inputs) (m : q ∈ productsOf (F.op s)) (l : s < r) :
    q ∈ made (F.path.take r) ∧ (F.slips r).1 q.name = unpack (productsOf (F.op s)) (F.errors s) q.name := by
  induction r with
  | zero => omega
  | succ r ih =>
    have nd := sh.namesUpTo (r + 1)
    rw [made_succ, List.map_append] at nd
    have dis := (List.nodup_append.1 nd).2.2
    rw [made_succ, slips_succ]
    by_cases e : s = r
    · subst e
      exact ⟨List.mem_append_right _ m, by rw [slips_unmade fun x => dis _ x _ (List.mem_map_of_mem m) rfl, K.zero_add]⟩
    · obtain ⟨x, y⟩ := ih (by omega)
      exact ⟨List.mem_append_left _ x, by
        rw [unpack_of_not_mem (ps := productsOf (F.op r)) fun z => dis _ (List.mem_map_of_mem x) _ z rfl, K.add_zero, y]⟩

theorem slips_field (sh : Shape F.path inputs) (m : q ∈ pending (F.path.take r)) :
    q.field.proj ((F.slips r).1 q.name) = (F.slips r).1 q.name := by
  obtain ⟨s, l, m, _⟩ := mem_pending.1 m
  have nd := sh.namesUpTo (s + 1)
  rw [made_succ, List.map_append] at nd
  rw [(slips_made sh m l).2, proj_unpack (List.nodup_append.1 nd).2.1 m]

/-! ## The first check with a wrong product -/

def Dirty (F : Full) (b : Nat) (p : Plan) : Prop := Checks F.path b p ∧ ∃ q ∈ pending (F.path.take b), (F.slips b).1 q.name ≠ 0
def First (F : Full) (b : Nat) (p : Plan) : Prop := Dirty F b p ∧ ∀ b' p', b' < b → ¬ Dirty F b' p'

theorem First.unique {b' p'} (h : First F b p) (h' : First F b' p') : b = b' ∧ p = p' := by
  obtain rfl : b = b' := Nat.le_antisymm (Nat.le_of_not_lt (h.2 _ _ · h'.1)) (Nat.le_of_not_lt (h'.2 _ _ · h.1))
  exact ⟨rfl, (Op.toss.inj (h.1.1.firstToss.symm.trans h'.1.1.firstToss)).1⟩

theorem Twin.first (h : Twin r F G) (l : b ≤ r) (f : First F b p) : First G b p := by
  have {b p} (l : b ≤ r) : Dirty G b p ↔ Dirty F b p := by simp only [Dirty, h.path, h.slips l]
  exact ⟨(this l).2 f.1, fun b' p' l' d => f.2 b' p' l' ((this (by omega)).1 d)⟩

theorem first_of_miss {sent} (sh : Shape F.path inputs) (h : F.Miss sent) :
    ∃ b p i, First F b p ∧ F.reach sent (b + 2 * p.folds.length + 5 + 1) i := by
  obtain ⟨r, p, e, ⟨i, re⟩, no⟩ := h
  simp only [Full.Clean, Classical.not_forall] at no
  obtain ⟨s, ps, _, l, (es : opAt F.path s = _), q, m, ne⟩ := no
  have m' : q ∈ productsOf (opAt F.path s) := es ▸ m
  obtain ⟨b, p, d, re⟩ : ∃ b p, Dirty F b p ∧ F.reach sent (b + 2 * p.folds.length + 5 + 1) i := by
    induction r using Nat.strongRecOn generalizing p with
    | _ r ih =>
      by_cases ex : ∃ t p, s < t ∧ t < r ∧ F.op t = .verify p
      · obtain ⟨t, p, x, y, z⟩ := ex
        exact ih t y p z (reach_le re (by omega)) x
      obtain ⟨b, c, rfl⟩ := sh.verify e
      have lt : s < b := Nat.lt_of_not_le fun x => by simpa [es] using c.toCheckAt.cases x (by omega)
      refine ⟨b, p, ⟨c, q, mem_pending.2 ⟨s, lt, m', fun t p x y z => ex ⟨t, p, x, by omega, z⟩⟩, ?_⟩, re⟩
      rw [(slips_made sh m' lt).2, Full.op, es]; exact ne
  induction b using Nat.strongRecOn generalizing p with
  | _ b ih =>
    by_cases ex : ∃ b' p', b' < b ∧ Dirty F b' p'
    · obtain ⟨b', p', x, d'⟩ := ex
      have : b' + 2 * p'.folds.length + 5 < b := Nat.lt_of_not_le fun y => by
        simpa [d.1.load, Nat.ne_of_gt x] using d'.1.toCheckAt.cases (Nat.le_of_lt x) y
      exact ih b' x p' d' (reach_le re (by omega))
    · exact ⟨b, p, i, ⟨d, fun b' p' x y => ex ⟨b', p', x, y⟩⟩, re⟩

/-! ## Inside a check -/

theorem tosses_succ : F.tosses (r + 1) = ((F.left r).own.update ((F.left r).toPrev (F.op r))
    ((F.left r).value (F.op r) ((F.right r).toNext (F.op r)) (F.got (F.c + 2) r)) (F.op r)).tosses := rfl

theorem tosses_toss {C P B} (g : F.Good C P B) (e : F.op r = .toss p s) : F.tosses (r + 1) s = element (F.drawn r) := by
  rw [tosses_succ, e]
  refine (ite_eq_left rfl).trans (congrArg element ?_)
  show F.blocks (F.c + 2) r .main ⊻ F.blocks F.c r .main ⊻ (F.blocks (F.c + 1) r .main ++ _).take (128 * p.tossed s) = _
  rw [List.take_left' (by rw [g.blocks, e]; rfl), xorBits_assoc, xorBits_comm]; rfl

/-- Nothing is overwritten during a check. -/
theorem stable {ps v} (c : CheckAt F.path b p ps) (h1 : b < r) (h2 : r ≤ v) (h3 : v ≤ b + 2 * p.folds.length + 5) :
    (∀ t, b + tossAt p t < r → F.tosses v t = F.tosses r t) ∧ (∀ t, (F.slips v).2 (.z t) = (F.slips r).2 (.z t)) ∧
    ∀ t slot, b + reshareAt p t < r → (F.slips v).2 (.reshared t slot) = (F.slips r).2 (.reshared t slot) := by
  induction h2 with
  | refl => exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  | @step v le ih =>
    have le : r ≤ v := le
    have ih := ih (by omega)
    rw [tosses_succ]
    rcases c.cases (r := v) (by omega) (by omega) with ⟨x, _⟩ | ⟨s, _, x, e⟩ | ⟨s, _, x, e⟩ | ⟨_, e⟩ | ⟨x, _⟩
    · omega
    · simp only [Full.slips, Full.op, e]
      exact ⟨fun t l => (ite_eq_right (by rintro rfl; omega)).trans (ih.1 t l), ih.2⟩
    · simp only [Full.slips, Full.op, e]
      exact ⟨ih.1, ih.2.1, fun t slot l => (ite_eq_right (by rintro rfl; omega)).trans (ih.2.2 t slot l)⟩
    · simp only [Full.slips, Full.op, e]; exact ih
    · omega

open Classical in
def lucky (p : Plan) (ps : List Product) : Nat → Tosses → Memory → (Nat → K) → Prop :=
  if h : CheckFacts p ps then h.sound.choose else fun _ _ _ _ => False

def Picked (s : Nat) (F : Full) (r : Nat) : Prop := ∃ b p, First (consistent F) b p ∧ s ≤ p.folds.length + 1 ∧ r = b + tossAt p s

def Lucky (s : Nat) (F : Full) (r : Nat) (v : Bits) : Prop :=
  match F.op r with
  | .toss p _ => lucky p (pending (F.path.take (r - tossAt p s))) s ((consistent F).tosses r) ((consistent F).slips r).2 (element v)
  | _ => False

theorem lucky_eq (c : Checks F.path b p) (h : CheckFacts p (pending (F.path.take b))) (hs : s ≤ p.folds.length + 1) (v) :
    Lucky s F (b + tossAt p s) v =
      h.sound.choose s ((consistent F).tosses (b + tossAt p s)) ((consistent F).slips (b + tossAt p s)).2 (element v) := by
  simp only [Lucky, Full.op, c.toss hs, Nat.add_sub_cancel]
  rw [lucky, dite_eq_left h]

theorem lucky_of_miss (hc : CheckStep) (hv : ValueStep) {C P B sent} (g : F.Good C P B) (h : F.Miss sent) :
    ∃ s ∈ List.range 7, ∃ r, (Picked s F r ∧ F.reach sent r (F.c + 2)) ∧ Lucky s F r (F.drawn r) := by
  obtain ⟨b, p, i, f, re⟩ := first_of_miss g.shape h
  have c := f.1.1
  have e : F.op _ = _ := c.verify
  have ⟨_, _, _, m, gets, ok⟩ := re
  have alive : F.dead (b + 2 * p.folds.length + 5) = false := Bool.eq_false_iff.2 fun d => by simp [Full.line, d] at ok
  simp only [Full.dead, e, Bool.or_eq_false_iff, Bool.not_eq_false'] at alive
  have len : m.length = 128 * (2 * p.length + 1) := by
    rw [gets.2, e]
    rcases honest_cases (reach_le re (Nat.zero_le _)) with rfl | rfl <;> simp [Op.size, Op.sizeToPrev, Op.sizeToNext]
  have V := hv F C P B g
  have facts := hc p _ c.valid
  have z (t) : (F.slips (b + 2 * p.folds.length + 5)).2 (.z t) = (pending (F.path.take b))[t]?.elim 0 ((F.slips b).1 ·.name) := by
    rw [(stable c.toCheckAt (Nat.lt_succ_self b) (by omega) (Nat.le_refl _)).2.1]
    simp only [Full.slips, Full.op, c.load]
  obtain ⟨s, hs, l⟩ := facts.sound.choose_spec.2.2 _ _ _ alive.2 (V.errors b _ p _ c.load e rfl alive.1)
    (fun t => by
      simp only [z]
      cases x : (pending (F.path.take b))[t]? with
      | none => rfl
      | some q => exact (slips_field g.shape (List.mem_of_getElem? x)).symm)
    (by
      obtain ⟨q, x, ne⟩ := f.1.2
      obtain ⟨t, x⟩ := List.getElem?_of_mem x
      exact ⟨t, by rw [z, x]; exact ne⟩)
    (V.accepts _ p i m e len ok)
  have tw := twin_of_agreed alive.1
  have at_ : 0 < tossAt p s ∧ tossAt p s < 2 * p.folds.length + 5 := by unfold tossAt; split <;> omega
  have few := c.valid.folds
  refine ⟨s, List.mem_range.2 (by omega), b + tossAt p s,
    ⟨⟨b, p, tw.first (by omega) f, hs, rfl⟩, left_of_toss (c.toss hs) re (by omega)⟩, ?_⟩
  have st := stable (r := b + tossAt p s) c.toCheckAt (by omega) (by omega) (Nat.le_refl _)
  rw [lucky_eq c facts hs, tw.tosses (by omega), tw.slips (by omega), ← tosses_toss g (c.toss hs),
    ← (stable (r := b + tossAt p s + 1) c.toCheckAt (by omega) (by omega) (Nat.le_refl _)).1 s (by omega),
    ← facts.sound.choose_spec.1 s _ _ _ _ (fun t x => st.1 t (by unfold tossAt; split <;> split <;> omega)) st.2.1
      fun t slot x => st.2.2 t slot (by unfold tossAt reshareAt; split <;> split <;> omega)]
  exact l

end Misses
open Misses

theorem missStep (hc : CheckStep) (hv : ValueStep) (hcausal : CausalStep) : MissStep := by
  intro I box final ad
  refine Rat.le_trans (avg_mono fun σ => ind_mono (lucky_of_miss hc hv (I.good ..))) (Rat.le_trans (avg_ind_exists_le _ _) ?_)
  refine Rat.le_trans (lsum_mono (g := fun s => ((if s = 0 then 130 else if s = 1 then 28 else 2 : Nat) : Rat) / 2 ^ 128) fun s hs => ?_)
    (by decide +kernel)
  refine toss_le hcausal ad (redraws I) (Picked s) (Lucky s) (by revert s; decide +kernel) ?_ ?_ ?_
  · rintro F _ _ ⟨b, p, f, _, rfl⟩ ⟨b', p', f', _, rfl⟩
    obtain ⟨rfl, rfl⟩ := f.unique f'
    rfl
  · rintro F G r h ⟨b, p, f, x, e⟩
    refine ⟨⟨b, p, h.twin.first (by omega) f, x, e⟩, funext fun v => ?_⟩
    simp only [Lucky, h.op, h.path, h.twin.tosses (Nat.le_refl r), h.twin.slips (Nat.le_refl r)]
  · rintro F _ ⟨b, p, f, x, rfl⟩
    have c : Paths.Checks F.path b p := f.1.1
    refine ⟨p, s, c.toss x, ?_⟩
    simp only [lucky_eq c (hc p _ c.valid) x]
    exact (hc p _ c.valid).sound.choose_spec.2.1 s _ _ x

end Faest.Rep3.Three
