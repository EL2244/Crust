import Proof.Keccak.SumSound
/-! # Soundness of the checker -/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec PQ.Spec.Keccak

variable {P : Trie Desc} {α : Nat → W} {ν : Nat → State} {σ : Nat → W} {E : Trie V}

def Known (P : Trie Desc) (α : Nat → W) (ν : Nat → State) (σ : Nat → W) (E : Trie V) : Prop :=
  ∀ i v, E.get i = some v → V.Is P α ν v (σ i)

theorem valueOf_sound (K : Known P α ν σ E) (a : Atom) : V.Is P α ν (valueOf E a) (a.eval σ) := by
  cases a with
  | c w => rfl
  | n i =>
    simp only [valueOf]
    cases h : E.get i with
    | none => trivial
    | some v => exact K i v h

theorem bit_run1 (pos len i : Nat) (hi : i < 64) : (run1 pos len).getLsbD i = (decide (pos ≤ i) && decide (i - pos < len)) := by
  show (BitVec.ofNat 64 ((2 ^ len - 1) <<< pos)).getLsbD i = _
  simp only [BitVec.getLsbD_ofNat, hi, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, decide_true, Bool.true_and, ge_iff_le]

theorem catAff_sound (C : Con P α ν) (K : Known P α ν σ E) {t} : ∀ {l pos},
    Gives (words P α ν t) (catAff P t E l pos) (BitVec.ofNat 64 (catNat σ l <<< pos))
  | [], pos => fun x hx => by cases hx; simp [catNat, Aff.val, Sum.val]
  | s :: r, pos => fun x hx => by
    rw [catAff] at hx
    split at hx
    case h_2 => cases hx
    rename_i a b ha hb
    split at hx <;> cases hx
    rename_i g
    simp only [Bool.and_eq_true, Nat.ble_eq] at g
    rw [Aff.xor_val, Aff.mask_val, Aff.rot_val, ← toAff_sound C (valueOf_sound K s.src) a ha, ← catAff_sound C K b hb]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [catNat, Nat.add_comm, BitVec.getLsbD_xor, BitVec.getLsbD_and, bit_run1 _ _ _ hi, bit_rot _ _ _ hi]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos s.len)), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ge_iff_le]
    by_cases h1 : pos ≤ i
    · by_cases h2 : i - pos < s.len
      · have : ¬ pos + s.len ≤ i := by omega
        simp only [h1, h2, this, decide_true, decide_false, if_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.xor_false]
        rw [show (i + 64 - (pos + 64 - s.lo) % 64) % 64 = s.lo + (i - pos) by omega]; rfl
      · have : pos + s.len ≤ i := by omega
        simp [h1, h2, this, Nat.sub_sub]
    · have : ¬ pos + s.len ≤ i := by omega
      simp [h1, this]

theorem close_sound (C : Con P α ν) {h : Hint} {a w} (g : Gives (words P α ν h.step) a w) : V.Is P α ν (close P h a) w := by
  unfold close
  split
  · trivial
  · exact (g _ rfl).trans BitVec.zero_xor
  · split
    · exact g _ rfl
    · split
      · rename_i e
        split
        · rename_i z
          simp only [Bool.and_eq_true, Nat.beq_eq] at z
          rw [g _ rfl, V.Is, target_sound C e, sameW_eq z.1, z.2]
          simp only [Aff.val, Sum.val, ones_and, ev_rotF, rot_xor]; bitwise
        · trivial
      · trivial
  · exact g _ rfl

theorem ternV_sound (C : Con P α ν) {h i a b c u v w} (ha : V.Is P α ν a u) (hb : V.Is P α ν b v) (hc : V.Is P α ν c w) :
    V.Is P α ν (ternV P h i a b c) ((Op.tern i).eval u v w) :=
  close_sound C (tern_sound (toAff_sound C ha) (toAff_sound C hb) (toAff_sound C hc))

theorem tern_of (i : Nat) (u v y : W) (h : ∀ j, y.getLsbD j = i.testBit (4 * (u.getLsbD j).toNat + 2 * (v.getLsbD j).toNat)) :
    y = (Op.tern i).eval u v 0 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have c2 : ∀ k (y : W), (ternBit i k y).getLsbD j = (i.testBit k && y.getLsbD j) := by
    intro k y; unfold ternBit; cases i.testBit k <;> simp
  rw [h]
  simp only [Op.eval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, c2, hj, decide_true, Bool.true_and]
  cases u.getLsbD j <;> cases v.getLsbD j <;> simp

theorem twice (u : W) : u + u = u.rotateLeft 1 &&& run1 1 63 := by
  rw [show u + u = u <<< 1 by rw [BitVec.shiftLeft_eq_mul_twoPow]; show _ = u * 2#64; grind]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, bit_rot _ _ _ hi, bit_run1 _ _ _ hi, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 1
  · have : ¬ 1 ≤ i := by omega
    simp [h, this]
  · have : 1 ≤ i ∧ i - 1 < 63 := by omega
    simp only [h, hi, this, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
    congr 1; omega

theorem opV_sound (C : Con P α ν) {h o a b c t u v w} (ha : V.Is P α ν a u) (hb : V.Is P α ν b v) (hc : V.Is P α ν c w)
    (ht : t = true → u = v) : V.Is P α ν (opV P h o a b c t) (o.eval u v w) := by
  have z : V.Is P α ν (.c 0) 0 := rfl
  unfold opV
  split
  · rw [ha, hb, hc]; rfl
  · split
    · rw [hb]; show u ^^^ _ = _; rw [ha, BitVec.xor_assoc]
    · rw [tern_of 0x3c u v (Op.xor.eval u v w) fun j => by
        simp only [Op.eval, BitVec.getLsbD_xor]; cases u.getLsbD j <;> cases v.getLsbD j <;> rfl]
      exact ternV_sound C ha hb z
    · rw [tern_of 0xc0 u v (Op.and.eval u v w) fun j => by
        simp only [Op.eval, BitVec.getLsbD_and]; cases u.getLsbD j <;> cases v.getLsbD j <;> rfl]
      exact ternV_sound C ha hb z
    · rw [tern_of 0xfc u v (Op.or.eval u v w) fun j => by
        simp only [Op.eval, BitVec.getLsbD_or]; cases u.getLsbD j <;> cases v.getLsbD j <;> rfl]
      exact ternV_sound C ha hb z
    · exact ternV_sound C ha hb hc
    · rename_i x _
      obtain rfl : u = x := ha
      simp only [Op.eval]
      split
      · rename_i e; rw [if_pos (show u = 0 from sameW_eq e)]; exact hc
      · rename_i e; rw [if_neg fun y => e (by rw [y]; rfl)]; exact hb
    · split
      · rename_i e
        refine close_sound C fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
        rw [Aff.mask_val, Aff.rot_val, ← toAff_sound C ha y hy, ← ht e]; exact twice u
      · trivial
    · trivial

theorem turn_sound {v w} (k) (h : V.Is P α ν v w) : V.Is P α ν (turn k v) (w.rotateLeft k) := by
  cases v with
  | none => trivial
  | c x => rw [h]; rfl
  | nm n r c => rw [h, rot_xor, rot_rot]; exact congrArg (· ^^^ _) (rot_congr _ (Nat.mod_mod ..).symm)
  | lin s l c => rw [h]; exact (Aff.rot_val (l, c) k).symm

theorem catV_sound (C : Con P α ν) (K : Known P α ν σ E) {h l} : V.Is P α ν (catV P h E l) (catEval σ l) := by
  have gen : V.Is P α ν (close P h (catAff P h.step E l 0)) (catEval σ l) := close_sound C (catAff_sound C K (pos := 0))
  unfold catV
  split
  · rename_i s t
    split
    · rename_i g
      simp only [Bool.and_eq_true, Nat.beq_eq] at g
      obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, _⟩ := g
      have : catEval σ [s, t] = (s.src.eval σ).rotateLeft s.len := by
        refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
        rw [bit_rot _ _ _ hi, catEval, catNat, catNat, catNat, Nat.add_comm, ← sameAtom_eq g1, g2]
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.add_zero,
          Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos s.len)), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        split
        · rename_i y
          rw [show (i + 64 - s.len % 64) % 64 = s.lo + i by omega]; simp [y, BitVec.getLsbD]
        · rw [show (i + 64 - s.len % 64) % 64 = i - s.len by omega]
          simp [show i - s.len < t.len by omega, BitVec.getLsbD]
      rw [this]; exact turn_sound _ (valueOf_sound K _)
    · exact gen
  · exact gen

/-! ## Calls -/

theorem toAff_back (C : Con P α ν) {t u a} (h : toAff P t u = some a) : V.Is P α ν u (a.val (words P α ν t)) := by
  cases u with
  | none => trivial
  | c w => exact (toAff_sound C (v := .c w) rfl a h).symm
  | nm n r c => exact (toAff_sound C (v := .nm n r c) rfl a h).symm
  | lin s l c => exact (toAff_sound C (v := .lin s l c) rfl a h).symm

theorem eq_range {a : State} (h : a.length = 25) : a = (List.range 25).map (a.getD · 0) := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h1]

theorem sameSum_eq : ∀ {l r : Sum}, sameSum l r = true → l = r
  | [], [], _ => rfl
  | (m, F) :: l, (n, G) :: r, h => by
    simp only [sameSum, Bool.and_eq_true, Nat.beq_eq] at h
    rw [sameW_eq h.1.1, h.1.2, sameSum_eq h.2]

theorem readsAs_sound {t l c v} (h : readsAs P t l c v = true) : ∃ a, toAff P t v = some a ∧ a = (l, c) := by
  unfold readsAs at h
  split at h
  · rw [Bool.and_eq_true] at h
    exact ⟨_, ‹_›, by rw [sameSum_eq h.1, sameW_eq h.2]⟩
  · cases h

theorem agrees_sound (C : Con P α ν) {u v w} (h : agrees P u v = true) (hv : V.Is P α ν v w) : V.Is P α ν u w := by
  unfold agrees at h
  split at h
  · trivial
  · rw [hv]; exact (sameW_eq h).symm
  · rename_i n r c m s d
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    have : m.val α ν = n.val α ν := by
      rcases h.2 with e | e
      · rw [sameName_eq e]
      · split at e
        · exact same_sound C e
        · rename_i t F s' G
          simp only [Bool.and_eq_true, Nat.beq_eq] at e
          obtain ⟨rfl, e⟩ := e
          split at e
          case h_2 => cases e
          rename_i g
          obtain rfl := Nat.eq_of_beq_eq_true e
          have : ν t = ν s' := by
            rw [C.2 _ _ g, Desc.eval]
            exact (List.map_congr_left fun k _ => BitVec.xor_zero).trans (eq_range (C.1 _)).symm
          simp only [Name.val, this]
        · cases e
    rw [hv, this, sameW_eq h.1.2]; exact congrArg (· ^^^ _) (rot_congr _ h.1.1.symm)
  · obtain ⟨a, e, z⟩ := readsAs_sound h
    rw [toAff_sound C hv a e, z]; rfl
  · obtain ⟨a, e, z⟩ := readsAs_sound h
    rw [hv, ← z]; exact toAff_back C e
  · cases h

theorem agreeAll_sound (C : Con P α ν) (K : Known P α ν σ E) : ∀ {l as}, agreeAll P E l as = true →
    ∀ j v, l[j]? = some v → V.Is P α ν v ((as.map (·.eval σ)).getD j 0)
  | v :: r, a :: as, h, j, u, hu => by
    rw [agreeAll, Bool.and_eq_true] at h
    cases j with
    | zero => cases hu; exact agrees_sound C h.1 (valueOf_sound K a)
    | succ j => exact agreeAll_sound C K h.2 j u hu

variable {ns : Trie Name} {μ : Trie Nat}

def inner (α : Nat → W) (ν : Nat → State) (ns : Trie Name) (j : Nat) : W := (mapAtom ns (.n j)).val α ν
def innerState (ν : Nat → State) (μ : Trie Nat) (s : Nat) : State := ν ((μ.get s).getD 0)

theorem mapAtom_val (a : Atom) : (mapAtom ns a).val α ν = a.eval (inner α ν ns) := by cases a <;> rfl

theorem mapName_val (n : Name) : (mapName ns μ n).val α ν = n.val (inner α ν ns) (innerState ν μ) := by
  cases n with
  | atom a => exact mapAtom_val a
  | _ => rfl

theorem sameAtoms_sound : ∀ {l l'}, sameAtoms ns l l' = true → ∀ k, atomAt (inner α ν ns) l k = atomAt α l' k
  | [], [], _, _ => rfl
  | a :: l, b :: r, h, k => by
    rw [sameAtoms, Bool.and_eq_true] at h
    cases k with
    | zero => show a.eval _ = b.eval _; rw [← mapAtom_val, sameName_eq h.1]; rfl
    | succ k => exact sameAtoms_sound h.2 k

theorem loads_sound (C : Con P α ν) {s l} : ∀ {n}, loads P ns s l n = true → ∀ k, k < n →
    (ν s).getD k 0 = atomAt (inner α ν ns) l k
  | n + 1, h, k, hk => by
    rw [loads, Bool.and_eq_true] at h
    by_cases e : k = n
    · rw [e, ← same_sound C h.1, mapAtom_val]; rfl
    · exact loads_sound C h.2 k (by omega)

theorem embeds_sound (C : Con P α ν) : ∀ {l t}, embeds P ns μ t l = true → ∀ s d, l[s]? = some d →
    innerState ν μ (t + s) = d.eval (inner α ν ns) (innerState ν μ)
  | d :: r, t, h, s + 1, e, he => by
    unfold embeds at h
    rw [Bool.and_eq_true] at h
    rw [← Nat.add_assoc, Nat.add_right_comm]; exact embeds_sound C h.2 s e he
  | d :: r, t, h, 0, e, he => by
    cases he
    unfold embeds at h
    rw [Bool.and_eq_true] at h
    replace h := h.1
    show ν ((μ.get t).getD 0) = _
    split at h
    · rename_i g
      rw [eq_range (a := ν _) (C.1 _)]
      exact List.map_congr_left fun k hk => loads_sound C h k (List.mem_range.1 hk)
    · rename_i g
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [C.2 _ _ g]; simp only [Desc.eval, innerState, h.1, sameAtoms_sound h.2]
    · rename_i g
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [C.2 _ _ g]; simp only [Desc.eval, innerState, h.1, ← mapAtom_val, sameName_eq h.2]; rfl
    · rw [← Nat.eq_of_beq_eq_true h]; rfl
    · cases h

theorem embeds_round : ∀ {l i}, embeds P ns μ i l = true → ∀ t s rc, l[t]? = some (.round s rc) →
    ∃ rc', P.get ((μ.get (i + t)).getD 0) = some (.round ((μ.get s).getD 0) rc') ∧ mapAtom ns rc = .atom rc'
  | d :: r, i, h, t + 1, s, rc, he => by
    unfold embeds at h
    rw [Bool.and_eq_true] at h
    rw [← Nat.add_assoc, Nat.add_right_comm]; exact embeds_round h.2 t s rc he
  | d :: r, i, h, 0, s, rc, he => by
    cases he
    unfold embeds at h
    rw [Bool.and_eq_true] at h
    replace h := h.1
    rw [Nat.add_zero]
    generalize P.get ((μ.get i).getD 0) = o at h
    rcases o with _ | _ | _ | ⟨s', rc'⟩ | _ <;> simp only [Bool.false_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨rc', by rw [h.1], sameName_eq h.2⟩

theorem words_embed {l t} (h : embeds P ns μ 0 l = true) (p : isRound (Trie.ofList l) t = true) :
    words (Trie.ofList l) (inner α ν ns) (innerState ν μ) t = words P α ν ((μ.get t).getD 0) := by
  unfold isRound at p
  split at p
  case h_2 => cases p
  rename_i s rc g
  obtain ⟨rc', e1, e2⟩ := embeds_round h t s rc (by simpa using g)
  rw [Nat.zero_add] at e1
  funext k
  simp only [words, g, e1, innerState, ← mapAtom_val, e2, Name.val]

theorem mapV_iff {l v w} (h : embeds P ns μ 0 l = true) (p : plainV (Trie.ofList l) v = true) :
    V.Is P α ν (mapV ns μ v) w ↔ V.Is (Trie.ofList l) (inner α ν ns) (innerState ν μ) v w := by
  cases v with
  | nm n r c =>
    rw [V.Is, ← mapName_val]
    simp only [mapV]
    split
    · rename_i e; rw [e]; rfl
    · rfl
  | lin t l c => simp only [mapV, V.Is, words_embed h p]
  | _ => rfl

def Table (F : Calls) (T : List (Nat × Summary)) : Prop := ∀ e ∈ T, e.2.Holds (F.fn e.1)

theorem callV_sound (C : Con P α ν) (K : Known P α ν σ E) {F T h f args} (hT : Table F T) (j v)
    (hv : (callV P T h E f args)[j]? = some v) : V.Is P α ν v ((F.fn f (args.map (·.eval σ))).getD j 0) := by
  unfold callV at hv
  split at hv
  · cases hv
  rename_i S hS
  dsimp only at hv
  split at hv
  case isFalse => cases hv
  rename_i he
  simp only [Bool.and_eq_true, List.all_eq_true] at he
  rw [List.getElem?_map, Option.map_eq_some_iff] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have mem : (f, S) ∈ T := by
    obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 hS
    simp [e]
  refine (mapV_iff he.2 (he.1.1 u (List.mem_append_right _ (List.mem_of_getElem? hu)))).2 (hT _ mem _ _ _ ⟨fun _ => C.1 _, fun s d hd => ?_⟩ (fun i u hu => ?_) j u hu)
  · have := embeds_sound C he.2 s d (by simpa using hd)
    rwa [Nat.zero_add] at this
  · exact (mapV_iff he.2 (he.1.1 u (List.mem_append_left _ (List.mem_of_getElem? hu)))).1 (agreeAll_sound C K he.1.2 i _ (by simp [hu]))

theorem Known.set (K : Known P α ν σ E) {i v} (h : V.Is P α ν v (σ i)) : Known P α ν σ (E.set i v) := by
  intro j u e
  rw [Trie.get_set] at e
  split at e
  · cases e; subst j; exact h
  · exact K j u e

theorem Known.keep (K : Known P α ν σ E) {i v} (h : V.Is P α ν v (σ i)) : Known P α ν σ (keep E i v) := by
  unfold Keccak.keep; split
  · exact K
  · exact K.set h

theorem setAll_sound : ∀ {n i l E}, Known P α ν σ E → (∀ j v, j < n → l[j]? = some v → V.Is P α ν v (σ (i + j))) →
    Known P α ν σ (setAll E n i l)
  | 0, _, _, _, K, _ => K
  | _ + 1, _, [], _, K, _ => K
  | n + 1, i, v :: r, E, K, h =>
    setAll_sound (n := n) (i := i + 1) (l := r) (E := E.set i v) (K.set (h 0 v (by omega) rfl)) fun j u hj e => by rw [Nat.add_right_comm]; exact h (j + 1) u (by omega) e

theorem step_sound (C : Con P α ν) (K : Known P α ν σ E) {F T h i s} (hT : Table F T) (hs : Stmt.Sat F σ i s) :
    Known P α ν σ (step P T h E i s) := by
  cases s with
  | op o a b c =>
    refine K.keep ?_
    rw [show σ i = _ from hs]
    exact opV_sound C (valueOf_sound K a) (valueOf_sound K b) (valueOf_sound K c) fun e => by rw [sameAtom_eq e]
  | cat l => refine K.keep ?_; rw [show σ i = _ from hs]; exact catV_sound C K
  | app f args k => exact setAll_sound K fun j v hj e => by rw [hs j hj]; exact callV_sound C K hT j v e
  | _ => exact K

theorem forced_eq (E k) : forced E k = k E := by cases E <;> rfl

theorem run_sound (C : Con P α ν) {F T} (hT : Table F T) : ∀ {l hs i E}, Known P α ν σ E → Sat F σ i l →
    Known P α ν σ (run P T l hs i E)
  | [], _, _, _, K, _ => by unfold run; exact K
  | _ :: _, [], _, _, K, _ => K
  | _ :: _, _ :: _, _, _, K, S => by rw [run, forced_eq]; exact run_sound C hT (step_sound C K hT S.1) S.2

theorem start_known {S : Summary} {f : Fn} {F : Calls} {x} (h : S.ins.length ≤ f.nIn)
    (hx : ∀ i (v : V), S.ins[i]? = some v → v.Is P α ν (x.getD i 0)) : Known P α ν (f.nodes F.fn x) (Trie.ofList S.ins) := by
  intro i v e
  rw [Trie.get_ofList] at e
  rw [Fn.nodes_in _ _ _ _ (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 h)]; exact hx i v e

/-- If the check succeeds and the functions that are called do what the table says, the function does what its summary says. -/
theorem check_sound {F : Calls} {T S f hs} (wf : wfBody f.nIn f.body = true) (hT : Table F T) (h : check T S f hs = true) :
    S.Holds (f.eval F) := by
  intro α ν x C hx
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
  exact agreeAll_sound C (run_sound C hT (start_known h.1 hx) (f.nodes_sat F x wf)) h.2

end PQ.Keccak
