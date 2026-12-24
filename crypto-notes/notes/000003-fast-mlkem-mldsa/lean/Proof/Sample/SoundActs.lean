import Proof.Sample.SoundGather
/-! # Each step of a certificate preserves the facts that the checker holds; the ends of paths -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym
variable {z : Scene} {w : Way} {K : Know}

theorem word_bit (m : Mem) (a : W) (size n j : Nat) (hj : j < 8 * min 8 (size - 8 * n)) :
    (m.word a size n).getLsbD j = (m (a + BitVec.ofNat 64 (8 * n + j / 8))).getLsbD (j % 8) := by
  rw [Mem.word, BitVec.getLsbD_ofNat, readNat_bit, BitVec.add_assoc, ← BitVec.ofNat_add]
  simp [hj, show j < 64 by omega]

theorem isLoad_sat (Z : z.Ok w) {l : Load} (h : isLoad w l = true) : l.tab = none ∧
    ∀ n, n < (l.size + 7) / 8 → z.σ (l.first + n) = z.wd.m0.word (l.addr.eval z.σ) l.size n := by
  simp only [isLoad, Bool.and_eq_true, Nat.blt_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨s, hs, e⟩ := (Option.any_eq_true _ _).1 h.2
  have := Z.text.sat _ s hs
  rw [Stmt.eq_of_same e] at this
  refine ⟨h.1.1, fun n hn => ?_⟩
  rw [this n hn]
  simp [reads_word _ _ h.1.2, List.getD_eq_getElem?_getD, hn]

theorem addSrc_get {T : Trie (Nat × Nat)} {i o size} : ∀ {n j x}, (addSrc T i o size n).get j = some x →
    T.get j = some x ∨ ∃ u, u < n ∧ j = i + u ∧ x = (o + 64 * u, 8 * min 8 (size - 8 * u))
  | 0, _, _, h => Or.inl h
  | n + 1, j, x, h => by
    rw [addSrc, Trie.get_set] at h
    split at h
    · cases h; exact Or.inr ⟨n, by omega, ‹_›, rfl⟩
    · exact (addSrc_get h).imp id fun ⟨u, a, b⟩ => ⟨u, by omega, b⟩

theorem setForms_get {T : Trie Form} : ∀ {l : List (Nat × Form)} {i f}, (setForms T l).get i = some f → T.get i = some f ∨ (i, f) ∈ l
  | [], _, _, h => Or.inl h
  | c :: r, i, f, h => by
    rw [setForms, Trie.get_set] at h
    split at h
    · cases h; subst i; exact Or.inr (List.mem_cons_self ..)
    · exact (setForms_get h).imp id (List.mem_cons_of_mem _)

theorem newFlags_mem (Z : z.Ok w) : ∀ {l : List Item} {t}, (∀ i it, l[i]? = some it → ItemIs z w (t + i) it) →
    ∀ f ∈ newFlags w t l, f ∈ w.leaf.shown ∧ z.FlagIs f
  | [], _, _, _, h => by cases h
  | a :: r, t, I, f, h => by
    unfold newFlags at h
    split at h
    · rename_i c
      rcases List.mem_cons.1 h with rfl | h
      · simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem, Bool.not_eq_true'] at c
        refine ⟨c.2, ?_⟩
        have := (I 0 a rfl).flag
        rw [c.1.2] at this
        show z.σ a.flag.node = _
        rw [isLazy_val Z.text c.1.1.2, this, Z.tellFlag c.1.1.1]; rfl
      · exact newFlags_mem Z (tail_at I) f h
    · exact newFlags_mem Z (tail_at I) f h

theorem Ready.push {ahead n p s} (G : Gathered z w ahead n p s) : ∀ {l t}, Ready z w ahead t l → Ready z w (ahead + n) t (l ++ [(n, p, s)])
  | [], _, h => by cases h; exact ⟨G, rfl⟩
  | _ :: _, _, h => ⟨h.1, Ready.push G h.2⟩

theorem set_case {α} {T : Trie α} {i x} {P : Nat → α → Prop} (h : ∀ j y, T.get j = some y → P j y) (e : P i x) :
    ∀ j y, (T.set i x).get j = some y → P j y := fun j y hj => by
  rw [Trie.get_set] at hj
  split at hj
  · cases hj; subst j; exact e
  · exact h j y hj

/-- The address of a store at offset `o` of the output. -/
theorem store_at (Z : z.Ok w) {a : W} {o : Int} {size : Nat} (h : a = BitVec.ofInt 64 (z.γ 1 + o)) (h0 : 0 ≤ o)
    (h1 : o ≤ (w.g.room : Int) - size) : a = z.wd.out + BitVec.ofNat 64 o.toNat ∧ Inside a size z.wd.out z.wd.size := by
  have T := tidy_parts Z.tidy
  have l := Z.low
  have e := toNat_ofInt h (by rw [Z.out]; omega) (by rw [Z.out]; omega)
  rw [Z.out] at e
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [Inside, Z.size]; omega

theorem read_before (m : Mem) (out : W) (o size x e : Nat) (ws : List W) (h : x + e ≤ o) (top : out.toNat + o + size < 2 ^ 64) :
    (m.write (out + BitVec.ofNat 64 o) size ws).readNat (out + BitVec.ofNat 64 x) e = m.readNat (out + BitVec.ofNat 64 x) e := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [readNat_bit, readNat_bit]
  by_cases c : i < 8 * e
  · unfold Mem.write
    rw [ite_eq_right]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp [c]

theorem read_lane (σ : Nat → W) (m : Mem) (out : W) (o e j : Nat) (s : Store) (he : e = 1 ∨ e = 2 ∨ e = 4) (h : e * j + e ≤ s.size)
    (top : s.size < 2 ^ 64) :
    (m.write (out + BitVec.ofNat 64 o) s.size (s.words.map (·.eval σ))).readNat (out + BitVec.ofNat 64 (o + e * j)) e =
      catNat σ (lane e .nil s j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [readNat_bit, catNat_testBit, lane, bit_fit, bit_skip, look_bit ok_nil]
  by_cases c : i < 8 * e
  · have d : (out + BitVec.ofNat 64 (o + e * j) + BitVec.ofNat 64 (i / 8) - (out + BitVec.ofNat 64 o)).toNat = e * j + i / 8 := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc out, BitVec.add_comm (out + _), BitVec.add_sub_cancel,
        ← BitVec.ofNat_add, BitVec.toNat_ofNat]; omega
    unfold Mem.write
    rw [d, ite_eq_left (by omega), byteOf_bit, show (e * j + i / 8) / 8 = e * j / 8 by rcases he with rfl | rfl | rfl <;> omega,
      show 8 * ((e * j + i / 8) % 8) + i % 8 = 8 * (e * j % 8) + i by rcases he with rfl | rfl | rfl <;> omega]
    have : (s.words.map (·.eval σ)).getD (e * j / 8) 0 = (s.words.getD (e * j / 8) (.c 0)).eval σ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases s.words[e * j / 8]? <;> rfl
    rw [this]; simp [show i % 8 < 8 by omega]
  · simp [c]

theorem narrow_in {x : Int} {r : Span} {lt eq gt : Bool} (h : In x r) (h1 : x < 0 → lt = true) (h2 : x = 0 → eq = true)
    (h3 : 0 < x → gt = true) : In x (narrow r lt eq gt) := by
  cases lt <;> cases eq <;> cases gt <;> simp only [narrow, In, Bool.false_and, Bool.true_and, decide_eq_true_eq, Bool.false_eq_true,
    ite_false, ite_true, imp_false] at * <;> (try split) <;> (try split) <;> omega

theorem sign_neg {x : Int} (h : x < 0) : Sign x (-1) := ⟨by omega, by omega⟩
theorem sign_zero {x : Int} (h : x = 0) : Sign x 0 := ⟨by omega, by omega⟩
theorem sign_pos {x : Int} (h : 0 < x) : Sign x 1 := ⟨by omega, by omega⟩

theorem sign_cases (x : Int) : (x < 0 ∧ Sign x (-1)) ∨ (x = 0 ∧ Sign x 0) ∨ (0 < x ∧ Sign x 1) := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Or.inl ⟨h, sign_neg h⟩
  · exact Or.inr (Or.inl ⟨h, sign_zero h⟩)
  · exact Or.inr (Or.inr ⟨h, sign_pos h⟩)

theorem picks_sound (Z : z.Ok w) (k : KOk z w K) {D front cone c x y s want i} (e : w.x.defs.get i = some (.op .mux c x y))
    (hD : Sign (ev z.γ 0 D) s) (h : picks w K D front cone c x y s want = true) : z.σ i = BitVec.ofInt 64 (ev z.γ 0 want) := by
  unfold picks at h
  split at h
  case h_2 => cases h
  rename_i u hu
  have s1 : z.σ i = _ := Z.text.sat i _ e
  rw [← k.formIs Z h, s1, ← look_sound (evalAll_ok Z.text cone (frontVals_ok Z k hD front)) c, const?_sound hu]
  simp only [Op.eval]
  split <;> rfl

theorem act_sound (Z : z.Ok w) (k : KOk z w K) {a K'} (h : act w K a = some K') : KOk z w K' := by
  have T := tidy_parts Z.tidy
  have low := Z.low
  cases a with
  | lin i hints =>
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨s, hs, hf⟩ := Option.bind_eq_some_iff.1 hf
    exact { k with forms := set_case k.forms (linStmt_sound Z k (Z.text.sat i s hs) hf) }
  | load j d =>
    simp only [act] at h
    split at h
    case h_2 => cases h
    rename_i l hl
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true] at c
    obtain ⟨tab, sat⟩ := isLoad_sat Z c.1.1
    have ad := k.formIs Z c.1.2
    have r := k.within c.2
    have lf := Z.left
    have bd := k.bound
    simp only [ev_fadd, ev_fsub, ev_var, ev_cst Z.one, Z.stop] at ad
    have lf0 : z.pos ≤ z.total := by
      have := Z.t0; rw [Nat.mul_add] at bd; omega
    have an := toNat_ofInt ad (by omega) (by omega)
    have ae : l.addr.eval z.σ = z.inp + BitVec.ofNat 64 (z.pos + d) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine { k with src := fun i o len e u hu => ?_, seen := fun j' hj l' e => ?_ }
    · rcases addSrc_get e with e' | ⟨n, hn, rfl, e'⟩
      · exact k.src i o len e' u hu
      · cases e'
        rw [sat n hn, word_bit _ _ _ _ _ hu, ae, BitVec.add_assoc, ← BitVec.ofNat_add, Scene.sb, sbit,
          show (8 * z.pos + (8 * d + 64 * n) + u) / 8 = z.pos + d + (8 * n + u / 8) by omega,
          show (8 * z.pos + (8 * d + 64 * n) + u) % 8 = u % 8 by omega]
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [hl] at e; cases e
        simp only [Load.Fine, tab]
        exact Z.rdIn _ _ (by omega) (by omega)
      · exact k.seen j' hj l' e
  | back j =>
    simp only [act] at h
    split at h
    case h_2 => cases h
    rename_i l hl
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at c
    obtain ⟨tab, sat⟩ := isLoad_sat Z c.1.1.1
    have ad := k.formIs Z c.1.1.2
    rw [ev_var, Z.sp, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ad
    obtain ⟨r1, r2⟩ := Z.rdBack c.2
    refine { k with forms := set_case k.forms ?_, seen := fun j' hj l' e => ?_ }
    · have := sat 0 (by omega)
      rw [Nat.add_zero, ad, c.1.2, ← r2] at this
      rw [this, ev_var, Z.link, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [hl] at e; cases e
        simp only [Load.Fine, tab, ad, c.1.2]
        exact r1
      · exact k.seen j' hj l' e
  | «show» i t cone =>
    simp only [act] at h
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at c
    have r := (k.within c.2).1
    have lf := Z.left
    have t0 := Z.t0
    refine { k with flags := fun f hf => ?_ }
    rcases List.mem_cons.1 hf with rfl | hf
    · refine ⟨c.1.2, ?_⟩
      have := isCand_toNat Z k c.1.1.2
      rw [look_sound (evalAll_ok Z.text cone ok_nil)] at this
      show z.σ i = z.tell (z.t0 + t) false
      rw [Z.tellCand c.1.1.1 _ _ ?_, ← this]
      · simp [Atom.eval]
      · rw [ev_fmul] at r
        have : ((w.g.stride * (t + 1) : Nat) : Int) = w.g.stride * (t + 1) := by simp
        rw [Nat.add_assoc, Nat.mul_add]; omega
    · exact k.flags f hf
  | group items how v j =>
    simp only [act] at h
    split at h
    · cases h
    rename_i s hs
    split at h
    case isFalse => cases h
    rename_i c
    split at h
    case h_2 => cases h
    rename_i p counts seen hg
    cases h
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at c
    have r := (k.within c.1.2).1
    have lf := Z.left
    have t0 := Z.t0
    have hb : w.g.stride * (z.t0 + K.ahead + items.length) ≤ 8 * z.total := by
      rw [ev_fmul, ← Int.natCast_add, ← Int.natCast_mul] at r
      rw [Nat.add_assoc, Nat.mul_add]; omega
    have hv : how.counted = true → z.γ v = (z.S (z.t0 + K.ahead + items.length) : Int) - z.S (z.t0 + K.ahead) := fun e =>
      c.2.elim (fun n => by rw [n] at e; cases e) fun x => Z.pop v _ _ x.1 x.2
    obtain ⟨g1, g2, g3, g4, g5⟩ := gather_sound Z k hb hv hg
    refine { k with forms := fun i f e => ?_, iv := ?_, seen := fun j hj => ?_, flags := fun f hf => ?_,
                    ready := Ready.push ⟨g1, c.1.1, hb, g2⟩ k.ready }
    · exact (setForms_get e).elim (k.forms i f) (g3 _)
    · show ∀ i s, Trie.get (if how.counted = true then _ else _) i = some s → _
      split
      · rename_i e
        refine set_case k.iv ?_
        have := S_le Z (z.t0 + K.ahead) items.length
        rw [hv e]; simp only [In]; omega
      · exact k.iv
    · exact (List.mem_append.1 hj).elim (g4 j) (k.seen j)
    · change f ∈ (if how.counted = true then _ else _) at hf
      split at hf
      · rename_i e
        exact (List.mem_append.1 hf).elim (newFlags_mem Z (g5 e) f) (k.flags f)
      · exact k.flags f hf
  | commit c =>
    simp only [act] at h
    split at h
    case h_2 => cases h
    rename_i s todo n p s' ready e1 e2
    split at h
    case isFalse => cases h
    rename_i q
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    obtain ⟨⟨⟨rfl, q1⟩, q2⟩, q3⟩ := q
    have rd := k.ready
    rw [e2] at rd
    obtain ⟨G, rd⟩ := rd
    have ps := k.posIs q1
    have ad := k.formIs Z q2
    have r := k.within q3
    rw [ev_fadd, ev_var] at ad
    obtain ⟨a1, a2⟩ := store_at Z ad r.1 r.2
    have cn := G.count
    have sl := S_le Z (z.t0 + K.t) n
    simp only [] at cn
    refine { k with pos := fun x hx => ?_, mem := ?_, stores := fun x hx => ?_, bound := by simpa [Nat.add_assoc] using G.bound, ready := rd }
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := k.pos y hy
      simp only [Pos, ev_fadd, ← Nat.add_assoc] at *; omega
    · obtain ⟨mc, m1, m2⟩ := k.mem
      rw [e1] at m1
      refine ⟨_, m1, fun j hj => ?_⟩
      simp only [← Nat.add_assoc] at hj
      rw [ev_fmul] at r a1
      have sz := G.size
      simp only [] at sz
      rw [a1]
      by_cases b : j < min (z.S (z.t0 + K.t)) 256
      · rw [read_before _ _ _ _ _ _ _ ?_ (by omega), m2 j b]
        simp only [Pos] at ps
        rcases T.2.2.2.1 with e | e | e <;> rw [e] <;> omega
      · have ce : ev z.γ 0 c = z.S (z.t0 + K.t) := by simp only [Pos] at ps; omega
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show z.S (z.t0 + K.t) ≤ j by omega)
        rw [ce, ← Int.natCast_mul, Int.toNat_natCast, Nat.mul_add, read_lane _ _ _ _ _ _ _ T.2.2.2.1 ?_ (by omega), G.lanes j' (by simp only []; omega)]
        have : j' + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.mul_le_mul_left _ this) sz
    · rcases k.stores x hx with m | m
      · rw [e1] at m
        rcases List.mem_cons.1 m with rfl | m
        · exact Or.inr a2
        · exact Or.inl m
      · exact Or.inr m
  | junk c d =>
    simp only [act] at h
    split at h
    · cases h
    rename_i s todo e1
    split at h
    case isFalse => cases h
    rename_i q
    cases h
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨q1, q2⟩, q4⟩, q3⟩ := q
    have ps := k.posIs q1
    have ad := k.formIs Z q2
    have r := k.within q3
    have r4 := k.within q4
    rw [ev_fadd, ev_var] at ad
    obtain ⟨a1, a2⟩ := store_at Z ad r.1 r.2
    refine { k with mem := ?_, stores := fun x hx => ?_ }
    · obtain ⟨mc, m1, m2⟩ := k.mem
      rw [e1] at m1
      refine ⟨_, m1, fun j hj => ?_⟩
      rw [ev_fadd, ev_fmul] at r a1
      rw [a1, read_before _ _ _ _ _ _ _ ?_ (by omega), m2 j hj]
      simp only [Pos] at ps hj
      rcases T.2.2.2.1 with e | e | e <;> rw [e] <;> omega
    · rcases k.stores x hx with m | m
      · rw [e1] at m
        rcases List.mem_cons.1 m with rfl | m
        · exact Or.inr a2
        · exact Or.inl m
      · exact Or.inr m
  | refine j D front cone lt eq gt v a c0 s =>
    simp only [act] at h
    split at h
    case h_2 => cases h
    rename_i x r e1 e2
    obtain ⟨q, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at q
    obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := q
    have ax := asm_sound Z k e1
    have no : ∀ u, Sign (ev z.γ 0 D) u → ¬ refutes (evalAll w.x cone (frontVals w K D u front)) x = true := fun u hu c =>
      refutes_sound (evalAll_ok Z.text cone (frontVals_ok Z k hu front)) c ax
    have nr := narrow_in (lt := lt) (eq := eq) (gt := gt) (k.range e2)
      (fun c => q1.resolve_right (no _ (sign_neg c))) (fun c => q2.resolve_right (no _ (sign_zero c)))
      (fun c => q3.resolve_right (no _ (sign_pos c)))
    rw [same_ev q4, ev_fadd, ev_fmul, ev_cst Z.one] at nr
    refine { k with facts := fun e he => ?_ }
    rcases List.mem_cons.1 he with rfl | he
    case inr => exact k.facts e he
    generalize narrow r lt eq gt = r' at *
    simp only [In] at nr ⊢
    split at q5
    · rename_i ap
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q5
      have h1 : s.1 - 1 < ev z.γ 0 v := Int.lt_of_mul_lt_mul_left (a := a) (by omega) (by omega)
      have h2 : ev z.γ 0 v < s.2 + 1 := Int.lt_of_mul_lt_mul_left (a := a) (by omega) (by omega)
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at q5
      have h1 : s.1 - 1 < ev z.γ 0 v := Int.lt_of_mul_lt_mul_left (a := -a) (by simp only [Int.neg_mul]; omega) (by omega)
      have h2 : ev z.γ 0 v < s.2 + 1 := Int.lt_of_mul_lt_mul_left (a := -a) (by simp only [Int.neg_mul]; omega) (by omega)
      omega
  | clamp i D front cone c q a delta top v =>
    simp only [act] at h
    split at h
    case h_2 => cases h
    rename_i cc x y r e1 e2
    split at h
    case isFalse => cases h
    rename_i u
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq, beq_iff_eq] at u
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩, u8⟩, u9⟩, u10⟩ := u
    have gv := Z.clamp v c top u8 u9 u10
    have ps := k.posIs u1
    have rg := k.range e2
    have eD := same_ev (γ := z.γ) u4
    rw [ev_fmul, ev_fsub, ev_cst Z.one] at eD
    refine { k with forms := set_case k.forms ?_, iv := set_case k.iv ?_, pos := fun f hf => ?_ }
    · have lo : ev z.γ 0 c ≤ top → ev z.γ 0 (fadd (fmul a (var v)) q) = ev z.γ 0 (fadd (fmul a c) q) := fun h => by
        simp only [ev_fadd, ev_fmul, ev_var, gv, Int.min_eq_left h]
      have hi : top ≤ ev z.γ 0 c → ev z.γ 0 (fadd (fmul a (var v)) q) = ev z.γ 0 (fadd (cst (a * top)) q) := fun h => by
        simp only [ev_fadd, ev_fmul, ev_var, gv, Int.min_eq_right h, ev_cst Z.one]
      rcases sign_cases (ev z.γ 0 D) with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩
      · have : ev z.γ 0 c - top < 0 := Int.lt_of_mul_lt_mul_left (a := delta) (by omega) (by omega)
        rw [lo (by omega)]; exact picks_sound Z k e1 s2 u5
      · have : ev z.γ 0 c - top = 0 := (Int.mul_eq_zero.1 (eD ▸ s1)).resolve_left (by omega)
        rcases u7 with u7 | u7
        · rw [lo (by omega)]; exact picks_sound Z k e1 s2 u7
        · rw [hi (by omega)]; exact picks_sound Z k e1 s2 u7
      · have : 0 < ev z.γ 0 c - top := Int.lt_of_mul_lt_mul_left (a := delta) (by omega) (by omega)
        rw [hi (by omega)]; exact picks_sound Z k e1 s2 u6
    · simp only [In] at *; omega
    · rcases List.mem_cons.1 hf with rfl | hf
      · simp only [Pos, ev_var] at *; omega
      · exact k.pos f hf

end PQ.Sample
