import Cost.Proof.Range.Tools
import Cost.Proof.Nilas.Lattice
import Cost.Proof.Nilas.Tools
/-! # The routine for queries in the lattice solvers -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
open Common.Ladder (Written)
open Cost.Nilas (askSide lays_id lays_key lays_side reads_reg' reads_entries depth_sub depth_trim text_entries join_entries join_reg whole_node whole_reg
  whole_num whole_entries wired_of)
variable {Λ : Lent} {a g k n : ℕ} {F : Form} {M : Reduction}

/-- On (the code of a label and an opening, the table): the digest, and then the pad of that digest. -/
def fresh : Code := .comp (.pair .snd (.comp askSide (.pair (.num 2) (.pair (.comp .fst (.comp .fst .fst)) .snd)))) (.pair .id (.comp askSide (.pair (.num 0) .fst)))
def cellRead : Code := .comp (.ite .snd (.comp .snd .snd) (.comp fresh .fst)) (.pair .id (ap .get .snd .fst))
def tableAns : Code := .ite (.comp .fst .fst) (.comp cellRead (.pair (.comp .snd .fst) (.comp .fst (.comp .fst (.comp .snd .snd)))))
  (.comp readCode (.pair .fst (.comp .fst .snd)))
instance : Sized tableAns 300 := ⟨by decide +kernel⟩
theorem plain_table : Cost.Plain anyCall tableAns 2 := Plain.mono (by unfold tableAns cellRead fresh; infer_instance) (by decide)

/-! ## As circuits -/
abbrev label : Shape := node (reg 64) (node (reg 7) (reg 13))
abbrev fields : Shape := node label (entries 17 (reg 23))
abbrev halves (n k : ℕ) : Shape := node (entries n (reg 23)) (entries n (reg k))
abbrev valued (n k : ℕ) : Shape := node (reg 513) (halves n k)
abbrev place (n k : ℕ) : Shape := Shape.cell 0 (known (num 1)) (valued n k)
def reach (n k : ℕ) (d : Need) : ℕ := 26 * depth n d.fst + (k + 3) * depth n d.snd
theorem reach_sub {d e : Need} (h : d.Sub e) : depth n d.fst ≤ depth n e.fst ∧ depth n d.snd ≤ depth n e.snd :=
  ⟨depth_sub h.parts.1, depth_sub h.parts.2⟩
theorem trim_halves (d : Need) : depth n ((halves n k).trim d).fst ≤ depth n d.fst ∧ depth n ((halves n k).trim d).snd ≤ depth n d.snd := by
  have := depth_trim (reg 23) n d.fst; have := depth_trim (reg k) n d.snd
  cases d <;> first | exact ⟨le_rfl, le_rfl⟩ | exact ⟨by assumption, by assumption⟩
theorem reads_halves (d : Need) : (halves n k).reads d ≤ reach n k d + 1 := by
  have := reads_entries (k := 23) n d.fst; have := reads_entries (k := k) n d.snd
  cases d <;> first | exact Nat.zero_le _ | (change (entries n (reg 23)).reads _ + (entries n (reg k)).reads _ + 1 ≤ _; unfold reach; omega)
theorem reads_place (d : Need) : (place n k).reads d ≤ 519 + reach n k d.snd.snd := by
  have := reads_cell 0 (known (num 1)) (valued n k) d
  have : (valued n k).reads d.snd ≤ 517 + reach n k d.snd.snd := by
    have := reads_reg' 513 d.snd.fst; have := reads_halves (n := n) (k := k) d.snd.snd
    generalize d.snd = e at *
    cases e <;> first | exact Nat.zero_le _ | (change (reg 513).reads _ + (halves n k).reads _ + 1 ≤ _; omega)
  have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
  simp only [reads_known, place] at *; omega
theorem blocks_mono {m m' : ℕ} (h : m ≤ m') : blocks m ≤ blocks m' := by unfold blocks; split_ifs <;> omega
theorem blocks'_mono {m m' : ℕ} (h : m ≤ m') : blocks' k m ≤ blocks' k m' := by have := Nat.mul_le_mul_left k h; unfold blocks'; omega
/-- The units of the two calls, for `m` and `m'` entries. -/
def calling (k g m m' : ℕ) : ℕ := g * (1 + max 1 (blocks m + blocks' k m')) + 2 ^ 15 * blocks m + (26 * m + (k + 3) * m') + 2000
theorem fresh_lays (t : Shape) : Lays (sideLent (k + 1)) a g fresh (node fields t) (valued 1536 (k + 1)) 40
    (fun d => calling (k + 1) g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd)) fun _ => .all := by
  have one := (lays_id (Λ := sideLent (k + 1)) (a := a) (g := g)).pair (lays_free ((lays_num (k := 0)).pair (lays_fst (x := fields) (y := t))) (lays_side (u := reg 513) rfl))
  have lab := lays_free (lays_free (lays_fst (L := sideLent (k + 1)) (a := a) (g := g) (x := node fields t) (y := reg 513)) lays_fst) lays_fst
  have two := lays_snd.pair (lays_free ((lays_num (k := 2)).pair (lab.pair lays_snd)) (lays_side (u := halves 1536 (k + 1)) rfl))
  refine (one.comp (N := fun _ => g + 1200) (M := fun _ => .all) two fun d e _ => ⟨?_, Need.sub_all _⟩).mono (by omega) (fun d => ?_) fun _ => trivial
  · have := reads_reg' 513 e.snd
    change 0 + ((node (known (num 1)) (node (known (num 0)) fields)).whole + ((reg 513).reads e.snd + 0) + g * (((node (known (num 1)) (node (known (num 0)) fields)).size - 1) / 1088 + max 1 1)) ≤ _
    have : (node (known (num 1)) (node (known (num 0)) fields)).whole ≤ 650 := by decide +kernel
    rw [show ((node (known (num 1)) (node (known (num 0)) fields)).size - 1) / 1088 + max 1 1 = 1 by decide +kernel]; omega
  · have := reads_halves (n := 1536) (k := k + 1) d.snd
    change 0 + ((node (known (num 1)) (node (known (num 2)) (node label (reg 513)))).whole + ((halves 1536 (k + 1)).reads d.snd + 2 ^ 15 * blocks (depth 1536 d.snd.fst)) +
      g * (((node (known (num 1)) (node (known (num 2)) (node label (reg 513)))).size - 1) / 1088 + max 1 (blocks (depth 1536 d.snd.fst) + blocks' (k + 1) (depth 1536 d.snd.snd)))) + (g + 1200) ≤ _
    have : (node (known (num 1)) (node (known (num 2)) (node label (reg 513)))).whole ≤ 650 := by decide +kernel
    rw [show ((node (known (num 1)) (node (known (num 2)) (node label (reg 513)))).size - 1) / 1088 = 0 by decide +kernel, Nat.zero_add (max _ _)]
    unfold calling reach at *; rw [Nat.mul_add g 1]; omega
theorem read_lays (hk : k < 16) (hn : n ≤ 1536) (h0 : 0 < n) (T : Val) (fr : Lays Λ a g fresh (node fields (.table T (place n (k + 1)))) (valued n (k + 1)) 40
    (fun d => calling (k + 1) g (depth n d.snd.fst) (depth n d.snd.snd)) fun _ => .all) : ∃ u, Lays Λ a g cellRead (node fields (.table T (place n (k + 1)))) u 26000
    (fun d => commitUnits (k + 1) a g (depth n d.snd.fst) (depth n d.snd.snd) - 26100) fun _ => .all := by
  let t := node fields (.table T (place n (k + 1))); let u := Shape.cell 0 (reg 513) (halves n (k + 1))
  have inner : Lays Λ a g .snd (place n (k + 1)) u 1 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 0) (k := fun d => (0, .part 1 .none d)) (by
      simp [lay, u, Shape.part, Shape.right, Shape.orNum, Shape.width, Shape.left]) le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := t)).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := Λ) (a := a) (g := g) (x := t) (y := place n (k + 1))).comp (N := fun _ => 0) (M := fun _ => .part 1 .all .none) fr
    fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : u.join (valued n (k + 1)) = u := by
    simp only [u, Shape.join, Shape.width, Shape.left, Shape.right, Shape.around, join_reg, join_entries]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  have tr (d : Need) : depth n (u.trim d).snd.fst ≤ depth n d.snd.fst ∧ depth n (u.trim d).snd.snd ≤ depth n d.snd.snd := by
    have := trim_halves (n := n) (k := k + 1) d.snd
    cases d <;> first | exact ⟨le_rfl, le_rfl⟩ | exact this
  have rd (d : Need) : u.reads d ≤ 518 + reach n (k + 1) d.snd := by
    have := reads_cell 0 (reg 513) (halves n (k + 1)) d
    have := reads_reg' 513 d.fst; have := reads_halves (n := n) (k := k + 1) d.snd
    have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
    simp only [u]; omega
  have pick := h.mono (m' := 25000) (n' := fun d => calling (k + 1) g (depth n d.snd.fst) (depth n d.snd.snd) + 520 + reach n (k + 1) d.snd)
    (K' := fun d => .part 1 .all (.part 1 .none (u.trim d)))
    (by simp only [u, Shape.text, text_entries (show 23 < 2 ^ 64 by decide), text_entries (show k + 1 < 2 ^ 64 by omega), Val.size, Nat.size_zero]; omega) (fun d => by
      have := rd d; obtain ⟨p, p'⟩ := tr d
      have := blocks_mono p; have := blocks'_mono (k := k + 1) p'; have := Nat.mul_le_mul_left (k + 1 + 3) p'
      have := Nat.mul_le_mul_left g (show 1 + max 1 (blocks (depth n (u.trim d).snd.fst) + blocks' (k + 1) (depth n (u.trim d).snd.snd)) ≤
        1 + max 1 (blocks (depth n d.snd.fst) + blocks' (k + 1) (depth n d.snd.snd)) by omega)
      simp only [calling]; omega) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩ (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  have look := lays_free ((lays_snd (L := Λ) (a := a) (g := g) (x := fields) (y := .table T (place n (k + 1)))).pair lays_fst)
    (lays_key (x := label) (y := entries 17 (reg 23)) (by decide +kernel))
  refine ⟨u, ((lays_id.pair look).comp (M := fun _ => .all) (N := fun d => (1230 + reach n (k + 1) d.snd + 2 * a) * a) pick fun d e h => ⟨?_, Need.sub_all _⟩).mono
    (by rw [show fields.text = 81 by decide +kernel]; omega) (fun d => ?_) fun _ => trivial⟩
  · obtain ⟨p, p'⟩ := reach_sub (n := n) (show e.snd.snd.snd.Sub (u.trim d).snd from h.parts.2.parts.2.parts.2); obtain ⟨r, r'⟩ := tr d
    have := Nat.mul_le_mul_left (k + 1 + 3) (p'.trans r'); have := reads_place (n := n) (k := k + 1) e.snd
    change 0 + (fields.whole + (place n (k + 1)).reads e.snd + 2 * a) * a ≤ _
    rw [show fields.whole = 616 by decide +kernel, Nat.zero_add]
    exact Nat.mul_le_mul_right a (by unfold reach at *; omega)
  · simp only [commitUnits, calling, reach, ← Nat.add_assoc 1230]; omega
section
variable {b : ℕ} {T : Written} {tbl rest t rest' hs : Val}
theorem tables_hold (h : Tbl n T tbl) (h₁ : ∀ key : Val, (padded b).Holds (t.get key.path)) :
    ((tables b).fill (pair (pair tbl rest) (pair (pair t rest') hs))).Holds (pair (pair tbl rest) (pair (pair t rest') hs)) :=
  ⟨⟨⟨rfl, h.2.2.1⟩, rfl⟩, ⟨⟨rfl, h₁⟩, rfl⟩, rfl⟩
theorem wired_hash (e : M.ans = tableAns) (h : Tbl n T tbl) (hs : ((tables b).fill (pair (pair tbl rest) t)).Holds (pair (pair tbl rest) t)) (ℓ : ℕ) :
    Wired hashLent a g M (tables b) (hashQuery ℓ).right (fun d => lookUnits a g ℓ (d.cut 2050) + 16) (pair (pair tbl rest) t) := by
  obtain ⟨-, z, h1, h2⟩ := wired_read (M := ⟨.id, readCode, .id, .id⟩) (rest := rest) rfl h a g ℓ
  have r : Lays hashLent a g readCode _ z.out z.pre (fun d => (z.back d).1) fun _ => .all := ⟨z, h1, rfl, le_rfl, fun d => ⟨le_rfl, Need.sub_all _⟩⟩
  have x := lays_free ((lays_fst (L := hashLent) (a := a) (g := g) (x := node (known (num 0)) (bits (ℓ + 1))) (y := (tables b).fill (pair (pair tbl rest) t))).pair
    (lays_free lays_snd lays_fst)) r
  exact wired_of hs e ((lays_free lays_fst lays_fst).zero x) fun d => by have := h2 d; beta_reduce at *; omega
theorem kept_hash {E : Library} (e : M.ans = tableAns) (h : Tbl n T tbl) (hs : ((tables b).fill (pair (pair tbl rest) t)).Holds (pair (pair tbl rest) t)) :
    KeptTable E g M (tables b) (.comp .fst .fst) (fun x => code (.hash x : Move F.G)) (pair (pair tbl rest) t) :=
  kept_table h hs rfl (fun _ => ⟨_, (lays_free lays_fst lays_fst).mono (by decide) (fun _ => le_rfl) fun _ => .refl _⟩) fun f x => by
    rw [e, tableAns, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (code x)) (pair tbl rest)) rfl]
    exact value_comp (c := overlayCode) rfl
theorem wired_commit (hb : 0 < b ∧ b ≤ 16) (e : M.ans = tableAns) {s : Val} (hs : ((tables b).fill s).Holds s) :
    Wired (sideLent b) a g M (tables b) commitQuery (fun d => commitUnits b a g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd)) s := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨u, r⟩ := read_lays (a := a) (g := g) (k := b) (by omega) le_rfl (by decide) s.snd.fst.fst (fresh_lays _)
  have x := lays_free ((lays_free (lays_fst (L := sideLent (b + 1)) (a := a) (g := g) (x := node (known (num 1)) fields) (y := (tables (b + 1)).fill s)) lays_snd).pair
    (lays_free (lays_free (lays_free lays_snd lays_snd) lays_fst) lays_fst)) r
  exact wired_of hs e (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) x) fun d => by simp only [commitUnits]; omega
end

/-! ## As programs -/
instance {G : Setting} : Faithful (Side G) := ⟨fun x y e => by
  cases x <;> cases y <;> first
    | (have h : (_ : ℕ) = _ := num.inj (pair.inj e).1; simp at h; done)
    | (have h := code_inj (pair.inj e).2; simp only [Prod.mk.injEq] at h; simp [h])⟩
instance {G : Setting} : ∀ z : Side G, Faithful z.Ans := fun z => by cases z <;> exact ⟨fun _ _ e => code_inj e⟩
theorem cover_size [Roomy F] (x : Vec 6 Fq × Pad F.r.b) : (code x).size ≤ 67600 := by
  have := size_six x.1; have := Nilas.pad_size (small (F := F)).2.1 x.2
  change (code x.1).size + (code x.2).size + 1 ≤ _; omega
theorem label_size [h : Fine F] (e : Label F.G) : (code e).size ≤ 89 := by
  obtain ⟨-, -, hN, hU, -, hΛ, -⟩ := h.out
  have := Nilas.size_nat (e.1.isLt.trans hU); have := Nilas.size_nat (k := 7) (e.2.1.isLt.trans_le hN); have := Nilas.size_nat (e.2.2.isLt.trans_le hΛ)
  change (code e.1.val).size + ((code e.2.1.val).size + (code e.2.2.val).size + 1) + 1 ≤ _; omega
theorem op_size (x : Fin 17 → Fq) : (code x).size ≤ 426 := (Small.out x).trans (by decide +kernel)
abbrev toAt (G : Setting) (y : Bytes) : Prog (Bytes ⊕ Side G) (Plain G) Out := call (R := Plain G) (.inl y)
abbrev toH (F : Form) := toAt F.G
section
variable {G : Setting} {V : View F}
theorem sim_onH {β γ : Type} {T : β → γ → ℕ → Prop} {p : Prog (bare g).Q (bare g).R β} {m : Cost.Run γ} (h : Sim 0 (bare g).port T p m) :
    Sim 0 (wire (Plain G) g (long g)) T (onH (toAt G) p) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    rcases x with y | e
    · have f : (wire (Plain G) g (long g)).fee (.inl y) = (bare g).port.fee (.inl y) := by
        change toll g _ + long g (pair (num 0) _) = (bare g).toll _
        rw [bare_toll, long, if_neg (by simp [Val.fst])]; rfl
      exact Sim.ask (J := wire (Plain G) g (long g)) (x := .inl y) hc fun r w hr => f ▸ ih r w hr.1
    · exact e.elim
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem ex_onH {β : Type} {v p} {r : Rep β} {c n} (e : Ex (bare g).library 0 (bare g).port v p r c n) : Ex lib 0 (wire (Plain G) g (long g)) v (onH (toAt G) p) r c n :=
  ⟨sim_onH ((Nilas.ex_lib _).1 e).out⟩
theorem side_ex (z : Side G) : Ex lib 0 (wire (Plain G) g (long g)) (code z) (call (R := Plain G) (.inr z)) asCode askSide
    (toll g ((code z).size + 3) + (if (code z).fst = num 0 then 0 else 61 * g) + (code z).size + 8) :=
  ⟨Sim.ask (J := wire (Plain G) g (long g)) (x := .inr z) (k := .ret) (k' := fun w => .ret (w, 4 + (2 + (code z).size + 1) + 1)) rfl fun r w hr => .ret ⟨hr.1, by
    change 4 + (2 + (code z).size + 1) + 1 + (0 + (toll g (2 + (code z).size + 1) + long g (pair (num 1) (code z)))) ≤ _
    have e : long g (pair (num 1) (code z)) = if (code z).fst = num 0 then 0 else 61 * g := by
      change (if num 1 = num 1 ∧ (code z).fst ≠ num 0 then _ else _) = _; by_cases h : (code z).fst = num 0 <;> simp [h]
    rw [e, show 2 + (code z).size + 1 = (code z).size + 3 by omega]; omega⟩⟩
theorem fresh_ex {Q X : Type} {R : Q → Type} {J : Port Q R} [Data X] (e o t : Val) {n n' : ℕ} {p : Prog Q R Dig} {p' : Dig → Prog Q R X}
    (h : Ex lib 0 J (pair (num 0) (pair e o)) p asCode askSide n) (h' : ∀ dg, Ex lib 0 J (pair (num 2) (pair e (code dg))) (p' dg) asCode askSide n') :
    Ex lib 0 J (pair (pair e o) t) (do let dg ← p; pure (dg, ← p' dg)) asCode fresh (n + n' + 32) := by
  refine ⟨Sim.next (h.after (c' := .pair (.num 0) .fst) (k := 3) rfl) fun dg w m g hw hm => ?_⟩
  obtain rfl : w = code dg := hw
  have a := (h' dg).after (v := pair (pair (pair e o) t) (code dg)) (c' := .pair (.num 2) (.pair (.comp .fst (.comp .fst .fst)) .snd)) (k := 11) rfl
  exact a.out.maps _ _ |>.mono (by
    rintro _ _ g' ⟨b, z, ⟨u, u'⟩, rfl, rfl⟩
    exact ⟨congrArg (pair (code dg)) u, by simp only; omega⟩)
theorem name_size [h : Roomy F] (e : Fin F.U × Fin F.N × Fin F.Λ) : (code e).size ≤ 537 := by
  obtain ⟨-, -, hN, hU, -, hΛ, -⟩ := h.out
  have := Nilas.size_nat (k := 512) (e.1.isLt.trans_le hU); have := Nilas.size_nat (k := 7) (e.2.1.isLt.trans_le hN); have := Nilas.size_nat (e.2.2.isLt.trans_le hΛ)
  change (code e.1.val).size + ((code e.2.1.val).size + (code e.2.2.val).size + 1) + 1 ≤ _; omega
theorem cm_ex [Roomy F] (e : Label V.G) (op : Fin 17 → Fq) : Ex lib 0 (wire (Plain V.G) g (long g)) (pair (num 0) (pair (code e) (code op)))
    (call (R := Plain V.G) (.inr (.cm e op))) (asCode (α := Dig)) askSide (2 * g + 1000) := by
  have l := name_size e; have o := op_size op
  have s₁ : (code (.cm e op : Side V.G)).size = 1 + ((code e).size + (code op).size + 1) + 1 := rfl
  have t₁ : toll g ((code (.cm e op : Side V.G)).size + 3) ≤ g * 2 := Nat.mul_le_mul_left g (by omega)
  have := side_ex (g := g) (.cm e op)
  rw [if_pos (show (code (.cm e op : Side V.G)).fst = num 0 from rfl)] at this
  exact Ex.mono this (fun _ _ u => u) (by omega)
theorem pad_ex [Roomy F] (e : Label V.G) (d : Dig) : Ex lib 0 (wire (Plain V.G) g (long g)) (pair (num 2) (pair (code e) (code d)))
    (call (R := Plain V.G) (.inr (.pad e d))) (asCode (α := Cover V.G)) askSide (63 * g + 1100) := by
  have l := name_size e; have := Nilas.dig_size d
  have s₂ : (code (.pad e d : Side V.G)).size = Nat.size 2 + 1 + ((code e).size + (code d).size + 1) + 1 := rfl
  rw [show Nat.size 2 = 2 by decide] at s₂
  have t₂ : toll g ((code (.pad e d : Side V.G)).size + 3) ≤ g * 2 := Nat.mul_le_mul_left g (by omega)
  exact Ex.mono (side_ex (g := g) (.pad e d)) (fun _ _ u => u) (by split_ifs <;> omega)
variable (g) in
def tableQuery (s : Shown G × DrawnAt G) (T : Written) : (y : Move G) → Prog (Bytes ⊕ Side G) (Plain G) y.Reply
  | .hash x => onH (toAt G) ((bare g).overlay T x)
  | .commit e op => (cellOf s (e, op)).elim (do let d : Dig ← call (R := Plain G) (.inr (.cm e op)); pure (d, ← call (R := Plain G) (.inr (.pad e d)))) pure
  | .ask .. | .sign .. => pure none
/-- The price of a classical query, but for its bits. -/
def queryFee (g : ℕ) (v : Val) : ℕ := toll g (v.size + 16) + 5 * v.size + 2 ^ 16 + if v.fst = num 1 then 64 * g else 0
theorem table_ex [Roomy F] [Data V.Γ.Sig] {s : Shown V.G × DrawnAt V.G} {T : Written} {tbl rest t rest' hs : Val} (h : Tbl k T tbl) (h₁ : table asCode (cellOf s) t) (y : Move V.G) (hy : y.isHash) :
    Ex lib 0 (wire (Plain V.G) g (long g)) (pair (code y) (pair (pair tbl rest) (pair (pair t rest') hs))) (tableQuery g s T y) (sized (2 ^ 17)) tableAns
      (queryFee g (code y)) := by
  obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
  · have a := ex_onH (G := V.G) (Short.hash_move (O := bare g) (S := F.r.signer F.n) (rest := rest) h x)
    have := toll_mono g (show 1 + (code x).size + 1 ≤ 1 + (code x).size + 1 + 16 by omega)
    exact (ex_zero (k := 3) rfl (a.after (k := 5) rfl)).mono (fun _ _ u => sized_le (show 2050 ≤ 2 ^ 17 by decide) u) (by
      rw [bare_toll, queryFee, if_neg (by simp [code, Val.fst])]
      change _ + (toll g (1 + (code x).size + 1) + 4 * (1 + (code x).size + 1) + _ + _ + _) + _ ≤ toll g (1 + (code x).size + 1 + 16) + 5 * (1 + (code x).size + 1) + _ + 0; omega)
  · have l := name_size e; have o := op_size op
    have big (r : Dig × Cover V.G) : (code r).size ≤ 2 ^ 17 := by
      have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
    let v := pair (code (e, op)) t
    have fr : Ex lib 0 (wire (Plain V.G) g (long g)) v (do let d : Dig ← call (R := Plain V.G) (.inr (.cm e op)); pure (d, ← call (R := Plain V.G) (.inr (.pad e d))))
        asCode fresh (65 * g + 2200) := by
      exact (fresh_ex (code e) (code op) t (cm_ex e op) (pad_ex e)).mono (fun _ _ => id) (by omega)
    have got : run lib (.pair .id (ap .get .snd .fst)) v = pure (pair v (code (cellOf s (e, op))), 1 + (1 + 1 + 1 + 2 * (code (e, op)).size + 1) + 1) := by
      rw [← show t.get (code (e, op)).path = code (cellOf s (e, op)) from h₁ (e, op)]; rfl
    have rd : Ex lib 0 (wire (Plain V.G) g (long g)) v (tableQuery g s T (.commit e op)) asCode cellRead (65 * g + 4300) := by
      have sz : (code (e, op)).size ≤ 964 := by change (code e).size + (code op).size + 1 ≤ _; omega
      simp only [tableQuery]
      cases w : cellOf s (e, op) with
      | none => rw [w] at got; exact ((ex_zero (k := 1) rfl (fr.after (c' := .fst) (k := 1) rfl)).after got).mono (fun _ _ => id) (by omega)
      | some r =>
        rw [w] at got
        exact ((ex_pos (w := code (some r)) (k := 1) rfl nofun (Ex.pure (h := (⟨_, 3, rfl, rfl, le_rfl⟩ : Ev lib (pair v (code (some r))) r asCode _ 3)))).after got).mono
          (fun _ _ => id) (by omega)
    refine (ex_pos (w := num 1) (k := 3) rfl (by simp) (rd.after (k := 11) rfl)).mono (fun r w u => ⟨u, by rw [show w = code r from u]; exact big r⟩) ?_
    have : g * 2 ≤ toll g ((code (.commit e op : Move V.G)).size + 16) := Nat.mul_le_mul_left g (by omega)
    unfold queryFee; rw [if_pos (show (code (.commit e op : Move V.G)).fst = num 1 from rfl)]; omega
end
end Cost.Range
