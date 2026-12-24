import NistP.Word.LanesEvalSound
/-! # Soundness of the checks on lanes -/
namespace NistP.Word.Lanes
open Isa Isa.Sym

section
variable {S : Shape} {c : Nat} {x : Nat → Bool} {τ : Nat → W} (h : S.Ok) (hc : c < S.n) {ev : Ev}
  (hev : EvOk S x c τ ev)
include h hc hev

theorem both_gives {f : Nat → Nat → Nat} {g : W → W → W} {a b : Atom} {need : Nat}
    (hf : ∀ X Y u v, Rel S x c need X u → Rel S x c need Y v → Rel S x c need (f X Y) (g u v)) :
    Gives S x c τ need True (g (a.eval τ) (b.eval τ)) (both ev f a b need) := fun M hM => by
  have r1 := hev a need M hM
  unfold both
  generalize ev a need M = p at r1
  obtain ⟨X, M1⟩ := p
  dsimp only
  have r2 := hev b need M1 r1.1
  generalize ev b need M1 = q at r2
  obtain ⟨Y, M2⟩ := q
  dsimp only
  exact ⟨r2.1, fun _ => hf _ _ _ _ r1.2 r2.2⟩

omit hev in
theorem bit0_lane {C : Nat} {u : W} (hu : u.toNat = S.lane C c) (l : S.lane C c < 2 ^ 1) :
    C.testBit (S.w * c) = !(u == 0) := by
  have := lane_testBit h hc (A := C) (r := 0) h.pos
  rw [Nat.add_zero] at this
  rw [this, ← hu]
  have : u.toNat < 2 := by rw [hu]; exact l
  have z : (u == 0) = decide (u.toNat = 0) := by
    cases e : u == 0
    · have : u ≠ 0 := by simpa using e
      have : ¬ u.toNat = 0 := fun k => this (BitVec.eq_of_toNat_eq (by simp [k]))
      simp [this]
    · have : u = 0 := by simpa using e
      simp [this]
  rw [z]
  rcases (show u.toNat = 0 ∨ u.toNat = 1 by omega) with e | e <;> simp [e]

theorem muxL_gives {a y z : Atom} {need : Nat} :
    Gives S x c τ need True (Op.eval .mux (a.eval τ) (y.eval τ) (z.eval τ)) (muxL S ev a y z need) := fun M hM => by
  have r1 := hev a ones M hM
  unfold muxL
  generalize ev a ones M = p at r1
  obtain ⟨C, M1⟩ := p
  dsimp only
  cases e : Nat.beq (C &&& S.starts) C
  · rw [cond_false]; exact ⟨r1.1, fun _ => unknown_rel h hc⟩
  · rw [cond_true]
    have e1 : Nat.beq (C &&& (2 ^ 1 - 1) * S.starts) C = true := by rw [show (2 ^ 1 - 1) * S.starts = S.starts by omega]; exact e
    have v := narrow_val h hc (by omega) e1 r1.2
    have b0 := bit0_lane h hc v (narrow_lane h hc (by omega) e1)
    refine pickL_gives h hc (fun M hM => ⟨(hev y need M hM).1, fun k => ?_⟩) (fun M hM => ⟨(hev z need M hM).1, fun k => ?_⟩) M1 r1.1
    · rw [b0] at k
      have : a.eval τ ≠ 0 := by simpa using k
      simp only [Op.eval, this, if_false]; exact (hev y need M hM).2
    · rw [b0] at k
      have : a.eval τ = 0 := by simpa using k
      simp only [Op.eval, this, if_true]; exact (hev z need M hM).2

theorem shiftL_gives {a b : Atom} {need : Nat} :
    Gives S x c τ need True (Op.eval .shr (a.eval τ) (b.eval τ) 0) (shiftL S ev a b) := fun M hM => by
  have r1 := hev b ones M hM
  unfold shiftL
  generalize ev b ones M = p at r1
  obtain ⟨A, M1⟩ := p
  dsimp only
  cases e : Nat.beq (A &&& 63 * S.starts) A
  · rw [cond_false]; exact ⟨r1.1, fun _ => unknown_rel h hc⟩
  · rw [cond_true]
    have e6 : Nat.beq (A &&& (2 ^ 6 - 1) * S.starts) A = true := by rw [show (2 ^ 6 - 1) = 63 by rfl]; exact e
    have v := narrow_val h hc (by omega) e6 r1.2
    have l := narrow_lane h hc (by omega) e6
    have r2 := hev a ones M1 r1.1
    generalize ev a ones M1 = q at r2
    obtain ⟨X, M2⟩ := q
    dsimp only
    refine ⟨r2.1, fun _ => ?_⟩
    have s := shrL_rel h hc (a := S.lane A c) (fun t ht => lane_testBit h hc (by rw [h.w]; omega)) r2.2 6 (by omega)
    rw [Nat.mod_eq_of_lt l] at s
    simp only [Op.eval, v, show S.lane A c < 64 from l, if_true]
    exact s.all

theorem otherL_gives {o : Op} {a b d : Atom} {need : Nat} :
    Gives S x c τ need True (Op.eval o (a.eval τ) (b.eval τ) (d.eval τ)) (otherL S ev o a b d) := fun M hM => by
  have r1 := hev a ones M hM
  unfold otherL
  generalize ev a ones M = p at r1
  obtain ⟨X, M1⟩ := p
  dsimp only
  have r2 := hev b ones M1 r1.1
  generalize ev b ones M1 = q at r2
  obtain ⟨Y, M2⟩ := q
  dsimp only
  have r3 := hev d ones M2 r2.1
  generalize ev d ones M2 = q at r3
  obtain ⟨Z, M3⟩ := q
  dsimp only
  exact ⟨r3.1, fun _ => (byLanes_rel h hc r1.2 r2.2 r3.2).all⟩

theorem choiceL_gives {a : Atom} {alts : List Atom} {need : Nat} :
    Gives S x c τ need True ((alts.getD (a.eval τ).toNat (.c 0)).eval τ) (choiceL S ev a alts need) := fun M hM => by
  have r1 := hev a ones M hM
  unfold choiceL
  generalize ev a ones M = p at r1
  obtain ⟨A, M1⟩ := p
  dsimp only
  rw [force_eq]
  generalize (alts.length - 1).log2 + 1 = k
  cases e : (Nat.ble k 64 && Nat.beq (A &&& (2 ^ k - 1) * S.starts) A)
  · rw [cond_false]; exact ⟨r1.1, fun _ => unknown_rel h hc⟩
  · rw [cond_true]
    simp only [Bool.and_eq_true] at e
    have hk : k ≤ 64 := Nat.le_of_ble_eq_true e.1
    have v := narrow_val h hc hk e.2 r1.2
    rw [v]
    exact selL_ok h hc hev need k A alts _ (narrow_lane h hc hk e.2)
      (fun t ht => lane_testBit h hc (by rw [h.w]; omega)) M1 r1.1

end

theorem keep_ok {S x c τ i need} {r : Nat × Memo} {M : Memo} (hm : MemoOk S x c τ r.2) (hr : Rel S x c need r.1 (τ i)) :
    MemoOk S x c τ (keep i need r).2 ∧ Rel S x c need (keep i need r).1 (τ i) := by
  obtain ⟨X, M'⟩ := r
  refine ⟨fun j nd Y e => ?_, hr⟩
  simp only [keep, Trie.get_set] at e
  split at e
  · cases e; subst j; exact hr
  · exact hm j nd Y e

section
variable {S : Shape} {c : Nat} {x : Nat → Bool} {τ : Nat → W} (h : S.Ok) (hc : c < S.n) {ev : Ev}
  (hev : EvOk S x c τ ev)
include h hc hev

theorem keep_gives {i need need'} {g : Memo → Nat × Memo} (hg : Gives S x c τ need' True (τ i) g)
    (hn : need' = need ∨ need' = ones) : Gives S x c τ need True (τ i) (fun M => keep i need' (g M)) := fun M hM => by
  obtain ⟨m, r⟩ := hg M hM
  obtain ⟨m', r'⟩ := keep_ok (M := M) m (r trivial)
  refine ⟨m', fun _ => ?_⟩
  rcases hn with rfl | rfl
  · exact r'
  · exact r'.all

theorem catRel_gives {l : List Slice} {need : Nat} :
    Gives S x c τ need True (catEval τ l) (fun M => catL S ev need l 0 M) := fun M hM => by
  obtain ⟨m, r⟩ := catL_ok h hc hev need l 0 M hM
  refine ⟨m, fun _ i hi => ((r i hi).1.weaken fun n => ⟨by simpa using n, ?_⟩)⟩
  rw [catEval_bit]; simp [hi]

set_option maxRecDepth 20000 in
theorem stmtL_gives {F : Calls} {i need : Nat} {s : Stmt} (hs : s.Sat F τ i) :
    Gives S x c τ need True (τ i) (fun M => stmtL S ev i need M s) := by
  cases s with
  | op o a b d =>
    have e : τ i = Op.eval o (a.eval τ) (b.eval τ) (d.eval τ) := hs
    rw [show (fun M => stmtL S ev i need M (.op o a b d)) = fun M => opL S ev i need M o a b d from rfl]
    cases o
    case mux => rw [e]; exact muxL_gives h hc hev
    case shr => rw [e]; exact shiftL_gives h hc hev
    case or =>
      rw [show Op.eval .or (a.eval τ) (b.eval τ) (d.eval τ) = a.eval τ ||| b.eval τ from rfl] at e
      exact keep_gives (need' := need) h hc hev (by rw [e]; exact both_gives (g := fun u v => u ||| v) h hc hev fun X Y u v => orL_rel h hc) (.inl rfl)
    case xor =>
      rw [show Op.eval .xor (a.eval τ) (b.eval τ) (d.eval τ) = a.eval τ ^^^ b.eval τ from rfl] at e
      exact keep_gives (need' := need) h hc hev (by rw [e]; exact both_gives (g := fun u v => u ^^^ v) h hc hev fun X Y u v => xorL_rel h hc) (.inl rfl)
    case and =>
      rw [show Op.eval .and (a.eval τ) (b.eval τ) (d.eval τ) = a.eval τ &&& b.eval τ from rfl] at e
      exact keep_gives (need' := need) h hc hev (by rw [e]; exact both_gives (g := fun u v => u &&& v) h hc hev fun X Y u v => andL_rel h hc) (.inl rfl)
    case add =>
      rw [show Op.eval .add (a.eval τ) (b.eval τ) (d.eval τ) = a.eval τ + b.eval τ from rfl] at e
      exact keep_gives (need' := ones) h hc hev (by rw [e]; exact both_gives (g := fun u v => u + v) h hc hev fun X Y u v => addL_rel h hc) (.inr rfl)
    case sub =>
      rw [show Op.eval .sub (a.eval τ) (b.eval τ) (d.eval τ) = a.eval τ - b.eval τ from rfl] at e
      exact keep_gives (need' := ones) h hc hev (by rw [e]; exact both_gives (g := fun u v => u - v) h hc hev fun X Y u v => subL_rel h hc) (.inr rfl)
    all_goals exact keep_gives (need' := ones) h hc hev (by rw [e]; exact otherL_gives h hc hev) (.inr rfl)
  | cat l =>
    have e : τ i = catEval τ l := hs
    show Gives S x c τ need True (τ i) (fun M => keep i need (catL S ev need l 0 M))
    exact keep_gives h hc hev (by rw [e]; exact catRel_gives h hc hev) (.inl rfl)
  | sel a alts =>
    have e : τ i = (alts.getD (a.eval τ).toNat (.c 0)).eval τ := hs
    show Gives S x c τ need True (τ i) (fun M => choiceL S ev a alts need M)
    rw [e]; exact choiceL_gives h hc hev
  | app _ _ _ => exact fun M hM => ⟨hM, fun _ => unknown_rel h hc⟩
  | assert _ => exact fun M hM => ⟨hM, fun _ => unknown_rel h hc⟩

end
/-! ## Inputs and nodes -/

theorem minV_whole (i : Nat) : minV (whole (.n i)) = 0 := by simp [minV, Sym.catEval_whole, Atom.eval]
theorem maxV_whole (i : Nat) : maxV (whole (.n i)) = -1 := by simp [maxV, Sym.catEval_whole, Atom.eval]

theorem inLane_lt {K m v kn : Nat} (hk : kn < 2 ^ 64) : inLane K m v kn < 2 ^ (64 * (K + 3)) := by
  unfold inLane
  cases Nat.ble (64 * (m + 1)) (2 ^ K)
  · rw [cond_false]
    have a : v &&& kn < 2 ^ 64 := Nat.and_lt_two_pow _ hk
    have b : (ones ^^^ kn) <<< 64 < 2 ^ 128 := by
      rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rfl]
      exact Nat.mul_lt_mul_of_pos_right (Nat.xor_lt_two_pow (by decide) hk) (by decide)
    exact Nat.lt_of_lt_of_le (Nat.or_lt_two_pow (Nat.lt_trans a (by decide)) b) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [cond_true]; exact pack_lt _

theorem inputL_rel {S : Shape} (h : S.Ok) {c : Nat} (hc : c < S.n) {xs : List W} {bits : List Bits} {vals : Trie Nat}
    (hv : (vals.get c).getD 0 = catNat (xs.getD · 0) (bits.map (·.slice))) (hb : bits.all (fun s => Nat.ble s.len 64) = true)
    (i : Nat) : Rel S (inBit xs) c ones (inputL S bits vals i) (xs.getD i 0) := by
  unfold inputL
  cases bits.any fun s => Nat.beq s.i i
  · rw [cond_false]
    have e : inLane S.K i 0 0 = argLane S.K i (whole (.n i)) := by
      rw [argLane, minV_whole, maxV_whole]; rfl
    have lt : inLane S.K i 0 0 < 2 ^ S.w := by rw [h.w]; exact inLane_lt (by decide)
    refine lane_rel h hc (L := argLane S.K i (whole (.n i))) (fun r hr => ?_) fun j hj =>
      argLane_col (by simp [Arg.val, Sym.catEval_whole, Atom.eval]) hj
    rw [Shape.const, h.const_bit hc lt hr, e]
  · rw [cond_true]
    refine lane_rel h hc (L := argLane S.K i (fixOne i bits ((vals.get c).getD 0) (whole (.n i)))) (fun r hr => ?_)
      fun j hj => argLane_col (by rw [hv]; exact fixOne_val (k := i + 1) hb (by omega)) hj
    rw [testBit_pack hr]; simp [hc]

/-- The function's statements hold of `τ`. -/
theorem tableOf_sat {F : Calls} {τ : Nat → W} : ∀ (l : List Stmt) (k : Nat) (t : Trie Stmt), Sat F τ k l →
    (∀ i s, t.get i = some s → s.Sat F τ i) → ∀ i s, (tableOf l k t).get i = some s → s.Sat F τ i
  | [], _, _, _, ht => ht
  | s :: r, k, t, hs, ht => tableOf_sat r (k + s.width) (t.set k s) hs.2 fun i s' e => by
    rw [Trie.get_set] at e
    split at e
    · cases e; subst i; exact hs.1
    · exact ht i s' e

/-! ## The evaluator -/

section
variable {S : Shape} (h : S.Ok) {c : Nat} (hc : c < S.n) {F : Calls} {xs : List W} {P : Prep} {τ : Nat → W}
  {bits : List Bits} {vals : Trie Nat}
  (hv : (vals.get c).getD 0 = catNat (xs.getD · 0) (bits.map (·.slice))) (hb : bits.all (fun s => Nat.ble s.len 64) = true)
  (ht : ∀ i s, P.stmts.get i = some s → s.Sat F τ i) (hi : ∀ i, i < P.nIn → τ i = xs.getD i 0)
include h hc hv hb ht hi

theorem evL_ok : ∀ d, EvOk S (inBit xs) c τ (evL S P bits vals d)
  | 0 => fun _ _ M hM => ⟨hM, unknown_rel h hc⟩
  | d + 1 => by
    have ih := evL_ok d
    have node : ∀ i need M, MemoOk S (inBit xs) c τ M →
        MemoOk S (inBit xs) c τ (nodeL S P bits vals (evL S P bits vals d) i need M).2 ∧
          Rel S (inBit xs) c need (nodeL S P bits vals (evL S P bits vals d) i need M).1 (τ i) := fun i need M hM => by
      unfold nodeL
      cases e : Nat.blt i P.nIn
      · rw [cond_false]
        cases g : P.stmts.get i with
        | none => exact ⟨hM, unknown_rel h hc⟩
        | some s =>
          dsimp only
          have := stmtL_gives h hc ih (need := need) (ht i s g) M hM
          exact ⟨this.1, this.2 trivial⟩
      · rw [cond_true, force_eq]
        have r := inputL_rel h hc hv hb i
        rw [← hi i (by simpa [Nat.blt_eq] using e)] at r
        obtain ⟨m, r'⟩ := keep_ok (M := M) (r := (inputL S bits vals i, M)) hM r
        exact ⟨m, r'.all⟩
    intro a need M hM
    cases a with
    | c v =>
      show MemoOk S (inBit xs) c τ (stepL S P bits vals (evL S P bits vals d) (.c v) need M).2 ∧
        Rel S (inBit xs) c need (stepL S P bits vals (evL S P bits vals d) (.c v) need M).1 (v)
      rw [stepL.eq_def]; dsimp only; rw [force_eq]
      exact ⟨hM, const_rel h hc⟩
    | n i =>
      show MemoOk S (inBit xs) c τ (stepL S P bits vals (evL S P bits vals d) (.n i) need M).2 ∧
        Rel S (inBit xs) c need (stepL S P bits vals (evL S P bits vals d) (.n i) need M).1 (τ i)
      rw [stepL.eq_def]
      dsimp only
      cases g : M.get i with
      | none => exact node i need M hM
      | some p =>
        obtain ⟨nd, X⟩ := p
        dsimp only
        cases e : Nat.beq (need &&& nd) need
        · simp only [cond_false]
          obtain ⟨m, r⟩ := node i (need ||| nd) M hM
          exact ⟨m, r.mono fun j _ k => by rw [Nat.testBit_or, k]; rfl⟩
        · simp only [cond_true]
          refine ⟨hM, (hM i nd X g).mono fun j _ k => ?_⟩
          have e := Nat.eq_of_beq_eq_true e
          rw [← e, Nat.testBit_and] at k
          simp at k; exact k.2

end

/-- Two lists whose members are related in pairs. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a b l r} : R a b → Pairs R l r → Pairs R (a :: l) (b :: r)

theorem allL_ok {S x c τ} {ev : Ev} (hev : EvOk S x c τ ev) : ∀ (l : List Atom) (M : Memo), MemoOk S x c τ M →
    MemoOk S x c τ (allL ev l M).2 ∧ Pairs (fun X a => Rel S x c ones X (a.eval τ)) (allL ev l M).1 l
  | [], M, hM => ⟨hM, .nil⟩
  | a :: r, M, hM => by
    have r1 := hev a ones M hM
    unfold allL
    generalize ev a ones M = p at r1
    obtain ⟨X, M1⟩ := p
    dsimp only
    have r2 := allL_ok hev r M1 r1.1
    generalize allL ev r M1 = q at r2
    obtain ⟨l, M2⟩ := q
    exact ⟨r2.1, .cons r1.2 r2.2⟩

theorem constsAt_eq {S : Shape} (h : S.Ok) {c : Nat} (hc : c < S.n) {x τ} :
    ∀ {Xs : List Nat} {as : List Atom} {ws : List W}, Pairs (fun X a => Rel S x c ones X (a.eval τ)) Xs as →
      constsAt S c Xs = some ws → ws = as.map (·.eval τ)
  | [], [], ws, .nil, e => by cases e; rfl
  | X :: Xs, a :: as, ws, .cons r rs, e => by
    unfold constsAt at e
    rw [force_eq] at e
    cases k : Nat.blt (S.lane X c) top
    · rw [k, cond_false] at e; cases e
    · rw [k, cond_true] at e
      cases g : constsAt S c Xs with
      | none => rw [g] at e; cases e
      | some t =>
        rw [g] at e
        cases e
        rw [List.map_cons, ← constsAt_eq h hc rs g, lane_const h hc r (by simpa [Nat.blt_eq] using k)]

theorem prep_ok {f : Fn} {P : Prep} (e : prep f = some P) (F : Calls) (xs : List W) :
    (∀ i s, P.stmts.get i = some s → s.Sat F (f.nodes F.fn xs) i) ∧ (∀ i, i < P.nIn → f.nodes F.fn xs i = xs.getD i 0) ∧
      P.nIn = f.nIn ∧ ∀ j, P.out j = f.outs.getD j (.c 0) := by
  unfold prep at e
  cases w : wfBody f.nIn f.body
  · rw [w, cond_false] at e; cases e
  · rw [w, cond_true] at e
    cases e
    refine ⟨tableOf_sat _ _ _ (f.nodes_sat F xs w) (fun i s k => by simp at k), fun i k => f.nodes_in F xs i k, rfl, fun j => ?_⟩
    simp [Prep.out, Trie.get_ofList, List.getD_eq_getElem?_getD]

/-- STATUS: if `constLanes` accepts, the named results of the function pass the test for the value of the named bits. -/
theorem constLanes_sound {f : Fn} {P : Prep} (hp : prep f = some P) {bits : List Bits} {outs : List Nat}
    {T : Nat → List W → Bool} (e : constLanes P bits outs T = true) (F : Calls) (xs : List W) :
    T (catNat (xs.getD · 0) (bits.map (·.slice))) (outs.map ((f.eval F xs).getD · 0)) = true := by
  obtain ⟨ht, hi, -, ho⟩ := prep_ok hp F xs
  unfold constLanes at e
  simp only [Bool.and_eq_true] at e
  obtain ⟨hb, ha⟩ := e
  generalize hc : catNat (xs.getD · 0) (bits.map (·.slice)) = c
  have cl : c < 2 ^ bitsLen bits := hc ▸ catNat_lt _ bits
  have h := Shape.of_ok 0 (2 ^ bitsLen bits)
  have hv : ((Trie.ofList (List.range (2 ^ bitsLen bits))).get c).getD 0 = catNat (xs.getD · 0) (bits.map (·.slice)) := by
    rw [Trie.get_ofList, List.getElem?_range cl, hc]; rfl
  have hev := evL_ok h cl hv hb ht hi depth
  obtain ⟨-, rs⟩ := allL_ok hev (outs.map P.out) .nil (fun _ _ _ k => by simp at k)
  have k := allBelow_spec ha c cl
  rw [Option.any_eq_true] at k
  obtain ⟨ws, g, pw⟩ := k
  rw [constsAt_eq h cl rs g] at pw
  have : outs.map ((f.eval F xs).getD · 0) = (outs.map P.out).map (·.eval (f.nodes F.fn xs)) := by
    simp only [List.map_map]
    exact List.map_congr_left fun j _ => by
      simp only [Function.comp, ho, Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases f.outs[j]? <;> rfl
  rw [this]; exact pw

end NistP.Word.Lanes