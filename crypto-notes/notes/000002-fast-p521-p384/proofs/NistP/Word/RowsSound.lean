import NistP.Word.Rows
import NistP.Word.NormSound
/-! # Soundness of the checker of rows -/
namespace NistP.Word.Rows
open Isa Isa.Sym

variable {F : Calls}

def Holds (F : Calls) (T : Trie Stmt) (τ : Nat → W) : Prop := ∀ j s, T.get j = some s → s.Sat (total F) τ j

theorem stmtTrie_sat {σ} : ∀ (l : List Stmt) (i : Nat) (t : Trie Stmt), Sat (total F) σ i l → Holds F t σ →
    Holds F (stmtTrie l i t) σ
  | [], _, _, _, h => h
  | s :: r, i, t, hs, h => stmtTrie_sat r _ _ hs.2 fun x s' e => by
    rw [Trie.get_set] at e
    split at e
    · cases e; subst x; exact hs.1
    · exact h x s' e

theorem holds_of_wf {f : Fn} (w : wfBody f.nIn f.body = true) (x : List W) :
    Holds F (stmtTrie f.body f.nIn .nil) (f.nodes F.fn x) :=
  stmtTrie_sat _ _ _ (Fn.nodes_sat (total F) f x w) fun _ _ h => by simp at h

theorem symOrder_sound (T : Trie Stmt) : ∀ (l : List Nat) (e : SEnv) (b : Bld),
    b.le (symOrder T l e b).2 ∧ ∀ σ τ, (symOrder T l e b).2.Holds (total F) σ → e.Rel σ τ → Holds F T τ →
      (symOrder T l e b).1.Rel σ τ
  | [], _, b => ⟨b.le_refl, fun _ _ _ he _ => he⟩
  | j :: r, e, b => by
    unfold symOrder
    split
    · rename_i s hs
      obtain ⟨l0, s0⟩ := symStmt_sound (kb := false) (keepCall_ok (total F)) s j e b
      obtain ⟨l1, s1⟩ := symOrder_sound T r (symStmt false keepCall s j e b).1 (symStmt false keepCall s j e b).2
      exact ⟨Bld.le_trans l0 l1, fun σ τ hb he hT => s1 σ τ hb (s0 σ τ (hb.mono l1) he (hT j s hs)) hT⟩
    · exact symOrder_sound T r e b

theorem seedEnv_rel {σ τ} : ∀ (l : List (Nat × Nat)) (e : SEnv), e.Rel σ τ → (∀ p ∈ l, τ p.1 = σ p.2) → (seedEnv l e).Rel σ τ
  | [], _, h, _ => h
  | p :: r, _, h, hl => seedEnv_rel r _ (h.set (hl p (List.mem_cons_self ..))) fun q hq => hl q (List.mem_cons_of_mem _ hq)

theorem part_sound {T order seeds k outs h τ} (e : part T order seeds k outs = some h) (hT : Holds F T τ) (y : List W)
    (hs : ∀ p ∈ seeds, τ p.1 = y.getD p.2 0) : h.nIn = k ∧ h.eval F y = outs.map (·.eval τ) := by
  unfold part at e
  dsimp only at e
  split at e
  · cases e
  rename_i o b h1
  cases c : finish b && seeds.all (fun p => Nat.blt p.2 k) <;> rw [c] at e <;> cases e
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at c
  obtain ⟨l1, s1⟩ := symOrder_sound (F := F) T order (seedEnv seeds .nil) (Bld.init k)
  obtain ⟨l2, -, -⟩ := toAtoms_sound h1
  have base : b.base = k := l2.1.trans l1.1
  have hb := finish_holds (F := F) c.1 o y
  rw [base] at hb
  refine ⟨rfl, toAtoms_vals h1 hb (by simp) (Vals.map (s1 _ _ (hb.mono l2) (seedEnv_rel _ _ (fun i v h => by simp at h) ?_) hT) outs)⟩
  intro p hp
  rw [hs p hp, Fn.nodes_in F ⟨k, b.body, o⟩ y _ (c.2 p hp)]

theorem constOuts_eval (σ : Nat → W) : ∀ {l vs}, constOuts l = some vs → l.map (·.eval σ) = vs
  | [], _, e => by cases e; rfl
  | .c v :: r, _, e => by
    simp only [constOuts, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, rfl⟩ := e
    rw [List.map_cons, constOuts_eval σ ha]; rfl
  | .n _ :: _, _, e => by cases e

theorem constsAt_sound {g args cv} (e : constsAt g args = some cv) (x : List W) : g.eval F (args.map (·.val x)) = cv := by
  unfold constsAt at e
  dsimp only at e
  split at e
  · cases e
  rename_i outs b h1
  cases c : finish b && args.all (·.lt g.nIn) && Nat.beq outs.length g.outs.length <;> rw [c] at e
  · cases e
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq] at c
  obtain ⟨l1, s1⟩ := symFn_sound (kb := true) (keepCall_ok (total F)) g [] (args.map ofSlices) (Bld.init g.nIn)
  obtain ⟨l2, len, _⟩ := toAtoms_sound h1
  have base : b.base = g.nIn := l2.1.trans l1.1
  have hb := finish_holds (F := F) c.1.1 outs x
  rw [base] at hb
  exact (toAtoms_vals h1 hb (by simp [Fn.eval, ← len, c.2]) (s1 _ _ (hb.mono l2) (args_vals c.1.2 x))).symm.trans
    (constOuts_eval _ e)

theorem val_const (x : List W) (v : W) : Arg.val x (whole (.c v)) = v := by simp [Arg.val, catEval_whole, Atom.eval]

theorem val_input (x : List W) (j : Nat) : Arg.val x (whole (.n j)) = x.getD j 0 := by simp [Arg.val, catEval_whole, Atom.eval]

theorem consts_val (x cv : List W) : (cv.map fun v => whole (.c v)).map (Arg.val x) = cv := by
  simp [Function.comp_def, val_const]

/-- The first `n` inputs, then the results of the head. -/
def ext (n : Nat) (x cv : List W) : List W := (List.range n).map (x.getD · 0) ++ cv

theorem idArgs_val (n : Nat) (x : List W) : (idArgs n).map (Arg.val x) = (List.range n).map (x.getD · 0) := by
  simp [idArgs, Function.comp_def, val_input]

theorem ext_low {n j : Nat} (x cv : List W) (h : j < n) : (ext n x cv).getD j 0 = x.getD j 0 := by
  simp [ext, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

theorem ext_high (n j : Nat) (x cv : List W) : (ext n x cv).getD (n + j) 0 = cv.getD j 0 := by
  simp [ext, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem eval_ext {g : Fn} {n} (h : g.nIn ≤ n) (x cv : List W) : g.eval F (ext n x cv) = g.eval F x := by
  have : (List.range g.nIn).map ((ext n x cv).getD · 0) = (List.range g.nIn).map (x.getD · 0) :=
    List.map_congr_left fun i hi => ext_low x cv (by have := List.mem_range.1 hi; omega)
  simp only [Fn.eval, Fn.nodes, this]

theorem formArgs_val (first : Nat) (y : List W) : ∀ (cv : List W) (m j : Nat), (∀ i, y.getD (j + i) 0 = cv.getD i 0) →
    (formArgs (someOf first cv m) j).map (Arg.val y) = cv
  | [], _, _, _ => rfl
  | v :: r, m, j, h => by
    have ih := formArgs_val first y r (m + 1) (j + 1) fun i => by rw [Nat.add_assoc, Nat.add_comm 1 i, h]; rfl
    have h0 : y.getD j 0 = v := h 0
    cases c : first.testBit m <;> simp only [someOf, c, cond, formArgs, List.map_cons, ih, val_const, val_input, h0]

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], e => by cases e
  | (k, v) :: r, e => by
    simp only [List.lookup] at e
    split at e
    · rename_i c; cases e; rw [eq_of_beq c]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem e)

/-- All entries of the buckets have the property. -/
def All {α} (t : Trie (List α)) (P : α → Prop) : Prop := ∀ k l, t.get k = some l → ∀ e ∈ l, P e

theorem All.bucket {α} {t : Trie (List α)} {P} (h : All t P) (k : Nat) : ∀ e ∈ (t.get k).getD [], P e := by
  cases c : t.get k with
  | none => intro e he; cases he
  | some l => exact h k l c

theorem All.add {α} {t : Trie (List α)} {P} (h : All t P) (k : Nat) {a} (ha : P a) : All (t.set k (a :: (t.get k).getD [])) P := by
  intro j l e
  rw [Trie.get_set] at e
  split at e
  · cases e
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact h.bucket k b hb
  · exact h j l e

theorem All.nil {α} {P : α → Prop} : All .nil P := fun _ _ h => by simp at h

def Tail.Good (F : Calls) (n : Nat) (C : Tail) : Prop :=
  (∀ e ∈ C.forms, ∀ y, e.2.eval F y = C.fn.eval F ((idArgs n ++ formArgs e.1 n).map (Arg.val y))) ∧
  All C.done fun e => ∀ x, C.fn.eval F (ext n x e.1) = e.2.eval F x

theorem Tail.form_sound {n key h} {C C' : Tail} (g : C.Good F n) (e : C.form n key = some (C', h)) :
    C'.Good F n ∧ C'.fn = C.fn ∧ C'.done = C.done ∧ ∀ y, h.eval F y = C.fn.eval F ((idArgs n ++ formArgs key n).map (Arg.val y)) := by
  unfold Tail.form at e
  split at e
  · rename_i h' c; cases e; exact ⟨g, rfl, rfl, g.1 _ (lookup_mem c)⟩
  split at e
  · cases e
  rename_i h1 e1
  split at e
  · cases e
  rename_i h2 e2
  cases e
  have k : ∀ y, h.eval F y = C.fn.eval F ((idArgs n ++ formArgs key n).map (Arg.val y)) := fun y => by
    rw [flatten_sound (Inlines.nil F) e2, normAt_sound (Inlines.nil F) e1]
  refine ⟨⟨fun a ha => ?_, g.2⟩, rfl, rfl, k⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · exact k
  · exact g.1 a ha

theorem Tail.case_sound {n cv g} {C C' : Tail} (gd : C.Good F n) (e : C.case n cv g = some C') :
    C'.Good F n ∧ C'.fn = C.fn ∧ ∀ x, C.fn.eval F (ext n x cv) = g.eval F x := by
  unfold Tail.case at e
  dsimp only at e
  split at e
  · rename_i g' c
    cases q : g' == g <;> rw [q] at e <;> cases e
    exact ⟨gd, rfl, eq_of_beq q ▸ gd.2.bucket _ _ (lookup_mem c)⟩
  split at e
  · cases e
  rename_i C1 h e1
  obtain ⟨g1, f1, d1, k⟩ := Tail.form_sound gd e1
  cases q : Nat.ble g.nIn n && sameAt true .nil 0 h g [] [] n (idArgs n ++ cv.map fun v => whole (.c v)) <;> rw [q] at e <;> cases e
  simp only [Bool.and_eq_true, Nat.ble_eq] at q
  have key : ∀ x, C.fn.eval F (ext n x cv) = g.eval F x := fun x => by
    have a := sameAt_sound (Inlines.nil F) q.2 x
    rw [show (fun a : Arg => a.val x) = Arg.val x from rfl, List.map_append, idArgs_val, consts_val] at a
    change h.eval F (ext n x cv) = g.eval F (ext n x cv) at a
    rw [k, List.map_append, idArgs_val, formArgs_val _ _ cv 0 n fun i => ext_high n i x cv,
      List.map_congr_left fun i hi => ext_low x cv (List.mem_range.1 hi), eval_ext q.1] at a
    exact a
  refine ⟨⟨g1.1, ?_⟩, f1, key⟩
  have := g1.2.add (hashW cv 0) (a := (cv, g)) (f1 ▸ key)
  rwa [d1] at this ⊢

theorem takeTail_good {n f} : ∀ {Cs : List Tail}, (∀ C ∈ Cs, C.Good F n) →
    (takeTail n f Cs).1.Good F n ∧ (takeTail n f Cs).1.fn = f ∧ ∀ C ∈ (takeTail n f Cs).2, C.Good F n
  | [], _ => ⟨⟨fun _ h => (nomatch h), All.nil⟩, rfl, fun _ h => nomatch h⟩
  | C :: r, h => by
    have hr := fun D hD => h D (List.mem_cons_of_mem _ hD)
    unfold takeTail
    cases c : C.fn == f
    · obtain ⟨a, b, d⟩ := takeTail_good (f := f) hr
      refine ⟨a, b, fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · exact h _ (List.mem_cons_self ..)
      · exact d D hD
    · exact ⟨h _ (List.mem_cons_self ..), eq_of_beq c, hr⟩

def Middle.Good (F : Calls) (M : Middle) : Prop := All M.done fun e => M.fn.eval F e.1 = e.2

theorem Middle.at_sound {M M' : Middle} {lv cv} (g : M.Good F) (e : M.at lv = some (M', cv)) :
    M'.Good F ∧ M'.fn = M.fn ∧ M.fn.eval F lv = cv := by
  unfold Middle.at at e
  dsimp only at e
  split at e
  · rename_i c h; cases e; exact ⟨g, rfl, g.bucket _ _ (lookup_mem h)⟩
  split at e
  · cases e
  rename_i c h
  cases e
  have k := constsAt_sound (F := F) h []
  rw [show (fun a : Arg => a.val []) = Arg.val [] from rfl, consts_val] at k
  exact ⟨All.add g _ k, rfl, k⟩

theorem takeMiddle_good {f} : ∀ {Ms : List Middle}, (∀ M ∈ Ms, M.Good F) →
    (takeMiddle f Ms).1.Good F ∧ (takeMiddle f Ms).1.fn = f ∧ ∀ M ∈ (takeMiddle f Ms).2, M.Good F
  | [], _ => ⟨All.nil, rfl, fun _ h => nomatch h⟩
  | C :: r, h => by
    have hr := fun D hD => h D (List.mem_cons_of_mem _ hD)
    unfold takeMiddle
    cases c : C.fn == f
    · obtain ⟨a, b, d⟩ := takeMiddle_good (f := f) hr
      refine ⟨a, b, fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · exact h _ (List.mem_cons_self ..)
      · exact d D hD
    · exact ⟨h _ (List.mem_cons_self ..), eq_of_beq c, hr⟩

theorem grouped_flatten : ∀ l : List Bits, (grouped l).flatten = l
  | a :: b :: r => by
    unfold grouped
    cases Nat.blt 1 a.len && Nat.ble (a.len + b.len) 8
    · simp [grouped_flatten (b :: r)]
    · simp [grouped_flatten r]
  | [_] => rfl
  | [] => rfl

theorem catNat_bits (σ : Nat → W) (b : List Bits) : ∀ a : List Bits,
    catNat σ ((a ++ b).map (·.slice)) = catNat σ (a.map (·.slice)) + 2 ^ bitsLen a * catNat σ (b.map (·.slice))
  | [] => by simp [bitsLen, catNat]
  | s :: r => by
    simp only [List.cons_append, List.map_cons, catNat, catNat_bits σ b r, bitsLen, Nat.pow_add, Nat.mul_add, Nat.mul_assoc,
      Nat.add_assoc]
    rfl

theorem diag_mem {n : Nat} {p : Nat × Nat} (h : p ∈ diag n) : p.1 = p.2 ∧ p.1 < n := by
  simp only [diag, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨rfl, hj⟩

theorem fix_idArgs (x : List W) (bits : List Bits) (g : Fn) (h : bits.all (fun s => Nat.ble s.len 64) = true) :
    g.eval F ((fixBits bits (catNat (x.getD · 0) (bits.map (·.slice))) (idArgs g.nIn)).map (·.val x)) = g.eval F x := by
  rw [fixBits_val x bits _ h, eval_idArgs]
  intro i l hl
  simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp [val_input]

theorem leafParts_sound {T n fuel lab cuts ρ} {x : List W} (hT : Holds F T ρ) (hx : ∀ j < n, ρ j = x.getD j 0) :
    ∀ {gs k vals ts ls lv}, leafParts T n fuel lab cuts gs k vals = some (ts, ls) →
      leafVals ts (catNat (x.getD · 0) (gs.flatten.map (·.slice))) = some lv → lv = ls.map ρ
  | [], _, _, _, _, _, e, h => by cases e; cases h; rfl
  | grp :: r, k, vals, ts, ls, lv, e, h => by
    unfold leafParts at e
    dsimp only at e
    split at e
    case h_2 => cases e
    rename_i lf ts' rest e1 e2
    cases c : grp.all fun s => Nat.ble s.len 64 <;> rw [c] at e <;> cases e
    unfold leafVals at h
    have lt := catNat_lt (x.getD · 0) grp
    rw [List.flatten_cons, catNat_bits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, Nat.zero_add] at h
    split at h
    case h_2 => cases h
    rename_i a b ha hb
    cases h
    have m := lookup_mem ha
    simp only [leafTable, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at m
    obtain ⟨v, -, w, hw, rfl, rfl⟩ := m
    have p := (part_sound e1 hT x fun p hp => by rw [← (diag_mem hp).1]; exact hx _ (diag_mem hp).2).2
    rw [List.map_append, ← leafParts_sound hT hx e2 hb, ← constsAt_sound (F := F) hw x, fix_idArgs x grp lf c, p, List.map_map]
    rfl

theorem cases_sound {n ts g} : ∀ {vals : List Nat} {M C M' C'}, M.Good F → C.Good F n → cases n ts g vals M C = some (M', C') →
    M'.Good F ∧ C'.Good F n ∧ ∀ v ∈ vals, ∃ lv, leafVals ts v = some lv ∧
      ∀ x, C.fn.eval F (ext n x (M.fn.eval F lv)) = (g v).eval F x
  | [], _, _, _, _, a, b, e => by cases e; exact ⟨a, b, fun _ h => nomatch h⟩
  | v :: r, M, C, M', C', a, b, e => by
    unfold cases at e
    split at e
    · cases e
    rename_i M1 cv e1
    split at e
    · cases e
    rename_i C1 e2
    obtain ⟨lv, h1, h2⟩ := Option.bind_eq_some_iff.1 e1
    obtain ⟨a1, a2, a3⟩ := Middle.at_sound a h2
    obtain ⟨b1, b2, b3⟩ := Tail.case_sound b e2
    obtain ⟨c1, c2, c3⟩ := cases_sound a1 b1 e
    refine ⟨c1, c2, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨lv, h1, a3 ▸ b3⟩
    · exact a2 ▸ b2 ▸ c3 u hu

theorem zipIdx_seed {l : List Nat} {k : Nat} {p : Nat × Nat} (h : p ∈ l.zipIdx k) (τ : Nat → W) :
    ∃ i, p.2 = k + i ∧ τ p.1 = (l.map τ).getD i 0 := by
  obtain ⟨a, j⟩ := p
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
  refine ⟨j - k, by simp only; omega, ?_⟩
  simp [List.getD_eq_getElem?_getD, h3, show j - k < l.length by omega]

theorem cutHead_sound {head : Fn} {bits vals ts mid lv} (e : cutHead head bits vals = some (ts, mid)) (x : List W)
    (h : leafVals ts (catNat (x.getD · 0) (bits.map (·.slice))) = some lv) : mid.eval F lv = head.eval F x := by
  unfold cutHead at e
  dsimp only at e
  split at e
  · cases e
  rename_i ts' ls e1
  split at e
  · cases e
  rename_i mid' e2
  cases w : wfBody head.nIn head.body <;> rw [w] at e <;> cases e
  have hT := holds_of_wf (F := F) w x
  rw [← grouped_flatten bits] at h
  rw [leafParts_sound hT (fun j hj => Fn.nodes_in F head x j hj) e1 h]
  refine (part_sound e2 hT _ fun p hp => ?_).2
  obtain ⟨i, h1, h2⟩ := zipIdx_seed hp (head.nodes F.fn x)
  rw [h1, h2, Nat.zero_add]

theorem rowBy_sound {f : Fn} {heads lo fuel outs bits vals g Ms Cs r} (w : wfBody f.nIn f.body = true)
    (a : ∀ M ∈ Ms, M.Good F) (b : ∀ C ∈ Cs, C.Good F f.nIn)
    (e : rowBy f (stmtTrie f.body f.nIn .nil) heads lo fuel outs bits vals g Ms Cs = some r) :
    (∀ M ∈ r.1, M.Good F) ∧ (∀ C ∈ r.2, C.Good F f.nIn) ∧ ∀ x : List W, catNat (x.getD · 0) (bits.map (·.slice)) ∈ vals →
      outs.map ((f.eval F x).getD · 0) = (g (catNat (x.getD · 0) (bits.map (·.slice)))).eval F x := by
  unfold rowBy at e
  dsimp only at e
  split at e
  case h_2 => cases e
  rename_i tail head e1 e2
  split at e
  · cases e
  rename_i ts mid e3
  cases c : Nat.ble lo f.nIn <;> rw [c] at e
  · cases e
  obtain ⟨⟨M', C'⟩, e4, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a1, a2, a3⟩ := takeMiddle_good (f := mid) a
  obtain ⟨b1, b2, b3⟩ := takeTail_good (f := tail) b
  obtain ⟨c1, c2, c3⟩ := cases_sound a1 b1 e4
  refine ⟨fun M hM => ?_, fun C hC => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.1 hM with rfl | hM
    · exact c1
    · exact a3 M hM
  · rcases List.mem_cons.1 hC with rfl | hC
    · exact c2
    · exact b3 C hC
  obtain ⟨lv, h1, h2⟩ := c3 _ hx
  have hT := holds_of_wf (F := F) w x
  have lo' := Nat.le_of_ble_eq_true c
  have p2 := (part_sound e2 hT x fun p hp => by
    rw [← (diag_mem hp).1]; exact Fn.nodes_in F f x _ (by have := (diag_mem hp).2; omega)).2
  rw [← h2 x, a2, b2, cutHead_sound e3 x h1, p2, ← pick_eval, List.map_map]
  refine (part_sound e1 hT _ fun p hp => ?_).2.symm
  rcases List.mem_append.1 hp with hp | hp
  · rw [← (diag_mem hp).1, ext_low _ _ (diag_mem hp).2]; exact Fn.nodes_in F f x _ (diag_mem hp).2
  · obtain ⟨i, h1, h2⟩ := zipIdx_seed hp (f.nodes F.fn x)
    rw [h1, h2, ext_high]; rfl

theorem rowsFrom_sound {f : Fn} {heads lo fuel outs bits vals g} (w : wfBody f.nIn f.body = true) : ∀ {n Ms Cs},
    (∀ M ∈ Ms, M.Good F) → (∀ C ∈ Cs, C.Good F f.nIn) →
    rowsFrom f (stmtTrie f.body f.nIn .nil) heads lo fuel outs bits vals g n Ms Cs = true →
    ∀ i < n, ∀ x : List W, catNat (x.getD · 0) ((bits i).map (·.slice)) ∈ vals i →
      (outs i).map ((f.eval F x).getD · 0) = (g i (catNat (x.getD · 0) ((bits i).map (·.slice)))).eval F x
  | 0, _, _, _, _, _, _, h => nomatch h
  | n + 1, Ms, Cs, a, b, e, i, hi => by
    unfold rowsFrom at e
    split at e
    · cases e
    rename_i r e1
    obtain ⟨a1, b1, k⟩ := rowBy_sound w a b e1
    by_cases c : i = n
    · subst c; exact k
    · exact rowsFrom_sound w a1 b1 e i (by omega)

theorem rowsBy_sound {f : Fn} {lo n outs bits vals g} (e : rowsBy f lo n outs bits vals g = true) (x : List W) (i : Nat)
    (hi : i < n) (hv : catNat (x.getD · 0) ((bits i).map (·.slice)) ∈ vals i) :
    (outs i).map ((f.eval F x).getD · 0) = (g i (catNat (x.getD · 0) ((bits i).map (·.slice)))).eval F x := by
  simp only [rowsBy, Bool.and_eq_true] at e
  exact rowsFrom_sound (Ms := []) (Cs := []) e.1 (fun _ h => nomatch h) (fun _ h => nomatch h) e.2 i hi x hv

end NistP.Word.Rows
