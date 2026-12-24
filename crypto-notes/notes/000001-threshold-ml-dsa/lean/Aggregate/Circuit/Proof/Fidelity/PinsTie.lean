import Aggregate.Circuit.Statement.Fidelity.ParameterMeaning
open Aggregate.Circuit Aggregate.Iop.CompileOuter Aggregate.Iop.Fields Aggregate.Iop.Inner.Tables Aggregate.Iop.InnerGame Aggregate.Iop.KeyLists

open Finset

namespace Aggregate.Iop.Fidelity.PinsTie

open Aggregate.Iop.Fidelity.Pins Aggregate.Iop.Fidelity.All Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

theorem mem_classes {x : Row} (h : x ∈ classes) : x = ⟨c8, pins8, tabs8⟩ ∨
    x = ⟨c10, pins10, tabs10⟩ ∨ x = ⟨c12, pins12, tabs12⟩ := by
  simpa [classes] using h

theorem has_all : HasStmt :=
  ⟨rfl, fun _ _ => ⟨fun _ l s _ => ⟨rfl, l.bm, s, rfl⟩, fun _ _ _ s _ _ _ => ⟨rfl, _, s, rfl⟩⟩⟩

def Numbers (x : Row) : Prop :=
  let c := x.c
  let T := x.tabs
  let P := x.pins
  (c.n = P.n ∧ c.queries = P.t ∧ c.capLog = P.capLog ∧ c.lw0 = (276 + np c.n) / 2 ∧
    c.lw1 = (128 + np c.n) / 2 ∧
    c.steps = List.replicate ((22 - c.capLog) / 2) 2 ++ List.replicate ((22 - c.capLog) % 2) 1) ∧
  (17 = P.gW ∧ 21 = P.gR ∧ 13 = P.gSlot ∧ 16 = P.gPhi ∧ c.gReg = P.gReg ∧ 13 = P.gRound) ∧
  (c.g1 = P.g₁.logMsg ∧ 7 = P.g₁.kappa ∧ (∀ a ∈ c.vk ++ 131075 :: c.par, a < 2 ^ 64) ∧ c.vk.length = 7) ∧
  (c.dl = doms.regLeaf P.n ∧ c.dl + 1 = doms.regNode P.n ∧
    min (Nat.log2 P.queries₀ + 1) (P.g₀.logMsg + P.g₀.rate) = 7 ∧
    min (Nat.log2 P.queries₁ + 1) (P.g₁.logMsg + P.g₁.rate) = 7) ∧
  (c.clearAt = (List.range (T.n + 1 + nItems T.n T.nq)).map T.place ∧ c.clearEnd ≤ T.nclear ∧
    ∀ a ∈ T.kw, c.clearEnd ≤ a.1) ∧
  (c.n = T.n ∧ c.hc = T.hc ∧ c.kb = T.KB ∧ c.lr = T.lr ∧ c.le = T.le ∧ c.lc = T.lc ∧ c.we = T.we ∧
    c.wk = T.wk ∧ c.ck = T.ck ∧ c.mc = T.mc ∧ c.lmc = T.lmc ∧ c.mult = T.mult ∧ c.lm = T.lm ∧
    c.mult = T.one ∧ 0 = T.wec ∧ c.wkc = T.wkc ∧ c.gR0 = T.grind) ∧
  (2 ^ (c.cut - 1) < 2 ^ (T.lr - T.lm + 1) + 8 ∧ 2 ^ (T.lr - T.lm + 1) + 8 ≤ 2 ^ c.cut ∧ 1 ≤ c.cut ∧
    2 ^ 13 < T.nclear ∧ T.nclear ≤ 2 ^ 14) ∧
  (c.kw = T.kw ∧ (∀ a ∈ c.kw, a.2.1 < 2 ^ 64 ∧ a.2.2 < 2 ^ 64) ∧ 1 ≤ T.KB) ∧
  c.hc - c.n = P.g₁.logMsg - 1 - P.n ∧ P.lr0 = 7

instance (x : Row) : Decidable (Numbers x) := by unfold Numbers; infer_instance

theorem numbers : ∀ x ∈ classes, Numbers x := by
  intro x h
  rcases mem_classes h with rfl | rfl | rfl <;> decide +kernel

theorem clog_eq {a k : ℕ} (hk : 1 ≤ k) (h1 : 2 ^ (k - 1) < a) (h2 : a ≤ 2 ^ k) : Nat.clog 2 a = k := by
  have a1 := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).2 h2
  have a2 := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).2 h1
  omega

theorem kept_all : ∀ x ∈ classes, ∀ bm s, let M := x.tabs.rm Fields.β bm s
    Pins.kept.map ((Rows.shapeOf M [] []).cols.getD · 0) = M.kept ∧
      ∀ j ∈ Pins.kept, j < (Rows.shapeOf M [] []).cols.length := by
  intro x h bm s
  have : let M := x.tabs.rm Fields.β ∅ 0
      Pins.kept.map ((Rows.shapeOf M [] []).cols.getD · 0) = M.kept ∧
        ∀ j ∈ Pins.kept, j < (Rows.shapeOf M [] []).cols.length := by
    rcases mem_classes h with rfl | rfl | rfl <;> decide +kernel
  exact this

theorem wordOf_word (x : ℕ) : wordOf Fields.β x = word x := by
  rw [wordOf, word, ← Fin.sum_univ_eq_sum_range
    (fun k => if x.testBit k then xK ^ k else 0) 64]
  exact sum_congr rfl fun z _ => by rw [β_apply]

theorem word_pow {z : ℕ} (h : z < 64) : word (2 ^ z) = xK ^ z := by
  rw [word, sum_eq_single z (fun k _ hk => by simp [hk.symm])
    (fun c => absurd (mem_range.2 h) c)]
  simp

theorem pad_lt (c : Cls) (each : Bool) : c.pad each < 16 := Nat.mod_lt _ (by norm_num)

theorem agree_all : AgreeStmt := by
  rintro x hx each S ⟨P, M, ids, l, msg⟩ hS ⟨hP, bm, s, hM⟩
  dsimp only at hP hM
  subst hP hM
  obtain ⟨f, g, o, t, cl, m, lg, kw, pr, l0⟩ := numbers x hx
  have cut : (x.tabs.rm Fields.β bm s).cut = x.c.cut := clog_eq lg.2.2.1 lg.1 lg.2.1
  have lcl : (x.tabs.rm Fields.β bm s).lclear = 14 := by
    have : Nat.clog 2 x.tabs.nclear = 14 := clog_eq (by norm_num) lg.2.2.2.1 lg.2.2.2.2
    change max 3 (Nat.clog 2 x.tabs.nclear) = 14
    rw [this]; rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ := m
  refine ⟨⟨⟨f.1, f.2.1, f.2.2.1, rfl, f.2.2.2⟩, g, ⟨rfl, o.1, o.2.1, rfl, o.2.2.1, ?_⟩,
    ⟨rfl, t.1, t.2.1, by norm_num [Cls.top], ?_⟩, ⟨cl.1, cl.2.1, ?_⟩, m6, m11, m13, ?_, ?_, rfl, hS⟩,
    ⟨⟨m17, m4, rfl, pr⟩, kept_all x hx bm s⟩, ?_, ⟨m1, f.1, l0⟩, fun R _ _ X hw => ⟨fun b => ?_, ?_, ?_, kw.2.2, ?_⟩⟩
  · have := pad_lt x.c each
    simp only [Cls.top, o.2.2.2, Cls.par, List.length_cons, List.length_nil]; omega
  · have a := t.2.2.1
    have b := t.2.2.2
    rw [Nat.log2_eq_log_two] at a b
    simp [Ran.sizes, trees, proofTree, Pins.c₀, Pins.c₁, Cls.top, a, b, f.2.2.1]
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact cl.2.2 y hy
  · change x.c.lm + x.c.cut = x.tabs.lm + _
    rw [cut, m13]
  · change 3 + x.c.le + 2 = 3 + x.tabs.le + 2
    rw [m5]
  · simp only [Rows.shapeOf, cut, lcl]
    simp only [Cls.rows, Tabs.rm, ← m1, ← m2, ← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10, ← m11,
      ← m12, ← m13, ← m14, ← m15, ← m16]
  · rw [hw _ (Nat.pow_lt_pow_right (by norm_num) b.2), word_pow b.2]; exact β_apply b
  · simp only [Cls.rows, Tabs.rm, ← kw.1, List.map_map]
    exact List.map_congr_left fun a ha => by simp [hw _ (kw.2.1 a ha).1, wordOf_word]
  · simp only [Cls.rows, Tabs.rm, ← kw.1, List.map_map]
    exact List.map_congr_left fun a ha => by simp [hw _ (kw.2.1 a ha).2, wordOf_word]
  · rw [lcl]; norm_num

theorem class_all : ClassStmt := by
  intro x h each S
  rcases mem_classes h with rfl | rfl | rfl <;> cases each <;>
    exact ⟨⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => by first | exact absurd h (by decide) | rfl, by decide, ⟨by decide +kernel, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem apart_all : ApartStmt := by
  refine ⟨⟨by decide, ?_⟩, fun x hx x' hx' w h h' => ?_⟩
  · rintro a (rfl | rfl | ⟨n, rfl | rfl⟩) <;> simp only [doms] <;> omega
  · have head : ∀ y ∈ classes, (y.cls true).before.map word <+: w →
        w.head? = some (word (y.c.vk.headD 0)) := by
      rintro y hy ⟨t, rfl⟩
      rcases mem_classes hy with rfl | rfl | rfl <;> rfl
    have e := Option.some.inj ((head x hx h).symm.trans (head x' hx' h'))
    rcases mem_classes hx with rfl | rfl | rfl <;> rcases mem_classes hx' with rfl | rfl | rfl <;>
      first | rfl | exact absurd (word_injOn (by decide) (by decide) e) (by decide)

def ByteOk (table : List (ℕ × ℕ × ℕ × ℕ)) (each : Bool) (b : ℕ) : Prop :=
  match table.lookup b, circuitOf b with
  | some t, some (e, y) =>
    let P := (pins.find? fun p => p.byte = b).getD ⟨0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩
    e = each ∧ (pins.find? fun p => p.byte = b).isSome ∧ y.S.mu = P.MU ∧ y.S.m = P.M ∧ y.S.lty = P.lty ∧
      y.S.lty = 4 ∧ y.cz = cz ⟨t.1, t.2.1⟩ ∧ y.c.n = t.2.1 ∧ y.c.n + 2 ≤ y.cz ∧ y.cz ≤ y.S.mu ∧
      18 ≤ y.S.m ∧ y.height = t.1 - t.2.1 ∧ y.k = t.2.2 ∧ y.payload = 36 + 4 * (P.MU + P.M + 6)
  | some _, none => False
  | none, some (e, _) => e ≠ each
  | none, none => True

instance (table each b) : Decidable (ByteOk table each b) := by
  unfold ByteOk; split <;> infer_instance

theorem circuit_mem {b e y} (h : circuitOf b = some (e, y)) : ∃ x ∈ classes, y.c = x.c := by
  have hy : y ∈ circuits := by
    unfold circuitOf at h
    dsimp only at h
    split at h
    · next z hz => cases h; exact (List.of_mem_zip (List.mem_of_find?_eq_some hz)).2
    · next z _ hz => cases h; exact (List.of_mem_zip (List.mem_of_find?_eq_some hz)).2
    · cases h
  simp only [circuits, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [classes]

theorem of_byteOk {Nw : ℕ} (X : KeyLists.Form Nw) (each : Bool) (b : Compile.Cls)
    (h : ByteOk X.table each b.val) :
    (X.table.lookup b.val ≠ none ↔ ∃ y, circuitOf b.val = some (each, y)) ∧
    ∀ y, circuitOf b.val = some (each, y) → Meets X b y ∧
      y.dims = ⟨(X.shape b).lc - (X.shape b).ln, 2 ^ (X.shape b).ln / 64, X.k b, y.c.coms,
        36 + 4 * nv b, y.c.descPre⟩ := by
  unfold ByteOk at h
  split at h
  · next t e y ht hy =>
    obtain ⟨rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    refine ⟨⟨fun _ => ⟨y, hy⟩, fun _ => by simp [ht]⟩, fun y' hy' => ?_⟩
    obtain rfl : y = y' := by simpa [hy] using hy'
    have sh : X.shape b = ⟨t.1, t.2.1⟩ := by simp [Form.shape, ht]
    have k : X.k b = t.2.2 := by simp [Form.k, ht]
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h0
    have e : pinOf b = P := by simp [pinOf, hP]
    rw [hP, Option.getD_some] at h1 h2 h3 h12
    refine ⟨⟨e ▸ List.mem_of_find?_eq_some hP, e ▸ by simpa using List.find?_some hP, ?_, h4, sh ▸ h5,
      sh ▸ h6, circuit_mem hy, h7, h8, h9⟩, ?_⟩
    · rw [e, ← h1, ← h2, ← h3]
    · rw [Circuit.dims, sh, k, nv, e, h10, h11, h12, h6]
  · exact h.elim
  · next e y ht hy => exact ⟨by simp [ht, hy, h], fun y' hy' => absurd (by simp_all) h⟩
  · next ht hy => simp [ht, hy]

theorem circuit_all : CircuitStmt := by
  intro Nw F b
  have w := of_byteOk (KeyLists.wide F) false b ((by
    simp only [KeyLists.wide]; decide +kernel : ∀ b : Fin 256, ByteOk (KeyLists.wide F).table false b.val) b)
  have e := of_byteOk (KeyLists.each F) true b ((by
    simp only [KeyLists.each]; decide +kernel : ∀ b : Fin 256, ByteOk (KeyLists.each F).table true b.val) b)
  refine ⟨w.1, e.1, fun y hy => ⟨(w.2 y hy).1, fun Z h1 h2 => ?_⟩, fun y hy => ⟨(e.2 y hy).1, ?_⟩⟩
  · rw [(w.2 y hy).2, FidelityBridge.dims, h1, h2]
  · rw [(e.2 y hy).2, dimsOf]

end Aggregate.Iop.Fidelity.PinsTie
