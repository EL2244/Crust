import Proof.Sample.Ball.SoundBase
/-! # From the checks of the three cuts to the statement -/
namespace PQ.Sample.Ball
open Isa Isa.Core X86 Sym PQ.Math.Dsa
variable {env : Env} {p : Program} {g : Call} {entry : Nat} {s0 s s' : State} {r : Regs} {w : At} {σ : Nat → W}

def byteAt (r : Regs) (s : State) (n : Nat) : Nat := ((s.reg (r.places.getD (n / 8) 0)).toNat >>> (8 * (n % 8))) % 2 ^ 8

/-- The registers that are preserved. -/
structure Carry (g : Call) (r : Regs) (s0 s : State) : Prop where
  eight : r.places.length = 8
  out : s.reg r.out = g.out s0
  sp : s.reg r.sp = s0.reg g.sig.sp
  signs : s.reg r.signs = if r.pointer then g.inp s0 else s0.mem.word (g.inp s0) 8 0
  link : g.a64 = true → s.reg A64.link = g.back s0

structure Terms (tau i : Nat) (q : List Nat) (v : Nat → Nat) : Prop where
  step : i + tau = 256 + q.length
  below : ∀ t ∈ q, t < i
  drawn : ∀ n t, q[n]? = some t → v n = t
  next : q.length < tau → v q.length = 255 ∨ v q.length = i
  later : ∀ n, q.length < n → n < tau → v n = 255

structure Turn (env : Env) (g : Call) (r : Regs) (s0 : State) (c : Cut) (pos i : Nat) (q : List Nat) (s : State) : Prop where
  at_ : Stands env g s0 c s
  carry : Carry g r s0 s
  ptr : s.reg r.ptr = g.inp s0 + BitVec.ofNat 64 pos
  stop : s.reg r.stop = g.inp s0 + BitVec.ofNat 64 g.len
  step : s.reg r.step = BitVec.ofNat 64 i
  le : pos ≤ g.len
  walk : ((g.bytes s0).drop pos).foldl ballStep (i, q) = ballWalk g.tau (g.bytes s0)
  terms : Terms g.tau i q (byteAt r s)

theorem Terms.turn {tau i q v v'} (h : Terms tau i q v) (hi : i < 256) (ht : tau ≤ 256) (b : Byte)
    (e : ∀ n, n < tau → v' n = if v n = min b.toNat i then i else if 256 - tau + n = i then min b.toNat i else v n) :
    Terms tau (ballStep (i, q) b).1 (ballStep (i, q) b).2 v' := by
  have st := h.step
  have hq : q.length < tau := by omega
  have nx := h.next hq
  by_cases c : b.toNat ≤ i
  · simp only [ballStep, hi, c, and_self, ite_true]
    rw [Nat.min_eq_left c] at e
    refine ⟨by simp; omega, fun t ht => ?_, fun n t hn => ?_, fun k => ?_, fun n h1 h2 => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        have := h.below u hu; split <;> omega
      · rw [List.mem_singleton.1 ht]; omega
    · by_cases k : n < q.length
      · rw [List.getElem?_append_left (by simpa using k), List.getElem?_map, List.getElem?_eq_getElem k] at hn
        cases hn
        rw [e n (by omega), h.drawn n _ (List.getElem?_eq_getElem k), ite_eq_right (c := 256 - tau + n = i) (by omega)]
      · have := (List.getElem?_eq_some_iff.1 hn).1
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        obtain rfl : n = q.length := by omega
        rw [List.getElem?_append_right (by simp)] at hn
        simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hn
        rw [e _ hq, ← hn, ite_eq_left (c := 256 - tau + q.length = i) (by omega)]
        split <;> omega
    · simp only [List.length_append, List.length_map, List.length_singleton] at k ⊢
      rw [e _ k, h.later _ (by omega) k, ite_eq_right (c := 256 - tau + (q.length + 1) = i) (by omega)]
      split <;> omega
    · simp only [List.length_append, List.length_map, List.length_singleton] at h1
      rw [e _ h2, h.later _ (by omega) h2, ite_eq_right (c := 256 - tau + n = i) (by omega)]
      split <;> omega
  · simp only [ballStep, c, and_false, ite_false]
    rw [Nat.min_eq_right (by omega)] at e
    refine ⟨st, h.below, fun n t hn => ?_, fun k => ?_, fun n h1 h2 => ?_⟩
    · have k := (List.getElem?_eq_some_iff.1 hn).1
      have := h.below t (List.mem_of_getElem? hn)
      rw [e n (by omega), h.drawn n t hn, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [e _ k, ite_eq_left (c := 256 - tau + q.length = i) (by omega)]; simp
    · have := b.isLt
      rw [e _ h2, h.later _ h1 h2, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem all_get (h8 : r.places.length = 8) (a : Bool) :
    (r.all a)[0]? = some r.out ∧ (r.all a)[1]? = some r.sp ∧ (r.all a)[2]? = some r.ptr ∧ (r.all a)[3]? = some r.stop ∧
    (r.all a)[4]? = some r.step ∧ (∀ k, k < 8 → (r.all a)[5 + k]? = some (r.places.getD k 0)) ∧ (r.all a)[13]? = some r.signs ∧
    (a = true → (r.all a)[14]? = some A64.link) := by
  obtain ⟨o, sp, pt, st, i, pl, sg, b⟩ := r
  match pl, h8 with
  | [_, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun k hk => ?_, rfl, fun e => by subst e; rfl⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem place_val {n : Nat} (h : σ (5 + n / 8) = s.reg (r.places.getD (n / 8) 0)) {k : Nat} (hk : 8 ≤ k) :
    (catEval σ (nf (place n) k)).toNat = byteAt r s n :=
  Nat.eq_of_testBit_eq fun j => by
    rw [BitVec.testBit_toNat, nf_bit, byteAt, testBit_piece, BitVec.testBit_toNat, ← h]
    by_cases c : j < 8
    · simp [place, bit, c, Atom.eval, show j < 64 by omega, show j < k by omega]
    · simp [place, bit, c]

theorem num_val (n : Nat) : catEval σ (num n) = BitVec.ofNat 64 n := catEval_whole _

theorem nf_small {l : List Slice} (h : (catEval σ l).toNat < 2 ^ 8) : (catEval σ (nf l 8)).toNat = (catEval σ l).toNat := by
  rw [nf_low _ (by decide), Nat.mod_eq_of_lt h]

theorem setAll_ok {l : List Slice} {v : Vals} (ok : v.Ok σ) : ∀ {ls : List Load}, (∀ x ∈ ls, catEval σ l = σ x.first) → (setAll l ls v).Ok σ
  | [], _ => ok
  | x :: _, h => (setAll_ok ok fun y hy => h y (List.mem_cons_of_mem _ hy)).set (h x (List.mem_cons_self ..))

theorem word_byte (m : Mem) (a : W) : (m.word a 1 0).toNat = (m a).toNat := by
  have := (m a).isLt
  simp [Mem.word, Mem.readNat]; omega

theorem off_nat {a : W} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bytes_drop {pos : Nat} (h : pos < g.len) :
    (g.bytes s0).drop pos = s0.mem (g.inp s0 + BitVec.ofNat 64 pos) :: (g.bytes s0).drop (pos + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [Call.bytes, Mem.bytes] using h)]
  simp [Call.bytes, Mem.bytes]

theorem carried_sound {c} (C : Carry g r s0 s) (ha : w.a64 = g.a64) (S : Sem env s0.mem w σ) (N : Now env σ s.reg s.mem w s')
    (sin : ∀ i l, (r.all g.a64)[i]? = some l → σ i = s.reg l) (_ : Stands env g s0 c s) (h : carried r w = true) : Carry g r s0 s' := by
  obtain ⟨g0, g1, _, _, _, _, g13, g14⟩ := all_get C.eight g.a64
  simp only [carried, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ha] at h
  refine ⟨C.eight, ?_, ?_, ?_, fun a => ?_⟩
  · rw [S.reg N h.1.1.1, sin _ _ g0, C.out]; simp
  · rw [S.reg N h.1.1.2, sin _ _ g1, C.sp]; simp
  · rw [S.reg N h.1.2, sin _ _ g13, C.signs]; simp
  · rw [S.reg N (h.2.resolve_left (by simp [a])), sin _ _ (g14 a), C.link a]; simp

theorem pointers_ok {a : W} {x y : Nat} (h2 : σ 2 = a + BitVec.ofNat 64 x) (h3 : σ 3 = a + BitVec.ofNat 64 y) (top : a.toNat + y < 2 ^ 64)
    (le : x ≤ y) : ∀ f ∈ pointers (decide (x < y)), f.Ok σ := by
  have e2 : (σ 2).toNat = a.toNat + x := by rw [h2, off_nat (by omega)]
  have e3 : (σ 3).toNat = a.toNat + y := by rw [h3, off_nat top]
  intro f hf
  simp only [pointers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp only [Fact.Ok, catEval_whole, Atom.eval, Bool.cond_true, Bool.cond_false]
  · exact decide_eq_decide.2 (by omega)
  · rw [← decide_not]; exact decide_eq_decide.2 ⟨fun _ => BitVec.eq_of_toNat_eq (by omega), fun e => by rw [e] at e2; omega⟩

theorem call_stands (P : g.Pre env p entry s0) : Stands env g s0 (callCut g entry) s0 := ⟨P.rip, fun e he _ => by
    simp only [callCut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · cases a : g.a64 <;> rw [a] at he
      · cases List.mem_singleton.1 he; exact P.control a
      · cases he
    · exact P.len
    · exact P.tau, fun _ _ => rfl, rfl⟩

theorem goes_code {c} (h : w.goes c = true) : isCode w.R.rip = true := by
  simp only [At.goes, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]; rfl

section
variable (hl : g.len ≤ 1000) (ht : g.tau ≤ 60) (P : g.Pre env p entry s0)
include hl P

theorem end_step {loop pl ids i q} (I : Turn env g r s0 loop g.len i q s) (hi : i < 256)
    (e : Ways p g.a64 loop (r.all g.a64) pl (endOk ids) = true) (G : Given env p g loop (r.all g.a64) pl s0 s w σ) :
    Good env p g s0 s w σ (g.Post s0) := by
  obtain ⟨ha, hf, S, sin⟩ := G
  obtain ⟨_, g1, g2, g3, _, _, _, g14⟩ := all_get I.carry.eight g.a64
  have low := P.low
  have F := pointers_ok ((sin _ _ g2).trans I.ptr) ((sin _ _ g3).trans I.stop) (by omega) (Nat.le_refl _)
  rw [decide_eq_false (Nat.lt_irrefl _)] at F
  have ok := evalF_ok S.text F ids ok_nil
  have c := hf _ e
  simp only [endOk, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c.resolve_left (S.refuted ok)
  have hsp := (sin _ _ g1).trans I.carry.sp
  refine ⟨⟨fun l hl => (back_fine ha S hsp (c2 l hl)).1, by rw [c1]; nofun⟩, fun s' N => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := returns_sound ha P I.at_ S N ok hsp (fun a => (sin _ _ (g14 a)).trans (I.carry.link a)) c3
  refine ⟨a1, a2, a3, ?_, fun a _ => by rw [N.mem, c1, ← I.at_.mem]; rfl⟩
  have := I.walk
  rw [List.drop_of_length_le (by simp [Call.bytes, Mem.bytes])] at this
  rw [challenge, ← this, ite_eq_right (by simp; omega)]
  exact a4

include ht in
theorem turn_step {loop last pl conds shared cones pos i q from_ n} (I : Turn env g r s0 loop pos i q s) (hi : i < 256) (hp : pos < g.len)
    (h1 : from_ ≤ i) (h2 : i < from_ + n)
    (e : Ways p g.a64 loop (r.all g.a64) pl (turns g.tau r loop last conds shared cones from_ n) = true)
    (G : Given env p g loop (r.all g.a64) pl s0 s w σ) :
    let x := ballStep (i, q) ((g.bytes s0).getD pos 0)
    Good env p g s0 s w σ (Turn env g r s0 (bif Nat.beq x.1 256 then last else loop) (pos + 1) x.1 x.2) ∧ isCode w.R.rip = true := by
  obtain ⟨ha, hf, S, sin⟩ := G
  rw [show (g.bytes s0).getD pos 0 = s0.mem (g.inp s0 + BitVec.ofNat 64 pos) by simp [Call.bytes, Mem.bytes, hp]]
  obtain ⟨_, _, g2, g3, g4, g5, _, _⟩ := all_get I.carry.eight g.a64
  have low := P.low
  have s2 := (sin _ _ g2).trans I.ptr
  have F := pointers_ok s2 ((sin _ _ g3).trans I.stop) (by omega) I.le
  rw [decide_eq_true hp] at F
  generalize hb : s0.mem (g.inp s0 + BitVec.ofNat 64 pos) = b
  have bl := b.isLt
  have byte : ∀ l, isByte w l = true → l.Fine (world g s0) (cfgOf p (Trie.ofList p.code)) σ ∧ (σ l.first).toNat = b.toNat := fun l h => by
    simp only [isByte, Bool.and_eq_true, Nat.beq_eq] at h
    have ad : l.addr.eval σ = g.inp s0 + BitVec.ofNat 64 pos := by rw [S.atom h.2, s2]; simp
    have ld := S.load h.1.1
    refine ⟨?_, by rw [ld.2 (by omega), ad, h.1.2, word_byte, hb]⟩
    simp only [Load.Fine, ld.1, ad, h.1.2]
    exact Or.inl (by rw [off_nat (by omega)]; omega)
  obtain ⟨c, c3, c0, c1, c2⟩ : ∃ c, c < 3 ∧ (Nat.beq c 0 = decide (b.toNat < i)) ∧ (Nat.beq c 1 = decide (b.toNat = i)) ∧
      (Nat.beq c 2 = decide (i < b.toNat)) := by
    rcases Nat.lt_trichotomy b.toNat i with k | k | k
    · exact ⟨0, by decide, (decide_eq_true k).symm, (decide_eq_false (by omega)).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨1, by decide, (decide_eq_false (by omega)).symm, (decide_eq_true k).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨2, by decide, (decide_eq_false (by omega)).symm, (decide_eq_false (by omega)).symm, (decide_eq_true k).symm⟩
  have c' := allBelow_at (allBelow_at (hf _ e) (i - from_) (by omega)) c c3
  rw [show from_ + (i - from_) = i by omega] at c'
  unfold turnOk at c'
  simp only [] at c'
  generalize hB : w.R.loads.filter (isByte w) = bytes at c'
  generalize hs : (bif Nat.beq c 1 then num i else [⟨.n (bytes.headD default).first, 0, 8⟩] : List Slice) = bs at c'
  have inb : ∀ x ∈ bytes, isByte w x = true := fun x hx => (List.mem_filter.1 (hB ▸ hx)).2
  have iv : (catEval σ (num i)).toNat = i := by rw [num_val, BitVec.toNat_ofNat]; omega
  have bv : bytes ≠ [] → (catEval σ bs).toNat = b.toNat := fun ne => by
    rw [← hs, c1]
    by_cases k : b.toNat = i
    · simp [k, iv]
    · obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ne
      have := (byte x (inb x (List.mem_cons_self ..))).2
      simp only [k, decide_false, Bool.cond_false, List.headD_cons, catEval, catNat, Atom.eval, this, BitVec.toNat_ofNat]
      simp; omega
  generalize hF : pointers true ++ (bif bytes.isEmpty then [] else _) = fs at c'
  have FF : ∀ f ∈ fs, f.Ok σ := by
    intro f hf
    rcases List.mem_append.1 (hF ▸ hf) with hf | hf
    · exact F f hf
    · cases k : bytes.isEmpty <;> rw [k] at hf
      case true => cases hf
      have bv := bv (by intro z; rw [z] at k; cases k)
      simp only [Bool.cond_false, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp only [Fact.Ok, nf_64, Bool.cond_true, Bool.cond_false, bv, iv, c0, c1, c2]
      exact decide_eq_decide.2 ⟨fun z => BitVec.eq_of_toNat_eq (by omega), fun z => by rw [z] at bv; omega⟩
  have ok0 := evalF_ok S.text FF conds (setAll_ok (l := bs) (ok_nil.set (i := 4) (l := num i) (by rw [num_val, sin _ _ g4, I.step]))
    (ls := bytes) fun x hx => BitVec.eq_of_toNat_eq (by rw [bv (List.ne_nil_of_mem hx), (byte x (inb x hx)).2]))
  have ok := evalF_ok S.text FF shared ok0
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Nat.beq_eq] at c'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩ := c'.resolve_left (S.refuted ok0)
  have bv := bv (by intro z; rw [z] at d1; cases d1)
  have ns : w.R.stores = [] := by
    simp only [At.goes, Bool.and_eq_true, List.isEmpty_iff] at d7; exact d7.1.1.2
  have nx : (bif Nat.beq c 2 then i else i + 1) = (ballStep (i, q) b).1 := by
    rw [c2, ballStep]
    by_cases k : i < b.toNat
    · rw [decide_eq_true k, ite_eq_right (by simp only []; omega)]; rfl
    · rw [decide_eq_false k, ite_eq_left ⟨hi, by omega⟩]; rfl
  rw [nx] at d4 d7
  refine ⟨⟨⟨fun l hl => (byte l (d2 l hl)).1, by rw [ns]; nofun⟩, fun s' N => ⟨goes_sound ha I.at_ N d7, carried_sound I.carry ha S N sin I.at_ d3, ?_, ?_,
    regIs_sound N ok d4, hp, ?_, I.terms.turn hi (by omega) b fun k hk => ?_⟩⟩, goes_code d7⟩
  · rw [S.reg N d5, s2, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [S.reg N d6, sin _ _ g3, I.stop]; simp
  · rw [← I.walk, bytes_drop hp, hb]; rfl
  · have lane := zipAll_at d9 k _ (List.getElem?_eq_getElem (by omega))
    simp only [Nat.zero_add, Bool.and_eq_true] at lane
    generalize hj : (bif Nat.beq c 0 then bs else num i) = j at lane
    have jv : (catEval σ j).toNat = min b.toNat i := by
      rw [← hj, c0]
      by_cases z : b.toNat < i
      · simp [z, bv]; omega
      · simp [z, iv]; omega
    have pk := sin _ _ (g5 (k / 8) (by omega))
    have one : ∀ e, e = decide (byteAt r s k = min b.toNat i) →
        laneOk g.tau r w fs (evalF w.x fs shared (evalF w.x fs conds (setAll bs bytes (Trie.nil.set 4 (num i))))) i j cones[k] k e = true →
        byteAt r s' k = if byteAt r s k = min b.toNat i then i else if 256 - g.tau + k = i then min b.toNat i else byteAt r s k := by
      intro e he h
      obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
      have okc := evalLane_ok S.text (fs := ⟨nf (place k) 64, nf j 64, true, e⟩ :: fs) (fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · simp only [Fact.Ok, Bool.cond_true, he]
          have a := place_val pk (k := 64) (by decide)
          rw [nf_64 j]
          exact decide_eq_decide.2 ⟨fun z => BitVec.eq_of_toNat_eq (by omega), fun z => by rw [z] at a; omega⟩
        · exact FF f hf) (lo := 8 * (k % 8)) (by omega) cones[k] ok
      have got : byteAt r s' k = (catEval σ x).toNat := Nat.eq_of_testBit_eq fun t => by
        rw [BitVec.testBit_toNat, bits_sound N okc hx, byteAt, testBit_piece, BitVec.testBit_toNat]
        by_cases z : t < 8 <;> simp [z]; omega
      rw [got, eq_of_sameSlices h, he]
      by_cases z : byteAt r s k = min b.toNat i
      · simp only [z, decide_true, Bool.cond_true, ite_true]; rw [nf_small (by omega), iv]
      · simp only [z, decide_false, Bool.cond_false, ite_false]
        by_cases y : 256 - g.tau + k = i
        · simp only [y, Nat.beq_refl, Bool.cond_true, ite_true]; rw [nf_small (by omega), jv]
        · rw [nbeq, decide_eq_false y, ite_eq_right y]; exact place_val pk (Nat.le_refl _)
    by_cases z : byteAt r s k = min b.toNat i
    · exact one true (by simp [z]) lane.1
    · exact one false (by simp [z]) lane.2

include ht in
theorem call_step {loop pl} (h8 : 8 ≤ g.len) (h0 : 0 < g.tau) (e : Ways p g.a64 (callCut g entry) (callIns g) pl (callOk g r loop) = true)
    (G : Given env p g (callCut g entry) (callIns g) pl s0 s0 w σ) :
    Good env p g s0 s0 w σ (Turn env g r s0 loop 8 (256 - g.tau) []) ∧ isCode w.R.rip = true := by
  have I := call_stands P
  obtain ⟨ha, hf, S, sin⟩ := G
  have low := P.low
  have c := hf _ e
  simp only [callOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.beq_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := c
  have s0' : σ 0 = g.out s0 := sin 0 _ rfl
  have s1 : σ 1 = s0.reg g.sig.sp := sin 1 _ rfl
  have s2 : σ 2 = g.inp s0 := sin 2 _ rfl
  have eight : ∀ l, firstEight w l = true → l.Fine (world g s0) (cfgOf p (Trie.ofList p.code)) σ ∧ σ l.first = s0.mem.word (g.inp s0) 8 0 := fun l h => by
    simp only [firstEight, Bool.and_eq_true, Nat.beq_eq] at h
    have ad : l.addr.eval σ = g.inp s0 := by rw [S.atom h.2, s2]; simp
    have ld := S.load h.1.1
    refine ⟨?_, by rw [ld.2 (by omega), ad, h.1.2]⟩
    simp only [Load.Fine, ld.1, ad, h.1.2]
    exact Or.inl (by omega)
  have ns : w.R.stores = [] := by
    simp only [At.goes, Bool.and_eq_true, List.isEmpty_iff] at c1; exact c1.1.1.2
  refine ⟨⟨⟨fun l hl => (eight l (c9 l hl)).1, by rw [ns]; nofun⟩, fun s' N => ?_⟩, goes_code c1⟩
  have ones : ∀ n, n < g.tau → byteAt r s' n = 255 := fun n hn => by
    have m : r.places.getD (n / 8) 0 ∈ r.places := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    rw [byteAt, regIs_sound N ok_nil (c7 _ m)]
    have : ∀ k, k < 8 → ((BitVec.ofNat 64 (2 ^ 64 - 1)).toNat >>> (8 * k)) % 2 ^ 8 = 255 := by decide
    exact this _ (Nat.mod_lt _ (by decide))
  refine ⟨goes_sound ha I N c1, ⟨c0, ?_, ?_, ?_, fun a => ?_⟩, by rw [S.reg N c4, s2], by rw [S.reg N c5, s2],
    regIs_sound N ok_nil c6, h8, rfl, by simp; omega, nofun, nofun, fun k => Or.inl (ones _ k), fun n _ k => ones n k⟩
  · rw [S.reg N c2, s0']; simp
  · rw [S.reg N c3, s1]; simp
  · cases k : r.pointer <;> rw [k] at c10
    · obtain ⟨l, _, h⟩ := List.any_eq_true.1 c10
      rw [Bool.and_eq_true] at h
      rw [S.reg N h.2, (eight l h.1).2]; simp
    · rw [S.reg N c10, s2]; simp
  · rw [S.reg N (c8.resolve_left (by simp [a])), sin 3 A64.link (by simp [callIns, link, a]), Call.back, a]; simp

end

theorem tiles_sound (S : Sem env s0.mem w σ) {out : W} (h0 : σ 0 = out) (top : out.toNat + 128 < 2 ^ 64) (m : Mem) :
    ∀ {l : List Store} {os}, tiles w l os = true → (∀ st ∈ l, Inside (st.addr.eval σ) st.size out 128) ∧
      ∀ e ∈ l.zip os, e.2 + e.1.size ≤ 128 ∧ ∀ x, e.2 ≤ x → x < e.2 + e.1.size →
        apply σ l m (out + BitVec.ofNat 64 x) = byteOf (e.1.words.map (·.eval σ)) (x - e.2)
  | [], [], _ => ⟨nofun, nofun⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | st :: l, o :: os, h => by
    simp only [tiles, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨i1, i2⟩ := tiles_sound S h0 top m h4
    have ad : st.addr.eval σ = out + BitVec.ofNat 64 o := h0 ▸ S.atom h1
    have df : ∀ x, x ≤ 128 → (out + BitVec.ofNat 64 x - (out + BitVec.ofNat 64 o)).toNat = (2 ^ 64 - o + x) % 2 ^ 64 := fun x hx => by
      rw [BitVec.toNat_sub, off_nat (by omega), off_nat (by omega)]; omega
    refine ⟨fun t ht => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · rw [ad]; simp only [Inside]; rw [off_nat (by omega)]; omega
      · exact i1 t ht
    · rcases List.mem_cons.1 he with rfl | he
      · refine ⟨h2, fun x x1 x2 => ?_⟩
        simp only at x1 x2
        rw [apply, Mem.write, ad, df x (by omega), ite_eq_left (by omega)]
        congr 1; simp only; omega
      · refine ⟨(i2 e he).1, fun x x1 x2 => ?_⟩
        have := (i2 e he).1
        have := h3 e he
        rw [apply, Mem.write, ad, df x (by omega), ite_eq_right (by omega)]
        exact (i2 e he).2 x x1 x2

theorem little_eq : ∀ l : List Byte, PQ.Spec.Keccak.little l = number l
  | [] => rfl
  | b :: l => by rw [number, ← little_eq l]; rfl

theorem signs_eq (h8 : 8 ≤ g.len) : PQ.Spec.Keccak.little ((g.bytes s0).take 8) = s0.mem.readNat (g.inp s0) 8 := by
  rw [little_eq, ← number_bytes]
  congr 1
  simp [Call.bytes, Mem.bytes, ← List.map_take, List.take_range, Nat.min_eq_left h8]

theorem fixSign_ok (S : Sem env s0.mem w σ) {a : W} (h13 : σ 13 = a) {n : Nat} {v : Vals} (ok : v.Ok σ) :
    ∀ {l : List Load}, (∀ x ∈ l, w.isBack 1 x = true ∨ isSigns w x = true) →
      (fixSign w n (s0.mem.readNat a 8 / 2 ^ n % 2) l v).Ok σ
  | [], _ => ok
  | x :: l, h => by
    have ih := fixSign_ok S h13 (n := n) ok fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold fixSign
    simp only []
    generalize hc : (w.isBack 1 x || _) = c
    cases c
    case true => exact ih
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    have sg := (h x (List.mem_cons_self ..)).resolve_left (by simp [hc.1])
    unfold isSigns at sg
    split at sg
    case h_2 => cases sg
    rename_i k ek
    simp only [ek, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at sg hc ⊢
    have ld := (S.load sg.1.1).2 (by omega)
    have ad := S.based k
    rw [sg.1.2, h13] at ad
    generalize (basedAtom w.T k).2 = off at *
    refine fix_ok ih (by omega) fun j hj => ?_
    obtain rfl : j = 0 := by omega
    rw [ld, ek, Mem.word, BitVec.getLsbD_ofNat, readNat_bit, Nat.testBit_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq, readNat_bit]
    simp only [Atom.eval, ad]
    rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true (show n < 8 * 8 by omega)]
    simp only [Bool.true_and, Nat.mul_zero, BitVec.add_assoc]
    have e1 : off + (BitVec.ofNat 64 0 + BitVec.ofNat 64 ((n - 8 * off.toNat + 0) / 8)) = BitVec.ofNat 64 (n / 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e1, show (n - 8 * off.toNat + 0) % 8 = n % 8 by omega]

theorem last_step (hl : g.len ≤ 1000) (ht : g.tau ≤ 60) (h8 : 8 ≤ g.len) (P : g.Pre env p entry s0)
    {last pl offs shared pos q} (I : Turn env g r s0 last pos 256 q s) (e : Ways p g.a64 last (r.all g.a64) pl (lastOk r offs shared) = true)
    (en : ∀ n, n < 60 → ∃ cones from_ cone, Ways p g.a64 last (r.all g.a64) pl (entriesOk r offs shared cones from_) = true ∧ from_ ≤ n ∧
      cones[n - from_]? = some cone) (G : Given env p g last (r.all g.a64) pl s0 s w σ) : Good env p g s0 s w σ (g.Post s0) := by
  obtain ⟨ha, hf, S, sin⟩ := G
  obtain ⟨g0, g1, _, _, _, g5, g13, g14⟩ := all_get I.carry.eight g.a64
  have low := P.low
  have c := hf _ e
  simp only [lastOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have hsp := (sin _ _ g1).trans I.carry.sp
  have s13 := (sin _ _ g13).trans I.carry.signs
  have ok := evalAll_ok S.text shared ok_nil
  obtain ⟨t1, t2⟩ := tiles_sound S ((sin _ _ g0).trans I.carry.out) (by omega) s.mem c2
  refine ⟨⟨fun l hl => by
    rcases c1 l hl with k | ⟨k, sg⟩
    · exact (back_fine ha S hsp k).1
    · unfold isSigns at sg
      split at sg
      case h_2 => cases sg
      rename_i a ea
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at sg
      have ad := S.based a
      rw [sg.1.2, s13, k] at ad
      simp only [Load.Fine, (S.load sg.1.1).1, ea, Atom.eval, ad, ite_true]
      refine Or.inl ?_
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega, t1⟩, fun s' N => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := returns_sound ha P I.at_ S N ok hsp (fun a => (sin _ _ (g14 a)).trans (I.carry.link a)) c3
  refine ⟨a1, a2, a3, ?_, fun a h => ?_⟩
  case refine_2 =>
    rw [N.mem]
    exact apply_same (w := world g s0) (by simp only [world]; omega) (fun a _ => by rw [I.at_.mem]; rfl) t1 a h
  have wk := I.walk
  rw [walk_done] at wk
  have ql : q.length = g.tau := by have := I.terms.step; omega
  rw [challenge, ← wk, ite_eq_left rfl, signs_eq h8]
  refine ⟨a4, List.ext_getElem (by simp [Call.offsets, ql]) fun k h1 h2 => ?_⟩
  have hk : k < g.tau := by simpa [Call.offsets] using h1
  simp only [Call.offsets, List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add]
  obtain ⟨cones, from_, cone, e1, e2, e3⟩ := en k (by omega)
  have d := zipAll_at (hf _ e1) _ _ e3
  rw [show from_ + (k - from_) = k by omega] at d
  unfold entryOk at d
  split at d
  · cases d
  rename_i st o fd
  have f1 := List.find?_some fd
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at f1
  have tl := (t2 _ (List.mem_of_find?_eq_some fd)).2
  have qk := I.terms.drawn k _ (List.getElem?_eq_getElem (by omega))
  have d := allBelow_at (allBelow_at d (s0.mem.readNat (g.inp s0) 8 / 2 ^ k % 2) (Nat.mod_lt _ (by decide))) q[k]
    (I.terms.below _ (List.getElem_mem _))
  have okv : Vals.Ok σ (bif r.pointer then fixSign w k (s0.mem.readNat (g.inp s0) 8 / 2 ^ k % 2) w.R.loads (evalAll w.x shared .nil)
      else fix (evalAll w.x shared .nil) 13 k 1 (s0.mem.readNat (g.inp s0) 8 / 2 ^ k % 2)) := by
    cases pt : r.pointer <;> rw [pt] at s13
    · refine fix_ok ok (by omega) fun j hj => ?_
      obtain rfl : j = 0 := by omega
      rw [s13, Nat.testBit_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq]
      rw [ite_eq_right (by simp), Mem.word, BitVec.getLsbD_ofNat]
      simp [show k < 64 by omega]
    · exact fixSign_ok S s13 ok fun x hx => (c1 x hx).imp id (·.2)
  have okp := evalAll_ok S.text cone (fix_ok okv (i := 5 + k / 8) (lo := 8 * (k % 8)) (len := 8) (x := q[k]) (by omega) fun j hj => by
    rw [sin _ _ (g5 (k / 8) (by omega)), ← qk, byteAt, testBit_piece, BitVec.testBit_toNat]; simp [hj])
  rw [← constIs_fit (σ := σ) (by decide) d]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [readNat_bit, catNat_testBit, bit_fit, bit_skip, look_bit okp]
  by_cases z : t < 8 * 2
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, N.mem, tl _ (by simp only; omega) (by simp only; omega), byteOf_bit,
      decide_eq_true (Nat.mod_lt t (by decide))]
    simp only [z, decide_true, Bool.true_and]
    rw [show (2 * k + t / 8 - o) / 8 = 2 * (k - o / 2) / 8 by omega,
      show 8 * ((2 * k + t / 8 - o) % 8) + t % 8 = 8 * (2 * (k - o / 2) % 8) + t by omega]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases st.words[2 * (k - o / 2) / 8]? <;> rfl
  · simp [z]

/-- Steps `i` to 255 are checked. -/
def TurnsFrom (p : Program) (a : Bool) (tau : Nat) (r : Regs) (loop last : Cut) (pl : Plan) (i0 : Nat) : Prop :=
  ∀ i, i0 ≤ i → i < 256 → ∃ conds shared cones from_ n, from_ ≤ i ∧ i < from_ + n ∧
    Ways p a loop (r.all a) pl (turns tau r loop last conds shared cones from_ n) = true

theorem TurnsFrom.nil {a tau loop last pl} : TurnsFrom p a tau r loop last pl 256 := fun _ _ _ => by omega

theorem TurnsFrom.cons {a tau loop last pl conds shared cones i n} (e : Ways p a loop (r.all a) pl (turns tau r loop last conds shared cones i n) = true)
    (h : TurnsFrom p a tau r loop last pl (i + n)) : TurnsFrom p a tau r loop last pl i := fun j h1 h2 =>
  if c : j < i + n then ⟨conds, shared, cones, i, n, h1, c, e⟩ else h j (by omega) h2

def EntriesFrom (p : Program) (a : Bool) (r : Regs) (last : Cut) (pl : Plan) (offs shared : List Nat) (n0 : Nat) : Prop :=
  ∀ n, n0 ≤ n → n < 60 → ∃ cones from_ cone, Ways p a last (r.all a) pl (entriesOk r offs shared cones from_) = true ∧ from_ ≤ n ∧
    cones[n - from_]? = some cone

theorem EntriesFrom.nil {a last pl offs shared} : EntriesFrom p a r last pl offs shared 60 := fun _ _ _ => by omega

theorem EntriesFrom.cons {a last pl offs shared cones n} (e : Ways p a last (r.all a) pl (entriesOk r offs shared cones n) = true)
    (h : EntriesFrom p a r last pl offs shared (n + cones.length)) : EntriesFrom p a r last pl offs shared n := fun j h1 h2 =>
  if c : j < n + cones.length then ⟨cones, n, _, e, h1, List.getElem?_eq_getElem (by omega)⟩ else h j (by omega) h2

theorem Draws.ofPieces {name a len tau loop last pl1 pl2 ids pl3 offs shared i1 i2 i3} (hn : p.labels.lookup name = some entry)
    (b : (Nat.ble 8 len && Nat.ble len 1000 && Nat.blt 0 tau && Nat.ble tau 60) = true)
    (c1 : Ways p a (callCut ⟨a, len, tau⟩ entry) (callIns ⟨a, len, tau⟩) pl1 (callOk ⟨a, len, tau⟩ r loop) = true)
    (c2 : Ways p a loop (r.all a) pl2 (endOk ids) = true) (c3 : TurnsFrom p a tau r loop last pl2 (256 - tau))
    (c4 : Ways p a last (r.all a) pl3 (lastOk r offs shared) = true) (c5 : EntriesFrom p a r last pl3 offs shared 0)
    (o1 : Ways p a (callCut ⟨a, len, tau⟩ entry) (callIns ⟨a, len, tau⟩) pl1 (opens (callIns ⟨a, len, tau⟩).length i1 (r.all a)) = true)
    (o2 : Ways p a loop (r.all a) pl2 (opens (r.all a).length i2 (r.all a)) = true)
    (o3 : Ways p a last (r.all a) pl3 (opens (r.all a).length i3 (r.all a)) = true) :
    Draws p name ⟨a, len, tau⟩ := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at b
  obtain ⟨⟨⟨h8, hl⟩, h0⟩, ht⟩ := b
  let g : Call := ⟨a, len, tau⟩
  refine ⟨entry, hn, fun env L => ?_⟩
  suffices ∀ sh, ∃ tr, ∀ s0, g.Pre env p entry s0 → g.shown s0 = sh → Runs env p g s0 s0 tr (g.Post s0) by
    obtain ⟨T, hT⟩ := Classical.axiomOfChoice this
    exact ⟨T, fun s u P => hT _ s P rfl u⟩
  intro sh
  let A (c : Cut) (pos i : Nat) (q : List Nat) (vals : Loc → W) (s0 s : State) := Turn env g r s0 c pos i q s ∧ ∀ l ∈ r.all a, s.reg l = vals l
  have fin : ∀ {tr s0 s} {val : Loc → W} {o : List Loc}, Runs env p g s0 s tr (fun s' => g.Post s0 s' ∧ (False → ∀ l ∈ o, s'.reg l = val l)) →
      Runs env p g s0 s tr (g.Post s0) := fun h u => let ⟨n, s', x, y, z⟩ := h u; ⟨n, s', x, y.1, z⟩
  have loopAll : ∀ k pos i q vals, len - pos = k → i < 256 → ∃ tr, ∀ s0 s, g.Pre env p entry s0 → g.shown s0 = sh → A loop pos i q vals s0 s →
      Runs env p g s0 s tr (g.Post s0) := by
    intro k
    induction k with
    | zero =>
      intro pos i q vals e hi
      obtain ⟨tr, _, h⟩ := one_way (g := g) (entry := entry) L hl o2 sh vals (A loop pos i q vals) g.Post False (fun _ _ x => ⟨x.1.at_, x.2⟩)
        fun s0 s w σ P _ I G => by
          obtain rfl : pos = len := by have : pos ≤ len := I.1.le; omega
          exact ⟨end_step hl P I.1 hi c2 G, nofun⟩
      exact ⟨tr, fun s0 s P e I => fin (h s0 s P e I)⟩
    | succ k ih =>
      intro pos i q vals e hi
      let x := ballStep (i, q) (sh.2.getD pos 0)
      obtain ⟨tr, val, h⟩ := one_way (g := g) (entry := entry) L hl o2 sh vals (A loop pos i q vals)
        (fun s0 => Turn env g r s0 (bif Nat.beq x.1 256 then last else loop) (pos + 1) x.1 x.2) True (fun _ _ x => ⟨x.1.at_, x.2⟩)
        fun s0 s w σ P e' I G => by
          obtain ⟨conds, shared, cones, from_, n, h1, h2, c⟩ := c3 i (by have : i + tau = _ := I.1.terms.step; omega) hi
          have := turn_step hl ht P I.1 hi (show pos < len by omega) h1 h2 c G
          subst e'
          exact ⟨this.1, fun _ => this.2⟩
      have rest : ∃ tr, ∀ s0 s, g.Pre env p entry s0 → g.shown s0 = sh → A (bif Nat.beq x.1 256 then last else loop) (pos + 1) x.1 x.2 val s0 s →
          Runs env p g s0 s tr (g.Post s0) := by
        by_cases z : x.1 = 256
        · rw [z]
          obtain ⟨tr, _, h⟩ := one_way (g := g) (entry := entry) L hl o3 sh val (A last (pos + 1) 256 x.2 val) g.Post False
            (fun _ _ x => ⟨x.1.at_, x.2⟩) fun s0 s w σ P _ I G => ⟨last_step hl ht h8 P I.1 c4 (fun n => c5 n (Nat.zero_le _)) G, nofun⟩
          exact ⟨tr, fun s0 s P e I => fin (h s0 s P e I)⟩
        · rw [nbeq, decide_eq_false z]
          refine ih _ _ _ _ (by omega) ?_
          have : x.1 ≤ 256 := by simp only [x, ballStep]; split <;> simp only [] <;> omega
          omega
      obtain ⟨tr', h'⟩ := rest
      exact ⟨tr ++ tr', fun s0 s P e I => (h s0 s P e I).trans fun t J => h' s0 t P e ⟨J.1, J.2 trivial⟩⟩
  by_cases ex : ∃ s0, g.Pre env p entry s0 ∧ g.shown s0 = sh
  case neg => exact ⟨[], fun s0 P e => absurd ⟨s0, P, e⟩ ex⟩
  obtain ⟨t0, _, et⟩ := ex
  obtain ⟨tr, val, h⟩ := one_way (g := g) (entry := entry) L hl o1 sh t0.reg
    (fun s0 s => s = s0 ∧ g.Pre env p entry s0 ∧ g.shown s0 = g.shown t0) (fun s0 => Turn env g r s0 loop 8 (256 - tau) []) True
    (fun s0 s x => by
      obtain ⟨rfl, P, e⟩ := x
      obtain ⟨e1, e2, e3, e4, _⟩ := shown_parts e
      refine ⟨call_stands P, fun l hl => ?_⟩
      simp only [callIns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with (rfl | rfl | rfl) | hl
      · exact e1
      · exact e3
      · exact e2
      · cases y : g.a64 <;> rw [show a = _ from y] at hl
        · cases hl
        · rw [List.mem_singleton.1 hl]; simpa only [Call.back, y, ite_true] using e4)
    fun s0 s w σ P _ x G => by
      obtain ⟨rfl, _⟩ := x
      have := call_step hl ht P h8 h0 c1 G
      exact ⟨this.1, fun _ => this.2⟩
  obtain ⟨tr', h'⟩ := loopAll _ 8 (256 - tau) [] val rfl (by omega)
  exact ⟨tr ++ tr', fun s0 P e => (h s0 s0 P e ⟨rfl, P, e.trans et.symm⟩).trans fun t J => h' s0 t P e ⟨J.1, J.2 trivial⟩⟩

theorem Challenges.intro {name a} (h : Draws p name ⟨a, 136, 39⟩ ∧ Draws p name ⟨a, 136, 49⟩ ∧ Draws p name ⟨a, 136, 60⟩ ∧
    Draws p name ⟨a, 272, 39⟩ ∧ Draws p name ⟨a, 272, 49⟩ ∧ Draws p name ⟨a, 272, 60⟩) : Challenges p name a := by
  intro len hl tau ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ht
  rcases hl with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp only [h]

end PQ.Sample.Ball
