import NistP.GoSmall.Seam.Copied
import NistP.GoSmall.Words.NeonMain
/-! # divideNEON, called from word code -/
namespace NistP.GoSmall.Seam
open Isa Isa.Core Isa.X86 Asm

variable {env : Env} {p : Program} {c : Contract} {name kept changed} {σ : State}

theorem cell_part {β M b k w} (H) (hb : p.data.length ≤ b) (hr : ∀ r ∈ c.regions, r.base = b → r.hi ≤ H) (h : ∀ j < 8, 8 * k + j < H → M (addr β b (8 * k + j)) = byteOf [w] j) :
    CellIs β (c.all p) M b k w := fun r hm j hj has => by
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨i, d, e, rfl⟩ := Sym.dataRegions_mem hm
    have := (List.getElem?_eq_some_iff.1 e).1
    have := has.1; dsimp only at this; omega
  · exact h j hj (has.2.2.trans_le (hr r hm has.1))

theorem pair_byte (a b : W) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (j) (hj : j < 8) :
    byteOf [a.ext 0 32 ||| b.ext 0 32 <<< 32] j = .ofNat 8 ((if j < 4 then a else b).toNat >>> (8 * (j % 4))) := by
  have e : (a.ext 0 32 ||| b.ext 0 32 <<< 32).toNat = 2 ^ 32 * b.toNat + a.toNat := by
    simp only [W.ext, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat * 2 ^ 32 < 2 ^ 64 by omega), Nat.or_comm, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt ha]
  refine BitVec.eq_of_toNat_eq ?_
  rw [Abi.byteOf_one _ _ hj, e, BitVec.toNat_ofNat]
  interval_cases j <;> simp only [Nat.shiftRight_eq_div_pow] <;> norm_num <;> omega

theorem lagged {e N b f A B} {inv last : W} {l k : List W} (V : Lag.Serves env p e N b f) (E : Enter true env p name [.ofNat 64 A, .ofNat 64 B, inv, .ofNat 64 N, last] kept changed σ)
    (hA : changed (0, A) 304) (hB : changed (0, B) 76) (ap : Apart (0, A) 304 (0, B) 76) (flag : last.toNat % 256 = b.toNat)
    (entry : p.labels.lookup ("Lgo_" ++ name.toLower) = some e) (ll : l.length = 38) (lk : k.length = 19) (sk : ∀ i, (k.getD i 0).toNat < 2 ^ 32)
    (hl : ∀ i < 38, word σ.mem (.ofNat 64 A) i = l.getD i 0) (hk : ∀ o < 76, σ.mem (.ofNat 64 (B + o)) = .ofNat 8 ((k.getD (o / 4) 0).toNat >>> (8 * (o % 4)))) (u) {own} (ho : ∀ o < 304, own (0, A + o))
    {stored loaded} (hs : stored (0, A) 304) (hd : loaded (0, B) 76) :
    ∃ σ', Returns true env u own (Touch true env p 5 stored loaded σ) σ σ' ∧ (∀ i < 38, word σ'.mem (.ofNat 64 A) i = (Lag.onCall f (l ++ (k ++ [inv]))).getD i 0) ∧ ∀ o < 76, σ'.mem (.ofNat 64 (B + o)) = σ.mem (.ofNat 64 (B + o)) := by
  generalize hc : lagCall p.data.length e N b = c
  have regions : c.regions = [⟨p.data.length, 8, 41, false⟩, ⟨p.data.length + 1, 0, 304, true⟩, ⟨p.data.length + 2, 0, 76, false⟩] := hc ▸ rfl
  have pre : c.pre = [(.reg A64.spLoc, .ptr p.data.length 0), (.cell p.data.length 1, .ptr (p.data.length + 1) 0), (.cell p.data.length 2, .ptr (p.data.length + 2) 0),
      (.cell p.data.length 4, .c (.ofNat 64 N)), (.cell p.data.length 5, .c (.ofNat 64 b.toNat)) ] ++ (List.range 38).map (fun i => (.cell (p.data.length + 1) i, .inp i)) ++
      (List.range 10).map (fun i => (.cell (p.data.length + 2) i, .inp (38 + i))) ++ [(.cell p.data.length 3, .inp 48), (.reg (A64.xLoc 30), .inp 49)] := hc ▸ rfl
  have post : c.post = (List.range 38).map (fun i => (.cell (p.data.length + 1) i, .out i)) ++ (.reg A64.spLoc, .ptr p.data.length 0) :: (lagCall 0 0 0 false).post.drop 39 := hc ▸ rfl
  have post1 (i) (hi : i < 38) : (Place.cell (p.data.length + 1) i, Val.out i) ∈ c.post := post ▸ List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have rest : ∀ x ∈ (lagCall 0 0 0 false).post.drop 39, x.1 matches .reg _ := by decide +kernel
  have others : ∀ r ∈ [A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.fpcrLoc, A64.ditLoc], ∀ x ∈ Place.reg A64.spLoc :: ((lagCall 0 0 0 false).post.drop 39).map (·.1), x ≠ .reg r := by decide +kernel
  have post2 (i v) : (Place.cell (p.data.length + 2) i, v) ∉ c.post := fun h => by
    rw [post] at h
    rcases List.mem_append.1 h with h | h
    · simp at h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · cases rest _ h
  let a (i : ℕ) := if i = 0 then A else B
  obtain ⟨L, dat⟩ := E.layout (c := c) (k := 0) (a := a) (sz := fun i => if i = 0 then 304 else 76) (cnt := 2) (by omega)
    (fun i _ => by simp only [a]; split <;> assumption)
    (fun i _ j _ ne => by
      simp only [a, Apart] at ap ⊢
      split <;> split <;> omega)
    (by
      simp only [regions, List.forall_mem_cons]
      exact ⟨.inl ⟨trivial, by simp, nofun⟩, .inr ⟨0, by omega, rfl, by simp⟩, .inr ⟨1, by omega, rfl, by simp⟩, nofun⟩)
    (by subst hc; intro x hx; exact ⟨List.mem_singleton.1 hx, rfl, rfl⟩)
  simp only [if_true] at L dat
  set β := bases env p (σ.reg A64.spLoc) 0 a with hβ
  have b0 : β p.data.length = σ.reg A64.spLoc := bases_frame.trans (BitVec.sub_zero _)
  have b1 : β (p.data.length + 1) = .ofNat 64 A := bases_object 0
  have b2 : β (p.data.length + 2) = .ofNat 64 B := bases_object 1
  obtain ⟨T, V⟩ := V
  rw [hc] at V
  obtain ⟨e', he, rip⟩ := E.rip
  generalize hy : Lag.joined (l ++ (k ++ [inv])) = y
  have ly : y.length = 49 := by simp [← hy, Lag.joined]
  have at' (i) : (l ++ (k ++ [inv])).getD (38 + i) 0 = (k ++ [inv]).getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, ll]
  have kk (i) (hi : i < 19) : (k ++ [inv]).getD i 0 = k.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, lk, hi]
  have y0 (i) (hi : i < 49) : (y ++ [σ.reg (A64.xLoc 30)]).getD i 0 = y.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, ly, hi]
  have y1 (i) (hi : i < 38) : y.getD i 0 = l.getD i 0 := by simp [← hy, Lag.joined, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, ll]
  have y2 (i) (hi : i < 9) : y.getD (38 + i) 0 = (k.getD (2 * i) 0).ext 0 32 ||| (k.getD (2 * i + 1) 0).ext 0 32 <<< 32 := by
    rw [← kk _ (by omega), ← kk _ (by omega), ← at', ← at', ← hy, show 38 + (2 * i + 1) = 39 + 2 * i by omega]
    simp [Lag.joined, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left, hi]
  have y3 : y.getD 47 0 = (k.getD 18 0).ext 0 32 ||| (0 : W).ext 0 32 <<< 32 := by
    rw [← kk _ (by omega), ← at', ← hy]; simp [Lag.joined, List.getD_eq_getElem?_getD, W.ext]
  have y4 : y.getD 48 0 = inv := by
    have := at' 19
    rw [← hy]; simp [Lag.joined, List.getD_eq_getElem?_getD, List.getElem?_append_right, lk, ll] at this ⊢
  have y5 : (y ++ [σ.reg (A64.xLoc 30)]).getD 49 0 = σ.reg (A64.xLoc 30) := by simp [List.getD_eq_getElem?_getD, ly]
  have cell {x b i v} (h : Val.Is env β x [] v (word σ.mem (β b) i)) : Place.Is env β (c.all p) x [] σ (.cell b i, v) := ⟨_, h, cellIs_word _ _ _ _⟩
  have arg {i w} (h : [.ofNat 64 A, .ofNat 64 B, inv, .ofNat 64 N, last][i]? = some w) : word σ.mem (β p.data.length) (i + 1) = w := b0 ▸ E.arg h
  obtain ⟨steps, σ', run, post, safe⟩ := V β (y ++ [σ.reg (A64.xLoc 30)]) σ u L ⟨rip.trans (by rw [Option.some.inj (he.symm.trans entry), ← hc]; rfl), dat, fun x hx => by
    rw [pre] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
    rcases hx with (((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl | rfl
    · exact b0.symm.trans (BitVec.add_zero _).symm
    · exact cell ((arg (i := 0) rfl).trans (b1.symm.trans (BitVec.add_zero _).symm))
    · exact cell ((arg (i := 1) rfl).trans (b2.symm.trans (BitVec.add_zero _).symm))
    · exact cell (arg (i := 3) rfl)
    · refine ⟨_, rfl, cell_part 41 le_rfl (by simp [regions]) fun j _ hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [addr, ← byte_word σ.mem _ 5 0 (by omega), arg (i := 4) rfl]
      exact BitVec.eq_of_toNat_eq (by rw [Abi.byteOf_one _ _ (by omega), Abi.byteOf_one _ _ (by omega)]; cases b <;> simpa using flag)
    · exact cell (by show _ = _; rw [b1, hl i hi, y0 _ (by omega), y1 i hi])
    · refine ⟨_, rfl, cell_part 76 (by omega) (by simp [regions]) fun j hj lt => ?_⟩
      rw [addr, b2, ← BitVec.ofNat_add, hk _ lt, y0 _ (by omega)]
      by_cases q : i < 9
      · rw [y2 i q, pair_byte _ _ (sk _) (sk _) j hj, show (8 * i + j) % 4 = j % 4 by omega]
        split
        · rw [show (8 * i + j) / 4 = 2 * i by omega]
        · rw [show (8 * i + j) / 4 = 2 * i + 1 by omega]
      · obtain rfl : i = 9 := by omega
        rw [y3, pair_byte _ _ (sk _) (by decide) j hj, if_pos (by omega), show (8 * 9 + j) % 4 = j % 4 by omega, show (8 * 9 + j) / 4 = 18 by omega]
    · exact cell (by show _ = _; rw [arg (i := 2) rfl, y0 _ (by omega), y4])
    · exact y5.symm⟩ trivial
  have ret : σ'.rip = σ.reg (A64.xLoc 30) := by
    have := post.rip
    rw [show c.exit = .inp 49 from hc ▸ rfl] at this
    exact this.trans y5
  refine ⟨σ', ⟨⟨steps, _, run, fun x hx => E.safe (c := c) (k := 0) (a := a) (sz := fun i => if i = 0 then 304 else 76) (cnt := 2) ⟨by omega, fun _ => rfl⟩ (by
      simp only [regions, List.forall_mem_cons]
      exact ⟨.inl ⟨trivial, by simp, nofun⟩, .inr ⟨0, by omega, rfl, by simp, .inl hs⟩, .inr ⟨1, by omega, rfl, by simp, .inr ⟨trivial, hd⟩⟩, nofun⟩) (safe x hx)⟩, ⟨ret, fun r hr => ?_⟩, fun x => ?_⟩, fun i hi => ?_, fun o ho => ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · rw [show σ'.reg A64.spLoc = _ from post.places (.reg A64.spLoc, .ptr p.data.length 0) (by rw [‹c.post = _›]; exact List.mem_append_right _ (.head _)), b0]; exact BitVec.add_zero _
    · refine post.regs r fun v h => ?_
      rw [‹c.post = _›] at h
      rcases List.mem_append.1 h with h | h
      · simp at h
      · exact others r hr _ (List.mem_cons.2 ((List.mem_cons.1 h).imp (fun e => by cases e; rfl) List.mem_map_of_mem)) rfl
  · rcases post.mem x with h | ⟨r, hr, w, o, has, rfl, -⟩
    · exact .inl h
    have far := (E.stack.2.2.2.1 _ _ (.inr hA)).2.1
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> try cases w
    have := has.2.2
    dsimp only at far this ⊢
    rw [addr, b1, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .inr (.inl (ho o this))
  · rw [← b1, object_result post (post1 i hi) ⟨_, 0, 304, true⟩ (by simp [regions]) ⟨rfl, by simp, by dsimp only; omega⟩]
    dsimp only
    rw [List.take_left' ly, Lag.onCall, hy]; simp [List.getD_eq_getElem?_getD, hi]
  · have := object_after L post (post2 (o / 8)) ⟨_, 0, 76, false⟩ (by simp [regions]) ⟨rfl, by simp, ho⟩
    rwa [addr, b2, ← BitVec.ofNat_add] at this

open Words Edge Edge.Sym in
theorem lag_acts {env : Isa.Core.Env} {code : Isa.Core.Program} {P : Edge.Program} {X e N b f} (hN : N < 2 ^ 64) (far : P.funcs.lookup (Neon.lagCall N b).name = none) (entry : code.labels.lookup ("Lgo_" ++ "divideNEON".toLower) = some e)
    (H : Serves true env code X "divideNEON" [.ptr (.array 19 (.array 2 (.int 64 false))), .ptr (.array 19 (.int 32 false)), .int 64 false, .int 64 true, .bool])
    (V : Isa.Core.Loaded env code → Lag.Serves env code e N b f) : ActsWith P X (Neon.lagCall N b) fun x y => y = Lag.onCall f x := fun m args x _ I pw => by
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := args
  · exact I.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  swap; · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, I⟩ := I; exact I.elim
  obtain ⟨_, p, l, _, ⟨⟩, rfl, ok, op, -, len, w, rfl, _, q, k, _, ⟨⟩, rfl, ok', -, -, len', w', rfl, i, _, rfl, rfl, rfl, rfl⟩ := I
  replace ok : m.ok p 304 8 := ok
  replace ok' : m.ok q 76 4 := ok'
  replace len : l.length = 38 := len
  replace len' : k.length = 19 := len'
  replace w : Sym.Words m p 8 l := w
  replace w' : Sym.Words m q 4 k := w'
  have ap : p.apart 304 q 76 := ((List.pairwise_cons.1 pw).1 _ (.head _) 0 true true 1 true false p q _ _ rfl rfl rfl rfl).2 (by decide) (.inl rfl) (.inl rfl)
  obtain ⟨u, σ, a, last, fl, E, ap', cp, R⟩ := H [.ptr (.array 19 (.array 2 (.int 64 false))), .ptr (.array 19 (.int 32 false)), .int 64 false, .int 64 true] (some b) [.ptr p, .ptr q, .int i.toNat, .int N] m rfl
    (.cons ⟨ok, fun o ho => by rw [words_set w (by decide) (by rw [len]; exact ho)]; rfl⟩ (.cons ⟨ok', fun o ho => by rw [words_set w' (by decide) (by rw [len']; exact ho)]; rfl⟩
      (.cons i.isLt (.cons hN .nil)))) (show List.Pairwise _ [(0, p, 304), (1, q, 76)] by simpa using ap)
  replace ap' : List.Pairwise _ [(0, p, 304), (1, q, 76)] := ap'
  have c0 := cp (0, p, 304) (.head _)
  have c1 := cp (1, q, 76) (.tail _ (.head _))
  dsimp only at c0 c1
  have sk (j) : (k.getD j 0).toNat < 2 ^ 32 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : k[j]? with
    | none => decide
    | some v => exact (w' j v e).1
  have ei : BitVec.ofNat 64 i.toNat = i := by simp
  replace E : Enter true env code "divideNEON" [.ofNat 64 (a 0), .ofNat 64 (a 1), .ofNat 64 i.toNat, .ofNat 64 N, last] _ (fun x n => ∃ o ∈ [(0, p, 304), (1, q, 76)], x = (0, a o.1) ∧ n = o.2.2) σ := E
  rw [ei] at E
  obtain ⟨σ', ret, r0, r1⟩ := lagged (l := l) (k := k) (V E.loaded) E ⟨(0, p, 304), .head _, rfl, rfl⟩ ⟨(1, q, 76), .tail _ (.head _), rfl, rfl⟩
    (by simpa using ap') (fl b rfl) entry len len' sk
    (fun j hj => word_copy fun t ht => by
      rw [c0 _ (by omega), ← Nat.add_assoc, List.getD_eq_getElem _ _ (by omega)]; exact held_has (w j _ (List.getElem?_eq_getElem (by omega))) ht)
    (fun o ho => seen_byte (by rw [c1 o ho, words_set w' (by decide) (by omega)])) u (own := fun x => ∃ o ∈ [(0, p, 304), (1, q, 76)], m.opened o.2.1.blk ∧ ∃ j < o.2.2, x = (0, a o.1 + j)) (fun o ho => ⟨_, .head _, op rfl, o, ho, rfl⟩)
    (stored := fun y k => ∃ x ∈ [(0, p, 304), (1, q, 76)], m.opened x.2.1.blk ∧ y = (0, a x.1) ∧ k = x.2.2) (loaded := fun y k => ∃ x ∈ [(0, p, 304), (1, q, 76)], y = (0, a x.1) ∧ k = x.2.2)
    ⟨_, .head _, op rfl, rfl, rfl⟩ ⟨_, .tail _ (.head _), rfl, rfl⟩
  have R : X (Neon.lagCall N b).name [.ptr p, .ptr q, .int i.toNat, .int N] m = some (.unset, List.foldl (fun m o => if m.opened o.2.1.blk then m.write o.2.1 (back σ'.mem (a o.1) o.2.2) else m) m [(0, p, 304), (1, q, 76)]) := by cases b <;> exact R σ' ret
  simp only [List.foldl, op rfl, if_true] at R
  generalize hm : m.write p (back σ'.mem (a 0) 304) = m1 at R
  have ok1 : m1.ok q 76 4 := by rw [← hm]; simpa [Mem.ok_iff] using ok'
  have same (b o) : (if m1.opened q.blk then m1.write q (back σ'.mem (a 1) 76) else m1).cell b o = m1.cell b o := by
    split
    · rw [cell_back ok1]
      split <;> rename_i c
      · obtain ⟨rfl, c1', c2⟩ := c
        obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le c1'
        have h := c1 o (by omega)
        rw [← hm, cell_back ok, if_neg (by simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ap; omega), Nat.add_sub_cancel_left, r1 o (by omega)]
        rw [words_set w' (by decide) (by omega)] at h
        have lt : o / 4 < k.length := by omega
        have := (w' _ _ (List.getElem?_eq_getElem lt)).2 (o % 4) (by omega)
        rw [show q.off + 4 * (o / 4) + o % 4 = q.off + o by omega] at this
        rw [this, seen_byte h, List.getD_eq_getElem _ _ lt]; rfl
      · rfl
    · rfl
  have shape' (b) : shape (if m1.opened q.blk then m1.write q (back σ'.mem (a 1) 76) else m1) b = shape m b := by
    split
    · exact (Mem.shape_write ..).trans (hm ▸ Mem.shape_write ..)
    · exact hm ▸ Mem.shape_write ..
  refine ⟨.unset, _, outside_ran far R, by split <;> simp [← hm], fun b _ => ⟨shape' b, fun o ho => ?_⟩, rfl, _, rfl, ?_⟩
  · rw [same, ← hm, cell_back ok, if_neg fun c => ho ⟨0, true, p, _, .head _, rfl, c⟩]
  · refine ⟨_, p, _, [], rfl, rfl, by split <;> simpa [Mem.ok_iff, ← hm] using ok, fun _ => by split <;> simpa [← hm] using op, fun _ => rfl, by simp [width, Lag.onCall],
      words_back (m := m) (n := 38) (by simp [Lag.onCall]) (fun o ho => by rw [same, ← hm, cell_back ok, if_pos ⟨rfl, by omega, by omega⟩, Nat.add_sub_cancel_left]) r0, by simp, rfl⟩

end NistP.GoSmall.Seam
