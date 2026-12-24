import Proof.Top.SoundMem
/-! # Operations -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {Z : Scene} {s : S}

/-- An operation whose events and final symbolic state are fixed. -/
theorem Acts.fixed {c l run} (ev : List Event) (a : V) (s' : S) (dp : Nat) (top : s'.top = s.top)
    (h : ∀ [Z.At] k m0 σ v m Φ x p, Vals Z.Γ σ l x → Rel Z.E Z.P Z.Γ m0 σ s v m → Calm Z.M Z.ω (run k) σ p Φ →
      ∃ ρ b v' m', action c x ⟨v, m, []⟩ = some (.ok b, ⟨v', m', ev⟩) ∧ a.Is Z.Γ (σ ++ ρ) b ∧
        Rel Z.E Z.P Z.Γ m0 (σ ++ ρ) s' v' m' ∧ Calm Z.M Z.ω (k a s') (σ ++ ρ) (p + dp) Φ) : Acts Z c l s run := fun p =>
  ⟨(· = (ev, a, s', p + dp)), fun _ _ _ x y => x.trans y.symm, fun k m0 σ v m Φ x pre rel calm =>
    let ⟨ρ, b, v', m', h1, h2, h3, h4⟩ := h k m0 σ v m Φ x p pre rel calm
    ⟨ev, a, s', p + dp, ρ, b, v', m', rfl, h1, h2, h3, top, h4⟩⟩

/-- The same, where no new string is made. -/
theorem Acts.same {c l} {run : (V → S → Tree) → Tree} (ev : List Event) (a : V) (s' : S) (top : s'.top = s.top) (e : ∀ k, run k = k a s')
    (h : ∀ m0 σ v m x, Vals Z.Γ σ l x → Rel Z.E Z.P Z.Γ m0 σ s v m →
      ∃ b v' m', action c x ⟨v, m, []⟩ = some (.ok b, ⟨v', m', ev⟩) ∧ a.Is Z.Γ σ b ∧ Rel Z.E Z.P Z.Γ m0 σ s' v' m') :
    Acts Z c l s run := Acts.fixed ev a s' 0 top fun k m0 σ v m Φ x p pre rel calm =>
  let ⟨b, v', m', h1, h2, h3⟩ := h m0 σ v m x pre rel
  ⟨[], b, v', m', h1, by rwa [List.append_nil], by rwa [List.append_nil], by rw [List.append_nil]; rw [e] at calm; exact calm⟩

theorem Acts.stuck {c l} {run : (V → S → Tree) → Tree} {n} (e : ∀ k, run k = .stuck n) : Acts Z c l s run :=
  Acts.fixed [] .top s 0 rfl fun k _ _ _ _ _ _ _ _ _ calm => by rw [e] at calm; exact calm.elim

theorem Vals.zero {Γ σ x} (h : Vals Γ σ [] x) : x = [] := List.eq_nil_of_length_eq_zero h.1.symm
theorem Vals.one {Γ σ a x} (h : Vals Γ σ [a] x) : ∃ y, x = [y] ∧ a.Is Γ σ y := by
  match x, h with
  | [y], h => exact ⟨y, rfl, h.2 (a, y) (by simp)⟩
theorem Vals.two {Γ σ a b x} (h : Vals Γ σ [a, b] x) : ∃ y z, x = [y, z] ∧ a.Is Γ σ y ∧ b.Is Γ σ z := by
  match x, h with
  | [y, z], h => exact ⟨y, z, rfl, h.2 (a, y) (by simp), h.2 (b, z) (by simp)⟩
theorem Vals.three {Γ σ a b c x} (h : Vals Γ σ [a, b, c] x) : ∃ y z w, x = [y, z, w] ∧ a.Is Γ σ y ∧ b.Is Γ σ z ∧ c.Is Γ σ w := by
  match x, h with
  | [y, z, w], h => exact ⟨y, z, w, rfl, h.2 (a, y) (by simp), h.2 (b, z) (by simp), h.2 (c, w) (by simp)⟩

theorem acts_glob {g} : Acts Z (.glob g) [] s fun k => orStuck 15 (Z.E.globs.get g) fun o => k (.ptr ⟨.glob g, 0, o.size, 0, false, none⟩) s := by
  cases e : Z.E.globs.get g with
  | none => exact Acts.stuck fun _ => rfl
  | some o =>
    refine Acts.same [] _ s rfl (fun _ => rfl) fun m0 σ v m x pre rel => ?_
    cases pre.zero
    obtain ⟨L, _, ex, _⟩ := glob_lies (Γ := Z.Γ) (σ := σ) Z.ok.globs rel.loaded e
    have old := (glob_lies (Γ := Z.Γ) (σ := σ) Z.ok.globs rel.ok.loaded e).1.blk
    have lt : g < m.size := L.blk
    refine ⟨.ptr ⟨g, 0, o.size, 0⟩, v, m, ?_, ⟨by simp [Ctx.place, Ctx.blk, Ctx.off, shift], nofun, .inr (rel.ok.size ▸ old)⟩, rel⟩
    simp only [Mem.extent, Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] at ex
    simp only [action, bind_run, look, must, act_run, pure_run, Array.getElem?_eq_getElem lt, ex, Option.map_some]

theorem V.Is.set {Γ σ} {a : V} {x} (e : a.Is Γ σ x) (h1 : a ≠ .top) (h2 : a ≠ .void) : x ≠ .unset := by
  cases a with
  | top => exact absurd rfl h1
  | void => exact absurd rfl h2
  | k | fn => cases e; nofun
  | sym | ptr | far => obtain ⟨rfl, _⟩ := e; nofun

theorem acts_get {x} : Acts Z (.get x) [] s fun k => match s.vars.getD x .top with
    | .top | .void => .stuck 16
    | v => k v s := by
  generalize e : s.vars.getD x .top = a
  by_cases h1 : a = .top
  · subst h1; exact Acts.stuck fun _ => rfl
  by_cases h2 : a = .void
  · subst h2; exact Acts.stuck fun _ => rfl
  refine Acts.same [] a s rfl (fun _ => by cases a <;> first | rfl | contradiction) fun m0 σ v m y pre rel => ?_
  cases pre.zero
  have ha : s.vars[x]? = some a := by
    rw [List.getD_eq_getElem?_getD] at e
    cases k : s.vars[x]? <;> rw [k] at e
    · exact absurd e.symm h1
    · exact congrArg some e
  have i := rel.vars.2 x a ha
  refine ⟨_, v, m, ?_, i, rel⟩
  have ne := i.set h1 h2
  rw [Array.getD_eq_getD_getElem?] at ne ⊢
  cases k : v[x]? <;> rw [k] at ne
  · exact absurd rfl ne
  · simp only [Option.getD_some] at ne
    simp [action, act_run, k, Option.filter, ne]

theorem acts_set {x e a} : Acts Z (.set x e) [a] s fun k => orStuck 17 (setVar s x a) (k a) := by
  cases h : setVar s x a with
  | none => exact Acts.stuck fun _ => rfl
  | some s' =>
    obtain ⟨hx, rfl⟩ := setVar_spec h
    refine Acts.same [] a { s with vars := s.vars.set x a } rfl (fun _ => rfl) fun m0 σ v m y pre rel => ?_
    obtain ⟨y, rfl, i⟩ := pre.one
    refine ⟨y, v.setIfInBounds x y, m, ?_, i, rel.vars' (vars_set rel.vars hx i)⟩
    simp only [action, bind_run, assign, act_run, pure_run, rel.vars.1, hx, ite_true, Option.map_some]

theorem pat_lt {t : Ty} (h : t.bits ≤ 64) (z : Int) : t.pat z < 2 ^ 64 := by
  have p : (0 : Int) < 2 ^ t.bits := Int.pow_pos (by decide)
  have a := Int.emod_nonneg z (Int.ne_of_gt p)
  have b := Int.emod_lt_of_pos z p
  have c : 2 ^ t.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h
  have d : ((2 ^ t.bits : Nat) : Int) = 2 ^ t.bits := by simp
  unfold Ty.pat; omega

theorem total_spec {o t b x y} (h : total o t b = true) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hb : ∀ n, b = .k n → y = n) :
    ∃ r, o.eval t x y = some r ∧ r < 2 ^ 64 ∧
      o.shows x y r = if compares o then [.word r] else match o, b with
        | .shl, .k n | .shr, .k n => [.word n]
        | _, _ => [] := by
  have bit : ∀ c : Bool, c.toNat < 2 ^ 64 := fun c => by cases c <;> decide
  cases o <;> simp only [total, Bool.and_eq_true, Nat.ble_eq, reduceCtorEq] at h
  case add | sub | mul => exact ⟨_, by simp only [Op.eval, Ty.fit, h.1, true_or, ite_true]; rfl, pat_lt h.2 _, rfl⟩
  case and => exact ⟨_, rfl, Nat.and_lt_two_pow _ hy, rfl⟩
  case or => exact ⟨_, rfl, Nat.or_lt_two_pow hx hy, rfl⟩
  case xor => exact ⟨_, rfl, Nat.xor_lt_two_pow hx hy, rfl⟩
  case shl =>
    cases b <;> simp only [Nat.blt_eq, reduceCtorEq, and_false] at h
    cases hb _ rfl
    exact ⟨_, by simp only [Op.eval, Ty.fit, h.1.1, h.2, true_or, and_self, ite_true]; rfl, pat_lt h.1.2 _, rfl⟩
  case shr =>
    cases b <;> simp only [Nat.blt_eq, reduceCtorEq, and_false] at h
    cases hb _ rfl
    exact ⟨_, by simp only [Op.eval, h.2, ite_true]; rfl, pat_lt h.1 _, rfl⟩
  all_goals exact ⟨_, rfl, bit _, rfl⟩

theorem nat_lt64 {σ} {l : Str} (h : l.len ≤ 8) : l.nat σ < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (nat_lt l) (Nat.pow_le_pow_right (n := 256) (by decide) h)

theorem fresh_word {E P Γ m0 σ v m r} (rel : Rel E P Γ m0 σ s v m) (h : r < 2 ^ 64) :
    (fresh s).1.Is Γ (σ ++ [word r]) (.int r) ∧ Rel E P Γ m0 (σ ++ [word r]) (fresh s).2 v m := by
  have := fresh_is (Γ := Γ) (σ := σ) (b := word r) (by simp [word])
  rw [little_word h, ← rel.next] at this
  exact ⟨this, rel.extend (ρ := [word r])⟩

theorem bin_run {o t c d x y r v m} (e : Op.eval o t x y = some r) :
    action (.bin o t c d) [.int x, .int y] ⟨v, m, []⟩ = some (.ok (.int r), ⟨v, m, (o.shows x y r).reverse⟩) := by
  simp only [action, bind_run, must, see, act_run, pure_run, e, Option.map_some, List.append_nil]

theorem acts_sym {o t c d} {a b : V} : Acts Z (.bin o t c d) [a, b] s fun k => match a.str, b.str with
    | some x, some y => bif total o t b then .bin o t x y (k (fresh s).1 (fresh s).2) else .stuck 2
    | _, _ => .stuck 3 := by
  cases ha : a.str with
  | none => exact Acts.stuck fun _ => rfl
  | some x =>
  cases hb : b.str with
  | none => exact Acts.stuck fun _ => rfl
  | some y =>
  cases ht : total o t b with
  | false => exact Acts.stuck fun _ => rfl
  | true =>
  intro p
  refine ⟨fun z => ∃ r, (compares o = true → Sees Z.ω p ([], [r])) ∧ z = (List.reverse (if compares o then [.word r] else match o, b with
    | .shl, .k n | .shr, .k n => [.word n]
    | _, _ => []), (fresh s).1, (fresh s).2, p + 1), ?_, fun k m0 σ v m Φ g pre rel calm => ?_⟩
  · rintro q _ _ ⟨r, h1, rfl⟩ ⟨r', h2, rfl⟩
    cases hc : compares o
    · rfl
    · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 q
      cases (h1 hc f hf).symm.trans (h2 hc f hf); rfl
  · obtain ⟨u, w, rfl, i, j⟩ := pre.two
    obtain ⟨rfl, _, l1, _⟩ := V.str_is i ha
    obtain ⟨rfl, _, l2, _⟩ := V.str_is j hb
    obtain ⟨r, e, lt, sh⟩ := total_spec (x := x.nat σ) (y := y.nat σ) ht (nat_lt64 l1) (nat_lt64 l2) fun n hn => by
      subst hn; exact Val.int.inj j
    obtain ⟨c1, c2⟩ := calm r e lt
    obtain ⟨f1, f2⟩ := fresh_word rel lt
    exact ⟨_, _, _, _, [word r], .int r, v, m, ⟨r, c1, rfl⟩, sh ▸ bin_run e, f1, f2, rfl, c2⟩

theorem acts_bin {o t c d a b} : Acts Z (.bin o t c d) [a, b] s (bin o t a b s) := by
  unfold bin
  split
  · rename_i x y
    cases e : o.eval t x y with
    | none => exact Acts.stuck fun _ => rfl
    | some r =>
      refine Acts.same (o.shows x y r).reverse (.k r) s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
      obtain ⟨u, w, rfl, rfl, rfl⟩ := pre.two
      exact ⟨_, v, m, bin_run e, rfl, rel⟩
  · exact acts_sym

theorem small_val {σ} {t : Ty} {l : Str} (h : small t l = true) : t.val (l.nat σ) = l.nat σ := by
  unfold Ty.val
  rw [ite_eq_right]
  rintro ⟨a, b⟩
  simp only [small, a, Bool.not_true, Bool.false_or, Nat.blt_eq] at h
  have c := nat_lt (σ := σ) l
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at c
  have : 2 ^ (8 * l.len + 1) ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) h
  omega

theorem acts_cast {f t c a} : Acts Z (.cast f t c) [a] s (cast f t a s) := by
  unfold cast
  split
  · refine Acts.same [] _ s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
    obtain ⟨u, rfl, rfl⟩ := pre.one
    exact ⟨_, v, m, rfl, rfl, rel⟩
  · rename_i l
    cases h : small f l && Nat.ble (8 * l.len) t.bits with
    | true =>
      refine Acts.same [] _ s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
      obtain ⟨u, rfl, rfl, i⟩ := pre.one
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      refine ⟨_, v, m, rfl, ⟨?_, i⟩, rel⟩
      have c := nat_lt (σ := σ) l
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at c
      have c := Nat.lt_of_lt_of_le c (Nat.pow_le_pow_right (by decide) h.2)
      rw [small_val h.1, Ty.pat, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast c), Int.toNat_natCast]
    | false =>
      cases h' : Nat.ble t.bits 64 with
      | false => exact Acts.stuck fun _ => rfl
      | true =>
        refine Acts.fixed [] (fresh s).1 (fresh s).2 0 rfl fun k m0 σ v m Φ g p pre rel calm => ?_
        obtain ⟨u, rfl, rfl, i⟩ := pre.one
        obtain ⟨f1, f2⟩ := fresh_word rel (pat_lt (Nat.le_of_ble_eq_true h') (f.val (l.nat σ)))
        exact ⟨_, _, v, m, rfl, f1, f2, calm⟩
  · exact Acts.stuck fun _ => rfl

theorem place_with {Γ : Ctx} {σ} (p : Place) (o : Nat) (x : Option Ix) :
    Γ.place σ { p with off := o, ix := x } = { Γ.place σ p with off := Γ.off p.r + o + shift σ x } := by
  obtain ⟨r, lo, hi, off, wh, ix⟩ := p
  cases r <;> cases wh <;> rfl

theorem acts_step {z t c d p i} : Acts Z (.step z t c d) [p, i] s (step Z.E z t p i s) := by
  unfold step
  split
  · rename_i p n
    dsimp only
    split
    · rename_i h
      refine Acts.same [] _ s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
      obtain ⟨u, w, rfl, ⟨rfl, k⟩, rfl⟩ := pre.two
      obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 h.2.2
      obtain ⟨b1, b2, _⟩ := place_bounds (σ := σ) Z.ok.globs rel e
      have sh := shift_le k
      have p2 := (place_spec (Γ := Z.Γ) (σ := σ) p).2
      refine ⟨_, v, m, ?_, ⟨rfl, k⟩, rel⟩
      simp only [action]
      rw [ite_eq_left (by omega), place_with p (↑p.off + z * t.val n).toNat p.ix, pure_run]
      congr 5; omega
    · exact Acts.stuck fun _ => rfl
  · rename_i p x
    dsimp only
    cases h : p.ix.isNone && small t [.seg x] && (decide (0 ≤ z) && Nat.blt 0 x.n) &&
        (access Z.E s { p with ix := some ⟨x, z.toNat, Z.E.most⟩ } 0 1).isSome with
    | false => exact Acts.stuck fun _ => rfl
    | true =>
      refine Acts.fixed [] (.ptr { p with ix := some ⟨x, z.toNat, Z.E.most⟩ }) s 0 rfl fun k m0 σ v m Φ g q pre rel calm => ?_
      obtain ⟨u, w, rfl, ⟨rfl, kp⟩, rfl, i⟩ := pre.two
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, Nat.blt_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3, y⟩, h4⟩ := h
      obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 h4
      have a := access_spec e
      obtain ⟨b1, b2, _⟩ := place_bounds (σ := σ) Z.ok.globs rel e
      have p2 := (place_spec (Γ := Z.Γ) (σ := σ) p).2
      rw [place_with p p.off] at b1 b2
      simp only [h1, shift, reach] at a b1 b2 p2
      have lt : x.a < σ.length := by
        have := i.2.2 0 (by simpa [Str.len, Piece.len] using y)
        simp only [Str.Is, Piece.len, y, ite_true] at this
        exact this.1
      have le := Nat.mul_le_mul_left z.toNat calm.1
      have cz : z * (Str.nat σ [.seg x] : Int) = (z.toNat * x.nat σ : Nat) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg h3]; rfl
      refine ⟨[], .ptr (Z.Γ.place σ { p with ix := some ⟨x, z.toNat, Z.E.most⟩ }), v, m, ?_, ?_, by rwa [List.append_nil], by rw [List.append_nil]; exact calm.2⟩
      rotate_left
      · rw [List.append_nil]; exact ⟨rfl, fun y hy => by cases hy; exact ⟨lt, calm.1⟩, kp.2⟩
      · simp only [action, small_val h2, cz]
        rw [ite_eq_left (by omega), place_with p p.off (some ⟨x, z.toNat, Z.E.most⟩), pure_run]
        simp only [shift]
        congr 5; omega
  · exact Acts.stuck fun _ => rfl

theorem acts_narrow {c d p n} : Acts Z (.narrow c d) [p, n] s fun k => match p, n with
    | .ptr p, .k m => bif p.ix.isNone && (access Z.E s p m 1).isSome then
        k (.ptr { p with lo := p.off, hi := p.off + m, whole := false }) s else .stuck 18
    | _, _ => .stuck 19 := by
  split
  · rename_i p n
    cases h : p.ix.isNone && (access Z.E s p n 1).isSome with
    | false => exact Acts.stuck fun _ => rfl
    | true =>
      refine Acts.same [] _ s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
      obtain ⟨u, w, rfl, ⟨rfl, k⟩, rfl⟩ := pre.two
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 h.2
      obtain ⟨_, _, _, _, ok, p1, p2, _⟩ := access_ok Z.ok.globs rel k e
      rw [Mem.ok_iff] at ok
      refine ⟨_, v, m, ?_, ⟨rfl, k⟩, rel⟩
      simp only [action]
      rw [ite_eq_left ⟨ok.2.1, ok.2.2.1⟩, pure_run, p1, p2]
      obtain ⟨r, lo, hi, off, wh, ix⟩ := p
      cases h.1
      cases r <;> simp [Ctx.place, shift, Nat.add_assoc]
  · exact Acts.stuck fun _ => rfl

/-- The cells at a place without index. -/
theorem read_mid {E P Γ m0 σ v m} {p : Place} {n al o} (hg : Globs E P) (rel : Rel E P Γ m0 σ s v m) (k : p.Known Γ σ)
    (e : access E s p n al = some o) (ix : p.ix = none) : (o.l.mid p.off n).len = n ∧ Γ.place σ p = Γ.place [] p ∧
      ∀ i, i < n → (o.l.mid p.off n).Is Γ σ i ((m.read (Γ.place σ p) n).getD i .unset) := by
  obtain ⟨_, L, le, _, _, p1, p2, _⟩ := access_ok hg rel k e
  refine ⟨len_mid (by rw [L.len]; omega), by simp only [Ctx.place, ix, shift], fun i hi => Is_mid hi ?_⟩
  have := L.cells (p.off + i) (by omega)
  simp only [Mem.read, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, p1, p2,
    ix, shift, Nat.add_zero, Nat.add_assoc]
  exact this

theorem number_cells : ∀ b : Bytes, number (cells b) = some (Spec.Keccak.little b)
  | [] => rfl
  | x :: b => by simp only [cells, List.map_cons, number] at *; rw [← cells, number_cells b]; rfl

theorem decode_cells (b : Bytes) : decode (cells b) = some (.int (Spec.Keccak.little b)) := by
  rw [← Option.map_some, ← number_cells]; cases b <;> rfl

theorem link_ptr {Γ : Ctx} {σ} (w : Link) : ∃ q, Γ.link σ w = .ptr q := by cases w <;> exact ⟨_, rfl⟩

theorem list_of {l k : List Cell} (n : Nat) (a : l.length = n) (b : k.length = n) (h : ∀ i, i < n → k[i]? = some (l.getD i .unset)) : l = k := by
  refine List.ext_getElem (a.trans b.symm) fun i h1 h2 => ?_
  have := h i (a ▸ h1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, Option.some.injEq] at this
  exact this.symm

theorem decode_link {Γ σ w} {l : List Cell} (n : l.length = 8) (h : ∀ i, i < 8 → Str.Is Γ σ [.link w 0 8] i (l.getD i .unset)) :
    decode l = some (Γ.link σ w) ∧ (∀ p, w = .near p → p.Known Γ σ) ∧ ∀ a, w = .far a → (Γ.far a).isSome = true := by
  have h : ∀ i, i < 8 → Piece.Is Γ σ i (l.getD i .unset) (.link w 0 8) := fun i hi => by
    have := h i hi
    simpa only [Str.Is, Piece.len, hi, ite_true] using this
  refine ⟨?_, (h 0 (by decide)).1, (h 0 (by decide)).2.1⟩
  obtain ⟨q, e⟩ := link_ptr (Γ := Γ) (σ := σ) w
  have : l = (List.range 8).map (.part (.ptr q)) := list_of 8 n (by simp) fun i hi => by
    have := (h i hi).2.2
    rwa [e, Nat.zero_add] at this
  rw [this, e]; simp [decode, List.range_succ]

theorem data_cells {Γ σ} {x : Str} {l : List Cell} (d : x.all Piece.data = true) (n : l.length = x.len)
    (h : ∀ i, i < x.len → x.Is Γ σ i (l.getD i .unset)) : l = cells (x.bytes σ) ∧ x.Has Γ σ := by
  have k : ∀ i, i < x.len → l.getD i .unset = .byte ⟨(x.byte σ i).getD 0⟩ := fun i hi => by
    obtain ⟨y, h1, h2⟩ := Is_data d hi (h i hi)
    rw [h1, h2]; rfl
  exact ⟨list_of x.len n (by simp [cells]) fun i hi => by rw [k i hi]; simp [cells, Str.bytes, hi], fun i hi => k i hi ▸ h i hi⟩

theorem num_is {Γ σ} {x : Str} (d : x.all Piece.data = true) (n : x.len ≤ 8) (h : x.Has Γ σ) : (num x).Is Γ σ (.int (x.nat σ)) := by
  unfold num; split
  · exact congrArg Val.int (const_nat _ _)
  · exact ⟨rfl, d, n, h⟩

def touch (Γ : Ctx) (p : Place) (n : Nat) : Event := .touch (Γ.place [] p).blk (Γ.place [] p).off n

theorem acts_load {n c p} : Acts Z (.load n c) [p] s fun k => orStuck 20 (load Z.E n p s) (k · s) := by
  cases h : load Z.E n p s with
  | none => exact Acts.stuck fun _ => rfl
  | some a =>
    unfold load at h
    split at h
    case h_2 => cases h
    rename_i p
    split at h
    case h_2 => cases h
    rename_i o e
    rw [Bool.cond_eq_ite] at h
    split at h
    case isFalse => cases h
    rename_i ix
    refine Acts.same [touch Z.Γ p n] a s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
    obtain ⟨u, rfl, rfl, k⟩ := pre.one
    obtain ⟨r1, r2, r3⟩ := read_mid Z.ok.globs rel k e (Option.isNone_iff_eq_none.1 ix)
    have ok := (access_ok Z.ok.globs rel k e).2.2.2.2.1
    suffices ∃ b, decode (m.read (Z.Γ.place σ p) n) = some b ∧ a.Is Z.Γ σ b by
      obtain ⟨b, h1, h2⟩ := this
      refine ⟨b, v, m, ?_, h2, rel⟩
      simp [action, fetch, bind_run, need, see, look, must, act_run, ok, h1, touch, ← r2]
    split at h
    · rename_i q hq
      cases h; rw [hq] at r1 r3; cases r1
      obtain ⟨d1, d2, _⟩ := decode_link (Mem.length_read ..) r3
      exact ⟨_, d1, rfl, d2 _ rfl⟩
    · rename_i q hq
      cases h; rw [hq] at r1 r3; cases r1
      obtain ⟨d1, _, d2⟩ := decode_link (Mem.length_read ..) r3
      exact ⟨_, d1, rfl, d2 _ rfl⟩
    · rw [Bool.cond_eq_ite] at h
      split at h <;> cases h
      rename_i y
      simp only [Bool.and_eq_true, Nat.ble_eq] at y
      obtain ⟨d1, d2⟩ := data_cells y.1 ((Mem.length_read ..).trans r1.symm) fun i hi => r3 i (r1 ▸ hi)
      exact ⟨_, d1 ▸ decode_cells _, num_is y.1 (r1.symm ▸ y.2) d2⟩

/-- Cells that fit the string are written. -/
theorem put_ok {E P Γ m0 σ v m} {p : Place} {al o} {x : Str} {l : List Cell} (hg : Globs E P) (rel : Rel E P Γ m0 σ s v m)
    (k : p.Known Γ σ) (e : access E s p x.len al = some o) (w : writable p o = true) (n : l.length = x.len)
    (h : ∀ i, i < x.len → x.Is Γ σ i (l.getD i .unset) ∧ ((∃ j, p.r = .loc j) ∨ plainCell (l.getD i .unset)))
    (b : l.all (·.before (Γ.blk p.r + 1)) = true) (ev : List Event) :
    put (Γ.place σ p) l al ⟨v, m, ev⟩ = some (.ok (), ⟨v, m.write (Γ.place σ p) l, touch Γ p x.len :: ev⟩) ∧
      Rel E P Γ m0 σ (write E s p o x) v (m.write (Γ.place σ p) l) := by
  obtain ⟨_, L, le, _, _, p1, p2, room⟩ := access_ok hg rel k e
  have ix := (writable_spec w).2.1
  have r2 : Γ.place [] p = Γ.place σ p := by simp only [Ctx.place, ix, shift]
  have := L.room
  simp only [ix, shift, reach, Nat.add_zero] at p2 le
  refine ⟨by simp only [put, bind_run, need, see, NistP.Edge.change, act_run, n, room w, p1, touch, r2, b, Bool.and_self, ite_true, Option.map_some,
    List.reverse_singleton, List.singleton_append], ?_⟩
  refine write_ok hg rel k e w (Mem.size_write ..) (fun _ => Mem.shape_write ..) (fun i hi => ?_) fun c i hc => ?_
  · rw [Mem.cell_write, p1, p2, ite_eq_left ⟨rfl, by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]
    exact ⟨(h i hi).1, (h i hi).2.imp_right .inr⟩
  · rw [Mem.cell_write, p1, p2, ite_eq_right (by omega)]

theorem plain_before {l : List Cell} (b : Nat) (h : ∀ i, i < l.length → plainCell (l.getD i .unset)) : l.all (·.before b) = true :=
  List.all_eq_true.2 fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := h i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    rcases this with e | ⟨x, e⟩ <;> rw [e] <;> rfl

theorem cells_is {Γ σ} {x : Str} (h : x.Has Γ σ) : (cells (x.bytes σ)).length = x.len ∧ ∀ i, i < x.len →
    x.Is Γ σ i ((cells (x.bytes σ)).getD i .unset) ∧ plainCell ((cells (x.bytes σ)).getD i .unset) := by
  refine ⟨by simp [cells], fun i hi => ?_⟩
  have : (cells (x.bytes σ)).getD i .unset = .byte ⟨(x.byte σ i).getD 0⟩ := by simp [cells, Str.bytes, hi]
  rw [this]; exact ⟨h i hi, .inr ⟨_, rfl⟩⟩

theorem stored_ok {E P Γ m0 σ r n a x y} (ok : Ctx.Ok Γ E P m0) (h : stored r n a = some x) (i : V.Is Γ σ a y) :
    x.len = n ∧ ∃ l, encode n y = some l ∧ l.length = n ∧ l.all (·.before (Γ.blk r + 1)) = true ∧
      ∀ i, i < n → x.Is Γ σ i (l.getD i .unset) ∧ ((∃ j, r = .loc j) ∨ plainCell (l.getD i .unset)) := by
  have data : ∀ {x : Str}, x.len = n → x.Has Γ σ → encode n y = some (cells (x.bytes σ)) → x.len = n ∧ ∃ l, encode n y = some l ∧
      l.length = n ∧ l.all (·.before (Γ.blk r + 1)) = true ∧
      ∀ i, i < n → x.Is Γ σ i (l.getD i .unset) ∧ ((∃ j, r = .loc j) ∨ plainCell (l.getD i .unset)) := fun hl hh he => by
    obtain ⟨c1, c2⟩ := cells_is hh
    exact ⟨hl, _, he, c1.trans hl, plain_before _ fun i hi => (c2 i (c1 ▸ hi)).2, fun i hi => ⟨(c2 i (hl ▸ hi)).1, .inr (c2 i (hl ▸ hi)).2⟩⟩
  have link : ∀ w, (bif Nat.beq n 8 && older r w then some [Piece.link w 0 8] else none) = some x → y = Γ.link σ w →
      (∀ p, w = .near p → p.Known Γ σ) → (∀ a, w = .far a → (Γ.far a).isSome = true) → x.len = n ∧ ∃ l, encode n y = some l ∧
      l.length = n ∧ l.all (·.before (Γ.blk r + 1)) = true ∧
      ∀ i, i < n → x.Is Γ σ i (l.getD i .unset) ∧ ((∃ j, r = .loc j) ∨ plainCell (l.getD i .unset)) := fun w h e k1 k2 => by
    rw [Bool.cond_eq_ite] at h
    split at h <;> cases h
    rename_i c
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    obtain ⟨rfl, c⟩ := c
    obtain ⟨j, rfl⟩ : ∃ j, r = .loc j := by cases r <;> first | exact ⟨_, rfl⟩ | cases c
    obtain ⟨q, hq⟩ := link_ptr (Γ := Γ) (σ := σ) w
    have old : q.blk < Γ.size + j + 1 := by
      cases w with
      | far a => obtain ⟨q', h1, h2⟩ := far_old (σ := σ) ok (k2 a rfl); cases hq.symm.trans h1; omega
      | near p =>
        cases hq
        rw [(place_spec p).1]
        rcases (k1 p rfl).2 with ⟨i, hi⟩ | hi
        · obtain ⟨r, _⟩ := p
          cases hi
          have := Nat.le_of_ble_eq_true c
          simp only [Ctx.blk]; omega
        · omega
    subst e
    refine ⟨rfl, (List.range 8).map (.part (.ptr q)), by rw [hq]; rfl, rfl, by simp [Cell.before, Val.before, Ctx.blk, old],
      fun i hi => ⟨?_, .inl ⟨_, rfl⟩⟩⟩
    simp only [Str.Is, Piece.len, hi, ite_true, Piece.Is]
    exact ⟨k1, k2, by rw [hq]; simp [encode, hi]⟩
  cases a <;> simp only [stored, reduceCtorEq, Option.some.injEq] at h
  · subst h; cases i
    refine data (by simp [Str.len, Piece.len]) (const_has _ _) ?_
    rw [encode_cells, const_bytes]
    exact congrArg (some <| cells ·) (List.map_congr_left fun i hi => (byte_mod _ _ _ (List.mem_range.1 hi)).symm)
  · subst h
    obtain ⟨rfl, d, _, hh⟩ := i
    obtain ⟨_, f2, f3, _⟩ := fit_is n d hh
    exact data (len_fit _ _) f2 f3
  · exact link _ h i.1 (fun p e => by cases e; exact i.2) nofun
  · exact link _ h i.1 nofun fun a e => by cases e; exact i.2

theorem acts_store {n c d p a} : Acts Z (.store n c d) [p, a] s fun k => orStuck 21 (store Z.E n p a s) (k a) := by
  cases h : store Z.E n p a s with
  | none => exact Acts.stuck fun _ => rfl
  | some s' =>
    unfold store at h
    split at h
    case h_2 => cases h
    rename_i p
    split at h
    case h_2 => cases h
    rename_i o x e hx
    rw [Bool.cond_eq_ite] at h
    split at h <;> cases h
    rename_i w
    refine Acts.same [touch Z.Γ p n] a (write Z.E s p o x) rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
    obtain ⟨u, y, rfl, ⟨rfl, k⟩, i⟩ := pre.two
    obtain ⟨rfl, l, e1, e2, e3, e4⟩ := stored_ok rel.ok hx i
    obtain ⟨r1, r2⟩ := put_ok Z.ok.globs rel k e w e2 e4 e3 []
    exact ⟨y, v, _, by simp only [action, bind_run, must, act_run, e1, Option.map_some, r1, pure_run], i, r2⟩

theorem acts_copy {o c d e a b n} : Acts Z (.copy o c d e) [a, b, n] s fun k => orStuck 22 (copy Z.E o a b n s) (k a) := by
  cases h : copy Z.E o a b n s with
  | none => exact Acts.stuck fun _ => rfl
  | some s' =>
    unfold copy at h
    split at h
    case h_2 => cases h
    rename_i p q n
    split at h
    case h_2 => cases h
    rename_i x y ex ey
    dsimp only at h
    rw [Bool.cond_eq_ite] at h
    split at h <;> cases h
    rename_i w
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at w
    obtain ⟨⟨⟨w, ix⟩, ap⟩, pl⟩ := w
    refine Acts.same [touch Z.Γ p n, touch Z.Γ q n] _ (write Z.E s p x (y.l.mid q.off n)) rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
    obtain ⟨_, _, _, rfl, ⟨rfl, kp⟩, ⟨rfl, kq⟩, rfl⟩ := pre.three
    obtain ⟨r1, r2, r3⟩ := read_mid Z.ok.globs rel kq ey ix
    have ok := (access_ok Z.ok.globs rel kq ey).2.2.2.2.1
    have plain : ∀ i, i < n → plainCell ((m.read (Z.Γ.place σ q) n).getD i .unset) := fun i hi => Is_plain pl (r1.symm ▸ hi) (r3 i hi)
    obtain ⟨t1, t2⟩ := put_ok Z.ok.globs rel kp (r1.symm ▸ ex) w ((Mem.length_read ..).trans r1.symm)
      (fun i hi => ⟨r3 i (r1 ▸ hi), .inr (plain i (r1 ▸ hi))⟩) (plain_before _ fun i hi => plain i (by simpa using hi)) [touch Z.Γ q n]
    refine ⟨_, v, _, ?_, ⟨rfl, kp⟩, t2⟩
    have c : (o || (Z.Γ.place σ p).apart n (Z.Γ.place σ q) n) = true :=
      Bool.or_eq_true _ _ ▸ ap.imp_right fun z => apart_ok Z.ok.globs rel kp kq ex ey w (.inl z)
    rw [r1] at t1
    have f : fetch (Z.Γ.place σ q) n 1 ⟨v, m, []⟩ = some (.ok (m.read (Z.Γ.place σ q) n), ⟨v, m, [touch Z.Γ q n]⟩) := by
      simp [fetch, bind_run, need, see, look, act_run, ok, touch, ← r2]
    simp only [action, c, ite_true, bind_run, f, t1, pure_run]

theorem acts_fill {c d e a b n} : Acts Z (.fill c d e) [a, b, n] s fun k => orStuck 23 (fill Z.E a b n s) (k a) := by
  cases h : fill Z.E a b n s with
  | none => exact Acts.stuck fun _ => rfl
  | some s' =>
    unfold fill at h
    split at h
    case h_2 => cases h
    rename_i p n
    split at h
    case h_2 => cases h
    rename_i x ex
    rw [Bool.cond_eq_ite] at h
    split at h <;> cases h
    rename_i w
    refine Acts.same [touch Z.Γ p n] _ (write Z.E s p x [.const 0 n]) rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
    obtain ⟨_, _, _, rfl, ⟨rfl, kp⟩, rfl, rfl⟩ := pre.three
    have ln : Str.len [.const 0 n] = n := by simp [Str.len, Piece.len]
    have cell : ∀ i, i < n → (List.replicate n (Cell.byte (UInt8.ofNat 0))).getD i .unset = .byte 0 := fun i hi => by simp [hi]
    obtain ⟨t1, t2⟩ := put_ok (x := [.const 0 n]) (l := List.replicate n (.byte (UInt8.ofNat 0))) Z.ok.globs rel kp (ln.symm ▸ ex) w
      (by simp [ln]) (fun i hi => by
        rw [ln] at hi
        rw [cell i hi]
        exact ⟨by simp [Str.Is, Piece.len, hi, Piece.Is, Piece.byte], .inr (.inr ⟨_, rfl⟩)⟩)
      (by simp [Cell.before]) []
    rw [ln] at t1
    exact ⟨_, v, _, by simp only [action, bind_run, t1, pure_run], ⟨rfl, kp⟩, t2⟩

theorem acts_apart {c d e f a b x y} :
    Acts Z (.apart c d e f) [a, b, x, y] s fun k => bif separate Z.E a b x y s then k .void s else .stuck 43 := by
  cases h : separate Z.E a b x y s with
  | false => exact Acts.stuck fun _ => rfl
  | true =>
    unfold separate at h
    split at h
    case h_2 => cases h
    split at h
    case h_2 => cases h
    rename_i p n q k _ _ o o' e1 e2
    simp only [Bool.and_eq_true] at h
    refine Acts.same [] .void s rfl (fun _ => rfl) fun m0 σ v m g pre rel => ?_
    match g, pre with
    | [g1, g2, g3, g4], pre =>
      obtain ⟨rfl, kp⟩ := pre.2 (.ptr p, g1) (by simp)
      obtain rfl := pre.2 (.k n, g2) (by simp)
      obtain ⟨rfl, kq⟩ := pre.2 (.ptr q, g3) (by simp)
      obtain rfl := pre.2 (.k k, g4) (by simp)
      exact ⟨_, v, m, by simp only [action, apart_ok Z.ok.globs rel kp kq e1 e2 h.1 (.inl h.2), ite_true, pure_run], rfl, rel⟩

end PQ.Top
