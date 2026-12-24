import Proof.Join.StandStr
import NistP.Edge.Lists
/-! # The runs of the stand-ins -/
namespace PQ.Join
open NistP.Edge Top

variable {Q : Program} {X : Outside} {Λ : Leak}

theorem seq_inv {a b v m e v' m' l} (D : Ev Q X Λ (.code (.seq a b)) v m e v' m' l) :
    (∃ x v1 m1 l1 l2, Ev Q X Λ (.code a) v m (.ok x) v1 m1 l1 ∧ Ev Q X Λ (.code b) v1 m1 e v' m' l2 ∧ l = l2 ++ l1) ∨
      ∃ j, Ev Q X Λ (.code a) v m (.error j) v' m' l := by
  cases D with
  | op o | opJump o => cases o
  | seq h k => exact .inl ⟨_, _, _, _, _, h, k, rfl⟩
  | jump c h => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact .inr ⟨_, h⟩

theorem seq_simple {a b v m e v' m' l} (s : simple a = true) (D : Ev Q X Λ (.code (.seq a b)) v m e v' m' l) :
    ∃ x m1 l1 l2, Str v a m x m1 l1 ∧ Ev Q X Λ (.code b) v m1 e v' m' l2 ∧ l = l2 ++ l1 := by
  rcases seq_inv D with ⟨_, _, _, _, _, h, k, rfl⟩ | ⟨_, h⟩
  · obtain ⟨x, -, rfl, h⟩ := straight h s; exact ⟨_, _, _, _, h, k, rfl⟩
  · exact nomatch straight h s

theorem arguments_foldr : ∀ l : List Code, arguments (l.foldr .arg .nil) = l ∧ closed (l.foldr .arg .nil) = true
  | [] => ⟨rfl, rfl⟩
  | _ :: r => ⟨congrArg _ (arguments_foldr r).1, (arguments_foldr r).2⟩

theorem fn_iff {h v m e v' m' l} : Ev Q X Λ (.code (.fn h)) v m e v' m' l ↔ e = .ok [.fn h] ∧ v' = v ∧ m' = m ∧ l = [] :=
  have k : Ev Q X Λ (.code (.fn h)) v m (.ok [.fn h]) v m [] := .op (e := .ok _) (l2 := []) rfl .nil rfl
  ⟨fun D => D.det k, fun ⟨a, b, c, d⟩ => by rw [a, b, c, d]; exact k⟩

theorem calling_iff {h g v m e v' m' l} (hh : Q.funcs.lookup h = none) (s : g.all simple = true) :
    Ev Q X Λ (.code (calling h g)) v m e v' m' l ↔ ∃ b m1 l1 r, Chain v g m b m1 l1 ∧ .unset ∉ b ∧ X h b m1 = some (r, m') ∧
      e = .ok [r] ∧ v' = v ∧ l = Λ h b m1 ++ .call h b :: l1 := by
  have A := arguments_foldr g
  refine ⟨fun D => ?_, fun ⟨b, m1, l1, r, c, u, x, e, v, l⟩ => ?_⟩
  · cases D with
    | op o | opJump o => cases o
    | jump c k => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (fn_iff.1 k).1
    | callJump _ k => rw [A.1] at k; exact nomatch straight k s
    | call k1 _ k2 u k3 =>
      obtain ⟨e, rfl, rfl, rfl⟩ := fn_iff.1 k1; cases e
      rw [A.1] at k2
      obtain ⟨_, e, rfl, c⟩ := straight k2 s; cases e
      cases k3 with
      | inside k => cases hh.symm.trans k
      | outside _ x => exact ⟨_, _, _, _, c, u, x, rfl, rfl, by simp⟩
  · subst e v l
    simpa [calling] using Ev.call (fn_iff.2 ⟨rfl, rfl, rfl, rfl⟩) A.2 (A.1.symm ▸ c.ev) u (.outside hh x)

/-- The local object of `noting`. -/
def record (i : Nat) (p q : Ptr) : Block := ⟨(parts (.ptr p) ++ parts (.ptr q) ++ List.replicate i Cell.unset).toArray, true, 8, none, 0⟩

def Storable (m : Mem) (p : Ptr) : Prop := p.lo ≤ p.off ∧ p.off ≤ p.hi ∧ p.blk ≤ m.size

theorem pointer_iff {v j m x m' l} : Str v (.step 1 u64 (.get j) (.num 0)) m x m' l ↔
    ∃ p, v[j]? = some (.ptr p) ∧ p.lo ≤ p.off ∧ p.off ≤ p.hi ∧ x = .ptr p ∧ m' = m ∧ l = [] := by
  refine ⟨fun h => ?_, fun ⟨p, h, a, b, e, k, c⟩ => ?_⟩
  · cases h with | step h k c =>
    cases h; cases k
    simp only [Ty.val, u64] at c ⊢
    exact ⟨_, ‹_›, by simpa using c.1, by simpa using c.2, by simp⟩
  · subst e k c
    simpa [Ty.val, u64] using Str.step (z := 1) (t := u64) (m := m') (.get h nofun) (.num (n := 0)) (by simp [Ty.val, u64, a, b])

theorem noting_iff {i x c} {v : Array Val} {m e v' m' l} (hx : 2 < x) : Ev Q X Λ (.code (noting i x c)) v m e v' m' l ↔ x < v.size ∧
    ∃ p q e1 v1 m1 l1, v[1]? = some (.ptr p) ∧ v[2]? = some (.ptr q) ∧ Storable m p ∧ Storable m q ∧
      Ev Q X Λ (.code c) (v.setIfInBounds x (.ptr ⟨m.size, 0, 16 + i, 0⟩)) (m.push (record i p q)) e1 v1 m1 l1 ∧
      e = e1.outlive m.size ∧ v' = v1.map (·.outlive m.size) ∧ m' = m1.shrink m.size ∧
      l = l1 ++ [.touch m.size 8 8, .touch m.size 0 8, .word (16 + i)] := by
  have w (p q : Ptr) : Mem.write (Mem.write (m.push ⟨.replicate (16 + i) .unset, true, 8, none, 0⟩) ⟨m.size, 0, 16 + i, 0⟩ (parts (.ptr p)))
      ⟨m.size, 0, 16 + i, 8⟩ (parts (.ptr q)) = m.push (record i p q) := by
    rw [← List.toArray_replicate, Mem.write_push_eq _ _ _ _ _ _ _ rfl, Mem.write_push_eq _ _ _ _ _ _ _ rfl, record,
      Mem.overlay_eq (List.replicate ..) _ _ (by simp [length_parts]; omega), Mem.overlay_eq _ _ _ (by simp [splice, length_parts]; omega)]
    simp [splice, parts, List.range_succ, show 16 + i = i + 16 by omega, List.replicate_succ]
  refine ⟨fun D => ?_, fun ⟨lt, p, q, e1, v1, m1, l1, h1, h2, s1, s2, D, e, v, m, l⟩ => ?_⟩
  · cases D with
    | op o | opJump o => cases o
    | jump c k => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact nomatch straight k rfl
    | scope k lt D =>
      obtain ⟨_, e, rfl, k⟩ := straight k rfl; cases e; cases k
      obtain ⟨_, _, _, _, a, D1, rfl⟩ := seq_simple rfl D
      obtain ⟨_, _, _, _, b, D2, rfl⟩ := seq_simple rfl D1
      clear D D1
      cases a with | store a1 a2 a3 a4 a5 =>
      cases b with | store b1 b2 b3 b4 b5 =>
      obtain ⟨p, h1, p1, p2, rfl, rfl, rfl⟩ := pointer_iff.1 a2
      obtain ⟨q, h2, q1, q2, rfl, rfl, rfl⟩ := pointer_iff.1 b2
      cases a1 with | get a1 =>
      cases b1 with | step b1 b6 =>
      cases b1 with | get b1 =>
      cases b6; cases a3; cases b3
      simp only [Array.getElem?_setIfInBounds, lt, ite_true, Option.some.injEq, Val.ptr.injEq] at a1 b1
      subst a1 b1
      rw [Array.getElem?_setIfInBounds_ne (by omega)] at h1 h2
      refine ⟨lt, p, q, _, _, _, _, h1, h2, ⟨p1, p2, ?_⟩, ⟨q1, q2, ?_⟩, w p q ▸ D2, rfl, rfl, rfl, by simp [u64, Ty.val]⟩
      · simpa [Cell.before, Val.before, Nat.lt_succ_iff] using List.all_eq_true.1 a5 (.part (.ptr p) 0) (by simp)
      · simpa [Cell.before, Val.before, Nat.lt_succ_iff] using List.all_eq_true.1 b5 (.part (.ptr q) 0) (by simp)
  · subst e v m l
    have g : (v.setIfInBounds x (.ptr ⟨m.size, 0, 16 + i, 0⟩))[x]? = some (.ptr ⟨m.size, 0, 16 + i, 0⟩) := by simp [lt]
    rw [← Array.getElem?_setIfInBounds_ne (i := x) (a := .ptr ⟨m.size, 0, 16 + i, 0⟩) (by omega)] at h1 h2
    have a := Str.store (n := 8) (m := m.push ⟨.replicate (16 + i) .unset, true, 8, none, 0⟩) (.get g nofun)
      (pointer_iff.2 ⟨p, h1, s1.1, s1.2.1, rfl, rfl, rfl⟩) (encode_ptr p)
      (by simp [Mem.room, Mem.ok, Block.aligned, length_parts]; omega) (before_parts (before_ptr (Nat.lt_succ_of_le s1.2.2)))
    have b := Str.store (n := 8) (m := Mem.write (m.push ⟨.replicate (16 + i) .unset, true, 8, none, 0⟩) ⟨m.size, 0, 16 + i, 0⟩ (parts (.ptr p)))
      (.step (z := 8) (t := u64) (.get g nofun) (.num (n := 1)) (by simp [u64, Ty.val]; omega))
      (pointer_iff.2 ⟨q, h2, s2.1, s2.2.1, rfl, rfl, rfl⟩) (encode_ptr q)
      (by simp [Mem.room_iff, Mem.ok_iff, Mem.extent_push, Mem.opened_push, Mem.aligned_push, Block.aligned, length_parts, u64, Ty.val])
      (before_parts (before_ptr (Nat.lt_succ_of_le s2.2.2)))
    rw [← w] at D
    simpa [noting, u64, Ty.val, length_parts] using Ev.scope (Str.num.ev) lt (.seq a.ev (.seq b.ev D))

theorem get_iff {v x m w m' l} : Str v (.get x) m w m' l ↔ v[x]? = some w ∧ w ≠ .unset ∧ m' = m ∧ l = [] :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, rfl, rfl⟩, fun ⟨a, b, c, d⟩ => by rw [c, d]; exact .get a b⟩

theorem num_iff {v n m w m' l} : Str v (.num n) m w m' l ↔ w = .int n ∧ m' = m ∧ l = [] :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => by rw [a, b, c]; exact .num⟩

theorem op_iff {c a v m e v' m' l} (o : operands c = some a) (s : a.all simple = true) : Ev Q X Λ (.code c) v m e v' m' l ↔
    ∃ xs m1 l1 e' l2, Chain v a m xs m1 l1 ∧ action c xs ⟨v, m1, []⟩ = some (e', ⟨v', m', l2⟩) ∧ e = e'.map ([·]) ∧ l = l2 ++ l1 := by
  refine ⟨fun D => ?_, fun ⟨_, _, _, _, _, c, a, e, l⟩ => by rw [e, l]; exact .op o c.ev a⟩
  cases D with
  | op o' h a => cases o.symm.trans o'; obtain ⟨_, e, rfl, h⟩ := straight h s; cases e; exact ⟨_, _, _, _, _, h, a, rfl, rfl⟩
  | opJump o' h => cases o.symm.trans o'; exact nomatch straight h s
  | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases o
  | _ => cases o

theorem chain_get {v x r m xs m' l} : Chain v (.get x :: r) m xs m' l ↔
    ∃ w ys, v[x]? = some w ∧ w ≠ .unset ∧ xs = w :: ys ∧ Chain v r m ys m' l :=
  ⟨fun ⟨_, _, _, _, _, e, g, c, k⟩ => by obtain ⟨a, b, rfl, rfl⟩ := get_iff.1 g; exact ⟨_, _, a, b, e, by simpa [k] using c⟩,
    fun ⟨_, _, a, b, e, c⟩ => ⟨_, _, _, _, _, e, .get a b, c, by simp⟩⟩

theorem chain_num {v n r m xs m' l} : Chain v (.num n :: r) m xs m' l ↔ ∃ ys, xs = .int n :: ys ∧ Chain v r m ys m' l :=
  ⟨fun ⟨_, _, _, _, _, e, g, c, k⟩ => by obtain ⟨rfl, rfl, rfl⟩ := num_iff.1 g; exact ⟨_, e, by simpa [k] using c⟩,
    fun ⟨_, e, c⟩ => ⟨_, _, _, _, _, e, .num, c, by simp⟩⟩

theorem chain_nil {v m xs m' l} : Chain v [] m xs m' l ↔ xs = [] ∧ m' = m ∧ l = [] := .rfl

theorem lt_iff {v m e v' m' l} : Ev Q X Λ (.code (.bin .lt u64 (.get 2) (.num 32))) v m e v' m' l ↔
    ∃ n, v[2]? = some (.int n) ∧ e = .ok [.int (decide (n < 32)).toNat] ∧ v' = v ∧ m' = m ∧ l = [.word (decide (n < 32)).toNat] := by
  have val (n : Nat) : decide (u64.val n < u64.val 32) = decide (n < 32) := by simp [u64, Ty.val]; omega
  rw [op_iff rfl rfl]
  simp only [chain_get, chain_num, chain_nil]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, _, ⟨x, _, h, -, rfl, _, rfl, rfl, rfl, rfl⟩, a, rfl, rfl⟩
    cases x <;> cases a
    exact ⟨_, h, by rw [val]; rfl, rfl, rfl, by rw [← val]; rfl⟩
  · rintro ⟨n, h, rfl, rfl, rfl, rfl⟩
    exact ⟨_, _, _, _, _, ⟨_, _, h, nofun, rfl, _, rfl, rfl, rfl, rfl⟩, rfl, by rw [← val]; rfl, by rw [← val]; rfl⟩

theorem apart_iff {v m e v' m' l} : Ev Q X Λ (.code (.apart (.get 0) (.num 32) (.get 1) (.get 2))) v m e v' m' l ↔
    ∃ d s n, v[0]? = some (.ptr d) ∧ v[1]? = some (.ptr s) ∧ v[2]? = some (.int n) ∧ d.apart 32 s n = true ∧
      e = .ok [.unset] ∧ v' = v ∧ m' = m ∧ l = [] := by
  rw [op_iff rfl rfl]
  simp only [chain_get, chain_num, chain_nil]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, _, ⟨x, _, h0, -, rfl, _, rfl, y, _, h1, -, rfl, z, _, h2, -, rfl, rfl, rfl, rfl⟩, a, rfl, rfl⟩
    cases x <;> cases y <;> cases z <;> simp only [action] at a <;> try cases a
    split at a <;> cases a
    exact ⟨_, _, _, h0, h1, h2, ‹_›, rfl, rfl, rfl, rfl⟩
  · rintro ⟨d, s, n, h0, h1, h2, ap, rfl, rfl, rfl, rfl⟩
    exact ⟨_, _, _, .ok _, [], ⟨_, _, h0, nofun, rfl, _, rfl, _, _, h1, nofun, rfl, _, _, h2, nofun, rfl, rfl, rfl, rfl⟩,
      by simp only [action, ap, ite_true]; rfl, rfl, rfl⟩

theorem length_read (m : Mem) (s n) : (m.read s n).length = n := by simp [Mem.read]

theorem copy_iff {v m e v' m' l} : Ev Q X Λ (.code (.copy true (.get 0) (.get 1) (.get 2))) v m e v' m' l ↔
    ∃ d s n, v[0]? = some (.ptr d) ∧ v[1]? = some (.ptr s) ∧ v[2]? = some (.int n) ∧ m.ok s n 1 = true ∧ m.room d n 1 = true ∧
      (m.read s n).all (·.before (d.blk + 1)) = true ∧ e = .ok [.ptr d] ∧ v' = v ∧ m' = m.write d (m.read s n) ∧
      l = [.touch d.blk d.off n, .touch s.blk s.off n] := by
  rw [op_iff rfl rfl]
  simp only [chain_get, chain_nil]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, _, ⟨x, _, h0, -, rfl, y, _, h1, -, rfl, z, _, h2, -, rfl, rfl, rfl, rfl⟩, a, rfl, rfl⟩
    cases x <;> cases y <;> cases z <;> simp only [action] at a <;> try cases a
    simp only [Bool.true_or, ite_true, bind_run, fetch_run] at a
    split at a <;> rename_i k <;> split at k <;> cases k <;> try cases a
    simp only [put_run, length_read] at a
    split at a <;> rename_i k <;> split at k <;> cases k <;> cases a
    rename_i k; simp only [Bool.and_eq_true] at k
    exact ⟨_, _, _, h0, h1, h2, ‹_›, k.1, k.2, rfl, rfl, rfl, rfl⟩
  · rintro ⟨d, s, n, h0, h1, h2, ok, rm, bf, rfl, rfl, rfl, rfl⟩
    exact ⟨_, _, _, .ok _, [_, _], ⟨_, _, h0, nofun, rfl, _, _, h1, nofun, rfl, _, _, h2, nofun, rfl, rfl, rfl, rfl⟩,
      by simp only [action, Bool.true_or, ite_true, bind_run, fetch_run, put_run, length_read, ok, rm, bf, Bool.and_self, pure_run], rfl, rfl⟩

theorem copying_iff {v m e v' m' l} : Ev Q X Λ (.code copying.body) v m e v' m' l ↔
    ∃ d s n, v[0]? = some (.ptr d) ∧ v[1]? = some (.ptr s) ∧ v[2]? = some (.int n) ∧ 32 ≤ n ∧ d.apart 32 s n = true ∧ m.ok s n 1 = true ∧
      m.room d n 1 = true ∧ (m.read s n).all (·.before (d.blk + 1)) = true ∧ e = .ok [.ptr d] ∧ v' = v ∧ m' = m.write d (m.read s n) ∧
      l = [.touch d.blk d.off n, .touch s.blk s.off n, .turn false, .word 0] := by
  refine ⟨fun D => ?_, fun ⟨d, s, n, h0, h1, h2, le, ap, ok, rm, bf, e, v, m, l⟩ => ?_⟩
  · cases D with
    | op o | opJump o => cases o
    | jump c k => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact nomatch lt_iff.1 k
    | ite k t D =>
      obtain ⟨n, h, e, rfl, rfl, rfl⟩ := lt_iff.1 k
      cases e; cases t
      by_cases lt : n < 32 <;> simp only [lt, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, bne_self_eq_false] at D ⊢
      · cases D with
        | op o | opJump o => cases o
        | jump c => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      rcases seq_inv D with ⟨_, _, _, _, _, a, b, rfl⟩ | ⟨_, a⟩
      · obtain ⟨d, s, n, h0, h1, h2, ap, -, rfl, rfl, rfl⟩ := apart_iff.1 a
        obtain ⟨_, _, _, k0, k1, k2, ok, rm, bf, rfl, rfl, rfl, rfl⟩ := copy_iff.1 b
        cases h0.symm.trans k0; cases h1.symm.trans k1; cases h2.symm.trans k2; cases h2.symm.trans h
        exact ⟨_, _, _, h0, h1, h2, by omega, ap, ok, rm, bf, rfl, rfl, rfl, rfl⟩
      · exact nomatch apart_iff.1 a
  · subst e v m l
    have f : decide (n < 32) = false := by simp [le]
    exact .ite (t := false) (l2 := [_, _]) (lt_iff.2 ⟨n, h2, by rw [f], rfl, rfl, by rw [f]; rfl⟩) rfl
      (.seq (l1 := []) (apart_iff.2 ⟨d, s, n, h0, h1, h2, ap, rfl, rfl, rfl, rfl⟩) (copy_iff.2 ⟨d, s, n, h0, h1, h2, ok, rm, bf, rfl, rfl, rfl, rfl⟩))

theorem call_iff {f F a v m e v' m' l} (hf : Q.funcs.lookup f = some F) : Ev Q X Λ (.call f a) v m e v' m' l ↔ a.length = F.params ∧ F.params ≤ F.vars ∧
    ∃ e1 r v1 m1 l1, Ev Q X Λ (.code F.body) (a.toArray ++ Array.replicate (F.vars - F.params) .unset) m e1 v1 m1 l1 ∧ e1.value = some r ∧
      e = .ok [r.outlive m.size] ∧ v' = v ∧ m' = m1.shrink m.size ∧ l = l1 ++ [.call f []] := by
  refine ⟨fun D => ?_, fun ⟨a, b, _, _, _, _, _, D, r, e, v, m, l⟩ => by rw [e, v, m, l]; exact .inside hf a b D r⟩
  cases D with
  | outside k => cases hf.symm.trans k
  | inside k a b D r => cases hf.symm.trans k; exact ⟨a, b, _, _, _, _, _, D, r, rfl, rfl, rfl, rfl⟩

/-- A stand-in with n parameters that calls `h` on the arguments `g` and then runs `rest`. -/
theorem noted_iff {f n i h g rest a v m e v' m' l} (hf : Q.funcs.lookup f = some ⟨n, n + 1, .seq (noting i n (calling h g)) rest⟩)
    (hh : Q.funcs.lookup h = none) (hn : 2 < n) (sg : g.all simple = true) (sr : simple rest = true) :
    Ev Q X Λ (.call f a) v m e v' m' l ↔ a.length = n ∧ ∃ p q b m0 l0 r x m1 l1, a[1]? = some (.ptr p) ∧ a[2]? = some (.ptr q) ∧
      Storable m p ∧ Storable m q ∧ Chain (a ++ [Val.ptr ⟨m.size, 0, 16 + i, 0⟩]).toArray g (m.push (record i p q)) b m0 l0 ∧ .unset ∉ b ∧
      X h b m0 = some r ∧ Str (a.map (·.outlive m.size) ++ [Val.unset]).toArray rest (r.2.shrink m.size) x m1 l1 ∧
      e = .ok [.unset] ∧ v' = v ∧ m' = m1.shrink m.size ∧
      l = l1 ++ (Λ h b m0 ++ .call h b :: l0 ++ [.touch m.size 8 8, .touch m.size 0 8, .word (16 + i)]) ++ [.call f []] := by
  rw [call_iff hf]
  refine and_congr_right fun len => ?_
  dsimp only at len ⊢
  have V : (a.toArray ++ Array.replicate (n + 1 - n) Val.unset).setIfInBounds n (.ptr ⟨m.size, 0, 16 + i, 0⟩) =
      (a ++ [Val.ptr ⟨m.size, 0, 16 + i, 0⟩]).toArray := by subst len; simp [← List.toArray_replicate]
  have W : (a ++ [Val.ptr ⟨m.size, 0, 16 + i, 0⟩]).toArray.map (·.outlive m.size) = (a.map (·.outlive m.size) ++ [Val.unset]).toArray := by
    simp [Val.outlive, Val.before]
  have G (j) (hj : j < n) : (a.toArray ++ Array.replicate (n + 1 - n) Val.unset)[j]? = a[j]? := by
    rw [Array.getElem?_append_left (by simpa [len] using hj)]; simp
  refine ⟨fun ⟨_, _, _, _, _, _, D, r, e, v, m, l⟩ => ?_, fun ⟨p, q, b, m0, l0, r, x, m1, l1, h1, h2, s1, s2, c, u, hx, S, e, v, m, l⟩ => ?_⟩
  · rcases seq_inv D with ⟨_, _, _, _, _, N, R, rfl⟩ | ⟨_, N⟩ <;> obtain ⟨-, p, q, _, _, _, _, h1, h2, s1, s2, C, k, rfl, rfl, rfl⟩ := (noting_iff hn).1 N <;>
      obtain ⟨b, m0, l0, _, c, u, hx, rfl, rfl, rfl⟩ := (calling_iff hh sg).1 C
    · obtain ⟨x, rfl, rfl, S⟩ := straight R sr
      cases r
      rw [G _ (by omega)] at h1 h2
      rw [V] at c S; rw [W] at S
      exact ⟨p, q, b, m0, l0, _, x, _, _, h1, h2, s1, s2, c, u, hx, S, e, v, m, l⟩
    · cases k
  · rw [← G _ (by omega)] at h1 h2
    rw [← W, ← V] at S; rw [← V] at c
    exact ⟨by omega, _, _, _, _, _, .seq ((noting_iff hn).2 ⟨by simp [len], p, q, _, _, _, _, h1, h2, s1, s2,
      (calling_iff hh sg).2 ⟨b, m0, l0, r.1, c, u, hx, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩) S.ev, rfl, e, v, m, l⟩

end PQ.Join
