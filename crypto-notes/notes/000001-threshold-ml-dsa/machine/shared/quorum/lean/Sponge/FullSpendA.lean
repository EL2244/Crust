import Sponge.SpendLangA
import Sponge.FullDef
import Lang.LogicFrame
/-! Programs over the five functions, with the calls of the permutation that they need. -/
namespace Threshold.Sponge.Full
open Skel Lang Processor

def calls5 : XQ → Nat := fun (d, M, j) => (Five.padded d M).length / Five.rate d M + (64 * j + 63) / Five.rate d M
def Cov (l : List XQ) (n : Nat) : Prop := ∃ C : List XQ, (∀ p ∈ l, ∃ j, p.2.2 ≤ j ∧ (p.1, p.2.1, j) ∈ C) ∧ (C.map calls5).sum ≤ n
theorem Cov.nil (n : Nat) : Cov [] n := ⟨[], nofun, Nat.zero_le _⟩
theorem Cov.le {l n m} (h : Cov l n) (hn : n ≤ m) : Cov l m := h.imp fun _ c => ⟨c.1, Nat.le_trans c.2 hn⟩
theorem Cov.append {l l' n m} (h : Cov l n) (h' : Cov l' m) : Cov (l ++ l') (n + m) := by
  obtain ⟨C, a, b⟩ := h
  obtain ⟨C', a', b'⟩ := h'
  refine ⟨C ++ C', fun p hp => ?_, by rw [List.map_append, List.sum_append]; omega⟩
  rcases List.mem_append.1 hp with k | k
  · exact (a p k).imp fun _ x => ⟨x.1, List.mem_append_left _ x.2⟩
  · exact (a' p k).imp fun _ x => ⟨x.1, List.mem_append_right _ x.2⟩
theorem calls_plain {d : Dom} {x : Bytes} (h : d = .shake128 → x.length < 168) (j : Nat) : calls5 (d, x, j) = calls (d, x, j) := by
  have k : ¬(d = .shake128 ∧ 168 ≤ x.length) := fun z => Nat.not_le.2 (h z.1) z.2
  simp only [calls5, calls, Five.rate, Five.padded, if_neg k]
theorem calls_hash (d : Dom) (x : Bytes) (n : Nat) : calls (d, x, (n + 63) / 64 - 1) ≤ hashCost d x.length n := by
  rw [calls_eq]
  cases d <;> simp only [hashCost, rate, reduceCtorEq, if_true, if_false] <;> omega
/-- The calls of the sponge of rate r for n bytes of output on l bytes. -/
def kc (r l n : Nat) : Nat := l / r + 1 + (64 * ((n + 63) / 64 - 1) + 63) / r
theorem kc_mono (r : Nat) {l l' n n' : Nat} (h : l ≤ l') (h' : n ≤ n') : kc r l n ≤ kc r l' n' :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.div_le_div_right h) _) (Nat.div_le_div_right (by omega))
theorem calls_sha (t : Nat) (y : Bytes) (n : Nat) :
    calls5 (.shake128, List.replicate 168 0 ++ t :: y, (n + 63) / 64 - 1) = kc (if t = 0 then 136 else 72) y.length n := by
  have l : (List.replicate 168 0 : Bytes).length = 168 := List.length_replicate
  generalize (List.replicate 168 0 : Bytes) = z at l
  have a : 168 ≤ (z ++ t :: y).length := by rw [List.length_append]; omega
  have b : (z ++ t :: y).getD 168 0 = t := by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l]; rfl
  have c : (z ++ t :: y).drop 169 = y := by rw [List.append_cons]; exact List.drop_left' (by rw [List.length_append, l]; rfl)
  simp only [calls5, Five.rate, Five.padded, a, b, c, and_self, if_true, kc]
  rw [spend_pad (s := 6) (by split <;> decide) (by decide)]

theorem Cov.each {l n p} (h : Cov l n) (m : p ∈ l) : calls5 p ≤ n := by
  obtain ⟨C, a, b⟩ := h
  obtain ⟨j, c, e⟩ := a p m
  obtain ⟨u, v, rfl⟩ := List.append_of_mem e
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at b
  exact Nat.le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left 64 c) 63)) _) (show calls5 (p.1, p.2.1, j) ≤ n by omega)
/-- The new events meet Few, n calls pay for the new points, and these meet F. -/
def payBy (F : XQ → Prop) (O : Oracle) : Graded (StateT Events Orc) where
  G n x P := ∀ tr l, Yields O (fun r l' => P r.1 ∧ ∃ u v, r.2 = tr ++ u ∧ l' = v ++ l ∧ Few u ∧ Cov v n ∧ ∀ p ∈ v, F p) (x.run tr) l
  pure h _ _ := ⟨h, [], [], by simp, rfl, nofun, .nil _, nofun⟩
  bind hx hf tr l := Yields.bind (hx tr l) fun r l' ⟨p, u, v, a1, a2, a3, a4, a5⟩ => (hf r.1 p r.2 l').mono
    fun r' l'' ⟨p', u', v', b1, b2, b3, b4, b5⟩ => ⟨p', u ++ u', v' ++ v, by rw [b1, a1, List.append_assoc], by rw [b2, a2, List.append_assoc],
      fun x n he => (List.mem_append.1 he).elim (a3 x n) (b3 x n), by rw [Nat.add_comm]; exact b4.append a4,
      fun q hq => (List.mem_append.1 hq).elim (b5 q) (a5 q)⟩
  mono h hn hP tr l := (h tr l).mono fun _ _ ⟨p, u, v, a1, a2, a3, a4, a5⟩ => ⟨hP _ p, u, v, a1, a2, a3, a4.le hn, a5⟩

variable {O : Oracle} {F : XQ → Prop}
abbrev pay5 (O : Oracle) := payBy Five.Fit O
abbrev PaysBy (F : XQ → Prop) (O : Oracle) (n : Nat) {α : Type} (x : OptionT (StateT Events Orc) α) (P : α → Prop) : Prop := (payBy F O).opt.G n x P
abbrev Pays (O : Oracle) (n : Nat) {α : Type} (x : OptionT (StateT Events Orc) α) (P : α → Prop) : Prop := PaysBy Five.Fit O n x P
theorem Pays.to {α : Type} {n} {x : OptionT (StateT Events Orc) α} {P} (k : ∀ p, Five.Fit p → calls5 p ≤ n → F p) (h : Pays O n x P) : PaysBy F O n x P :=
  fun tr l => (h tr l).mono fun _ _ ⟨p, u, v, a1, a2, a3, a4, a5⟩ => ⟨p, u, v, a1, a2, a3, a4, fun q m => k q (a5 q m) (a4.each m)⟩
theorem z_emit {e : Ev Store} (he : Few [e]) : PaysBy F O 0 (OptionT.lift (emitP e)) fun _ => True :=
  (payBy F O).lift fun _ _ => ⟨trivial, [e], [], rfl, rfl, he, .nil _, nofun⟩
theorem few_one {e : Ev Store} (h : ∀ d l n, e ≠ .hash d l n) : Few [e] := fun _ _ m => absurd (List.mem_singleton.1 m).symm (h _ _ _)
theorem z_check (c : Bool) : PaysBy F O 0 (check emitP c) fun _ => c = true := by
  cases c
  · exact (payBy F O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy F O).fail
  · exact (payBy F O).opt.pure rfl
theorem z_value (s : Lang.St) (e : Expr) : PaysBy F O 0 (value emitP s e) fun v => e.eval s = some v := by
  refine (payBy F O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => ?_
  cases e.eval s
  · exact (payBy F O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy F O).fail
  · exact (payBy F O).opt.pure rfl
theorem z_shown (s : Lang.St) (e : Expr) : PaysBy F O 0 (shown emitP s e) fun v => e.eval s = some v :=
  (payBy F O).opt.bind0 (z_value s e) fun _ k => (payBy F O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy F O).opt.pure k
def Reg (s : Lang.St) (x : Slice) (r : Region) : Prop :=
  r.a = x.a ∧ x.off.eval s = some r.off ∧ x.len.eval s = some r.len ∧ r.off + r.len ≤ (s.arr r.a).size
def Regs (s : Lang.St) : List Slice → List Region → Prop
  | [], [] => True
  | x :: xs, r :: rs => Reg s x r ∧ Regs s xs rs
  | _, _ => False
theorem z_region (s : Lang.St) (x : Slice) : PaysBy F O 0 (region emitP s x) (Reg s x) :=
  (payBy F O).opt.bind0 (z_shown _ _) fun _ a => (payBy F O).opt.bind0 (z_shown _ _) fun _ b => (payBy F O).opt.bind0 (z_check _) fun _ c =>
    (payBy F O).opt.pure ⟨rfl, a, b, of_decide_eq_true c⟩
theorem z_regions (s : Lang.St) : ∀ xs : List Slice, PaysBy F O 0 (xs.mapM (region emitP s)) (Regs s xs)
  | [] => (payBy F O).opt.pure trivial
  | x :: xs => by
    rw [List.mapM_cons]
    exact (payBy F O).opt.bind0 (z_region s x) fun _ a => (payBy F O).opt.bind0 (z_regions s xs) fun _ b => (payBy F O).opt.pure ⟨a, b⟩
theorem z_values (s : Lang.St) : ∀ es : List Expr, PaysBy F O 0 (es.mapM (value emitP s)) fun vs => es.map (·.eval s) = vs.map some
  | [] => (payBy F O).opt.pure rfl
  | e :: es => by
    rw [List.mapM_cons]
    exact (payBy F O).opt.bind0 (z_value s e) fun _ a => (payBy F O).opt.bind0 (z_values s es) fun _ b => (payBy F O).opt.pure (by
      rw [List.map_cons, List.map_cons, a, b])
theorem z_loop {I : Lang.St → Prop} {f : Nat → Lang.St → OptionT (StateT Events Orc) Lang.St} {B c : Nat}
    (hf : ∀ k s, k < B → I s → PaysBy F O c (f k s) I) : ∀ (n k : Nat) {s}, k + n ≤ B → I s → PaysBy F O (n * c) (loop f n k s) I
  | 0, _, _, _, hs => (payBy F O).opt.mono ((payBy F O).opt.pure hs) (Nat.zero_le _) fun _ h => h
  | n + 1, k, s, hk, hs => (payBy F O).opt.mono ((payBy F O).opt.bind (hf k s (by omega) hs) fun _ ht => z_loop hf n (k + 1) (by omega) ht)
    (by rw [Nat.succ_mul]; omega) fun _ h => h
theorem z_hash (d : Dom) (lens : List Nat) {x : Bytes} {n c : Nat} (hx : Five.Fit (d, x, 0)) (hl : Few [(.hash d lens n : Ev Store)])
    (hc : n = 0 ∨ calls5 (d, x, (n + 63) / 64 - 1) ≤ c) : (pay5 O).G c (emitP (.hash d lens n) >>= fun _ => xof askP d x n) IsBytes := fun tr l => by
  have e : (emitP (.hash d lens n) >>= fun _ => xof askP d x n : StateT Events Orc Bytes).run tr =
      (hash d x n).map (·, tr ++ [.hash d lens n]) := xof_lift d x n _
  rw [e]
  refine Yields.bind ((show Yields O (fun _ v => v = (Orc.pts d x ((n + 63) / 64)).reverse ++ l) (hash d x n) l by
    rw [Orc.hash_eq]; exact Yields.bind (yields_askAll _) fun _ _ e => e).gives (Lang.hash_gives O d x n)) fun y v ⟨c1, c2⟩ => ?_
  refine ⟨c2 ▸ Lang.stream_lt _ _ _ _, [.hash d lens n], _, rfl, c1, hl, ?_, fun p hp => ?_⟩
  · rcases hc with rfl | hc
    · exact .nil _
    refine ⟨[(d, x, (n + 63) / 64 - 1)], fun p hp => ?_, by simpa using hc⟩
    obtain ⟨q1, q2, q3⟩ := Orc.mem_pts.1 (List.mem_reverse.1 hp)
    exact ⟨(n + 63) / 64 - 1, by omega, by rw [q1, q2]; exact List.mem_cons_self⟩
  · obtain ⟨q1, q2, -⟩ := Orc.mem_pts.1 (List.mem_reverse.1 hp)
    exact ⟨q2 ▸ hx.1, fun z => q2 ▸ hx.2 (q1 ▸ z)⟩
/-- A call of a function. -/
theorem z_xof {d : Dom} {dst : Slice} {parts : List Slice} {s : Lang.St} {c : Nat} {P : Lang.St → Prop}
    (h : ∀ rs r, Regs s parts rs → Reg s dst r → Five.Fit (d, rs.flatMap fun r => (s.read r).toList, 0) ∧
      Few [(.hash d (rs.map (·.len)) r.len : Ev Store)] ∧
      (r.len = 0 ∨ calls5 (d, rs.flatMap fun r => (s.read r).toList, (r.len + 63) / 64 - 1) ≤ c) ∧
      ∀ y : Bytes, IsBytes y → P (s.write r y.toArray)) : Pays O c (exec askP emitP (.xof d dst parts) s) P := by
  refine (pay5 O).opt.bind0 (z_regions s parts) fun rs e1 => (pay5 O).opt.bind0 (z_region s dst) fun r e2 => ?_
  obtain ⟨a, b, k, f⟩ := h rs r e1 e2
  exact fun tr l => (pay5 O).opt.bind (b := 0) ((pay5 O).lift (z_hash d _ a b k)) (fun y hy => (pay5 O).opt.pure (f y hy)) tr l

variable {s : Lang.St} {L : Nat} {Γ : Sizes}
theorem Regs.all : ∀ {xs rs}, Regs s xs rs → rs.map (·.a) = xs.map (·.a) ∧ ∀ r ∈ rs, r.off + r.len ≤ (s.arr r.a).size
  | [], [], _ => ⟨rfl, nofun⟩
  | _ :: _, _ :: _, h => ⟨by rw [List.map_cons, List.map_cons, h.1.1, h.2.all.1], List.forall_mem_cons.2 ⟨h.1.2.2.2, h.2.all.2⟩⟩
theorem Reg.le (hs : Sz L Γ s) {x r} (h : Reg s x r) : r.len ≤ (x.bound Γ).getD L := by
  obtain ⟨a, -, b, c⟩ := h
  unfold Slice.bound
  split
  · rename_i k hk; rw [hk] at b; cases b; exact Nat.le_refl _
  · have := hs x.a; rw [a] at c; omega
theorem Regs.und (hs : Sz L Γ s) : ∀ {xs rs}, Regs s xs rs → Und L (xs.map (·.bound Γ)) (rs.map s.read)
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => .cons (Nat.le_trans size_slice_le (h.1.le hs)) (h.2.und hs)
theorem Regs.sum (hs : Sz L Γ s) : ∀ {xs rs}, Regs s xs rs →
    (rs.map (·.len)).sum ≤ (xs.map fun y => (y.bound Γ).getD 0).sum + xs.countP (·.bound Γ == none) * L
  | [], [], _ => Nat.zero_le _
  | x :: xs, r :: rs, h => by
    have a := h.1.le hs
    have b := h.2.sum hs
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul]
    generalize List.countP _ xs * L = z at b ⊢
    cases e : x.bound Γ <;> rw [e] at a <;> simp at a ⊢ <;> omega
theorem length_read {rs : List Region} (h : ∀ r ∈ rs, r.off + r.len ≤ (s.arr r.a).size) :
    (rs.flatMap fun r => (s.read r).toList).length = (rs.map (·.len)).sum := by
  rw [List.length_flatMap]
  exact congrArg _ (List.map_congr_left fun r hr => size_slice (h r hr))
theorem Reg.whole {k r} (h : Reg s ⟨k, .lit 0, .len k⟩ r) : r = ⟨k, 0, (s.arr k).size⟩ := by
  obtain ⟨a, o, l⟩ := r
  obtain ⟨e, b, c, -⟩ := h
  cases e; cases b; cases c; rfl
theorem read_whole (k : Nat) : s.read ⟨k, 0, (s.arr k).size⟩ = s.arr k := slice_all rfl
end Threshold.Sponge.Full
