import Proof.Stack.Micro
/-! # One step: the abstract state follows the run, and two runs stay related -/
namespace PQ.Stack
open Isa Isa.Core Isa.X86 Isa.Abi

abbrev pos (B : W) (o : Nat) : W := B + BitVec.ofNat 64 o

theorem pos_moved (B : W) (h k) : pos B h + k = pos B (moved h k) := by
  rw [moved, pos, pos, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

theorem pos_pos (B : W) (i j) : pos (pos B i) j = pos B (i + j) := add_ofNat ..

theorem pos_inj {B : W} {i j} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : pos B i = pos B j) : i = j := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj B).1 h)
  simp only [BitVec.toNat_ofNat] at this; omega

theorem write_in (m : Mem) (a : W) {n j} (ws) (h : j < n) (hj : j < 2 ^ 64) : m.write a n ws (pos a j) = byteOf ws j := by
  have : (pos a j - a).toNat = j := by rw [pos, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  simp [Mem.write, this, h]

theorem write_out (m : Mem) {a x : W} {n} (ws) (h : ∀ j < n, pos a j ≠ x) : m.write a n ws x = m x := by
  unfold Mem.write
  split
  · exact absurd (by rw [pos, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]) (h (x - a).toNat ‹_›)
  · rfl

theorem word_pos (m : Mem) (a : W) {n t} (h : 8 * t + 8 ≤ n) : m.word a n t = m.word (pos a (8 * t)) 8 0 := by
  simp [Mem.word, pos, show min 8 (n - 8 * t) = 8 by omega]

theorem word_write (m : Mem) (a : W) {n t} (ws) (h : 8 * t + 8 ≤ n) (hn : n < 2 ^ 64) : (m.write a n ws).word (pos a (8 * t)) 8 0 = ws.getD t 0 := by
  refine eq_of_bytes _ _ fun j hj => ?_
  rw [← word_byte _ _ 8 0 j hj (by omega), add_ofNat, ← pos, write_in _ _ _ (by omega) (by omega), byteOf_cell]
  congr 2
  · congr 1; omega
  · omega

theorem bits_test {o n i} : (bits o n).testBit i = true ↔ o ≤ i ∧ i < o + n := by
  simp [bits, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]; omega

variable (G : Arch) (S : Nat) (sym : Sym → W) (back B : W)

def Area (o : Nat) : Prop := 1024 - S ≤ o ∧ o < G.stop

def place : Ret → W
  | none => back
  | some j => sym (.code j)

structure Held (A : St) (s : State) : Prop where
  link : ∀ r, A.link = some r → s.reg G.lr = place sym back r
  rets : ∀ x ∈ A.rets, s.mem.word (pos B x.1) 8 0 = place sym back x.2 ∧ 1024 - S ≤ x.1 ∧ x.1 + 8 ≤ G.stop
  live : ∀ o, A.live.testBit o = true → Area G S o ∧ A.sp ≤ o + G.red

/-- `t` is `s` with the stack at `C`. -/
structure Rel (N : W → Prop) (C : W) (A : St) (s t : State) : Prop where
  rip : t.rip = s.rip
  regs : ∀ l, l ≠ G.sp → t.reg l = s.reg l
  sp : t.reg G.sp = pos C A.sp
  mem : ∀ a, N a → t.mem a = s.mem a
  live : ∀ o, A.live.testBit o = true → t.mem (pos C o) = s.mem (pos B o)

variable {G S sym back B}

theorem lift_sp (A : St) (k) : pos B A.sp + k = pos B (lift G A k).sp := by
  unfold lift; split
  · subst_vars; simp
  · exact pos_moved ..

theorem lift_live {A : St} {k o} (h : (lift G A k).live.testBit o = true) :
    A.live.testBit o = true ∧ (A.sp ≤ o + G.red → (lift G A k).sp ≤ o + G.red) := by
  unfold lift at h ⊢; split <;> rename_i e
  · rw [if_pos e] at h; exact ⟨h, id⟩
  · rw [if_neg e] at h
    simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by rw [← h.2]; congr 1; omega, fun _ => by simp only; omega⟩

theorem Held.lift {A s} (h : Held G S sym back B A s) (k) : Held G S sym back B (lift G A k) s := by
  refine ⟨?_, ?_, fun o q => ⟨(h.live o (lift_live q).1).1, (lift_live q).2 (h.live o (lift_live q).1).2⟩⟩ <;> unfold Stack.lift <;> split
  · exact h.link
  · exact h.link
  · exact h.rets
  · exact fun x m => h.rets x (List.mem_filter.1 m).1

variable {μ : Micro} {use move link falls target} {pc : Nat} {A : St}

/-- The cases of `access`. -/
theorem access_some {ld live rets} (h : access G pc A use = some (ld, live, rets)) :
    (use = none ∧ ld = none ∧ live = A.live ∧ rets = A.rets) ∨ ∃ x, use = some x ∧
      A.sp ≤ moved A.sp x.off + G.red ∧ moved A.sp x.off + x.size ≤ G.stop ∧
      (x.load = true → ∀ k < x.size, A.live.testBit (moved A.sp x.off + k) = true) ∧
      ld = (if x.load then some (moved A.sp x.off, x.size) else none) ∧
      ((x.store = [] ∧ live = A.live ∧ rets = A.rets) ∨ x.store ≠ [] ∧ moved A.sp x.off + x.size ≤ 1024 ∧
        live = A.live ||| bits (moved A.sp x.off) x.size ∧ ∀ r ∈ rets,
          (∃ t τ, x.store[t]? = some τ ∧ 8 * t + 8 ≤ x.size ∧ τ.val pc A ld = some r.2 ∧ r.1 = moved A.sp x.off + 8 * t) ∨
          r ∈ A.rets ∧ (r.1 + 8 ≤ moved A.sp x.off ∨ moved A.sp x.off + x.size ≤ r.1)) := by
  cases use with
  | none => cases h; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | some x =>
    simp only [access] at h
    split at h
    · rename_i c
      have L : x.load = true → ∀ k < x.size, A.live.testBit (moved A.sp x.off + k) = true := fun l k hk => by
        have := congrArg (·.testBit (moved A.sp x.off + k)) (c.2.2 l)
        simp only [Nat.testBit_and, (bits_test (o := moved A.sp x.off) (n := x.size) (i := moved A.sp x.off + k)).2 ⟨by omega, by omega⟩, Bool.and_true] at this
        exact this
      split at h
      · cases h; exact .inr ⟨x, rfl, c.1, c.2.1, L, rfl, .inl ⟨List.isEmpty_iff.1 ‹_›, rfl, rfl⟩⟩
      · split at h <;> cases h
        refine .inr ⟨x, rfl, c.1, c.2.1, L, rfl, .inr ⟨fun e => by simp_all, ‹_›, rfl, fun r m => ?_⟩⟩
        rcases List.mem_append.1 m with m | m
        · obtain ⟨y, my, e⟩ := List.mem_filterMap.1 m
          split at e
          · obtain ⟨q, z, rfl⟩ := Option.map_eq_some_iff.1 e
            exact .inl ⟨y.2, y.1, List.mem_zipIdx_iff_getElem?.1 my, ‹_›, z, rfl⟩
          · cases e
        · exact .inr (by simpa using List.mem_filter.1 m)
    · cases h

theorem tag_val {s ld e r} (H : Held G S sym back B A s)
    (hl : ∀ o n, ld = some (o, n) → lds μ sym (sym (.code (pc + 1))) s = s.mem.word (pos B o) n)
    (h : (tag G.lr e).val pc A ld = some r) : ev μ sym (sym (.code (pc + 1))) s e = place sym back r := by
  unfold tag at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · subst_vars; exact H.link r h
    · cases h
  · obtain ⟨⟨o, n⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨l1, l2, q, -⟩ := List.lookup_eq_some_iff.1 h
      show lds _ _ _ _ _ = _
      rw [hl o n e, word_pos _ _ ‹_›, pos, pos, add_ofNat]
      exact (H.rets (_, r) (by simp [q])).1
    · cases h
  · cases h

/-- What the regions of the two runs say of the access: through another register it lies in `N`, and a store then misses the stack at `C`;
a store through the stack pointer lies in the stack area. -/
structure Facts (G : Arch) (S : Nat) (μ : Micro) (use : Option Use) (A : St) (a : W) (N : W → Prop) (C : W) : Prop where
  out : use = none → ∀ k < sz μ, N (pos a k) ∧ (sto μ ≠ [] → ∀ o, Area G S o → pos a k ≠ pos C o)
  own : ∀ x, use = some x → sto μ ≠ [] → 0 < sz μ → 1024 - S ≤ moved A.sp x.off

variable {N : W → Prop} {C : W} {s t : State} {ld live rets}

theorem held_step (u) (Y : Says G μ use move link falls target) (stop : G.stop ≤ 1032) (stop' : 1024 ≤ G.stop) (H : Held G S sym back B A s)
    (sp : s.reg G.sp = pos B A.sp) (a : access G pc A use = some (ld, live, rets))
    (F : Facts G S μ use A (adr μ sym (sym (.code (pc + 1))) s.reg) N B) :
    Held G S sym back B ⟨A.sp, live, link.elim A.link (·.val pc A ld), rets⟩ (post μ sym (sym (.code (pc + 1))) u s) ∧
      ∀ e r, (tag G.lr e).val pc A ld = some r → ev μ sym (sym (.code (pc + 1))) s e = place sym back r := by
  have T : ∀ e r, (tag G.lr e).val pc A ld = some r → ev μ sym (sym (.code (pc + 1))) s e = place sym back r := fun e r => tag_val H fun o n e => by
    rcases access_some a with ⟨-, q, -⟩ | ⟨x, hx, -, -, -, q, -⟩ <;> rw [q] at e
    · cases e
    · obtain ⟨h1, h2, h3, -⟩ := Y.own x hx
      split at e <;> cases e
      rw [lds, h3, if_pos ‹_›, h1, h2, sp, pos_moved]
  refine ⟨⟨fun r h => ?_, fun r m => ?_, fun o h => ?_⟩, T⟩
  · cases link with
    | none => rw [(Y.link ..).1 rfl]; exact H.link r h
    | some τ =>
      rcases (Y.link sym (sym (.code (pc + 1))) u s).2 τ rfl with rfl | ⟨e, rfl, q⟩
      · cases h
      · rw [q]; exact T e r h
  · have old (m : r ∈ A.rets) (k : sto μ ≠ [] → ∀ k < sz μ, ∀ j < 8, pos (adr μ sym (sym (.code (pc + 1))) s.reg) k ≠ pos B (r.1 + j)) :
        (post μ sym (sym (.code (pc + 1))) u s).mem.word (pos B r.1) 8 0 = place sym back r.2 ∧ 1024 - S ≤ r.1 ∧ r.1 + 8 ≤ G.stop := by
      refine ⟨Eq.trans (word_congr _ _ _ _ _ _ fun j hj _ => ?_) (H.rets r m).1, (H.rets r m).2⟩
      simp only [post]
      split
      · rfl
      · exact write_out _ _ fun i hi => by rw [add_ofNat]; simpa using k (by simp_all) i hi j hj
    rcases access_some a with ⟨e, -, -, rfl⟩ | ⟨x, hx, -, b, -, -, ⟨e, -, rfl⟩ | ⟨e, b', -, k⟩⟩
    · have := (H.rets r m).2
      exact old m fun st k hk j hj => (F.out e k hk).2 st _ ⟨by omega, by omega⟩
    · exact old m fun st => absurd (by simpa [(Y.own x hx).2.2.2] using e) st
    · obtain ⟨h1, h2, -, h4⟩ := Y.own x hx
      have st : sto μ ≠ [] := fun q => e (by rw [h4, q]; rfl)
      rcases k r m with ⟨t, τ, ht, fit, v, q⟩ | ⟨m, ap⟩
      · have := F.own x hx st (by omega)
        refine ⟨?_, by omega, by omega⟩
        rw [h4, List.getElem?_map] at ht
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ht
        simp only [post]
        rw [if_neg (by simpa using st), h1, h2, sp, pos_moved, q, ← pos_pos, word_write _ _ _ fit (by omega), ← T w _ v]
        simp [hw]
      · have := (H.rets r m).2
        refine old m fun _ k hk j hj q => ?_
        rw [h1, sp, pos_moved, pos_pos] at q
        have := pos_inj (by omega) (by omega) q
        omega
  · rcases access_some a with ⟨-, -, rfl, -⟩ | ⟨x, hx, b0, b, -, -, ⟨-, rfl, -⟩ | ⟨e, b', rfl, -⟩⟩
    · exact H.live o h
    · exact H.live o h
    · simp only [Nat.testBit_or, Bool.or_eq_true, bits_test] at h
      refine h.elim (H.live o) fun h => ?_
      obtain ⟨-, h2, -, h4⟩ := Y.own x hx
      have := F.own x hx (fun q => e (by rw [h4, q]; rfl)) (by omega)
      exact ⟨⟨by omega, by omega⟩, by simp only; omega⟩

theorem rel_step (u nx lk) (Y : Says G μ use move link falls target) (stop : G.stop ≤ 1032) (H : Held G S sym back B A s)
    (sp : s.reg G.sp = pos B A.sp) (a : access G pc A use = some (ld, live, rets)) (R : Rel G B N C A s t)
    (F : Facts G S μ use A (adr μ sym nx s.reg) N B) (F' : Facts G S μ use A (adr μ sym nx s.reg) N C)
    (apart : ∀ o, 1024 - S ≤ o → o < 1024 → ¬N (pos B o) ∧ ¬N (pos C o)) :
    lds μ sym nx t = lds μ sym nx s ∧ Rel G B N C (lift G ⟨A.sp, live, lk, rets⟩ move) (post μ sym nx u s) (post μ sym nx u t) := by
  have L : lds μ sym nx t = lds μ sym nx s := by
    unfold lds
    split
    · funext i
      rcases access_some a with ⟨e, -⟩ | ⟨x, hx, -, -, l, -⟩
      · rw [Y.other e _ _ _ _ R.regs]
        exact word_congr _ _ _ _ _ _ fun j _ h => R.mem _ (F.out e _ h).1
      · obtain ⟨h1, h2, h3, -⟩ := Y.own x hx
        rw [h1, h1, sp, R.sp, pos_moved, pos_moved]
        refine word_congr _ _ _ _ _ _ fun j _ h => ?_
        rw [add_ofNat, add_ofNat]; exact R.live _ (l (h3 ▸ ‹_›) _ (h2 ▸ h))
    · rfl
  have V : (sto μ).map (ev μ sym nx t) = (sto μ).map (ev μ sym nx s) := List.map_congr_left fun e m => ev_free R.regs L (Y.stores e m)
  have M : (∀ a, N a → (post μ sym nx u t).mem a = (post μ sym nx u s).mem a) ∧
      ∀ o, live.testBit o = true → (post μ sym nx u t).mem (pos C o) = (post μ sym nx u s).mem (pos B o) := by
    simp only [post, V]
    by_cases st : sto μ = []
    · simp only [st, List.isEmpty_nil, if_true]
      refine ⟨R.mem, ?_⟩
      rcases access_some a with ⟨-, -, rfl, -⟩ | ⟨x, hx, -, -, -, -, ⟨-, rfl, -⟩ | ⟨e, -⟩⟩
      · exact R.live
      · exact R.live
      · exact absurd (by rw [(Y.own x hx).2.2.2, st]; rfl) e
    · simp only [List.isEmpty_iff, st, if_false]
      rcases access_some a with ⟨e, -, rfl, -⟩ | ⟨x, hx, -, -, -, -, ⟨e, -⟩ | ⟨e, b, rfl, -⟩⟩
      · rw [Y.other e _ _ _ _ R.regs]
        refine ⟨fun a n => by simp only [Mem.write, R.mem a n], fun o h => ?_⟩
        rw [write_out _ _ fun k hk => (F'.out e k hk).2 st o (H.live o h).1, write_out _ _ fun k hk => (F.out e k hk).2 st o (H.live o h).1]
        exact R.live o h
      · exact absurd (by simpa [(Y.own x hx).2.2.2] using e) st
      · obtain ⟨h1, h2, -, -⟩ := Y.own x hx
        have lo := F.own x hx st
        rw [h1, h1, sp, R.sp, pos_moved, pos_moved, h2] at *
        refine ⟨fun a n => ?_, fun o h => ?_⟩
        · rw [write_out, write_out, R.mem a n] <;> intro k hk q <;> rw [pos_pos] at q <;>
            have := apart (moved A.sp x.off + k) (by omega) (by omega)
          · exact this.1 (q ▸ n)
          · exact this.2 (q ▸ n)
        · by_cases c : moved A.sp x.off ≤ o ∧ o < moved A.sp x.off + x.size
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le c.1
            have e (D : W) : pos D (moved A.sp x.off + k) = pos (pos D (moved A.sp x.off)) k := (pos_pos ..).symm
            rw [e, e, write_in _ _ _ (by omega) (by omega), write_in _ _ _ (by omega) (by omega)]
          · simp only [Nat.testBit_or, Bool.or_eq_true, bits_test, c, or_false] at h
            have := (H.live o h).1.2
            rw [write_out, write_out, R.live o h] <;> intro k hk q <;> rw [pos_pos] at q <;>
              have := pos_inj (by omega) (by omega) q <;> omega
  have Q := Y.regs sym nx u s t R.regs L
  exact ⟨L, Q.1, Q.2, by rw [Y.sp, R.sp]; exact lift_sp ⟨A.sp, live, lk, rets⟩ move, M.1, fun o h => M.2 o (lift_live h).1⟩

end PQ.Stack
