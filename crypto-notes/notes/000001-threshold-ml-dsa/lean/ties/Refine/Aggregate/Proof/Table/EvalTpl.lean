import Refine.Aggregate.Proof.Table.EvalBase
open Aggregate.Iop.Fields Refine.Aggregate.Field aggregate_verify.table aggregate_verify.table.eval

namespace Refine.Aggregate.Table.Eval
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms hiding pt

set_option linter.unusedSectionVars false

variable {N : Usize}

theorem row_table_spec (rb : U32) (h : rb.val = 5 ∨ rb.val = 6) :
    row_table rb ⦃ r => ∃ k : Usize, r = .Ok k ∧ k.val < 2 ∧ rb.val = 5 + k.val ⦄ := by
  unfold row_table
  rcases h with h | h
  · obtain rfl : rb = 5#u32 := by scalar_tac
    exact (spec_ok _).2 ⟨_, rfl, by simp, by simp⟩
  · obtain rfl : rb = 6#u32 := by scalar_tac
    exact (spec_ok _).2 ⟨_, rfl, by simp, by simp⟩

theorem word_zero : Fields.word 0 = 0 := by simp [Fields.word]

@[irreducible] def InK (e : El) : Prop := toE4 e = algebraMap K E4 (toK e.val[0]!)

theorem is_word_spec (e : El) :
    is_word e ⦃ b => b = true → InK e ⦄ := by
  unfold is_word
  step as ⟨s, hs, _⟩
  simp only [core.slice.Slice.iter, bind_tc_ok]
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  obtain ⟨a', ha⟩ := Rust.all_spec
    (inst := is_word.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool 4#usize) (f := ())
    (p := fun x : U64 => decide (x = 0#u64)) (A := core.iter.traits.iterator.IteratorSliceIter U64)
    (Rust.yields_slice_zero s) fun x _ => rfl
  rw [ha]
  simp only [bind_tc_ok]
  refine (spec_ok _).2 fun h => ?_
  have hl4 : e.val.length = 4 := by simp
  replace hs : s.val = e.val.tail := by simpa using hs
  unfold InK toE4
  generalize e.val = l at hs hl4 ⊢
  match l, hl4 with
  | [a, b, c, d], _ =>
    have : s.val = [b, c, d] := by simpa using hs
    simp only [this, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [toK, of4, word_zero]

theorem add_entry_at_spec (add : El) (w : Wd) (x e : El) (one word : Bool) (hw : WOk w)
    (h1 : one = true → toE4 e = 1) (h2 : word = true → InK e) :
    add_entry_at add w x e one word ⦃ add' w' =>
      WOk w' ∧ toW w' + toE4 add' = toW w + toE4 add + toE4 x * toE4 e ⦄ := by
  unfold add_entry_at
  split_ifs with c1 c2
  · step as ⟨a, ha⟩
    exact ⟨hw, by rw [ha, h1 c1]; ring⟩
  · step as ⟨k, hk⟩
    step as ⟨a, ha1, ha⟩
    refine ⟨ha1, ?_⟩
    have : e.val[0]! = k := by rw [hk, getElem!_pos e.val 0 (by simp)]
    have h3 := h2 c2
    unfold InK at h3
    rw [ha, h3, this]
    ring
  · step as ⟨a, ha1, ha⟩
    exact ⟨ha1, by rw [ha]; ring⟩

def Both (add : List El) (w : List Wd) (f : ℕ → E4) : Prop := ∃ a b, Reads add a ∧ Holds w b ∧ ∀ k, b k + a k = f k

theorem Each.set {α : Type} {R : α → E4 → Prop} {a : List α} {f : ℕ → E4} (h : Each R a f) (i : ℕ) {x : α} {y : E4}
    (hx : R x y) : Each R (a.set i x) (Function.update f i y) := by
  intro k hk
  rw [List.getElem_set]
  split_ifs with e
  · subst e; simpa using hx
  · rw [Function.update_of_ne (Ne.symm e)]; exact h k (by simpa using hk)

theorem place_lt {s r c n : ℕ} (hs : s < 4) (hr : r < n) (hc : c < 64) : (s * n + r) * 64 + c < 4 * (n * 64) := by
  have := Nat.mul_le_mul_right n (show s ≤ 3 by omega)
  omega

theorem add_entry_spec (L : TermList E4) (P : ℕ → ℕ → E4) (add : Array El N) (w : Array Wd N)
    (tb : Array (Tables 4#usize) N) (k0 i : Usize) (e : El) (f : ℕ → E4) (ht : TabsOk L P tb) (hk : k0.val < 2)
    {s r c : ℕ} (hs : s < 4) (hr : r < 2 ^ (5 + k0.val)) (hc : c < 64) (hi : i.val = (s * 2 ^ (5 + k0.val) + r) * 64 + c)
    (hf : Both add.val w.val f) :
    add_entry add w tb k0 i e ⦃ add' w' =>
      Both add'.val w'.val fun k => f k + if k < N.val then L.low (P k) (5 + k0.val) s r c * toE4 e else 0 ⦄ := by
  unfold add_entry add_entry_loop
  step as ⟨o, ho⟩
  step as ⟨one, hone⟩
  step with is_word_spec as ⟨word, hword⟩
  refine range_loop _ N.val (fun j (x : Array El N × Array Wd N) => Both x.1.val x.2.val
    fun k => f k + if k < j then L.low (P k) (5 + k0.val) s r c * toE4 e else 0) _ _ _ rfl rfl (by simpa using hf) ?_ ?_
  · rintro j it it' ⟨add, w⟩ hj eq ⟨a, b, ha, hb, hab⟩
    unfold add_entry_loop.body
    dsimp only at ha hb ⊢; rw [eq]; simp only [bind_tc_ok]
    step as ⟨x, back, hx, hback⟩
    step as ⟨y, back', hy, hback'⟩
    step as ⟨u, hu⟩
    have u0 : TabOk L (P j.val) u := hu ▸ ht.2 j.val _
    step as ⟨v, hv⟩
    have v0 := u0.outer k0.val (by simpa using hk)
    rw [← hv] at v0
    have hlt : i.val < v.val.length := by rw [v0.1, hi]; exact place_lt hs hr hc
    step as ⟨z, hz⟩
    have z0 : toE4 z = L.low (P j.val) (5 + k0.val) s r c := by
      rw [hz, ← pt4_lt, hi]; exact v0.2 s hs r hr c hc
    have x0 := ha j.val (by simpa using hj)
    have y0 := hb j.val (by simpa using hj)
    rw [← hx] at x0
    rw [← hy] at y0
    step with add_entry_at_spec x y z e one word y0.1 (fun h => (hone.1 h).trans ho) hword as ⟨x', y', h1, h2⟩
    refine ⟨_, rfl, Function.update a j.val (toE4 x'), Function.update b j.val (toW y'), ?_, ?_, fun k => ?_⟩
    · rw [hback]; dsimp only; rw [Array.set_val_eq]; exact ha.set _ rfl
    · rw [hback']; dsimp only; rw [Array.set_val_eq]; exact hb.set _ ⟨h1, rfl⟩
    · dsimp only at hab ⊢
      by_cases e : k = j.val
      · subst e
        have := hab j.val
        rw [if_neg (by omega), add_zero] at this
        rw [Function.update_self, Function.update_self, h2, y0.2, x0, this, z0, if_pos (by omega)]
      · have e2 : k < j.val + 1 ↔ k < j.val := by omega
        rw [Function.update_of_ne e, Function.update_of_ne e, hab]; simp only [e2]
  · rintro it ⟨add, w⟩ e hv
    unfold add_entry_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

theorem Both.congr {add : List El} {w : List Wd} {f g : ℕ → E4} (h : Both add w f) (e : ∀ k, f k = g k) :
    Both add w g := (funext e : f = g) ▸ h

theorem template_value_spec (L : TermList E4) (P : ℕ → ℕ → E4) (tp : terms.Template 4#usize)
    (tb : Array (Tables 4#usize) N) (ht : TabsOk L P tb) (hrb : tp.rb.val = 5 ∨ tp.rb.val = 6)
    (hen : ∀ x ∈ (absTpl tp).entries, x.1 < 4 ∧ x.2.1 < 2 ^ tp.rb.val ∧ x.2.2.1 < 64) :
    template_value tp tb ⦃ r => ∃ v, r = .Ok v ∧ Reads v.val fun k => L.tplValue (absTpl tp) (P k) ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hN := ht.1
  unfold template_value template_value_loop
  refine spec_bind (row_table_spec _ hrb) ?_
  rintro _ ⟨k0, rfl, hk, erb⟩
  simp only [branch_ok, bind_tc_ok]
  step as ⟨z, hz, _⟩
  step as ⟨w0, hw1, _, hw0⟩
  have hl : (absTpl tp).entries.length = tp.entries.length := by simp [absTpl]
  refine range_loop _ tp.entries.length (fun j (x : Array El N × Array Wd N) => Both x.1.val x.2.val
    fun k => if k < N.val then L.tplPart (absTpl tp) (P k) j else 0) _ _ _ (by simp) rfl
    ⟨_, _, by rw [Array.repeat_val]; exact Each.replicate _ hz,
      by rw [Array.repeat_val]; exact Each.replicate _ ⟨hw1, hw0⟩, fun k => by simp [TermList.tplPart_zero]⟩ ?_ ?_
  · rintro j it it' ⟨add, w⟩ hj eq hb
    unfold template_value_loop.body
    dsimp only at hb ⊢; rw [eq]; simp only [bind_tc_ok]
    step as ⟨s, r, c, e, hx⟩
    have ex : (absTpl tp).entries[j.val]'(hl ▸ hj) = (s.val, r.val, c.val, toE4 e) := by
      simp [absTpl, ← hx]
    obtain ⟨b1, b2, b3⟩ := hen _ (ex ▸ List.getElem_mem (hl ▸ hj))
    dsimp only at b1 b2 b3
    have p : 2 ^ tp.rb.val ≤ 64 := by rcases hrb with h | h <;> simp [h]
    step as ⟨r32, hr32⟩
    step as ⟨top, htop⟩
    have htop' : top.val = 2 ^ tp.rb.val := by
      rw [htop]; rcases hrb with h | h <;> simp [h, U32.size, U32.numBits]
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    have big : 2 ^ 32 ≤ Usize.size := by
      rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
    have bits : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    have m1 : s.val * 2 ^ tp.rb.val ≤ 3 * 64 := Nat.mul_le_mul (by omega) p
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = s.val * 2 ^ tp.rb.val := by
      rw [hi3, Nat.shiftLeft_eq, show i2.val = s.val by scalar_tac, Nat.mod_eq_of_lt (by omega)]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have e5 : i5.val = s.val * 2 ^ tp.rb.val + r.val := by scalar_tac
    step as ⟨i6, hi6⟩
    have e6 : i6.val = i5.val * 64 := by
      rw [hi6, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    have e8 : i8.val = (s.val * 2 ^ (5 + k0.val) + r.val) * 64 + c.val := by rw [← erb]; scalar_tac
    step as ⟨u, hu⟩
    have u0 : TabOk L (P 0) u := hu ▸ ht.2 0 _
    step as ⟨v, hv⟩
    have v0 := (u0.outer k0.val (by simpa using hk)).1
    rw [← hv] at v0
    rw [erb] at b2
    have hlt : i8.val < v.val.length := by rw [v0, e8]; exact place_lt b1 b2 b3
    rw [if_neg (by scalar_tac)]
    step with add_entry_spec L P add w tb k0 i8 e _ ht hk b1 b2 b3 e8 hb as ⟨add', w', h'⟩
    refine ⟨_, rfl, h'.congr fun k => ?_⟩
    rw [TermList.tplPart_succ _ _ _ (hl ▸ hj), ex]
    split_ifs
    · rw [← erb]; rfl
    · simp
  · rintro it ⟨add, w⟩ e ⟨a, b, ha, hb, hab⟩
    unfold template_value_loop.body
    dsimp only at ha hb ⊢; rw [e]; simp only [bind_tc_ok]
    step with add_elements_spec w add b a hb ha as ⟨w1, h1⟩
    step with reduced_spec w1 _ h1 as ⟨v, hv⟩
    refine ⟨_, rfl, _, rfl, hv.congr fun k hk => ?_⟩
    rw [hab]
    dsimp only
    rw [if_pos (by simpa using hk), ← hl, TermList.tplPart_all]

def Rows {α : Type} (R : α → E4 → Prop) (v : List (Array α N)) (n : ℕ) (F : ℕ → ℕ → E4) : Prop :=
  v.length = n ∧ ∀ u (h : u < v.length), Each R v[u].val (F u)

theorem template_values_spec (P : ℕ → ℕ → E4) (t : terms.Terms 4#usize) (tb : Array (Tables 4#usize) N)
    (hL : (absTerms t).Formed) (ht : TabsOk (absTerms t) P tb) :
    Terms.template_values t tb ⦃ r => ∃ v, r = .Ok v ∧ Rows IsE v.val t.templates.length
      fun u k => (absTerms t).tplValue ((absTerms t).tpls.getD u ⟨0, []⟩) (P k) ⦄ := by
  unfold Terms.template_values Terms.template_values_loop
  refine range_loop _ t.templates.length (fun j (v : alloc.vec.Vec (Array El N)) => Rows IsE v.val j
    fun u k => (absTerms t).tplValue ((absTerms t).tpls.getD u ⟨0, []⟩) (P k)) _ _ _ (by simp) rfl
    ⟨by simp [alloc.vec.Vec.with_capacity], fun u h => absurd h (by simp [alloc.vec.Vec.with_capacity])⟩ ?_ ?_
  · intro j it it' v hj eq hv
    unfold Terms.template_values_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨tp, htp⟩
    have ej : (absTerms t).tpls.getD j.val ⟨0, []⟩ = absTpl tp := by simp [absTerms_tpls, hj, htp]
    have hf := hL.2.2.2.2.2.1 (absTpl tp) (by rw [absTerms_tpls, htp]; exact List.mem_map_of_mem (List.getElem_mem _))
    refine spec_bind (template_value_spec _ P tp tb ht hf.1 hf.2) ?_
    rintro _ ⟨x, rfl, hx⟩
    simp only [branch_ok, bind_tc_ok]
    have := hv.1
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, hv.1], fun u hu => ?_⟩
    simp only [hw] at hu ⊢
    by_cases c : u < v.val.length
    · rw [List.getElem_append_left c]; exact hv.2 u c
    · obtain rfl : u = j.val := by simp at hu; omega
      rw [List.getElem_append_right (by omega), ej]
      simpa using hx
  · intro it v e hv
    unfold Terms.template_values_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, hv⟩

end Refine.Aggregate.Table.Eval
