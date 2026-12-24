import Sylvanite.Gen.Tokens.Record
import Sylvanite.Proof.Impl.Tokens.Message
import Sylvanite.Proof.Math.Tokens.Record
/-! record.rs computes the parsers and encodings of Proof/Math/Tokens/Record. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Rec
namespace Recs

abbrev V8 := alloc.vec.Vec U8

/-- A value and the rest of the input. -/
def rv {α β} (v : α → β) (r : Option (α × Slice U8)) : Option (β × Bytes) := r.map fun p => (v p.1, bytesV p.2.val)

theorem get_be' (b : Slice U8) (n : Usize) (h : n.val ≤ 8) :
    message.get_be b n ⦃ r => getBe n.val (bytesV b.val) = rv (·.val) r ⦄ := get_be_spec b n h
theorem get_vec' (b : Slice U8) (n : Usize) (h : n.val ≤ 8) :
    message.get_vec b n ⦃ r => getVec n.val (bytesV b.val) = rv (bytesV ·.val) r ⦄ := get_vec_spec b n h
theorem get_token' (b : Slice U8) : message.get_token b ⦃ r => getToken (bytesV b.val) = rv tokenV r ⦄ :=
  get_token_spec b

@[simp] theorem rv_none {α β} (v : α → β) : rv v none = none := rfl
@[simp] theorem rv_some {α β} (v : α → β) (p) : rv v (some p) = some (v p.1, bytesV p.2.val) := rfl

theorem len_of {r o : V8} {x : Bytes} (h : bytesV r.val = bytesV o.val ++ x) : r.val.length = o.val.length + x.length := by
  simpa using congrArg List.length h

theorem put_be' (o : V8) (x : U64) (n : Usize) (h : n.val ≤ 8) (hl : o.val.length + n.val ≤ Usize.max) :
    message.put_be o x n ⦃ r => bytesV r.val = bytesV o.val ++ be n.val x.val ∧ r.val.length = o.val.length + n.val ⦄ :=
  put_be_spec o x n h hl

theorem put_vec' (o : V8) (x : Slice U8) (n : Usize) (h : n.val ≤ 8)
    (hl : o.val.length + n.val + x.val.length ≤ Usize.max) :
    message.put_vec o x n ⦃ r => bytesV r.val = bytesV o.val ++ vecN n.val (bytesV x.val) ∧
      r.val.length = o.val.length + n.val + x.val.length ⦄ :=
  put_vec_spec o x n h hl

attribute [scoped step] get_be' get_vec' get_token' put_be' put_vec'
attribute [local step] to_vec_spec

/-! ### Loops -/

theorem put_loop {α β} (l : List α) (v : α → β) (enc : β → Bytes) (body : V8 × Usize → Result (ControlFlow (V8 × Usize) V8))
    (h1 : ∀ o (i : Usize) (hi : i.val < l.length), o.val.length + (enc (v l[i.val])).length ≤ Usize.max →
      body (o, i) ⦃ r => ∃ o' j, r = cont (o', j) ∧ j.val = i.val + 1 ∧ bytesV o'.val = bytesV o.val ++ enc (v l[i.val]) ⦄)
    (h2 : ∀ o (i : Usize), ¬ i.val < l.length → body (o, i) = ok (done o)) (out : V8)
    (h : out.val.length + ((l.map v).flatMap enc).length ≤ Usize.max) :
    loop body (out, 0#usize) ⦃ r => bytesV r.val = bytesV out.val ++ (l.map v).flatMap enc ⦄ := by
  apply loop.spec_decr_nat (fun p => l.length - p.2.val) (fun p => p.2.val ≤ l.length ∧
    bytesV p.1.val ++ ((l.drop p.2.val).map v).flatMap enc = bytesV out.val ++ (l.map v).flatMap enc)
  · rintro ⟨o, i⟩ ⟨a, b⟩
    dsimp only at a b ⊢
    by_cases hi : i.val < l.length
    · rw [List.drop_eq_getElem_cons hi, List.map_cons, List.flatMap_cons] at b
      have := congrArg List.length b
      simp only [List.length_append, bytesV_len] at this
      apply WP.spec_mono (h1 o i hi (by omega))
      rintro _ ⟨o', j, rfl, hj, e⟩
      dsimp only
      exact ⟨⟨by omega, by rw [hj, e, List.append_assoc, b]⟩, by omega⟩
    · rw [h2 o i hi, WP.spec_ok, ← b, List.drop_of_length_le (by omega)]; simp
  · exact ⟨by simp, rfl⟩

def rowBody {α} (f : Slice U8 → Result (Option (α × Slice U8))) (n : U64)
    (x : alloc.vec.Vec α × Slice U8 × Bool × U64) :
    Result (ControlFlow (alloc.vec.Vec α × Slice U8 × Bool × U64) (alloc.vec.Vec α × Slice U8 × Bool)) :=
  if x.2.2.1 then
    if x.2.2.2 < n then do
      let o ← f x.2.1
      let (out1, rest1, ok2) ←
        match o with
        | none => ok (x.1, x.2.1, false)
        | some p => do
          let (y, more) := p
          let out2 ← alloc.vec.Vec.push x.1 y
          ok (out2, more, true)
      let i1 ← x.2.2.2 + 1#u64
      ok (cont (out1, rest1, ok2, i1))
    else ok (done (x.1, x.2.1, true))
  else ok (done (x.1, x.2.1, false))

theorem row_loop {α β} (f : Slice U8 → Result (Option (α × Slice U8))) (v : α → β) (p : Parser β)
    (hf : ∀ b, f b ⦃ r => p (bytesV b.val) = rv v r ⦄) (n : U64) (hn : n.val ≤ 65536) (b : Slice U8) :
    loop (rowBody f n) (alloc.vec.Vec.new α, b, true, 0#u64) ⦃ o r k =>
      getRow p n.val (bytesV b.val) = if k then some (o.val.map v, bytesV r.val) else none ⦄ := by
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.val) (fun x => x.2.2.2.val ≤ n.val ∧ x.1.val.length ≤ x.2.2.2.val ∧
    getRow p x.2.2.2.val (bytesV b.val) = if x.2.2.1 then some (x.1.val.map v, bytesV x.2.1.val) else none)
  · rintro ⟨o, r, k, i⟩ ⟨a1, a2, a3⟩
    dsimp only [rowBody] at a1 a2 a3 ⊢
    split
    · rw [if_pos ‹_›] at a3
      split
      · step with hf as ⟨y, hy⟩
        have s := getRow_snoc p i.val (bytesV b.val)
        rw [a3, Option.bind_some, hy] at s
        rcases y with _ | ⟨y, m⟩ <;> simp only [bind_tc_ok] <;> step* <;>
          refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩ <;> simp_all
      · rw [show n.val = i.val by scalar_tac]; exact (WP.spec_ok _).2 a3
    · rw [if_neg ‹_›] at a3
      exact (WP.spec_ok _).2 (getRow_none p a3 a1)
  · exact ⟨by simp, by simp, rfl⟩

/-! ### Readers -/

@[scoped step] theorem get_count_spec (b : Slice U8) (l : Usize) :
    record.get_count b l ⦃ r => getCount l.val (bytesV b.val) = rv (·.val) r ∧ ∀ p ∈ r, p.1.val ≤ l.val ⦄ := by
  unfold record.get_count getCount
  step as ⟨o, ho⟩
  rw [ho]
  rcases o with _ | ⟨n, t⟩ <;> step* <;> simp_all

theorem be2_lt {b x r} (h : getBe 2 b = some (x, r)) : x < 65536 := ((reads_getBe 2 _ _ _).1 h).1

@[scoped step] theorem get_entry_spec (b : Slice U8) :
    record.get_entry b ⦃ r => getEntry (bytesV b.val) = rv entryV r ⦄ := by
  unfold record.get_entry getEntry
  step as ⟨o, ho⟩
  rcases o with _ | ⟨k, b1⟩
  · simp [ho]
  have := be2_lt ho
  have e : (UScalar.cast .U16 k).val = k.val := by scalar_tac
  step*
  repeat' (casesm _ × _; step*)
  all_goals simp_all [entryV]

@[scoped step] theorem get_entries_spec (b : Slice U8) (m : Usize) (hm : m.val ≤ 65536) :
    record.get_entries b m ⦃ r => getList m.val getEntry (bytesV b.val) = rv (·.val.map entryV) r ⦄ := by
  unfold record.get_entries getList
  step as ⟨o, ho, hb⟩
  rw [ho]
  rcases o with _ | ⟨n, t⟩
  · exact (WP.spec_ok _).2 rfl
  have := hb _ rfl
  have l : record.get_entries_loop n (alloc.vec.Vec.new _) t true 0#u64 ⦃ o r k =>
      getRow getEntry n.val (bytesV t.val) = if k then some (o.val.map entryV, bytesV r.val) else none ⦄ := by
    rw [show record.get_entries_loop n (alloc.vec.Vec.new _) t true 0#u64 =
        loop (rowBody record.get_entry n) (alloc.vec.Vec.new _, t, true, 0#u64) by
      unfold record.get_entries_loop; congr 1; funext ⟨a, b, c, d⟩
      simp only [record.get_entries_loop.body, rowBody]
      split_ifs <;> try rfl
      congr 1; funext o; cases o <;> rfl]
    exact row_loop record.get_entry entryV getEntry get_entry_spec n (by scalar_tac) t
  step with l as ⟨o, r, k, h⟩
  split <;> simp_all

@[scoped step] theorem get_directory_spec (b : Slice U8) :
    record.get_directory b ⦃ r => getDir (bytesV b.val) = rv dirV r ⦄ := by
  unfold record.get_directory getDir
  simp only [global_simps]
  step*
  repeat' (casesm _ × _; step*)
  all_goals simp_all [dirV]

@[scoped step] theorem get_held_spec (b : Slice U8) :
    record.get_held b ⦃ r => getHeld (bytesV b.val) = rv (fun c => (tokenV c.token, bytesV c.extensions.val, c.ends.val)) r ⦄ := by
  unfold record.get_held getHeld
  simp only [global_simps]
  step*
  repeat' (casesm _ × _; step*)
  all_goals simp_all

@[scoped step] theorem get_all_held_spec (b : Slice U8) :
    record.get_all_held b ⦃ r => getList 1024 getHeld (bytesV b.val) = rv (·.val.map (fun c => (tokenV c.token, bytesV c.extensions.val, c.ends.val))) r ⦄ := by
  unfold record.get_all_held getList
  simp only [global_simps]
  step as ⟨o, ho, hb⟩
  rw [ho]
  rcases o with _ | ⟨n, t⟩
  · exact (WP.spec_ok _).2 rfl
  have := hb _ rfl
  have l : record.get_all_held_loop n (alloc.vec.Vec.new _) t true 0#u64 ⦃ o r k =>
      getRow getHeld n.val (bytesV t.val) = if k then some (o.val.map (fun c => (tokenV c.token, bytesV c.extensions.val, c.ends.val)), bytesV r.val) else none ⦄ := by
    rw [show record.get_all_held_loop n (alloc.vec.Vec.new _) t true 0#u64 =
        loop (rowBody record.get_held n) (alloc.vec.Vec.new _, t, true, 0#u64) by
      unfold record.get_all_held_loop; congr 1; funext ⟨a, b, c, d⟩
      simp only [record.get_all_held_loop.body, rowBody]
      split_ifs <;> try rfl
      congr 1; funext o; cases o <;> rfl]
    exact row_loop record.get_held (fun c => (tokenV c.token, bytesV c.extensions.val, c.ends.val)) getHeld get_held_spec n (by scalar_tac) t
  step with l as ⟨o, r, k, h⟩
  split <;> simp_all

/-! ### Writers -/

@[scoped step] theorem put_entry_spec (o : V8) (e) (h : o.val.length + (encEntry (entryV e)).length ≤ Usize.max) :
    record.put_entry o e ⦃ r => bytesV r.val = bytesV o.val ++ encEntry (entryV e) ⦄ := by
  unfold record.put_entry
  simp [encEntry] at h ⊢
  step* <;> simp_all <;> omega

@[scoped step] theorem put_entries_spec (o : V8) (l : Slice directory.Entry)
    (h : o.val.length + (encList encEntry (l.val.map entryV)).length ≤ Usize.max) :
    record.put_entries o l ⦃ r => bytesV r.val = bytesV o.val ++ encList encEntry (l.val.map entryV) ∧
      r.val.length = o.val.length + (encList encEntry (l.val.map entryV)).length ⦄ := by
  unfold record.put_entries record.put_entries_loop
  simp only [encList, List.length_append, length_be] at h
  step as ⟨i, hi⟩
  step as ⟨o1, h2, h2'⟩
  apply WP.spec_mono (put_loop l.val entryV encEntry _ ?_ ?_ _ ?_)
  · intro r hr
    have : bytesV r.val = bytesV o.val ++ encList encEntry (l.val.map entryV) := by simp_all [encList]
    exact ⟨this, len_of this⟩
  · intro o i hi h
    simp only [record.put_entries_loop.body]
    step*
  · intro o i hi
    simp only [record.put_entries_loop.body]
    rw [if_neg (by scalar_tac)]
  · scalar_tac

@[scoped step] theorem put_directory_spec (o : V8) (d) (h : o.val.length + (encDir (dirV d)).length ≤ Usize.max) :
    record.put_directory o d ⦃ r => bytesV r.val = bytesV o.val ++ encDir (dirV d) ∧
      r.val.length = o.val.length + (encDir (dirV d)).length ⦄ := by
  unfold record.put_directory
  simp only [encDir, dirV, List.length_append, length_vecN, bytesV_len] at h ⊢
  step* <;> simp_all <;> omega

@[scoped step] theorem put_held_spec (o : V8) (c : record.Held)
    (h : o.val.length + (encHeld (tokenV c.token, bytesV c.extensions.val, c.ends.val)).length ≤ Usize.max) :
    record.put_held o c ⦃ r => bytesV r.val = bytesV o.val ++ encHeld (tokenV c.token, bytesV c.extensions.val, c.ends.val) ⦄ := by
  unfold record.put_held
  simp only [encHeld, List.length_append, length_vecN, length_be, bytesV_len] at h ⊢
  step as ⟨v, hv⟩
  rw [← hv, bytesV_len] at h
  step* <;> simp_all <;> omega

end Recs
open Recs

@[step] theorem read_mirror_spec (b : Slice U8) :
    record.read_mirror b ⦃ r => r.map mirrorV = readMirror (bytesV b.val) ⦄ := by
  unfold record.read_mirror readMirror whole getMirror
  simp only [global_simps]
  step*
  repeat' (casesm _ × _; step*)
  all_goals simp_all [mirrorV, bytesV, len_zero]

def walletP (w : record.Wallet) : ℕ × List (Token × Bytes × ℕ) :=
  (w.version.val, w.held.val.map fun c => (tokenV c.token, bytesV c.extensions.val, c.ends.val))

@[step] theorem read_wallet_spec (b : Slice U8) :
    record.read_wallet b ⦃ r => r.map walletP = readWallet (bytesV b.val) ⦄ := by
  unfold record.read_wallet readWallet whole getWallet
  step*
  repeat' (casesm _ × _; step*)
  all_goals simp_all [walletP, bytesV, len_zero]

@[step] theorem write_mirror_spec (c) (h : MirrorOk (mirrorV c)) :
    record.write_mirror c ⦃ r => bytesV r.val = encMirror (mirrorV c) ⦄ := by
  have h := length_encMirror h
  unfold record.write_mirror
  simp only [encMirror, mirrorV, List.length_append, length_be] at h ⊢
  step* <;> simp_all <;> scalar_tac

@[step] theorem write_wallet_spec (w : record.Wallet) (h : w.held.length ≤ 1024)
    (hx : ∀ x ∈ w.held.val, x.extensions.length ≤ 256) :
    record.write_wallet w ⦃ r => bytesV r.val = encWallet (walletP w) ⦄ := by
  have l := length_flatMap_le encHeld (walletP w).2 num(digestBytes + 364) fun x hm => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    have := hx c hc
    simp [encHeld, tokenV, Token.enc, Token.input]; scalar_tac
  simp only [walletP, List.length_map] at l
  unfold record.write_wallet record.write_wallet_loop
  step as ⟨o, h1, h1'⟩
  step as ⟨i, hi⟩
  step as ⟨o1, h2, h2'⟩
  apply WP.spec_mono (put_loop w.held.val (fun c => (tokenV c.token, bytesV c.extensions.val, c.ends.val)) encHeld _ ?_ ?_ _ ?_)
  · intro r hr; simp_all [encWallet, encList, walletP]
  · intro o i hi h
    simp only [record.write_wallet_loop.body]
    step*
  · intro o i hi
    simp only [record.write_wallet_loop.body]
    rw [if_neg (by scalar_tac)]
  · generalize List.length (List.flatMap _ _) = n at *
    have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    simp at *; omega

@[step] theorem write_times_spec (t : Slice U64) (h : t.length ≤ 1024) :
    record.write_times t ⦃ r => bytesV r.val = encTimes (t.val.map (·.val)) ⦄ := by
  have l := length_flatMap_le (be 8) (t.val.map (·.val)) 8 fun x _ => (length_be 8 x).le
  simp only [List.length_map] at l
  unfold record.write_times record.write_times_loop
  step as ⟨i, hi⟩
  step as ⟨o1, h2, h2'⟩
  apply WP.spec_mono (put_loop t.val (·.val) (be 8) _ ?_ ?_ _ ?_)
  · intro r hr; simp_all [encTimes, encList]
  · intro o i hi h
    simp only [record.write_times_loop.body]
    rw [length_be] at h
    step*
  · intro o i hi
    simp only [record.write_times_loop.body]
    rw [if_neg (by scalar_tac)]
  · generalize List.length (List.flatMap _ _) = n at *
    have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    simp at *; omega

theorem row_length {n b l r} (h : getRow (getBe 8) n b = some (l, r)) : b.length = 8 * n + r.length := by
  obtain ⟨⟨rfl, -⟩, rfl⟩ := ((reads_getBe 8).row _ _ _ _).1 h
  simp [List.length_flatMap, mul_comm]

@[step] theorem read_times_spec (b : Slice U8) :
    record.read_times b ⦃ r => r.map (fun l => l.val.map (·.val)) = readTimes (bytesV b.val) ⦄ := by
  have l (t : Slice U8) (n : ℕ) (ht : t.length = 8 * n) (hn : n ≤ 1024) :
      record.read_times_loop t (alloc.vec.Vec.new U64) 0#usize ⦃ r =>
        getRow (getBe 8) n (bytesV t.val) = some (r.val.map (·.val), []) ⦄ := by
    unfold record.read_times_loop
    apply loop.spec_decr_nat (fun x => t.length - x.2.val) (fun x => x.2.val = 8 * x.1.val.length ∧ x.2.val ≤ t.length ∧
      getRow (getBe 8) x.1.val.length (bytesV t.val) = some (x.1.val.map (·.val), bytesV (t.val.drop x.2.val)))
    · rintro ⟨o, i⟩ ⟨a1, a2, a3⟩
      dsimp only at a1 a2 a3 ⊢
      unfold record.read_times_loop.body
      step*
      · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [out1_post, List.length_append, List.length_singleton, getRow_snoc, a3, Option.bind_some, getBe, getN,
          if_pos (by simp; scalar_tac)]
        simp [i3_post, sV, s_post, i2_post, List.slice, bytesV_take, bytesV_drop]
      · rw [show n = o.val.length by scalar_tac, a3, List.drop_of_length_le (by scalar_tac)]; rfl
    · exact ⟨by simp, by simp, rfl⟩
  unfold record.read_times readTimes whole getList
  simp only [global_simps]
  split
  · rw [if_pos (by simp_all [bytesV, len_zero])]; exact (WP.spec_ok _).2 rfl
  rw [if_neg (by simp_all [bytesV])]
  step as ⟨o, ho, hb⟩
  rw [ho]
  rcases o with _ | ⟨n, t⟩
  · exact (WP.spec_ok _).2 rfl
  have := hb _ rfl
  simp only [rv_some, Option.bind_some]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi : i.val = t.val.length := by simp [hi]
  split
  · rw [WP.spec_ok]
    rcases h : getRow (getBe 8) n.val (bytesV t.val) with _ | ⟨l, r⟩
    · rfl
    · have := row_length h
      rw [Option.bind_some, if_neg]; · rfl
      rintro rfl; simp at this; scalar_tac
  · step with l t n.val (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    simp [hr]

end Sylvanite.Impl.Tok
