import Sylvanite.Gen.Reduce.Table
import Sylvanite.Proof.Impl.ReduceTrie
import Sylvanite.Proof.Impl.WireBytes
import Sylvanite.Proof.Math.Cost.Sem
import Sylvanite.Proof.Math.Oracle.Basic
/-! The table code holds the three ideal tables. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Impl.Table
open Trie Cost Fips202 Final
variable {V : Type}

def toU (b : Bytes) : Key := b.map (⟨·⟩)
@[simp] theorem toU_bytesV (k : Key) : toU (bytesV k) = k := by simp [toU, bytesV, Function.comp_def]
@[simp] theorem bytesV_toU (b : Bytes) : bytesV (toU b) = b := by simp [toU, bytesV, Function.comp_def]

/-- Lookup by a specification string. -/
def lookB (t : trie.Trie V) (b : Bytes) : Option V := look t (toU b)

theorem getB (t : trie.Trie V) (k : Slice U8) : trie.get t k ⦃ r => r = lookB t (bytesV k.val) ⦄ := by
  simpa [lookB] using get_spec t k

theorem setB (t : trie.Trie V) (k : alloc.vec.Vec U8) (v : V) (h : Ok t) :
    trie.set t k v ⦃ r => Ok r ∧ ∀ y, lookB r y = if y = bytesV k.val then some v else lookB t y ⦄ :=
  WP.spec_mono (set_spec t k v h) fun _ e => ⟨e.1, fun y => by
    rw [lookB, e.2]
    exact if_congr ⟨fun h => by rw [← h, bytesV_toU], fun h => by rw [h, toU_bytesV]⟩ rfl rfl⟩

abbrev lane (x : U64) : Bytes := bytesOfLane x.bv
theorem lane_inj {x y : U64} (h : lane x = lane y) : x = y :=
  UScalar.eq_of_val_eq (congrArg BitVec.toNat (Hash.bytesOfLane_injective h))

theorem extend_u8 (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

@[step] theorem word_spec (x : U64) : table.word x ⦃ k => bytesV k.val = lane x ∧ k.length = 8 ⦄ := by
  unfold table.word
  step as ⟨s, hs⟩
  refine WP.spec_mono (words_to_bytes_spec' s _ (by simp [hs]; scalar_tac)) fun o ho => ?_
  have e : bytesV o.val = lane x := by simpa [hs, wordsV, Hash.bytes, bytesV] using ho
  exact ⟨e, by simpa [bytesV, bytesOfLane] using congrArg List.length e⟩

@[step] theorem public_key_spec (b : Slice U8) (h : b.length < 2 ^ 31) :
    table.public_key b ⦃ k => bytesV k.val = 0 :: bytesV b.val ∧ k.length = b.length + 1 ⦄ := by
  unfold table.public_key
  step as ⟨k, hk⟩
  step with extend_u8 as ⟨o, ho⟩
  simp [ho, hk, bytesV]

@[step] theorem private_key_spec (x : U64) (b : Slice U8) (h : b.length < 2 ^ 31) :
    table.private_key x b ⦃ k => bytesV k.val = 1 :: (lane x ++ bytesV b.val) ∧ k.length = b.length + 9 ⦄ := by
  unfold table.private_key
  step as ⟨k, hk⟩
  step as ⟨s, hs⟩
  step with words_to_bytes_spec' as ⟨k1, h1⟩
  have e : bytesV k1.val = 1 :: lane x := by simpa [hs, hk, wordsV, Hash.bytes, bytesV] using h1
  have l : k1.length = 9 := by simpa [bytesV, bytesOfLane] using congrArg List.length e
  step with extend_u8 as ⟨o, ho⟩
  refine ⟨?_, by simp [ho]; scalar_tac⟩
  rw [ho, ← List.cons_append, ← e]; simp [bytesV]

abbrev Entry := U64 × Array U64 17#usize

def dead (T : table.Table) (e : U64) : Bool := (lookB T.dead (lane e)).isSome
/-- The entry under a key, unless its period is dead. -/
def liveB (T : table.Table) (k : Bytes) : Option Entry := (lookB T.map k).filter fun e => !dead T e.1

@[step] theorem live_spec (T : table.Table) (k : Slice U8) :
    table.live T k ⦃ r => r = (liveB T (bytesV k.val)).map Prod.snd ⦄ := by
  unfold table.live
  step with getB as ⟨o, ho⟩
  rw [liveB, ← ho]
  rcases o with _ | ⟨i, a⟩
  · simp
  · step as ⟨v, hv, _⟩
    step with getB as ⟨o1, h1⟩
    rw [dval, hv] at h1
    cases o1 <;> simp [Option.filter, dead, ← h1]

theorem answer_spec (T : table.Table) (k : alloc.vec.Vec U8) (p : U64) (f) (h : Ok T.map) :
    table.answer T k p f ⦃ T' v => (∃ e, liveB T (bytesV k.val) = some e ∧ T' = T ∧ v = e.2) ∨
      (liveB T (bytesV k.val) = none ∧ v = f ∧ ∃ m, T' = { T with map := m } ∧ Ok m ∧
        ∀ y, lookB m y = if y = bytesV k.val then some (p, f) else lookB T.map y) ⦄ := by
  unfold table.answer
  step as ⟨o, ho⟩
  rw [dval] at ho
  cases e : liveB T (bytesV k.val) with
  | none =>
    rw [e] at ho; subst ho
    simp only [Option.map_none]
    step with setB as ⟨m, h1, h2⟩
    exact .inr ⟨m, rfl, h1, h2⟩
  | some x => rw [e] at ho; subst ho; simp

def val (e : Entry) : Block := blockV e.2

/-- `T` holds `t`, and `m` more marks or undos are possible. -/
structure Rep (m : ℕ) (T : table.Table) (t : Tabs) : Prop where
  map : Ok T.map
  deadOk : Ok T.dead
  room : T.now.val + m < 2 ^ 64
  pos : 0 < T.now.val
  own : T.own.val ≤ T.now.val
  deadLt : ∀ e, dead T e → 0 < e.val ∧ e.val < T.now.val
  per : ∀ k e, lookB T.map k = some e → e.1.val ≤ T.now.val
  perPriv : ∀ k e, lookB T.map (1 :: k) = some e → e.1 = 0#u64
  later : ∀ (o : U64) b, T.own.val < o.val → lookB T.map (1 :: (lane o ++ b)) = none
  pub : ∀ b, t.pub.get b = (liveB T (0 :: b)).map val
  saved : ∀ b, t.saved.get b = ((liveB T (0 :: b)).filter (·.1 ≠ T.now)).map val
  priv : ∀ b, t.priv.get b = (liveB T (1 :: (lane T.own ++ b))).map val

theorem Rep.mono {m m' T t} (e : m ≤ m') (h : Rep m' T t) : Rep m T t :=
  { h with room := by have := h.room; omega }

theorem rep_empty {m} (h : m < 2 ^ 63) : Rep m ⟨.Empty, .Empty, 1#u64, 0#u64⟩ {} := by
  constructor <;> simp [ok_empty, dead, liveB, lookB]
  omega

theorem get_cons (L : Cost.Table) (b v y) :
    Log.get (⟨b, v⟩ :: L) y = if y = b then some v else L.get y := by
  split
  · subst y; simp
  · exact Log.get_cons_ne ‹_› _ _

theorem lane_app {x y : U64} {a b : Bytes} (h : lane x ++ a = lane y ++ b) : x = y ∧ a = b :=
  (List.append_inj h (by simp [bytesOfLane])).imp lane_inj id

variable {m : ℕ} {T : table.Table} {t : Tabs}

theorem Rep.now_live (h : Rep m T t) : dead T T.now = false := by
  by_contra e; have := h.deadLt T.now (by simpa using e); omega
theorem Rep.zero_live (h : Rep m T t) : dead T 0#u64 = false := by
  by_contra e; have := h.deadLt 0#u64 (by simpa using e); simp at this

theorem live_set {mp k e} (hs : ∀ y, lookB mp y = if y = k then some e else lookB T.map y)
    (he : dead T e.1 = false) (y) :
    liveB { T with map := mp } y = if y = k then some e else liveB T y := by
  simp only [liveB, hs]; split
  · simp [Option.filter, show dead { T with map := mp } e.1 = false from he]
  · rfl

theorem hash_spec (h : Rep m T t) (b : Slice U8) (hb : b.length < 2 ^ 31) (f) :
    table.hash T b f ⦃ T' v => (t.pub.get (bytesV b.val) = some (blockV v) ∧ Rep m T' t) ∨
      (t.pub.get (bytesV b.val) = none ∧ v = f ∧
        Rep m T' { t with pub := ⟨bytesV b.val, blockV f⟩ :: t.pub }) ⦄ := by
  unfold table.hash
  step as ⟨k, hk, _⟩
  refine WP.spec_mono (answer_spec T k _ f h.map) ?_
  rintro ⟨T', v⟩ (⟨e, h1, rfl, rfl⟩ | ⟨h1, rfl, mp, rfl, h2, h3⟩) <;> rw [hk] at *
  · exact .inl ⟨by rw [h.pub, h1]; rfl, h⟩
  · have l := live_set h3 h.now_live
    refine .inr ⟨by rw [h.pub, h1]; rfl, rfl, { h with
      map := h2, per := fun k e => ?_, perPriv := fun k e => ?_, later := fun o y ho => ?_,
      pub := fun y => ?_, saved := fun y => ?_, priv := fun y => ?_ }⟩
    · rw [h3]; split
      exacts [by rintro ⟨⟩; rfl, h.per k e]
    · rw [h3, if_neg (by simp)]; exact h.perPriv k e
    · rw [h3, if_neg (by simp)]; exact h.later o y ho
    · rw [l, get_cons, h.pub]; simp only [List.cons.injEq, true_and]; split <;> rfl
    · rw [l, h.saved]; split
      · rename_i e; rw [e, h1]; simp [Option.filter]
      · rfl
    · rw [l, if_neg (by simp)]; exact h.priv y

theorem private_spec (h : Rep m T t) (b : Slice U8) (hb : b.length < 2 ^ 31) (f) :
    table.private T b f ⦃ T' v => (t.priv.get (bytesV b.val) = some (blockV v) ∧ Rep m T' t) ∨
      (t.priv.get (bytesV b.val) = none ∧ v = f ∧
        Rep m T' { t with priv := ⟨bytesV b.val, blockV f⟩ :: t.priv }) ⦄ := by
  unfold table.private
  step as ⟨k, hk, _⟩
  refine WP.spec_mono (answer_spec T k _ f h.map) ?_
  rintro ⟨T', v⟩ (⟨e, h1, rfl, rfl⟩ | ⟨h1, rfl, mp, rfl, h2, h3⟩) <;> rw [hk] at *
  · exact .inl ⟨by rw [h.priv, h1]; rfl, h⟩
  · have l := live_set h3 h.zero_live
    refine .inr ⟨by rw [h.priv, h1]; rfl, rfl, { h with
      map := h2, per := fun k e => ?_, perPriv := fun k e => ?_, later := fun o y ho => ?_,
      pub := fun y => ?_, saved := fun y => ?_, priv := fun y => ?_ }⟩
    · rw [h3]; split
      exacts [by rintro ⟨⟩; simp, h.per k e]
    · rw [h3]; split
      exacts [by rintro ⟨⟩; rfl, h.perPriv k e]
    · rw [h3, if_neg]
      · exact h.later o y ho
      · intro e; obtain ⟨rfl, -⟩ := lane_app (List.cons.inj e).2; simp at ho
    · rw [l, if_neg (by simp)]; exact h.pub y
    · rw [l, if_neg (by simp)]; exact h.saved y
    · rw [l, get_cons, h.priv]; simp only [List.cons.injEq, true_and, List.append_cancel_left_eq]
      split <;> rfl

theorem put_spec (h : Rep m T t) (b : Slice U8) (hb : b.length < 2 ^ 31) (v) :
    table.put T b v ⦃ T' => Rep m T' { t with
      pub := ⟨bytesV b.val, blockV v⟩ :: t.pub, saved := ⟨bytesV b.val, blockV v⟩ :: t.saved } ⦄ := by
  unfold table.put
  step as ⟨k, hk, _⟩
  step with setB _ _ _ h.map as ⟨mp, h2, h3⟩
  rw [hk] at h3
  have l := live_set h3 h.zero_live
  refine { h with
    map := h2, per := fun k e => ?_, perPriv := fun k e => ?_, later := fun o y ho => ?_,
    pub := fun y => ?_, saved := fun y => ?_, priv := fun y => ?_ }
  · rw [h3]; split
    exacts [by rintro ⟨⟩; simp, h.per k e]
  · rw [h3, if_neg (by simp)]; exact h.perPriv k e
  · rw [h3, if_neg (by simp)]; exact h.later o y ho
  · rw [l, get_cons, h.pub]; simp only [List.cons.injEq, true_and]; split <;> rfl
  · rw [l, get_cons, h.saved]; simp only [List.cons.injEq, true_and]; split
    · have : (0#u64 : U64) ≠ T.now := fun e => by have := h.pos; rw [← e] at this; simp at this
      simp [Option.filter, this, val]
    · rfl
  · rw [l, if_neg (by simp)]; exact h.priv y

theorem keep_new (h : Rep m T t) {n : U64} (hn : n.val = T.now.val + 1) {o : Option Entry} {k}
    (ho : ∀ e, o = some e → lookB T.map k = some e) : o.filter (·.1 ≠ n) = o := by
  rcases o with _ | e
  · rfl
  · have := h.per k e (ho e rfl)
    have : e.1 ≠ n := fun x => by rw [x] at this; omega
    simp [Option.filter, this]

theorem mark_spec (h : Rep (1 + m) T t) :
    table.mark T ⦃ T' => Rep m T' { t with saved := t.pub, priv := [] } ⦄ := by
  unfold table.mark
  have := h.room; have := h.own
  step as ⟨n, hn⟩
  refine { h with
    room := by dsimp only; omega, pos := by dsimp only; omega, own := le_rfl
    deadLt := fun e he => (h.deadLt e he).imp id fun _ => by dsimp only; omega
    per := fun k e he => (h.per k e he).trans (by dsimp only; omega)
    later := fun o b ho => h.later o b (by dsimp only at ho; omega)
    saved := fun b => ?_, priv := fun b => ?_ }
  · exact (h.pub b).trans (congrArg _ (keep_new h hn fun e he => (Option.filter_eq_some_iff.1 he).1).symm)
  · rw [liveB, h.later n b (by omega)]; rfl

theorem undo_spec (h : Rep (1 + m) T t) : table.undo T ⦃ T' => Rep m T' { t with pub := t.saved } ⦄ := by
  unfold table.undo
  have := h.room; have := h.own; have := h.pos
  step as ⟨k, hk, _⟩
  step with setB _ _ _ h.deadOk as ⟨d, h2, h3⟩
  step as ⟨n, hn⟩
  have hd : ∀ e, dead { T with dead := d, now := n } e = (dead T e || decide (e = T.now)) := fun e => by
    simp only [dead, h3, hk]
    by_cases x : e = T.now
    · simp [x]
    · simp [x, mt lane_inj x]
  have l : ∀ k, liveB { T with dead := d, now := n } k = (liveB T k).filter (·.1 ≠ T.now) := fun k => by
    simp only [liveB, hd, Option.filter_filter]; congr 1; funext e
    by_cases x : e.1 = T.now <;> simp [x]
  refine { h with
    deadOk := h2, room := by dsimp only; omega, pos := by dsimp only; omega
    own := by dsimp only; omega
    deadLt := fun e he => ?_
    per := fun k e he => (h.per k e he).trans (by dsimp only; omega)
    pub := fun b => by rw [l]; exact h.saved b
    saved := fun b => ?_, priv := fun b => ?_ }
  · rw [hd, Bool.or_eq_true, decide_eq_true_eq] at he
    rcases he with he | rfl
    · exact (h.deadLt e he).imp id fun _ => by dsimp only; omega
    · exact ⟨this, by dsimp only; omega⟩
  · refine ((h.saved b).trans (congrArg _ (l _).symm)).trans (congrArg _
      (keep_new h hn fun e he => (Option.filter_eq_some_iff.1 he).1).symm)
  · rw [l, h.priv]
    cases e : liveB T (1 :: (lane T.own ++ b)) with
    | none => rfl
    | some x =>
      have z := h.perPriv _ _ (Option.filter_eq_some_iff.1 e).1
      have : x.1 ≠ T.now := fun y => by rw [← y, z] at this; simp at this
      simp [Option.filter, this]

end Sylvanite.Impl.Table
