import Sylvanite.Spec.Tokens.Disk
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Impl.Tokens.Table
/-! The functions of spent.rs on the model of the disk. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem itemsV_inj {t : table.Table} {l : List Nonce} (h : itemsV t = l.map (bytesV ·.val)) : t.items.val = l :=
  List.map_injective_iff.2 (fun _ _ e => (Array.eq_iff _ _).2 (bytesV_inj.1 e)) h

theorem tbl_new (k) : table.new k ⦃ t => TableWF t ∧ t.items.val = [] ⦄ :=
  WP.spec_mono (table_new_spec k) fun _ h => ⟨h.1, itemsV_inj h.2.1⟩

theorem tbl_find (t x) (h : TableWF t) : table.find t x ⦃ o => o.isSome = true ↔ x ∈ t.items.val ⦄ := by
  refine WP.spec_mono (find_spec t x h) fun o h => ?_
  have := h.mem_iff
  simp only [Option.isSome_map, itemsV, List.mem_map, bytesV_inj, ← Array.eq_iff] at this
  simpa using this

theorem tbl_push (t x) (h : TableWF t) : table.push t x ⦃ b t' => TableWF t' ∧
    t'.items.val = (if b then t.items.val ++ [x] else t.items.val) ∧ (b = true ↔ t.items.val.length < 2 ^ 30) ⦄ := by
  refine WP.spec_mono (push_spec t x h) fun ⟨b, t'⟩ ⟨h1, _, h2, h3⟩ => ⟨h1, itemsV_inj ?_, ?_⟩
  · rw [h3]; split <;> simp [itemsV]
  · simp [h2, itemsV]

/-- The string holds the record, at a place that is not loose. -/
def HasRec (b : List U8) (lo : List ℕ) (n : Nonce) : Prop :=
  ∃ i, i ∉ lo ∧ 32 * i + 32 ≤ b.length ∧ (b.drop (32 * i)).take 32 = n.val

def OnDisk (d : Disk) (n : Nonce) (e : U64) : Prop :=
  (∃ t ∈ d.marks, e.val ≤ t.val) ∨ (e ∈ d.logs ∧ HasRec (d.bytes e) (d.loose e) n)

def InLogs (ls : List spent.Log) (n : Nonce) (e : U64) : Prop := ∃ l ∈ ls, l.expires = e ∧ n ∈ l.nonces.items.val

def InMem (m : spent.Spent) (n : Nonce) (e : U64) : Prop := e.val ≤ m.dropped.val ∨ InLogs m.logs.val n e

/-- Some log holds the nonce. -/
def Held (ls : List spent.Log) (n : Nonce) : Prop := ∃ l ∈ ls, n ∈ l.nonces.items.val

structure MemOk (m : spent.Spent) (d : Disk) : Prop where
  tables : ∀ l ∈ m.logs.val, TableWF l.nonces
  len : m.logs.val.length ≤ 4096
  mark : m.dropped.val = 0 ∨ ∃ t ∈ d.marks, m.dropped.val ≤ t.val

theorem call_spec (f : Option (List U8) → Disk → Disk) (d : Disk × List Fault) :
    Disk.call f d ⦃ b d' => (d'.1 = d.1 ∨ ∃ k, d'.1 = f k d.1) ∧ (b = true → d'.1 = f none d.1) ∧
      (d.2 = [] → b = true ∧ d'.2 = []) ⦄ := by
  rcases d with ⟨d, _ | ⟨_ | _ | k, xs⟩⟩ <;> simp [Disk.call]
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem HasRec.append {b : List U8} {lo lo' n} (h : HasRec b lo n) (x : List U8)
    (hl : ∀ i ∈ lo', i = b.length / 32 ∨ i ∈ lo) : HasRec (b.take (b.length / 32 * 32) ++ x) lo' n := by
  obtain ⟨i, h0, h1, h2⟩ := h
  have : 32 * i + 32 ≤ b.length / 32 * 32 := by omega
  have e : (b.take (b.length / 32 * 32)).length = b.length / 32 * 32 := by
    rw [List.length_take]; omega
  refine ⟨i, fun c => (hl i c).elim (by omega) h0, by rw [List.length_append]; omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.drop_take, List.take_take, min_eq_left (by omega), h2]

theorem hasRec_new (b : List U8) (n : Nonce) {lo} (h : b.length / 32 ∉ lo) :
    HasRec (b.take (b.length / 32 * 32) ++ n.val.take 32) lo n := by
  have e : (b.take (b.length / 32 * 32)).length = 32 * (b.length / 32) := by
    rw [List.length_take]; omega
  have hn : n.val.length = 32 := n.property
  refine ⟨b.length / 32, h, by rw [List.length_append, e, List.length_take, hn]; omega, ?_⟩
  rw [List.drop_left' e, List.take_take, min_self, List.take_of_length_le hn.le]

theorem OnDisk.append {d n e} (h : OnDisk d n e) (t x k) : OnDisk (Disk.append t x k d) n e := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · refine .inr ⟨List.mem_cons_of_mem _ h1, ?_⟩
    by_cases c : e = t
    · subst c
      simp only [Disk.append, Function.update_self]
      refine h2.append _ fun i hi => ?_
      split at hi
      · exact List.mem_cons.1 hi
      · exact .inr (List.mem_of_mem_filter hi)
    · simpa [Disk.append, c] using h2

theorem mem_set_or {α} {l : List α} {x : α} (h : x ∈ l) (i : ℕ) (hi : i < l.length) (y : α) :
    x = l[i] ∨ x ∈ l.set i y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases c : j = i
  · subst c; exact .inl rfl
  · refine .inr (List.mem_iff_getElem.2 ⟨j, by simpa using hj, ?_⟩)
    rw [List.getElem_set_ne (Ne.symm c)]

theorem lift_sat_add (x y : U64) : lift (core.num.U64.saturating_add x y) ⦃ z => z.val = min (x.val + y.val) U64.max ⦄ := by
  simp only [lift, WP.spec_ok]
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + y.val))).toNat = _
  have : UScalar.max .U64 = U64.max := by scalar_tac
  rw [BitVec.toNat_ofNat, this, U64.max_eq]; omega

theorem lift_sat_sub (x y : U64) : lift (core.num.U64.saturating_sub x y) ⦃ z => z.val = x.val - y.val ⦄ := by
  simp only [lift, WP.spec_ok]
  show (BitVec.ofNat 64 (max 0 (x.val - y.val))).toNat = _
  have : x.val < 2 ^ 64 := x.hBounds
  rw [BitVec.toNat_ofNat]; omega

theorem MAX_LOGS_eq : spent.MAX_LOGS.val = 4096 := by simp [spent.MAX_LOGS]
theorem MARGIN_eq : spent.MARGIN.val = 3600 := by simp [spent.MARGIN]

@[step] theorem position_spec (ls : Slice spent.Log) (e : U64) :
    spent.position ls e ⦃ i => i.val ≤ ls.length ∧ (∀ h : i.val < ls.val.length, ls.val[i.val].expires = e) ∧
      ∀ j (h : j < ls.val.length), j < i.val → ls.val[j].expires ≠ e ⦄ := by
  unfold spent.position spent.position_loop
  apply loop.spec_decr_nat (fun (i : Usize) => ls.length - i.val)
    (fun i => i.val ≤ ls.length ∧ ∀ j (h : j < ls.val.length), j < i.val → ls.val[j].expires ≠ e)
  · rintro i ⟨a1, a2⟩
    unfold spent.position_loop.body
    dsimp only
    split
    · have hi : i.val < ls.val.length := by scalar_tac
      step as ⟨l, hl⟩
      split
      · step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, fun j h hj => ?_, by scalar_tac⟩
        by_cases c : j = i.val
        · subst c; simp_all
        · exact a2 j h (by omega)
      · simp only [WP.spec_ok]; exact ⟨a1, fun _ => by rw [← hl]; scalar_tac, a2⟩
    · simp only [WP.spec_ok]; exact ⟨a1, fun h => by scalar_tac, a2⟩
  · simp

@[step] theorem holds_spec (ls : Slice spent.Log) (n : Nonce) (h : ∀ l ∈ ls.val, TableWF l.nonces) :
    spent.holds ls n ⦃ b => b = true ↔ Held ls.val n ⦄ := by
  unfold spent.holds spent.holds_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => ls.length - p.2.val)
    (fun p => p.2.val ≤ ls.length ∧ (p.1 = true ↔ Held (ls.val.take p.2.val) n))
  · rintro ⟨f, i⟩ ⟨a1, a2⟩
    unfold spent.holds_loop.body
    dsimp only at a1 a2 ⊢
    split
    · obtain ⟨l, h1, h2⟩ := a2.1 ‹_›
      simp only [WP.spec_ok]
      exact iff_of_true trivial ⟨l, List.mem_of_mem_take h1, h2⟩
    · split
      · have hi : i.val < ls.val.length := by scalar_tac
        step as ⟨l, hl⟩
        have := h l (hl ▸ List.getElem_mem hi)
        step with tbl_find as ⟨o, ho⟩
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi, ← hl]
        simp only [Held, List.mem_append, List.mem_singleton] at a2 ⊢
        simp only [ho]
        grind
      · simp only [WP.spec_ok]
        rw [List.take_of_length_le (by scalar_tac)] at a2
        simp_all
  · simp [Held]

@[step] theorem latest_expired_spec (ls : Slice spent.Log) (now : U64) :
    spent.latest_expired ls now ⦃ t => (t.val = 0 ∨ min (t.val + 3600) U64.max ≤ now.val) ∧
      ∀ l ∈ ls.val, l.expires.val + 3600 ≤ now.val → l.expires.val ≤ t.val ⦄ := by
  unfold spent.latest_expired spent.latest_expired_loop
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => ls.length - p.2.val)
    (fun p => p.2.val ≤ ls.length ∧ (p.1.val = 0 ∨ min (p.1.val + 3600) U64.max ≤ now.val) ∧
      ∀ l ∈ ls.val.take p.2.val, l.expires.val + 3600 ≤ now.val → l.expires.val ≤ p.1.val)
  · rintro ⟨t, i⟩ ⟨a1, a2, a3⟩
    unfold spent.latest_expired_loop.body
    dsimp only at a1 a2 a3 ⊢
    split
    · have hi : i.val < ls.val.length := by scalar_tac
      step as ⟨l, hl⟩
      have tk {P : spent.Log → Prop} {j} (e : j = i.val + 1) (h1 : ∀ y ∈ ls.val.take i.val, P y) (h2 : P l) :
          ∀ y ∈ ls.val.take j, P y := by
        rw [e, List.take_succ_eq_append_getElem hi, ← hl]; simpa [or_imp, forall_and] using ⟨h1, h2⟩
      step with lift_sat_add as ⟨x, hx⟩
      have hx' : x.val = min (l.expires.val + 3600) U64.max := by rw [hx, MARGIN_eq]
      split
      · split
        · step as ⟨i2, hi2⟩; exact ⟨by scalar_tac, .inr (by scalar_tac),
            tk hi2 (fun y hy h => (a3 y hy h).trans (by scalar_tac)) fun _ => le_rfl, by scalar_tac⟩
        · step as ⟨i2, hi2⟩; exact ⟨by scalar_tac, a2, tk hi2 a3 fun _ => by scalar_tac, by scalar_tac⟩
      · step as ⟨i2, hi2⟩; exact ⟨by scalar_tac, a2, tk hi2 a3 fun _ => by scalar_tac, by scalar_tac⟩
    · rw [List.take_of_length_le (by scalar_tac)] at a3
      exact (WP.spec_ok _).2 ⟨a2, a3⟩
  · simp

/-- What `sweep` keeps. -/
structure Swept (s : spent.Spent) (d : Disk × List Fault) (ls : List spent.Log) (d' : Disk × List Fault) : Prop where
  len : ls.length = s.logs.val.length
  sub : ∀ l ∈ ls, l ∈ s.logs.val ∨ (TableWF l.nonces ∧ l.nonces.items.val = [])
  sup : ∀ l ∈ s.logs.val, l ∈ ls ∨ l.expires.val ≤ s.dropped.val
  marks : d'.1.marks = d.1.marks
  disk : ∀ e, s.dropped.val < e.val → (e ∈ d.1.logs → e ∈ d'.1.logs) ∧ d'.1.bytes e = d.1.bytes e ∧
    d'.1.loose e = d.1.loose e
  calm : d.2 = [] → d'.2 = []

/-- The log is empty, free, or not covered by the mark. -/
def Stays (t : U64) (l : spent.Log) : Prop := l.nonces.items.val = [] ∨ l.expires.val = 0 ∨ t.val < l.expires.val

theorem sweep_spec (s : spent.Spent) (d : Disk × List Fault) :
    spent.sweep diskCalls s d ⦃ s' d' => s'.key = s.key ∧ s'.dropped = s.dropped ∧ Swept s d s'.logs.val d' ∧
      (d.2 = [] → ∀ l ∈ s'.logs.val, Stays s.dropped l) ⦄ := by
  unfold spent.sweep
  have : spent.sweep_loop diskCalls s d 0#usize ⦃ a t v d' => a = s.key ∧ t = s.dropped ∧ Swept s d v.val d' ∧
      (d.2 = [] → ∀ l ∈ v.val, Stays s.dropped l) ⦄ := by
    unfold spent.sweep_loop
    apply loop.spec_decr_nat (fun (p : spent.Spent × (Disk × List Fault) × Usize) => s.logs.length - p.2.2.val)
      (fun p => p.1.key = s.key ∧ p.1.dropped = s.dropped ∧ Swept s d p.1.logs.val p.2.1 ∧
        (d.2 = [] → ∀ l ∈ p.1.logs.val.take p.2.2.val, Stays s.dropped l))
    · rintro ⟨m, c, i⟩ ⟨a1, a2, a3, a4⟩
      unfold spent.sweep_loop.body
      dsimp only at a1 a2 a3 a4 ⊢
      have hlen := a3.len
      split
      · have hi : i.val < m.logs.val.length := by scalar_tac
        step as ⟨l, hl⟩
        have tk {j} (e : j = i.val + 1) (h2 : d.2 = [] → Stays s.dropped l) (h : d.2 = []) :
            ∀ y ∈ m.logs.val.take j, Stays s.dropped y := by
          rw [e, List.take_succ_eq_append_getElem hi, ← hl]; simpa [or_imp, forall_and] using ⟨a4 h, h2 h⟩
        split
        · split
          · have hle : l.expires.val ≤ s.dropped.val := by scalar_tac
            simp only [diskCalls, bind_assoc]
            step with call_spec as ⟨p, h1, h2, h3⟩
            obtain ⟨b, c'⟩ := p
            dsimp only at h1 h2 h3 ⊢
            show WP.spec ((_ >>= _) >>= _) _
            rw [bind_assoc]
            have hd : Swept s d m.logs.val c' := by
              refine ⟨a3.len, a3.sub, a3.sup, ?_, fun e he => ?_, fun h => (h3 (a3.calm h)).2⟩
              · rcases h1 with h | ⟨_, h⟩ <;> rw [h] <;> exact a3.marks
              · have ne : e ≠ l.expires := by rintro rfl; omega
                rcases h1 with h | ⟨_, h⟩ <;> rw [h]
                · exact a3.disk e he
                · have ne' : ¬ e.val = l.expires.val := by omega
                  simpa [ne, ne'] using a3.disk e he
            split
            · step with tbl_new as ⟨t, ht1, ht2⟩
              step as ⟨p, hl', hback⟩
              obtain ⟨l', back⟩ := p
              dsimp only at hback
              show WP.spec (Result.ok _ >>= _) _
              simp only [bind_tc_ok]
              step as ⟨i2, hi2⟩
              refine ⟨a1, a2, ⟨?_, fun x hx => ?_, fun x hx => ?_, hd.marks, hd.disk, hd.calm⟩, fun h => ?_,
                by scalar_tac⟩
              · simp [hback, hlen]
              · simp only [hback, alloc.vec.Vec.set_val_eq] at hx
                rcases List.mem_or_eq_of_mem_set hx with h | rfl
                · exact a3.sub x h
                · exact .inr ⟨ht1, ht2⟩
              · simp only [hback, alloc.vec.Vec.set_val_eq]
                rcases a3.sup x hx with h | h
                · rcases mem_set_or h _ hi _ with h | h
                  · exact .inr (by rw [h, ← hl]; exact hle)
                  · exact .inl h
                · exact .inr h
              · simp only [hback, alloc.vec.Vec.set_val_eq]
                rw [hi2, List.take_succ_eq_append_getElem (by simpa using hi), List.take_set_of_le le_rfl]
                simpa [or_imp, forall_and] using ⟨a4 h, .inl ht2⟩
            · step as ⟨i2, hi2⟩
              exact ⟨a1, a2, hd, tk hi2 fun h => absurd (h3 (a3.calm h)).1 ‹_›, by scalar_tac⟩
          · step as ⟨i2, hi2⟩
            exact ⟨a1, a2, a3, tk hi2 fun _ => .inr (.inr (by scalar_tac)), by scalar_tac⟩
        · step as ⟨i2, hi2⟩
          exact ⟨a1, a2, a3, tk hi2 fun _ => .inr (.inl (by scalar_tac)), by scalar_tac⟩
      · rw [List.take_of_length_le (by scalar_tac)] at a4
        exact (WP.spec_ok _).2 ⟨a1, a2, a3, a4⟩
    · exact ⟨rfl, rfl, ⟨rfl, fun _ h => .inl h, fun _ h => .inl h, rfl, fun _ _ => ⟨id, rfl, rfl⟩, id⟩, by simp⟩
  step as ⟨a, t, v, d', h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Nothing that was covered is uncovered. -/
def Keeps (m : spent.Spent) (d : Disk) (m' : spent.Spent) (d' : Disk) : Prop :=
  ∀ n (e : U64), 0 < e.val → (OnDisk d n e → OnDisk d' n e) ∧ (InMem m n e → InMem m' n e)

theorem Swept.ok {s d s' d'} (h : Swept s d s'.logs.val d') (hd : s'.dropped = s.dropped) (hm : MemOk s d.1) :
    MemOk s' d'.1 ∧ Keeps s d.1 s' d'.1 := by
  refine ⟨⟨fun l hl => (h.sub l hl).elim (hm.tables l) (·.1), h.len ▸ hm.len, by rw [hd, h.marks]; exact hm.mark⟩,
    fun n e he => ⟨?_, ?_⟩⟩
  · rintro (a | ⟨a, b⟩)
    · exact .inl (h.marks ▸ a)
    · by_cases c : s.dropped.val < e.val
      · exact .inr ⟨(h.disk e c).1 a, (h.disk e c).2.1 ▸ (h.disk e c).2.2 ▸ b⟩
      · rcases hm.mark with z | ⟨t, ht, z⟩
        · omega
        · exact .inl ⟨t, h.marks ▸ ht, by omega⟩
  · rintro (a | ⟨l, a, rfl, b⟩)
    · exact .inl (hd ▸ a)
    · exact (h.sup l a).elim (fun x => .inr ⟨l, x, rfl, b⟩) fun x => .inl (hd ▸ x)

/-- The logs of `m'` are logs of `m`, or empty. -/
def Fewer (m m' : spent.Spent) : Prop := m'.logs.val.length = m.logs.val.length ∧
  ∀ l ∈ m'.logs.val, l ∈ m.logs.val ∨ l.nonces.items.val = []

theorem drop_old_spec (s : spent.Spent) (d : Disk × List Fault) (now : U64) (hm : MemOk s d.1) :
    spent.drop_old diskCalls s d now ⦃ b s' d' => MemOk s' d'.1 ∧ Keeps s d.1 s' d'.1 ∧ Fewer s s' ∧
      (s'.dropped = s.dropped ∨ min (s'.dropped.val + 3600) U64.max ≤ now.val) ∧
      (d.2 = [] → b = true ∧ d'.2 = [] ∧ ∀ l ∈ s'.logs.val,
        l.nonces.items.val = [] ∨ l.expires.val = 0 ∨ now.val < l.expires.val + 3600) ⦄ := by
  unfold spent.drop_old
  step as ⟨top, htop, hall⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hall
  have fin {t : U64} {l : spent.Log} (ht : top.val ≤ t.val) (h : l ∈ s.logs.val ∨ TableWF l.nonces ∧ l.nonces.items.val = [])
      (g : Stays t l) : l.nonces.items.val = [] ∨ l.expires.val = 0 ∨ now.val < l.expires.val + 3600 := by
    rcases h with h | h
    · refine g.imp id (Or.imp id fun g => ?_)
      by_contra c
      have := hall l h (by omega); omega
    · exact .inl h.2
  split
  · have hlt : s.dropped.val < top.val := by scalar_tac
    simp only [diskCalls]
    step with call_spec as ⟨b, d1, h1, h2, h3⟩
    have e1 : d1.1.logs = d.1.logs ∧ (d1.1.bytes = d.1.bytes ∧ d1.1.loose = d.1.loose) ∧ ∀ t ∈ d.1.marks, t ∈ d1.1.marks := by
      rcases h1 with h | ⟨_, h⟩ <;> rw [h] <;> simp +contextual
    split
    · have ht : top ∈ d1.1.marks := by rw [h2 ‹_›]; simp
      have : (if (s.dropped != 0#u64) = true then (do
            let (_, disk3) ← Disk.call (fun _ d => { d with marks := d.marks.filter (· ≠ s.dropped) }) d1
            Result.ok disk3) else Result.ok d1) ⦃ d2 => d2.1.logs = d.1.logs ∧ (d2.1.bytes = d.1.bytes ∧ d2.1.loose = d.1.loose) ∧
            (∀ t ∈ d1.1.marks, t ≠ s.dropped → t ∈ d2.1.marks) ∧ (d1.2 = [] → d2.2 = []) ⦄ := by
        split
        · step with call_spec as ⟨b', d2, g1, g2, g3⟩
          refine ⟨?_, ?_, ?_, ?_, fun h => (g3 h).2⟩ <;> rcases g1 with h | ⟨_, h⟩ <;> rw [h] <;>
            simp +contextual [e1.1, e1.2.1]
        · simp +contextual [e1.1, e1.2.1]
      step as ⟨d2, g1, g2, g2', g3, g4⟩
      have ht2 : top ∈ d2.1.marks := g3 _ ht (by rintro rfl; omega)
      have hm2 : MemOk { s with dropped := top } d2.1 := ⟨hm.tables, hm.len, .inr ⟨top, ht2, le_rfl⟩⟩
      have := sweep_spec { s with dropped := top } d2
      simp only [diskCalls] at this
      step as ⟨s2, d3, k1, k2, k3, k4⟩
      obtain ⟨o1, o2⟩ := k3.ok k2 hm2
      refine ⟨o1, fun n e he => ⟨fun h => (o2 n e he).1 ?_, fun h => (o2 n e he).2 ?_⟩,
        ⟨k3.len, fun l hl => (k3.sub l hl).imp id (·.2)⟩, .inr ?_, fun h => ⟨k3.calm (g4 (h3 h).2),
          fun l hl => fin le_rfl (k3.sub l hl) (k4 (g4 (h3 h).2) l hl)⟩⟩
      · rcases h with ⟨t, a, b⟩ | h
        · by_cases c : t = s.dropped
          · exact .inl ⟨top, ht2, by rw [c] at b; omega⟩
          · exact .inl ⟨t, g3 t (e1.2.2 t a) c, b⟩
        · exact .inr (by rw [g1, g2, g2']; exact h)
      · exact h.imp (fun h => by dsimp only; omega) id
      · rw [k2]; omega
    · simp only [WP.spec_ok]
      refine ⟨⟨hm.tables, hm.len, hm.mark.imp id fun ⟨t, a, b⟩ => ⟨t, e1.2.2 t a, b⟩⟩, fun n e _ => ⟨?_, id⟩,
        ⟨rfl, fun _ h => .inl h⟩, .inl rfl, fun h => by simp_all⟩
      exact Or.imp (fun ⟨t, a, b⟩ => ⟨t, e1.2.2 t a, b⟩) (by rw [e1.1, e1.2.1.1, e1.2.1.2]; exact id)
  · step with sweep_spec as ⟨s2, d3, k1, k2, k3, k4⟩
    obtain ⟨o1, o2⟩ := k3.ok k2 hm
    exact ⟨o1, o2, ⟨k3.len, fun l hl => (k3.sub l hl).imp id (·.2)⟩, .inl k2,
      fun h => ⟨k3.calm h, fun l hl => fin (by scalar_tac) (k3.sub l hl) (k4 h l hl)⟩⟩

theorem slot_spec (s : spent.Spent) (d : Disk) (e : U64) (hm : MemOk s d) :
    spent.slot s e ⦃ o s' => MemOk s' d ∧ Keeps s d s' d ∧ s'.dropped = s.dropped ∧
      (∀ l ∈ s'.logs.val, l.nonces.items.val = [] ∨ ∃ l' ∈ s.logs.val, l'.nonces = l.nonces) ∧
      (∀ i, o = some i → ∃ h : i.val < s'.logs.val.length, s'.logs.val[i.val].expires = e) ∧
      (s.logs.val.length < 4096 → o.isSome) ∧ s'.logs.val.length ≤ s.logs.val.length + 1 ⦄ := by
  unfold spent.slot
  have := MAX_LOGS_eq
  have hl := hm.len
  step as ⟨i, h1, h2, h3⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length] at h1 h2 h3
  split
  · simp only [WP.spec_ok]
    refine ⟨hm, fun _ _ _ => ⟨id, id⟩, rfl, fun l hl => .inr ⟨l, hl, rfl⟩, ?_, by simp⟩
    rintro _ ⟨⟩; exact ⟨by scalar_tac, h2 (by scalar_tac)⟩
  · step as ⟨f, g1, g2, g3⟩
    simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length] at g1 g2 g3
    split
    · have hf : f.val < s.logs.val.length := by scalar_tac
      step as ⟨l, back, hl', hback⟩
      have lm : l ∈ s.logs.val := hl' ▸ List.getElem_mem hf
      simp only [hback, alloc.vec.Vec.set_val_eq]
      refine ⟨⟨fun x hx => ?_, by simpa using hl, hm.mark⟩, fun n t ht => ⟨id, Or.imp id ?_⟩,
        fun x hx => ?_, ?_, by simp⟩
      · simp only [alloc.vec.Vec.set_val_eq] at hx
        rcases List.mem_or_eq_of_mem_set hx with h | rfl
        · exact hm.tables x h
        · exact hm.tables l lm
      · rintro ⟨x, a, rfl, b⟩
        rcases mem_set_or a _ hf { l with expires := e } with h | h
        · rw [h, g2 hf] at ht; simp at ht
        · exact ⟨x, by simpa using h, rfl, b⟩
      · rcases List.mem_or_eq_of_mem_set hx with h | rfl
        · exact .inr ⟨x, h, rfl⟩
        · exact .inr ⟨l, lm, rfl⟩
      · rintro _ ⟨⟩; exact ⟨by simpa using hf, by simp⟩
    · have hf : f.val = s.logs.val.length := by scalar_tac
      split
      · step with tbl_new as ⟨t, ht1, ht2⟩
        step as ⟨v, hv⟩
        refine ⟨⟨fun x hx => ?_, by simp [hv]; scalar_tac, hm.mark⟩, fun n t ht => ⟨id, Or.imp id ?_⟩,
          fun x hx => ?_, ?_, by simp [hv]⟩
        · simp only [hv, List.mem_append, List.mem_singleton] at hx
          rcases hx with h | rfl
          · exact hm.tables x h
          · exact ht1
        · rintro ⟨x, a, rfl, b⟩; exact ⟨x, by simp [hv, a], rfl, b⟩
        · simp only [hv, List.mem_append, List.mem_singleton] at hx
          rcases hx with h | rfl
          · exact .inr ⟨x, h, rfl⟩
          · exact .inl ht2
        · rintro _ ⟨⟩; exact ⟨by simp [hv, hf], by simp [hv, hf]⟩
      · simp only [WP.spec_ok]
        exact ⟨hm, fun _ _ _ => ⟨id, id⟩, rfl, fun l hl => .inr ⟨l, hl, rfl⟩, by simp, fun h => by scalar_tac, by simp⟩

/-- The nonce is in no log that will be kept. -/
def Unspent (m : spent.Spent) (n : Nonce) (now : U64) : Prop :=
  ∀ l ∈ m.logs.val, n ∈ l.nonces.items.val → l.expires.val ≠ 0 ∧ l.expires.val + 3600 ≤ now.val

/-- What an accepted nonce adds. -/
structure Grew (m m' : spent.Spent) (n : Nonce) (e now : U64) : Prop where
  len : m'.logs.val.length ≤ m.logs.val.length + 1
  size : ∀ b, (∀ l ∈ m.logs.val, l.nonces.items.val.length ≤ b) → ∀ l ∈ m'.logs.val, l.nonces.items.val.length ≤ b + 1
  items : ∀ l ∈ m'.logs.val, ∀ x ∈ l.nonces.items.val, Held m.logs.val x ∨ x = n ∧ l.expires = e
  dropped : m'.dropped = m.dropped ∨ min (m'.dropped.val + 3600) U64.max ≤ now.val

/-- No limit is reached. -/
def Room (m : spent.Spent) : Prop :=
  m.logs.val.length < 4096 ∧ ∀ l ∈ m.logs.val, l.nonces.items.val.length < 2 ^ 30

theorem insert_spec (s : spent.Spent) (d : Disk × List Fault) (n : Nonce) (e now : U64) (hm : MemOk s d.1) :
    spent.insert diskCalls s d n e now ⦃ r s' d' => MemOk s' d'.1 ∧ Keeps s d.1 s' d'.1 ∧
      (r = .Ok () ∨ r = .Err .Spent ∨ r = .Err .Store) ∧
      (r = .Ok () → 0 < e.val ∧ OnDisk d'.1 n e ∧ InMem s' n e ∧ Grew s s' n e now ∧ ∀ t : U64, 0 < t.val → InMem s n t → t.val < e.val) ∧
      (r = .Err .Spent → e.val ≤ s'.dropped.val ∨ Held s.logs.val n) ∧
      (d.2 = [] → Room s → Unspent s n now → s.dropped.val < e.val → now.val < e.val → r = .Ok ()) ⦄ := by
  unfold spent.insert
  step with drop_old_spec as ⟨b, s1, d1, a1, a2, a3, a4, a5⟩
  have held {n} : Held s1.logs.val n → Held s.logs.val n := by
    rintro ⟨l, h1, h2⟩
    rcases a3.2 l h1 with h | h
    · exact ⟨l, h, h2⟩
    · simp [h] at h2
  have trans {m d'} (h : Keeps s1 d1.1 m d') : Keeps s d.1 m d' :=
    fun n t ht => ⟨fun x => (h n t ht).1 ((a2 n t ht).1 x), fun x => (h n t ht).2 ((a2 n t ht).2 x)⟩
  split
  · split
    · simp only [WP.spec_ok]
      refine ⟨a1, a2, by simp, by simp, fun _ => .inl (by scalar_tac), fun _ _ _ h1 h2 => ?_⟩
      exfalso; rcases a4 with h | h <;> scalar_tac
    · have hlt : s1.dropped.val < e.val := by scalar_tac
      step with holds_spec s1.logs.deref n (by simpa [alloc.vec.Vec.deref] using a1.tables) as ⟨b1, hb1⟩
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hb1
      split
      · simp only [WP.spec_ok]
        have := held (hb1.1 ‹_›)
        exact ⟨a1, a2, by simp, by simp, fun _ => .inr this, fun h0 _ h => by
          obtain ⟨l, x, y⟩ := hb1.1 ‹_›
          have ne := List.ne_nil_of_mem y
          have := h l ((a3.2 l x).resolve_right ne) y
          have := ((a5 h0).2.2 l x).resolve_left ne
          omega⟩
      · have nh : ¬ Held s1.logs.val n := by simp_all
        step with slot_spec s1 d1.1 e a1 as ⟨o, s3, c1, c2, c3, c4, c5, c6, c7⟩
        split
        · simp only [WP.spec_ok]
          refine ⟨c1, trans c2, by simp, by simp, by simp, fun _ h => ?_⟩
          simpa using c6 (a3.1 ▸ h.1)
        · rename_i i
          obtain ⟨hi, he⟩ := c5 i rfl
          have room : Room s → s3.logs.val[i.val].nonces.items.val.length < 2 ^ 30 := fun h => by
            rcases c4 _ (List.getElem_mem hi) with x | ⟨y, y1, y2⟩
            · simp [x]
            · rcases a3.2 y y1 with x | x
              · exact y2 ▸ h.2 y x
              · rw [← y2]; simp [x]
          have mi : table.MAX_ITEMS.val = 2 ^ 30 := by simp [table.MAX_ITEMS]
          step as ⟨l0, hl0⟩
          split
          · simp only [WP.spec_ok]
            refine ⟨c1, trans c2, by simp, by simp, by simp, fun _ h => ?_⟩
            have := room h
            scalar_tac
          simp only [diskCalls]
          step with call_spec as ⟨b2, d2, g1, g2, g3⟩
          have dk : ∀ n t, OnDisk d1.1 n t → OnDisk d2.1 n t := by
            intro x t h
            rcases g1 with g | ⟨k, g⟩ <;> rw [g]
            · exact h
            · exact h.append _ _ _
          have mk : d2.1.marks = d1.1.marks := by rcases g1 with g | ⟨k, g⟩ <;> rw [g]; rfl
          split
          · step as ⟨l, back, hl', hback⟩
            have lm : l ∈ s3.logs.val := hl' ▸ List.getElem_mem hi
            have := c1.tables l lm
            step with tbl_push as ⟨b3, t, t1, t2, t3⟩
            have ok' : MemOk { s3 with logs := back { l with nonces := t } } d2.1 := by
              refine ⟨fun x hx => ?_, by simpa [hback] using c1.len, mk ▸ c1.mark⟩
              simp only [hback, alloc.vec.Vec.set_val_eq] at hx
              rcases List.mem_or_eq_of_mem_set hx with h | rfl
              · exact c1.tables x h
              · exact t1
            have new : { l with nonces := t } ∈ (back { l with nonces := t }).val := by
              simp only [hback, alloc.vec.Vec.set_val_eq]; exact List.mem_set hi _
            have kp : Keeps s1 d1.1 { s3 with logs := back { l with nonces := t } } d2.1 := by
              refine fun x u hu => ⟨dk x u, fun h => Or.imp id ?_ ((c2 x u hu).2 h)⟩
              rintro ⟨y, a, rfl, b⟩
              rcases mem_set_or a _ hi { l with nonces := t } with h | h
              · refine ⟨_, new, by rw [h, hl'], ?_⟩
                rw [h, ← hl'] at b
                dsimp only; rw [t2]; split <;> simp [b]
              · exact ⟨y, by simpa [hback] using h, rfl, b⟩
            split
            · simp only [WP.spec_ok]
              refine ⟨ok', trans kp, by simp, fun _ => ⟨by omega, .inr ?_, .inr ⟨_, new, by rw [← he, hl'], ?_⟩,
                ⟨by simpa [hback, a3.1] using c7, fun B hB x hx => ?_, fun x hx y hy => ?_, c3 ▸ a4⟩, fun u hu h => ?_⟩, by simp, by simp⟩
              · rw [g2 ‹_›]; simpa [Disk.append] using hasRec_new _ _ (by simp)
              · dsimp only; simp [*]
              · have old : ∀ y ∈ s3.logs.val, y.nonces.items.val.length ≤ B := fun y hy => by
                  rcases c4 y hy with z | ⟨z, z1, z2⟩
                  · simp [z]
                  · rcases a3.2 z z1 with w | w
                    · exact z2 ▸ hB z w
                    · rw [← z2]; simp [w]
                simp only [hback, alloc.vec.Vec.set_val_eq] at hx
                rcases List.mem_or_eq_of_mem_set hx with h | rfl
                · exact (old x h).trans (by omega)
                · rw [t2, if_pos ‹_›]; simpa using old l lm
              · have old : ∀ z ∈ s3.logs.val, y ∈ z.nonces.items.val → Held s.logs.val y := fun z hz hy => by
                  rcases c4 z hz with w | ⟨w, w1, w2⟩
                  · simp [w] at hy
                  · exact held ⟨w, w1, w2 ▸ hy⟩
                simp only [hback, alloc.vec.Vec.set_val_eq] at hx
                rcases List.mem_or_eq_of_mem_set hx with h | rfl
                · exact .inl (old x h hy)
                · dsimp only at hy ⊢
                  rw [t2, if_pos ‹_›, List.mem_append, List.mem_singleton] at hy
                  exact hy.imp (old l lm) fun h => ⟨h, by rw [← he, hl']⟩
              · rcases (a2 n u hu).2 h with h | ⟨y, a, _, b⟩
                · omega
                · exact absurd ⟨y, a, b⟩ nh
            · simp only [WP.spec_ok]
              refine ⟨ok', trans kp, by simp, by simp, by simp, fun _ h => ?_⟩
              exact absurd (t3.2 (hl' ▸ room h)) ‹_›
          · simp only [WP.spec_ok]
            refine ⟨⟨c1.tables, c1.len, mk ▸ c1.mark⟩, trans fun x u hu => ⟨dk x u, (c2 x u hu).2⟩, by simp, by simp,
              by simp, fun h => ?_⟩
            simp_all
  · simp only [WP.spec_ok]
    exact ⟨a1, a2, by simp, by simp, by simp, fun h => by simp_all⟩

theorem load_log_spec (s : spent.Spent) (d : Disk) (e : U64) (b : Slice U8) (hm : MemOk s d) :
    spent.load_log s e b ⦃ ok s' => ok = true → MemOk s' d ∧ s'.dropped = s.dropped ∧
      (∀ l ∈ s.logs.val, l ∈ s'.logs.val) ∧ ∀ n, HasRec b.val [] n → InLogs s'.logs.val n e ⦄ := by
  unfold spent.load_log
  have := MAX_LOGS_eq
  dsimp only
  split
  · simp
  · step with tbl_new as ⟨t, t1, t2⟩
    have : spent.load_log_loop b t true 0#usize ⦃ t' ok => TableWF t' ∧
        (ok = true → ∀ n, HasRec b.val [] n → n ∈ t'.items.val) ⦄ := by
      unfold spent.load_log_loop
      apply loop.spec_decr_nat (fun (p : table.Table × Bool × Usize) => b.length - p.2.2.val)
        (fun p => TableWF p.1 ∧ (p.2.1 = true → ∀ (n : Nonce) j, j < p.2.2.val →
          (b.val.drop (32 * j)).take 32 = n.val → n ∈ p.1.items.val))
      · rintro ⟨u, ok, i⟩ ⟨a1, a2⟩
        unfold spent.load_log_loop.body
        dsimp only at a1 a2 ⊢
        split
        · step as ⟨q, hq⟩
          split
          · have hi : 32 * i.val + 32 ≤ b.val.length := by scalar_tac
            step as ⟨x, back, hx, hback⟩
            step as ⟨i3, h3⟩
            step as ⟨i4, h4⟩
            step as ⟨s1, hs1, hs1'⟩
            step as ⟨s2, hs2⟩
            step with tbl_push as ⟨ok2, u2, p1, p2, p3⟩
            step as ⟨i5, h5⟩
            refine ⟨p1, fun h n j hj hn => ?_, by scalar_tac⟩
            rw [p2, if_pos h]
            by_cases c : j = i.val
            · have : n = back s2 := by
                rw [Array.eq_iff, ← hn, hback, hs2, c]
                have : s1.val.length = 32 := by scalar_tac
                rw [Array.from_slice_val _ _ this]; simp [hs1, List.slice, h3, h4]
              simp [this]
            · simp [a2 ‹_› n j (by omega) hn]
          · simp only [WP.spec_ok]
            refine ⟨a1, fun _ n ⟨j, _, h1, h2⟩ => a2 ‹_› n j (by scalar_tac) h2⟩
        · simpa using a1
      · simpa using t1
    step as ⟨t', ok, u1, u2⟩
    step as ⟨v, hv⟩
    intro h
    refine ⟨⟨fun x hx => ?_, by simp [hv]; scalar_tac, hm.mark⟩, fun l hl => by simp [hv, hl],
      fun n hn => ⟨_, by rw [hv]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl, u2 h n hn⟩⟩
    simp only [hv, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hm.tables x h
    · exact u1

theorem load_mark_spec (s : spent.Spent) (t : U64) :
    spent.load_mark s t ⦃ s' => s'.logs = s.logs ∧ s'.dropped.val = max s.dropped.val t.val ⦄ := by
  unfold spent.load_mark
  split <;> simp only [WP.spec_ok, true_and] <;> scalar_tac

end Sylvanite.Impl.Tok
