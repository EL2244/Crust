import Sylvanite.Proof.Defs.Tokens.Plans
import Sylvanite.Gen.Tokens.Issuer
import Sylvanite.Proof.Impl.Tokens.DirLists
import Sylvanite.Proof.Impl.Tokens.Message
/-! The functions of issuer.rs. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem deref_val {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem valid_at_iff (e t) : directory.valid_at e t ⦃ r => r = true ↔ (entryV e).ValidAt t.val ⦄ :=
  WP.spec_mono (valid_at_spec e t) fun _ h => by simp [h]

theorem eq_iff (a b : Slice U8) : bytes.eq a b ⦃ r => r = true ↔ bytesV a.val = bytesV b.val ⦄ :=
  WP.spec_mono (eq_spec a b) fun _ h => by simp [h]

/-- Keys short enough to hash. -/
def Short (l : List directory.Entry) : Prop := ∀ e ∈ l, e.key.length ≤ 128

@[step] theorem clone_bytes (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step as ⟨s, hs⟩
  rw [← hs]

theorem short_of_ok {l : List directory.Entry} (h : ∀ e ∈ entriesV l, e.WF) : Short l := by
  intro e he
  obtain ⟨⟨k, hk, e⟩, -⟩ := h _ (List.mem_map_of_mem he)
  have b := kinds_bounds k ((kind_iff _ _).1 hk).1
  simp [entryV] at e
  simp only [alloc.vec.Vec.length]; omega

@[step] theorem all_ok_spec (keys : Slice directory.Entry) :
    issuer.all_ok keys ⦃ b => b = true ↔ ∀ e ∈ entriesV keys.val, e.WF ⦄ := by
  unfold issuer.all_ok issuer.all_ok_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => keys.length - p.2.val)
    (fun p => p.2.val ≤ keys.length ∧ (p.1 = true ↔ ∀ e ∈ keys.val.take p.2.val, (entryV e).WF))
  · rintro ⟨f, i⟩ ⟨a1, a2⟩
    unfold issuer.all_ok_loop.body
    dsimp only at a1 a2 ⊢
    split
    · split
      · have hi : i.val < keys.val.length := by scalar_tac
        step as ⟨l, hl⟩
        step as ⟨o, ho⟩
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi, ← hl]
        simp only [List.mem_append, List.mem_singleton]
        grind
      · simp only [WP.spec_ok]
        rw [List.take_of_length_le (by scalar_tac)] at a2
        simp_all [entriesV]
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      exact absurd (a2.2 fun e he => h _ (List.mem_map_of_mem (List.mem_of_mem_take he))) ‹_›
  · simp

theorem last_byte {a : Array U8 32#usize} {x : U8} (h : x = a.val[31]!) : (bytesV a.val)[31]? = some x.bv := by
  have : a.val.length = 32 := a.property
  simp [bytesV, h]

@[step] theorem issuer_clash_spec (a b : directory.Entry) (ha : a.key.length ≤ 128) (hb : b.key.length ≤ 128) :
    issuer.clash a b ⦃ r => r = true ↔ (entryV a).Clash (entryV b) ⦄ := by
  have tail (h1 : a.kind = b.kind) (h2 : (entryV a).ValidAt (entryV b).nb ∨ (entryV b).ValidAt (entryV a).nb) : (do
      let a1 ← directory.key_id a
      let i ← Array.index_usize a1 31#usize
      let a2 ← directory.key_id b
      let i1 ← Array.index_usize a2 31#usize
      Result.ok (decide (i = i1))) ⦃ r => r = true ↔ (entryV a).Clash (entryV b) ⦄ := by
    step as ⟨a1, e1⟩
    step as ⟨i, hi⟩
    step as ⟨a2, e2⟩
    step as ⟨j, hj⟩
    have x1 := last_byte (a := a1) (x := i) (by simp [hi])
    have x2 := last_byte (a := a2) (x := j) (by simp [hj])
    rw [Entry.Clash, ← e1, ← e2, x1, x2]
    have h3 : (entryV a).kind = (entryV b).kind := by simp [entryV, h1]
    simp only [h2, h3, true_and, Option.some.injEq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], U8.bv_eq_imp_eq _ _⟩
  unfold issuer.clash
  split
  · step with valid_at_iff as ⟨v, hv⟩
    split
    · exact tail ‹_› (.inl (hv.1 ‹_›))
    · step with valid_at_iff as ⟨w, hw⟩
      split
      · exact tail ‹_› (.inr (hw.1 ‹_›))
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨_, h | h, _⟩
        · exact absurd (hv.2 h) ‹_›
        · exact absurd (hw.2 h) ‹_›
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩
    exact absurd (UScalar.eq_of_val_eq h) ‹_›

@[step] theorem clashes_spec (keys : Slice directory.Entry) (i : Usize) (hi : i.val < keys.val.length)
    (h : Short keys.val) :
    issuer.clashes keys i ⦃ b => b = true ↔ ∃ e ∈ keys.val.take i.val, (entryV keys.val[i.val]).Clash (entryV e) ⦄ := by
  unfold issuer.clashes issuer.clashes_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => keys.length - p.2.val)
    (fun p => p.2.val ≤ i.val ∧ (p.1 = true ↔ ∃ e ∈ keys.val.take p.2.val, (entryV keys.val[i.val]).Clash (entryV e)))
  · rintro ⟨f, j⟩ ⟨a1, a2⟩
    unfold issuer.clashes_loop.body
    dsimp only at a1 a2 ⊢
    split
    · obtain ⟨l, h1, h2⟩ := a2.1 ‹_›
      simp only [WP.spec_ok]
      exact iff_of_true trivial ⟨l, (List.take_prefix_take_left a1).subset h1, h2⟩
    · split
      · have hj : j.val < keys.val.length := by scalar_tac
        step as ⟨l, hl⟩
        step as ⟨m, hm⟩
        have := h l (hl ▸ List.getElem_mem hi)
        have := h m (hm ▸ List.getElem_mem hj)
        step as ⟨o, ho⟩
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hj, ← hm]
        simp only [List.mem_append, List.mem_singleton]
        grind
      · simp only [WP.spec_ok]
        have : j.val = i.val := by scalar_tac
        simp_all
  · simp

@[step] theorem any_clash_spec (keys : Slice directory.Entry) (h : Short keys.val) :
    issuer.any_clash keys ⦃ b => b = false ↔ (entriesV keys.val).Pairwise fun x y => ¬ y.Clash x ⦄ := by
  unfold issuer.any_clash issuer.any_clash_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => keys.length - p.2.val)
    (fun p => p.2.val ≤ keys.length ∧
      (p.1 = false ↔ (keys.val.take p.2.val).Pairwise fun x y => ¬ (entryV y).Clash (entryV x)))
  · rintro ⟨f, i⟩ ⟨a1, a2⟩
    unfold issuer.any_clash_loop.body
    dsimp only at a1 a2 ⊢
    split
    · simp only [WP.spec_ok, Bool.true_eq_false, false_iff, entriesV, List.pairwise_map]
      intro hp
      have := a2.2 (hp.sublist (List.take_sublist _ _))
      simp_all
    · split
      · have hi : i.val < keys.val.length := by scalar_tac
        step as ⟨o, ho⟩
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi, List.pairwise_append]
        simp only [List.mem_singleton, List.pairwise_singleton]
        grind
      · simp only [WP.spec_ok]
        rw [List.take_of_length_le (by scalar_tac)] at a2
        simp_all [entriesV, List.pairwise_map]
  · simp

/-- Total on all inputs. -/
theorem keys_ok_spec (keys : Slice directory.Entry) :
    issuer.keys_ok keys ⦃ b => b = true ↔ (∀ e ∈ entriesV keys.val, e.WF) ∧
      Dir.repeats (entriesV keys.val) = false ∧ (entriesV keys.val).Pairwise fun x y => ¬ y.Clash x ⦄ := by
  unfold issuer.keys_ok
  step as ⟨b, hb⟩
  split
  · have := short_of_ok (hb.1 ‹_›)
    step as ⟨b1, h1⟩
    split
    · simp_all
    · step as ⟨b2, h2⟩
      simp_all
  · simp_all

@[step] theorem extensions_allowed_spec (k : kind.Kind) (l) (x : Slice U8) :
    issuer.extensions_allowed k.tagged l x ⦃ b => b = true ↔ Allowed (kindV k) (listV l.val) (bytesV x.val) ⦄ := by
  unfold issuer.extensions_allowed Allowed
  split
  · step as ⟨b, hb⟩; simp_all [kindV]
  · simp_all [kindV, bytesV, ← List.length_eq_zero_iff]; scalar_tac

@[step] theorem serves_spec (e : directory.Entry) (r : message.Request) (now : U64) (h : e.key.length ≤ 128) :
    issuer.serves e r.kind.value r.truncated now ⦃ b => b = true ↔ (entryV e).Serves (requestV r) now.val ⦄ := by
  unfold issuer.serves
  split
  · step with valid_at_iff as ⟨v, hv⟩
    split
    · step as ⟨a, ha⟩
      step as ⟨i, hi⟩
      have x1 := last_byte (a := a) (x := i) (by simp [hi])
      rw [Entry.Serves, ← ha, x1]
      have : (entryV e).kind = (requestV r).kind.value := by simp_all [entryV, requestV, kindV]
      simp only [this, hv.1 ‹_›, true_and, requestV, Option.some.injEq, decide_eq_true_eq]
      exact ⟨fun h => by rw [h], U8.bv_eq_imp_eq _ _⟩
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => absurd (hv.2 h.2.1) ‹_›
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => absurd (UScalar.eq_of_val_eq h.1) ‹_›

theorem first_serving_spec (keys : Slice directory.Entry) (r : message.Request) (now : U64) (h : Short keys.val) :
    issuer.first_serving keys r.kind.value r.truncated now ⦃ i =>
      (∀ h : i.val < keys.val.length, (entryV keys.val[i.val]).Serves (requestV r) now.val) ∧
      ∀ e ∈ keys.val.take i.val, ¬ (entryV e).Serves (requestV r) now.val ⦄ := by
  unfold issuer.first_serving issuer.first_serving_loop
  apply loop.spec_decr_nat (fun (i : Usize) => keys.length - i.val)
    (fun i => ∀ e ∈ keys.val.take i.val, ¬ (entryV e).Serves (requestV r) now.val)
  · intro i a
    unfold issuer.first_serving_loop.body
    dsimp only
    split
    · have hi : i.val < keys.val.length := by scalar_tac
      step as ⟨l, hl⟩
      have := h l (hl ▸ List.getElem_mem hi)
      step as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok]; exact ⟨fun _ => hl ▸ hb.1 ‹_›, a⟩
      · step as ⟨i2, hi2⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hi2, List.take_succ_eq_append_getElem hi, ← hl]
        simp only [List.mem_append, List.mem_singleton]
        grind
    · simp only [WP.spec_ok]; exact ⟨fun h => by scalar_tac, a⟩
  · simp

def foundV {ε} : core.result.Result Usize ε → Option ℕ | .Ok i => some i.val | .Err _ => none

@[step] theorem issuer_find_spec (keys : Slice directory.Entry) (al) (r : message.Request) (now : U64) (h : Short keys.val) :
    issuer.find keys al r now ⦃ o => Keyed (entriesV keys.val) (listV al.val) now.val (requestV r) (foundV o) ⦄ := by
  unfold issuer.find
  step as ⟨b, hb⟩
  rw [deref_val] at hb
  split
  · step with first_serving_spec as ⟨i, h1, h2⟩
    split
    · have hi : i.val < keys.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hb.1 ‹_›, ⟨_, by simp [entriesV, hi], h1 hi⟩, ?_⟩
      simpa [entriesV, ← List.map_take] using h2
    · simp only [WP.spec_ok]
      rw [List.take_of_length_le (by scalar_tac)] at h2
      exact .inr (by simpa [entriesV] using h2)
  · simp only [WP.spec_ok]
    exact .inl fun h => absurd (hb.2 h) ‹_›

theorem find_all_spec (keys : Slice directory.Entry) (al) (rs : Slice message.Request) (now : U64)
    (h : Short keys.val) (hn : rs.val.length ≤ 16) (hr : ∀ r ∈ rs.val, (requestV r).WF) :
    issuer.find_all keys al rs now ⦃ found c =>
      List.Forall₂ (Keyed (entriesV keys.val) (listV al.val) now.val) (rs.val.map requestV) (keysV found.val) ∧
      c.val = charge ((rs.val.map requestV).zip (keysV found.val)) ⦄ := by
  unfold issuer.find_all issuer.find_all_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (Option Usize) × Usize × Usize) => rs.length - p.2.2.val)
    (fun p => p.2.2.val ≤ rs.length ∧ p.2.1.val ≤ 31 * p.2.2.val ∧
      List.Forall₂ (Keyed (entriesV keys.val) (listV al.val) now.val) ((rs.val.take p.2.2.val).map requestV)
        (keysV p.1.val) ∧ p.2.1.val = charge (((rs.val.take p.2.2.val).map requestV).zip (keysV p.1.val)))
  · rintro ⟨f, c, i⟩ ⟨a1, a2, a3, a4⟩
    unfold issuer.find_all_loop.body
    dsimp only at a1 a2 a3 a4 ⊢
    have hl := a3.length_eq
    split
    · have hi : i.val < rs.val.length := by scalar_tac
      have hf : f.val.length = i.val := by simp [keysV] at hl; omega
      step as ⟨r, hr'⟩
      have ho : r.kind.outputs.val ≤ 31 := (kinds_bounds _ (hr r (hr' ▸ List.getElem_mem hi)).1).2.2.1
      step as ⟨o, ho'⟩
      have key (f2 : alloc.vec.Vec (Option Usize)) (x : Option Usize) (c2 i2 : Usize) (e1 : f2.val = f.val ++ [x])
          (e2 : foundV o = x.map (·.val)) (e3 : c2.val = c.val + if x.isSome then r.kind.outputs.val else 0)
          (e4 : i2.val = i.val + 1) : i2.val ≤ rs.length ∧ c2.val ≤ 31 * i2.val ∧
          List.Forall₂ (Keyed (entriesV keys.val) (listV al.val) now.val) ((rs.val.take i2.val).map requestV)
            (keysV f2.val) ∧ c2.val = charge (((rs.val.take i2.val).map requestV).zip (keysV f2.val)) ∧
          rs.length - i2.val < rs.length - i.val := by
        refine ⟨by scalar_tac, by split at e3 <;> omega, ?_, ?_, by scalar_tac⟩ <;>
          rw [e4, List.take_succ_eq_append_getElem hi, ← hr', e1, keysV, List.map_append, List.map_append]
        · exact List.rel_append a3 (.cons (e2 ▸ ho') .nil)
        · rw [keysV] at hl; rw [List.zip_append hl, e3, a4]; simp [charge, keysV, requestV, kindV]
      rcases o with k | e
      · simp only [bind_assoc]
        step as ⟨f2, h2⟩
        step as ⟨c2, h3⟩
        step as ⟨i2, h4⟩
        exact key f2 (some k) c2 i2 h2 rfl (by simpa using h3) h4
      · simp only [bind_assoc]
        step as ⟨f2, h2⟩
        step as ⟨i2, h4⟩
        exact key f2 none c i2 h2 rfl (by simp) h4
    · simp only [WP.spec_ok]
      rw [List.take_of_length_le (by scalar_tac)] at a3 a4
      exact ⟨a3, a4⟩
  · simp [keysV, charge]

/-- 1 for the amortized form, 0 for a single token. -/
theorem form_val (k : kind.Kind) : kind.form k ⦃ f => f.val = formOf (kindV k) ⦄ := by
  unfold kind.form formOf
  have : (kindV k).outputs = k.outputs.val := rfl
  split
  · rw [if_pos (by scalar_tac)]; simp [kind.AMORTIZED]
  · rw [if_neg (by scalar_tac)]; simp [kind.SINGLE]

theorem request_media_val (f : U8) : kind.request_media f ⦃ v => bytesV v.val = requestMedia f.val ⦄ := by
  unfold kind.request_media requestMedia
  split
  · step as ⟨s, hs⟩; step with to_vec_spec as ⟨v, hv⟩; rw [hv, hs]; decide +kernel
  · step as ⟨s, hs⟩; step with to_vec_spec as ⟨v, hv⟩; rw [hv, hs]; decide +kernel
  · rename_i h0 h1
    step as ⟨s, hs⟩; step with to_vec_spec as ⟨v, hv⟩
    rw [hv, hs, if_neg fun h : f.val = 0 => h0 (UScalar.eq_of_val_eq h),
      if_neg fun h : f.val = 1 => h1 (UScalar.eq_of_val_eq h)]
    decide +kernel

theorem limit_spec (media : Slice U8) : issuer.limit media ⦃ r => match r with
    | .Ok (f, n) => f.val ≤ 2 ∧ lower (bytesV media.val) = requestMedia f.val ∧
      n.val = if f.val = 2 then 8 + 16 * longest else longest
    | .Err s => s.val = 415 ∧ ∀ f, lower (bytesV media.val) ≠ requestMedia f ⦄ := by
  have long : kind.LONGEST_REQUEST ⦃ n => n.val = longest ∧ n.val < 2 ^ 20 ⦄ := by
    have : longest = longest := rfl
    conv_rhs at this => whnf
    unfold kind.LONGEST_REQUEST; step*
  have g0 : kind.SINGLE.val = 0 := by simp [kind.SINGLE]
  have g1 : kind.AMORTIZED.val = 1 := by simp [kind.AMORTIZED]
  have g2 : kind.GENERIC.val = 2 := by simp [kind.GENERIC]
  have g3 : kind.MAX_BATCH.val = 16 := by simp [kind.MAX_BATCH]
  unfold issuer.limit
  step as ⟨m, hm⟩
  step with request_media_val as ⟨v, hv⟩
  step with eq_iff as ⟨b, hb⟩
  simp only [deref_val, hm, hv] at hb
  split
  · step with long as ⟨n, hn, _⟩; exact ⟨by omega, hb.1 ‹_›, by simp [g0, hn]⟩
  · step with request_media_val as ⟨v1, hv1⟩
    step with eq_iff as ⟨b1, hb1⟩
    simp only [deref_val, hm, hv1] at hb1
    split
    · step with long as ⟨n, hn, _⟩; exact ⟨by omega, hb1.1 ‹_›, by simp [g1, hn]⟩
    · step with request_media_val as ⟨v2, hv2⟩
      step with eq_iff as ⟨b2, hb2⟩
      simp only [deref_val, hm, hv2] at hb2
      split
      · step with long as ⟨n, hn, _⟩
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        exact ⟨by omega, hb2.1 ‹_›, by simp [g2, hy, hx, hn, g3]⟩
      · refine (WP.spec_ok _).2 ⟨rfl, fun f e => ?_⟩
        simp only [g0, g1, g2, e] at hb hb1 hb2
        unfold requestMedia at hb hb1 hb2
        split_ifs at hb hb1 hb2 <;> simp_all

theorem plan_spec (keys : Slice directory.Entry) (al) (form : U8) (body : Slice U8) (now : U64) (h : Short keys.val) :
    issuer.plan keys al form body now ⦃ r => match r with
      | .Ok p => Planned (entriesV keys.val) (listV al.val) form.val (bytesV body.val) now.val p
      | .Err s => Turned (entriesV keys.val) (listV al.val) form.val (bytesV body.val) now.val s.val ⦄ := by
  unfold issuer.plan
  have g : kind.GENERIC.val = 2 := by simp [kind.GENERIC]
  split
  · have e : form.val = 2 := by scalar_tac
    step as ⟨r, hr⟩
    rcases r with rs | x
    · dsimp only at hr ⊢
      step with find_all_spec keys al rs.deref now h (by simpa [deref_val] using hr.1)
        (by simpa [deref_val] using hr.2.1) as ⟨f, c, h1, h2⟩
      rw [deref_val] at h1 h2
      exact ⟨rfl, by simpa [e] using hr, h1, h2⟩
    · simpa [Turned, e] using hr
  · have e : form.val ≠ 2 := by scalar_tac
    step as ⟨r, hr⟩
    rcases r with r | x
    · dsimp only at hr ⊢
      unfold issuer.plan_one
      step with form_val as ⟨f, hf⟩
      split
      · have : formOf (kindV r.kind) ≠ form.val := by scalar_tac
        simp only [WP.spec_ok, Turned, if_neg e]
        exact .inr ⟨_, hr.1, hr.2, by simp [requestV, this]⟩
      · have : formOf (kindV r.kind) = form.val := by scalar_tac
        step as ⟨o, ho⟩
        rcases o with k | x
        · dsimp only
          step as ⟨v, hv⟩
          step as ⟨w, hw⟩
          simp only [alloc.vec.Vec.from_val, List.nil_append] at hv hw
          refine ⟨rfl, ?_, ?_, ?_⟩
          · rw [if_neg e]; exact ⟨r, k, hv, hw, hr.1, hr.2, this⟩
          · simpa [hv, hw, keysV, foundV] using ho
          · simp [hv, hw, keysV, charge, requestV, kindV]
        · simp only [WP.spec_ok, Turned, if_neg e]
          exact .inr ⟨_, hr.1, hr.2, by rw [if_pos (by exact this)]; exact ⟨rfl, ho⟩⟩
    · simp only [WP.spec_ok, Turned, if_neg e]
      exact .inl ⟨rfl, hr⟩

def outV (o : Option (alloc.vec.Vec U8)) : Option Bytes := o.map (bytesV ·.val)

def sentV : core.result.Result (Option (alloc.vec.Vec U8)) Unit → Option (Option Bytes)
  | .Ok o => some (outV o) | .Err _ => none

theorem response_spec (p : issuer.Plan) (an : Slice issuer.Answer) (i : Usize) (h1 : i.val < p.requests.val.length)
    (h2 : i.val < p.keys.val.length) (h3 : i.val < an.val.length) :
    issuer.response p an i ⦃ r => sentV r = sent p.requests.val[i.val] p.keys.val[i.val] an.val[i.val] ⦄ := by
  unfold issuer.response
  step as ⟨o, ho⟩
  split
  · rw [← ho]; cases an.val[i.val] <;> simp_all [sent, sentV, outV]
  · step as ⟨a, ha⟩
    rw [← ho, ← ha]
    rcases a with b | _ | _
    · dsimp only
      step as ⟨r, hr⟩
      rw [← hr]
      split
      · step as ⟨v, hv⟩
        have : b.val.length = r.kind.response.val := by scalar_tac
        simp_all [sent, sentV, outV]
      · have : b.val.length ≠ r.kind.response.val := by scalar_tac
        simp_all [sent, sentV]
    · simp [sent, sentV, outV]
    · simp_all [sent, sentV]

theorem mapM_snoc {α β} (f : α → Option β) (l : List α) (x : α) :
    (l ++ [x]).mapM f = (l.mapM f).bind fun ys => (f x).map (ys ++ [·]) := by
  simp only [List.mapM_append, List.mapM_cons, List.mapM_nil]
  cases l.mapM f <;> cases f x <;> rfl

theorem mapM_forall₂ {α β} {f : α → Option β} {l : List α} {r} (h : l.mapM f = some r) :
    List.Forall₂ (fun a b => f a = some b) l r := by
  induction l generalizing r with
  | nil => simp at h; subst h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, bs, h2, h3⟩ := h
    cases h3; exact .cons h1 (ih h2)

theorem mapM_take_none {α β} (f : α → Option β) (l : List α) (n : ℕ) (h : (l.take n).mapM f = none) :
    l.mapM f = none := by
  rw [← List.take_append_drop n l, List.mapM_append, h]; rfl

theorem gather_spec (p : issuer.Plan) (an : Slice issuer.Answer) (h1 : an.val.length = p.requests.val.length)
    (h2 : an.val.length = p.keys.val.length) :
    issuer.gather p an ⦃ o => match o with
      | none => sentAll p an.val = none
      | some (ks, out, n) => sentAll p an.val = some (out.val.map outV) ∧
        ks.val = p.requests.val.map (·.kind.value) ∧ n.val = out.val.countP (·.isSome) ⦄ := by
  unfold issuer.gather
  set L := (p.requests.val.zip p.keys.val).zip an.val with hL
  have hlen : L.length = an.val.length := by simp [hL]; omega
  have : issuer.gather_loop p an (.new _) (.new _) 0#usize true 0#usize ⦃ ks out n ok =>
      if ok then sentAll p an.val = some (out.val.map outV) ∧ ks.val = p.requests.val.map (·.kind.value) ∧
        n.val = out.val.countP (·.isSome) else sentAll p an.val = none ⦄ := by
    unfold issuer.gather_loop
    apply loop.spec_decr_nat (fun (x : issuer.Plan × alloc.vec.Vec U16 × alloc.vec.Vec (Option (alloc.vec.Vec U8)) ×
        Usize × Bool × Usize) => an.length - x.2.2.2.2.2.val)
      (fun x => x.1 = p ∧ x.2.2.2.2.2.val ≤ an.length ∧ if x.2.2.2.2.1 then
        (L.take x.2.2.2.2.2.val).mapM (fun x => sent x.1.1 x.1.2 x.2) = some (x.2.2.1.val.map outV) ∧
        x.2.2.1.val.length = x.2.2.2.2.2.val ∧
        x.2.1.val = (p.requests.val.take x.2.2.2.2.2.val).map (·.kind.value) ∧
        x.2.2.2.1.val = x.2.2.1.val.countP (·.isSome) else sentAll p an.val = none)
    · rintro ⟨p', ks, out, n, ok, i⟩ ⟨a0, a1, a2⟩
      dsimp only at a0 a1 a2
      rw [a0]
      unfold issuer.gather_loop.body
      dsimp only
      split
      · rw [if_pos ‹_›] at a2
        obtain ⟨b1, b2, b3, b4⟩ := a2
        split
        · have hi : i.val < an.val.length := by scalar_tac
          step with response_spec as ⟨r, hr⟩
          have tk : (L.take (i.val + 1)).mapM (fun x => sent x.1.1 x.1.2 x.2) =
              (sentV r).map (out.val.map outV ++ [·]) := by
            rw [List.take_succ_eq_append_getElem (by omega), mapM_snoc, b1, hr]; simp [hL]
          rcases r with o | x
          · have := List.countP_le_length (p := (·.isSome)) (l := out.val)
            have hk : ks.val.length = i.val := by rw [b3]; simp; omega
            have : (if core.option.Option.is_some o = true then n + 1#usize else Result.ok n) ⦃ m =>
                m.val = n.val + if o.isSome then 1 else 0 ⦄ := by
              split
              · step as ⟨m, hm⟩; simp_all
              · simp_all
            simp only [bind_assoc]
            refine WP.spec_bind this fun m hm => ?_
            step as ⟨q, hq⟩
            step as ⟨ks2, hks⟩
            step as ⟨out2, hout⟩
            step as ⟨i2, hi2⟩
            refine ⟨by scalar_tac, ⟨?_, by simp [hout, hi2, b2], ?_, ?_⟩, by scalar_tac⟩
            · rw [hi2, tk, hout]; simp [sentV]
            · rw [hi2, List.take_succ_eq_append_getElem (by omega), hks, b3, hq, List.map_append]; rfl
            · rw [hm, hout, b4]; simp [List.countP_cons]
          · simp only [bind_tc_ok]
            step as ⟨i2, hi2⟩
            exact ⟨by scalar_tac, mapM_take_none _ L _ tk, by scalar_tac⟩
        · have : i.val = an.val.length := by scalar_tac
          rw [List.take_of_length_le (by omega)] at b1 b3
          simpa using ⟨b1, b3, b4⟩
      · simpa [*] using a2
    · simp
  step as ⟨ks, out, n, ok, h⟩
  split <;> simp_all

theorem sent_length {r k a b} (h : sent r k a = some (some b)) : b.length = r.kind.response.val := by
  cases a <;> simp only [sent] at h <;> (try split_ifs at h) <;> simp_all [bytesV]
  rw [← h]; simpa

theorem reply_spec (p : issuer.Plan) (an : Slice issuer.Answer) {keys al form body now}
    (hp : Planned keys al form body now p) (h1 : an.val.length = p.requests.val.length) :
    issuer.reply p an ⦃ s b => (s.val, bytesV b.val) = replyOf p an.val ⦄ := by
  have h2 : an.val.length = p.keys.val.length := by simpa [keysV, h1] using hp.keyed.length_eq
  have g : kind.GENERIC.val = 2 := by simp [kind.GENERIC]
  have hf := hp.form_eq
  have hq := hp.parsed
  unfold issuer.reply replyOf
  dsimp only
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  split
  · have e : form ≠ 2 := by scalar_tac
    rw [if_neg e] at hq
    obtain ⟨r, i, e1, e2, -⟩ := hq
    obtain ⟨a, e3⟩ := List.length_eq_one_iff.1 (by rw [h1, e1]; rfl : an.val.length = 1)
    rw [if_pos (by scalar_tac)]
    unfold issuer.reply_one
    step with response_spec p an 0#usize (by simp [e1]) (by simp [e2]) (by simp [e3]) as ⟨x, hx⟩
    simp only [e1, e2, e3] at hx
    have : sentAll p an.val = (sentV x).map ([·]) := by
      rw [hx]; simp only [sentAll, e1, e2, e3]; simp; cases sent r (some i) a <;> rfl
    rw [this]
    rcases x with (_ | b) | _ <;> simp [sentV, outV, hf, e, bytesV]
  · have e : form = 2 := by scalar_tac
    rw [if_pos e] at hq
    step with gather_spec as ⟨o, ho⟩
    rcases o with _ | ⟨ks, out, n⟩
    · simp_all [bytesV]
    · obtain ⟨c1, c2, c3⟩ := ho
      have all := mapM_forall₂ c1
      have hl : out.val.length = an.val.length := by have := all.length_eq; simp at this; omega
      dsimp only
      rw [c1]
      dsimp only
      rw [if_pos (hf.trans e)]
      show WP.spec (if n = 0#usize then _ else _) _
      split
      · have : out.val.countP (·.isSome) = 0 := by scalar_tac
        rw [if_pos (show ∀ x ∈ out.val.map outV, x = none by simpa [outV] using this)]; simp [bytesV]
      · have : out.val.countP (·.isSome) ≠ 0 := by scalar_tac
        rw [if_neg (show ¬ ∀ x ∈ out.val.map outV, x = none by simpa [outV] using this)]
        have : (if n = out.len then Result.ok 200#u16 else Result.ok 206#u16) ⦃ s =>
            s.val = if ∀ x ∈ out.val.map outV, x ≠ none then 200 else 206 ⦄ := by
          have : (∀ x ∈ out.val.map outV, x ≠ none) ↔ n.val = out.val.length := by
            rw [c3, List.countP_eq_length]; simp [outV, Option.isSome_iff_ne_none]
          split
          · rw [if_pos (this.2 (by scalar_tac))]; simp
          · rw [if_neg fun h => absurd (this.1 h) (by scalar_tac)]; simp
        refine WP.spec_bind this fun s hs => ?_
        have n16 := hq.1
        have big : ∀ x ∈ out.deref.val, ∀ v ∈ x, v.length ≤ num(31 * fpBytes + digestBytes) := ?_
        step with join_responses_spec ks.deref out.deref (by simp [c2]; omega)
          (by simp at n16 ⊢; omega) big as ⟨v, hv⟩
        · simp only [deref_val, c2, List.map_map] at hv
          rw [hs, hv]; exact ⟨rfl, rfl⟩
        · intro x hx v hv
          rw [deref_val] at hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have := List.forall₂_iff_get.1 all |>.2 j (by simp; omega) (by simpa using hj)
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zip, Option.mem_def.1 hv, outV,
            Option.map_some] at this
          have := sent_length this
          have b := (kinds_bounds _ (hq.2.1 _ (List.mem_map_of_mem
            (List.getElem_mem (show j < p.requests.val.length by omega)))).1).2.2.2.2.2.2.2.1
          simp [bytesV, requestV, kindV] at this b ⊢; omega

end Sylvanite.Impl.Tok
