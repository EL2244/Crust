import Refine.FrazilRobust.Statement.Calls
import Refine.Frazil.Proof.Batch.Base
import Rust.Std.Spec
import Refine.SeedEngine.Proof.Terms.Pieces
import Refine.SeedEngine.Proof.Large.Field
/-! Rules for running scripts, and the words that hold values. -/
noncomputable section
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
export Refine.Frazil.Batch (toVec_val toVec_le toVec_self toVec_of toVec_nil word_val word_self word_of words_of words_length)
variable {α β γ δ σ τ : Type}

/-! ## Running scripts -/
theorem ok_of_bind {x : Result α} {f : α → Result β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  induction x using Result.cases <;> simp_all
theorem map_ok {x : Result α} {f : α → β} {y} (h : f <$> x = .ok y) : ∃ a, x = .ok a ∧ y = f a := by
  obtain ⟨a, ha, e⟩ := ok_of_bind (show x >>= (fun a => .ok (f a)) = _ from h)
  exact ⟨a, ha, by simpa using e.symm⟩
@[simp] theorem run_pure (a : α) : (pure a : Calling α).run = .ok (.ok a) := rfl
theorem run_bind (x : Calling α) (f : α → Calling β) :
    (x >>= f).run = x.run >>= fun | .ok a => (f a).run | .error e => .ok (.error e) := rfl
theorem calling_ext {x y : Calling α} (h : x.run = y.run) : x = y := by cases x; cases y; congr
instance : LawfulMonad Calling := .mk' _
  (id_map := fun x => calling_ext (by
    show x.run >>= _ = _
    conv_rhs => rw [← bind_pure x.run]
    exact bind_congr fun | .ok _ => rfl | .error _ => rfl))
  (pure_bind := fun a f => calling_ext (by rw [run_bind, run_pure, bind_tc_ok]))
  (bind_assoc := fun x f g => calling_ext (by
    rw [run_bind, run_bind, run_bind, bind_assoc]
    exact bind_congr fun | .ok _ => rfl | .error _ => bind_tc_ok ..))
/-- A script that returns has run its first step. -/
theorem bind_ok {x : Calling α} {f : α → Calling β} {y} (h : (x >>= f).run = .ok y) :
    (∃ e, x.run = .ok (.error e) ∧ y = .error e) ∨ ∃ a, x.run = .ok (.ok a) ∧ (f a).run = .ok y := by
  obtain ⟨e | a, ha, h⟩ := ok_of_bind (run_bind x f ▸ h)
  · exact .inl ⟨e, ha, by simpa using h.symm⟩
  · exact .inr ⟨a, ha, h⟩
theorem run_map_ok {x : Calling α} {f : α → β} {y} (h : (f <$> x).run = .ok y) : ∃ z, x.run = .ok z ∧ y = z.map f := by
  rw [map_eq_pure_bind] at h
  obtain ⟨e, k, rfl⟩ | ⟨a, k, e⟩ := bind_ok h
  · exact ⟨_, k, rfl⟩
  · exact ⟨_, k, by simpa [Except.map] using e.symm⟩
theorem run_of_ok {x : Calling α} {a} (h : x.run = .ok (.ok a)) (f : α → Calling β) : (x >>= f).run = (f a).run := by
  rw [run_bind, h, bind_tc_ok]
theorem run_of_error {x : Calling α} {e} (h : x.run = .ok (.error e)) (f : α → Calling β) : (x >>= f).run = .ok (.error e) := by
  rw [run_bind, h, bind_tc_ok]
theorem ask_ok {x : Result α} {y} (h : (ask x).run = .ok y) : ∃ a, x = .ok a ∧ y = .ok a := map_ok h
theorem call_ok {x : Result (Res α)} {y} (h : (call x).run = .ok y) : ∃ r, x = .ok r ∧ y = toExcept r := map_ok h
theorem changed_ok {x : Result (Res Unit × σ)} {y} (h : (changed x).run = .ok y) :
    ∃ r, x = .ok r ∧ y = (toExcept r.1).map fun _ => r.2 := map_ok h
theorem rich_ok {x : Option α} {y} (h : (rich x).run = .ok y) : ∃ a, x = some a ∧ y = .ok a := by
  rcases x with _ | a <;> simp_all [rich]
theorem demand_ok {c : Prop} {y} (h : (demand c).run = .ok y) : c ∧ y = .ok () := by
  by_cases hc : c <;> simp_all [demand]
theorem tried_ok {x : Try α} {y} (h : (tried x).run = .ok y) : x.run = some y := by
  unfold tried at h
  cases e : x.run <;> simp_all
@[simp] theorem run_plainly (x : Except Abort α) : (plainly x).run = .ok x := rfl
@[simp] theorem run_test (c : Prop) (e) : (test c e).run = .ok (need c e) := rfl
theorem ask_run {x : Result α} {a} (h : x = .ok a) : (ask x).run = .ok (.ok a) := by rw [h]; exact bind_tc_ok ..
theorem plainly_ok (a : α) : plainly (.ok a) = pure a := rfl
theorem plainly_error (e : Abort) (f : α → Calling β) : plainly (.error e) >>= f = plainly (.error e) := calling_ext (run_of_error rfl f)
theorem test_pos {c : Prop} (h : c) (e) : test c e = pure () := by rw [test, need, if_pos h]; rfl
theorem test_neg {c : Prop} (h : ¬ c) (e) : test c e = plainly (.error e) := by rw [test, need, if_neg h]
theorem demand_pos {c : Prop} (h : c) : demand c = pure () := if_pos h
@[simp] theorem rich_some (a : α) : rich (some a) = pure a := rfl
@[simp] theorem matches_ok {rel : α → β → Prop} {a b} : Matches rel (.Ok a) (.ok b) ↔ rel a b := Iff.rfl
@[simp] theorem matches_err {rel : α → β → Prop} {e e'} : Matches rel (.Err e) (.error e') ↔ e = e' := Iff.rfl
theorem matches_ok' {rel : α → β → Prop} {r b} (h : Matches rel r (.ok b)) : ∃ a, r = .Ok a ∧ rel a b := by
  cases r with
  | Ok a => exact ⟨a, rfl, h⟩
  | Err _ => exact h.elim
theorem matches_err' {rel : α → β → Prop} {r e} (h : Matches rel r (.error e)) : r = .Err e := by
  cases r with
  | Ok _ => exact h.elim
  | Err _ => exact congrArg _ h
theorem matches_eq (r : Res α) : Matches (· = ·) r (toExcept r) := by cases r <;> rfl

theorem ok_inj {a b : α} (h : (.ok a : Result α) = .ok b) : a = b := by simpa using h
theorem mapM_eq_foldlM {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → m β) (l : List α) :
    l.mapM f = l.foldlM (fun out x => (fun b => out ++ [b]) <$> f x) [] := by
  suffices h : ∀ out, l.foldlM (fun out x => (fun b => out ++ [b]) <$> f x) out = (out ++ ·) <$> l.mapM f by simp [h]
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]
theorem calling_map (g : α → β) (x : Calling α) : g <$> x = x >>= fun a => pure (g a) := rfl
theorem test_ok {c : Prop} {e y} (h : (test c e).run = .ok y) : c ∧ y = .ok () ∨ ¬ c ∧ y = .error e := by
  by_cases hc : c <;> simp_all [test, need]

/-! ## Code against a script -/
/-- The code meets Q against the end of a script, where it returns. Runs is the case of Matches. -/
def Tracks (code : Result γ) (Q : γ → Except Abort β → Prop) (x : Calling β) : Prop := ∀ r, x.run = .ok r → code ⦃ y => Q y r ⦄
theorem runs_iff {rel : α → β → Prop} {code x} : Runs rel code x ↔ Tracks code (Matches rel) x := Iff.rfl
namespace Tracks
variable {code : Result γ} {Q : γ → Except Abort β → Prop}
theorem pure {b} (h : code ⦃ y => Q y (.ok b) ⦄) : Tracks code Q (pure b) := fun _ u => by cases ok_inj u; exact h
theorem plainly {x} (h : code ⦃ y => Q y x ⦄) : Tracks code Q (plainly x) := fun _ u => by cases ok_inj u; exact h
/-- The first part of the script, in any form. -/
theorem bind {x : Calling α} {f : α → Calling β} (ho : ∀ a, x.run = .ok (.ok a) → Tracks code Q (f a))
    (he : ∀ e, x.run = .ok (.error e) → code ⦃ y => Q y (.error e) ⦄) : Tracks code Q (x >>= f) := fun _ h => by
  obtain ⟨e, u, rfl⟩ | ⟨a, u, v⟩ := bind_ok h
  exacts [he e u, ho a u _ v]
theorem ask {x : Result α} {f : α → Calling β} (h : ∀ a, x = .ok a → Tracks code Q (f a)) : Tracks code Q (ask x >>= f) :=
  bind (fun a e => by obtain ⟨_, e, ⟨⟩⟩ := ask_ok e; exact h a e) fun _ e => by obtain ⟨_, _, ⟨⟩⟩ := ask_ok e
theorem call {x : Result (Res α)} {f : α → Calling β} (ho : ∀ a, x = .ok (.Ok a) → Tracks code Q (f a))
    (he : ∀ e, x = .ok (.Err e) → code ⦃ y => Q y (.error e) ⦄) : Tracks code Q (call x >>= f) :=
  bind (fun a e => by obtain ⟨_ | _, e, ⟨⟩⟩ := call_ok e; exact ho a e) fun a e => by obtain ⟨_ | _, e, ⟨⟩⟩ := call_ok e; exact he a e
theorem changed {x : Result (Res Unit × σ)} {f : σ → Calling β} (ho : ∀ t, x = .ok (.Ok (), t) → Tracks code Q (f t))
    (he : ∀ e t, x = .ok (.Err e, t) → code ⦃ y => Q y (.error e) ⦄) : Tracks code Q (changed x >>= f) :=
  bind (fun a e => by obtain ⟨⟨_ | _, t⟩, u, ⟨⟩⟩ := changed_ok e; exact ho _ u)
    fun a e => by obtain ⟨⟨_ | _, t⟩, u, ⟨⟩⟩ := changed_ok e; exact he a t u
theorem test {c : Prop} {e} {f : Unit → Calling β} (ho : c → Tracks code Q (f ())) (he : ¬ c → code ⦃ y => Q y (.error e) ⦄) :
    Tracks code Q (test c e >>= f) :=
  bind (fun a h => by obtain ⟨hc, -⟩ | ⟨-, ⟨⟩⟩ := test_ok h; exact ho hc) fun a h => by obtain ⟨-, ⟨⟩⟩ | ⟨hc, ⟨⟩⟩ := test_ok h; exact he hc
theorem clear {x : Except Abort α} {f : α → Calling β} (ho : ∀ a, x = .ok a → Tracks code Q (f a))
    (he : ∀ e, x = .error e → code ⦃ y => Q y (.error e) ⦄) : Tracks code Q (FrazilRobust.plainly x >>= f) :=
  bind (fun a e => ho a (by simpa using e)) fun a e => he a (by simpa using e)
theorem rich {x : Option α} {f : α → Calling β} (h : ∀ a, x = some a → Tracks code Q (f a)) : Tracks code Q (rich x >>= f) :=
  bind (fun a e => by obtain ⟨_, e, ⟨⟩⟩ := rich_ok e; exact h a e) fun _ e => by obtain ⟨_, _, ⟨⟩⟩ := rich_ok e
theorem demand {c : Prop} {f : Unit → Calling β} (h : c → Tracks code Q (f ())) : Tracks code Q (demand c >>= f) :=
  bind (fun _ e => h (demand_ok e).1) fun _ e => by obtain ⟨_, ⟨⟩⟩ := demand_ok e
/-- A step of the code alone. -/
theorem step {c : Result δ} {k : δ → Result γ} {P : δ → Prop} {x} (hc : c ⦃ P ⦄) (h : ∀ a, P a → Tracks (k a) Q x) :
    Tracks (c >>= k) Q x := fun r e => spec_bind hc fun a ha => h a ha r e
/-- A part of the code against a part of the script. -/
theorem both {c : Result δ} {k : δ → Result γ} {P : δ → Except Abort α → Prop} {x : Calling α} {f : α → Calling β} (hc : Tracks c P x)
    (ho : ∀ y a, P y (.ok a) → Tracks (k y) Q (f a)) (he : ∀ y e, P y (.error e) → k y ⦃ z => Q z (.error e) ⦄) :
    Tracks (c >>= k) Q (x >>= f) :=
  bind (fun a e => step (hc _ e) fun y hy => ho y a hy) fun a e => spec_bind (hc _ e) fun y hy => he y a hy
/-- The last part of the script against a part of the code. -/
theorem last {c : Result δ} {k : δ → Result γ} {P : δ → Except Abort β → Prop} {x : Calling β} (hc : Tracks c P x)
    (h : ∀ y r, P y r → k y ⦃ z => Q z r ⦄) : Tracks (c >>= k) Q x := fun r e => spec_bind (hc r e) fun y hy => h y r hy
theorem mono {P : γ → Except Abort β → Prop} {x} (h : Tracks code P x) (hQ : ∀ y r, P y r → Q y r) : Tracks code Q x :=
  fun r e => spec_mono (h r e) fun y hy => hQ y r hy
theorem assoc {x : Calling α} {f : α → Calling δ} {g : δ → Calling β} (h : Tracks code Q (x >>= fun a => f a >>= g)) :
    Tracks code Q ((x >>= f) >>= g) := by rwa [bind_assoc]
theorem map {x : Calling α} {g : α → β} (h : Tracks code Q (x >>= fun a => Pure.pure (g a))) : Tracks code Q (g <$> x) := h
/-- A script that ends with a call takes the rules above in this form. -/
theorem tail {x : Calling β} (h : Tracks code Q (x >>= Pure.pure)) : Tracks code Q x := by rwa [bind_pure] at h
/-- A loop on 0..n against a fold. I k s r ties the state before turn k to the end of the script on k items. After a refusal the loop runs on. -/
theorem fold {ι : Type} (body : Rust.Span × τ → Result (ControlFlow (Rust.Span × τ) γ)) (l : List ι) (g : β → ι → Calling β)
    (I : ℕ → τ → Except Abort β → Prop) (n : Usize) (s : τ) (b : β) (hn : n.val = l.length) (h0 : I 0 s (.ok b))
    (hs : ∀ (i : Usize) it it' s b (hi : i.val < l.length), Rust.nextOf it = .ok (some i, it') → I i.val s (.ok b) →
      Tracks (body (it, s)) (fun y r => ∃ s', y = .cont (it', s') ∧ I (i.val + 1) s' r) (g b l[i.val]))
    (he : ∀ (i : Usize) it it' s e, i.val < l.length → Rust.nextOf it = .ok (some i, it') → I i.val s (.error e) →
      body (it, s) ⦃ y => ∃ s', y = .cont (it', s') ∧ I (i.val + 1) s' (.error e) ⦄)
    (hd : ∀ it it' s r, Rust.nextOf it = .ok (none, it') → I l.length s r → body (it, s) ⦃ y => ∃ z, y = .done z ∧ Q z r ⦄) :
    Tracks (loop body (⟨0#usize, n⟩, s)) Q (l.foldlM g b) := fun r e => by
  refine Rust.index_loop body (fun k s => ∃ x, I k s x ∧ (FrazilRobust.plainly x >>= (l.drop k).foldlM g).run = .ok r) _ _ n s (by simp)
    ⟨_, h0, by simpa [run_bind] using e⟩ ?_ ?_
  · rintro i it it' s hi en ⟨e | b, u, v⟩
    · exact spec_mono (he i it it' s e (hn ▸ hi) en u) fun _ ⟨s', w, z⟩ => ⟨s', w, _, z, by simpa [run_bind] using v⟩
    · rw [run_bind, run_plainly, bind_tc_ok, List.drop_eq_getElem_cons (hn ▸ hi)] at v
      dsimp only at v
      rw [List.foldlM_cons, run_bind] at v
      obtain ⟨x, ex, v⟩ := ok_of_bind v
      exact spec_mono (hs i it it' s b (hn ▸ hi) en u x ex) fun _ ⟨s', w, z⟩ => ⟨s', w, _, z, by rwa [run_bind, run_plainly, bind_tc_ok]⟩
  · rintro it it' s en ⟨x, u, v⟩
    rw [hn, List.drop_length] at v
    obtain rfl : x = r := by rcases x with e | b <;> simpa [run_bind] using v
    exact hd it it' s x en (hn ▸ u)
end Tracks

/-! ## Words for values -/
theorem asK_elK (a : seed_engine.k.K) : asK (elK a) = a := SeedEngine.Proof.elK_inj (epsilon_spec (p := (elK · = elK a)) ⟨a, rfl⟩)
theorem asK_of {a : seed_engine.k.K} {y} (h : elK a = y) : asK y = a := h ▸ asK_elK a
theorem asF_of {a : seed_engine.fq.F} {y} (h : IsF a y) : asF y = a :=
  have s := epsilon_spec (p := (IsF · y)) ⟨a, h⟩
  SeedEngine.Proof.Rings.elF_inj s.1 h.1 (s.2.trans h.2.symm)
theorem asSix_of {a : seed_engine.large.Six} {y} (h : IsSix a y) : asSix y = a :=
  have s := epsilon_spec (p := (IsSix · y)) ⟨a, h⟩
  SeedEngine.Large.elSix_inj _ _ s.1 h.1 (s.2.trans h.2.symm)
theorem map_asK (l : List seed_engine.k.K) : (elsK l).map asK = l := by simp [elsK, Function.comp_def, asK_elK]
theorem map_asF {l : List seed_engine.fq.F} (h : RedF l) : (elsF l).map asF = l := by
  rw [elsF, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun a ha => asF_of ⟨h a ha, rfl⟩
theorem map_asSix {l : List seed_engine.large.Six} (h : RedSix l) : (elsSix l).map asSix = l := by
  rw [elsSix, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun a ha => asSix_of ⟨h a ha, rfl⟩
theorem dataK_of {v : alloc.vec.Vec seed_engine.k.K} {l} (h : elsK v.val = l) : dataK l = .K v := by rw [← h, dataK, map_asK, toVec_self]
theorem dataF_of {v : alloc.vec.Vec seed_engine.fq.F} {l} (r : RedF v.val) (h : elsF v.val = l) : dataF l = .F v := by
  rw [← h, dataF, map_asF r, toVec_self]
theorem dataSix_of {v : alloc.vec.Vec seed_engine.large.Six} {l} (r : RedSix v.val) (h : elsSix v.val = l) : dataSix l = .Large v := by
  rw [← h, dataSix, map_asSix r, toVec_self]
theorem wordsOf_of {v : alloc.vec.Vec U64} {l} (h : nats v.val = l) : wordsOf l = v := (words_of h).symm
@[simp] theorem wordsOf_nats (v : alloc.vec.Vec U64) : wordsOf (nats v.val) = v := wordsOf_of rfl
theorem nats_wordsOf {l : List ℕ} (h : l.length ≤ Usize.max) : nats (wordsOf l).val = l.map (· % 2 ^ 64) := by
  rw [wordsOf, Batch.words, toVec_le (by simpa using h), nats, List.map_map]; rfl
theorem bytesOf_eq (b : Bytes) : bytesOf b = vec (unbytes b) := by
  rw [bytesOf, unbytes]; congr 1
  exact List.map_congr_left fun x _ => UScalar.eq_of_val_eq (Nat.mod_eq_of_lt x.isLt)
@[simp] theorem bytesOf_bytes (v : alloc.vec.Vec U8) : bytesOf (bytes v.val) = v := by rw [bytesOf_eq, unbytes_bytes, toVec_self]
theorem bytesOf_of {v : alloc.vec.Vec U8} {b} (h : bytes v.val = b) : bytesOf b = v := h ▸ bytesOf_bytes v
theorem bytes_bytesOf {b : Bytes} (h : b.length ≤ Usize.max) : bytes (bytesOf b).val = b := by
  rw [bytesOf_eq, toVec_le (by simpa using h), bytes_unbytes]
@[simp] theorem sliceOf_val (v : alloc.vec.Vec α) : (sliceOf v).val = v.val := by simp [sliceOf, alloc.vec.Vec.deref]
theorem sliceOf_of {s : Slice α} {v : alloc.vec.Vec α} (h : v.val = s.val) : sliceOf v = s := Slice.ext _ _ (by rw [sliceOf_val, h])
@[simp] theorem sliceOf_vec (s : Slice α) : sliceOf (vec s.val) = s := sliceOf_of (toVec_le s.property)
theorem sliceOf_list {s : Slice α} {l} (h : s.val = l) : sliceOf (vec l) = s := h ▸ sliceOf_vec s
@[simp] theorem sliceOf_bytes (s : Slice U8) : sliceOf (bytesOf (bytes s.val)) = s := by rw [bytesOf_eq, unbytes_bytes, sliceOf_vec]
theorem sliceOf_words {s : Slice U64} {l} (h : nats s.val = l) : sliceOf (wordsOf l) = s := by
  rw [wordsOf_of (v := vec s.val) (by rw [toVec_le s.property, h]), sliceOf_vec]
@[simp] theorem digestOf_bytes (d : Digest) : digestOf (bytes d.val) = d :=
  Std.Array.ext _ _ (bytes_inj.1 (epsilon_spec (p := fun x : Digest => bytes x.val = bytes d.val) ⟨d, rfl⟩))
theorem digestOf_of {d : Digest} {b} (h : bytes d.val = b) : digestOf b = d := h ▸ digestOf_bytes d
theorem bytes_digestOf {b : Bytes} (h : b.length = 64) : bytes (digestOf b).val = b :=
  epsilon_spec (p := fun x : Digest => bytes x.val = b) ⟨.from (unbytes b) (by simpa using h), by simp⟩
/-- Each value has its words. -/
theorem wide_onto (n x : ℕ) (h : x < 2 ^ (64 * n)) : ∃ l : List U64, l.length = n ∧ wide l = x := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, by simp at h; simp [h]⟩
  | succ n ih =>
    obtain ⟨l, hl, e⟩ := ih (x / 2 ^ 64) (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact h)
    refine ⟨⟨.ofNat 64 x⟩ :: l, by simp [hl], ?_⟩
    rw [SeedEngine.Proof.wide_cons, e]
    exact Nat.mod_add_div ..
@[simp] theorem elK_asK (y : K) : elK (asK y) = y := by
  obtain ⟨n, hn, rfl⟩ := SeedEngine.Batch.Proof.Terms.digits_onto y
  obtain ⟨l, hl, rfl⟩ := wide_onto 4 n hn
  exact epsilon_spec (p := (elK · = _)) ⟨.from l hl, congrArg (fun l => digits gen (wide l)) (Std.Array.from_val ..)⟩
theorem small_words (ty : UScalarTy) {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ ty.numBits) : ∃ v : List (UScalar ty), nats v = l := by
  refine ⟨l.map fun x => ⟨.ofNat _ x⟩, ?_⟩
  rw [nats, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x m => Nat.mod_eq_of_lt (h x m)
theorem isSix_asSix (y : Six) : IsSix (asSix y) y := by
  obtain ⟨l, hl, r, rfl⟩ := SeedEngine.Large.sixFrom_onto y
  obtain ⟨v, rfl⟩ := small_words .U64 fun x m => (r x m).trans (by decide)
  exact epsilon_spec (p := (IsSix · _)) ⟨.from v (by simpa using hl), by simpa using SeedEngine.Large.redP_of_nats r, by simp [elSix]⟩
theorem fOf_onto (y : F) : ∃ l : List ℕ, l.length = 11 ∧ (∀ x ∈ l, x < q) ∧ fOf l = y := by
  let b := AdjoinRoot.powerBasis' SeedEngine.Proof.Rings.monic_F
  have d : b.dim = 11 := SeedEngine.Proof.Rings.degree_F
  refine ⟨List.ofFn fun i : Fin 11 => (b.basis.repr y (i.cast d.symm)).val, by simp, fun x hx => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ZMod.val_lt _
  · conv_rhs => rw [← b.basis.sum_repr y, ← Fin.sum_congr' _ d.symm]
    rw [SeedEngine.Proof.Rings.fOf_eq, List.length_ofFn, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, PowerBasis.basis_eq_pow, Algebra.smul_def,
      ← map_natCast (algebraMap Fq F), ZMod.natCast_zmod_val]
    rfl
theorem isF_asF (y : F) : IsF (asF y) y := by
  obtain ⟨l, hl, r, rfl⟩ := fOf_onto y
  obtain ⟨v, rfl⟩ := small_words .U32 fun x m => (r x m).trans (by decide)
  exact epsilon_spec (p := (IsF · _)) ⟨.from v (by simpa using hl), fun x m => r _ (List.mem_map_of_mem (by simpa using m)), by simp [elF]⟩

end Refine.FrazilRobust.Proof
