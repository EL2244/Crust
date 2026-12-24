import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Proof.HashBytes.Plan
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Encoding
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop}

theorem proper_mono {p : Prog Q R α} {P P' : α → Prop} (h : Proper good rare p P) (e : ∀ a, P a → P' a) :
    Proper good rare p P' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => (h.2 r).imp_right (ih r)⟩
theorem proper_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (h : Proper good rare p P)
    (h' : ∀ a, P a → Proper good rare (f a) P') : Proper good rare (p >>= f) P' := by
  show Proper good rare (p.bind f) P'
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => (h.2 r).imp_right (ih r)⟩
theorem proper_pure {a : α} {P : α → Prop} (h : P a) : Proper good rare (pure a) P := h
theorem proper_map {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : Proper good rare p fun a => P (f a)) :
    Proper good rare (f <$> p) P := proper_bind (f := fun a => pure (f a)) h fun _ e => e
theorem proper_call {x : Q} {P : R x → Prop} (h : good x) (h' : ∀ r, rare x r ∨ P r) : Proper good rare (call x) P := ⟨h, h'⟩
theorem proper_sample (p : PMF α) : Proper good rare (sample p) fun _ => True := fun _ _ => trivial
theorem proper_ite {p p' : Prog Q R α} {b : Prop} {d : Decidable b} {P : α → Prop} (h : b → Proper good rare p P)
    (h' : ¬ b → Proper good rare p' P) : Proper good rare (@ite _ b d p p') P := by
  split_ifs with e
  · exact h e
  · exact h' e
theorem proper_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} {P : α → Prop} (h : o = none → Proper good rare p P)
    (h' : ∀ b, o = some b → Proper good rare (f b) P) : Proper good rare (o.elim p f) P := by
  cases o
  · exact h rfl
  · exact h' _ rfl
theorem proper_each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Proper good rare (f i) (P i)) :
    Proper good rare (each n f) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact proper_bind (h 0) fun a ha => proper_bind (ih fun i => h i.succ) fun v hv => Fin.cases ha hv
theorem proper_via {good' : Q' → Prop} {rare' : (x : Q') → R' x → Prop} {r : (x : Q) → Prog Q' R' (R x)}
    (hr : ∀ x, good x → Proper good' rare' (r x) fun a => ¬ rare x a) {p : Prog Q R α} {P : α → Prop}
    (h : Proper good rare p P) : Proper good' rare' (p.via r) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact proper_bind (hr x h.1) fun a ha => ih a ((h.2 a).resolve_left ha)

theorem tags_length : ∀ s ∈ tags, (padded s).length = 64 := by decide +kernel
def Tagged (y : Bytes) : Prop := ∃ s ∈ tags, y.take 64 = padded s
theorem tagged_append {y z : Bytes} (h : y.length = 64) : Tagged (y ++ z) ↔ Tagged y := by
  simp only [Tagged, List.take_append_of_le_length h.ge]
theorem not_headed_short {y : Bytes} (h : y.length ≤ 64) : ¬ Headed y := fun k => absurd k.1 (by omega)
theorem take_length {m : ℕ} (o : Out) (h : m ≤ 256) : (take m o).length = m := by
  simp only [take, List.length_take, List.length_ofFn]; omega
theorem headed_out {o : Out} : Headed (B.bytes o) ↔ Tagged (take 64 o) :=
  ⟨fun ⟨_, s, hs, e⟩ => ⟨s, hs, by rw [← e, take, List.take_take]; rfl⟩,
    fun ⟨s, hs, e⟩ => ⟨by simp, s, hs, by rw [← e, take, List.take_take]; rfl⟩⟩
theorem not_headed_key {k : PK} (h : ¬ Half k.rho) : ¬ Headed k.encode := by
  rintro ⟨-, s, hs, e⟩
  refine h ⟨s, hs, ?_⟩
  rw [← e, List.take_take, PK.encode_form, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]; rfl
def Bare (mu : Bytes) : Prop := mu.length = 64 ∧ ¬ Tagged mu
theorem Bare.append {mu : Bytes} (h : Bare mu) (z : Bytes) : ¬ Headed (mu ++ z) := fun k => h.2 ((tagged_append h.1).1 k.2)
theorem bare_take {o : Out} (h : ¬ Headed (B.bytes o)) : Bare (take 64 o) :=
  ⟨take_length o (by omega), fun k => h (headed_out.2 k)⟩
theorem not_headed_take {o : Out} (h : ¬ Headed (B.bytes o)) (z : Bytes) : ¬ Headed (take 64 o ++ z) := (bare_take h).append z

variable {hash : Bytes → Prog Q R Out} (F : Fine good rare hash)
include F
theorem proper_digest {k : PK} (h : ¬ Half k.rho) (msg : Bytes) : Proper good rare (digest hash k msg) Bare :=
  proper_bind (F _ (not_headed_key h)) fun _ a => proper_bind (F _ (not_headed_take a _)) fun _ b => bare_take b
theorem proper_recompute {k : PK} (h : ¬ Half k.rho) (msg : Bytes) {s : Sig} (l : s.ct.length = 64) :
    Proper good rare (recompute hash k msg s) fun r => Bare r.1 :=
  proper_bind (proper_digest F h msg) fun _ a => proper_bind (F _ (not_headed_short (by omega))) fun _ _ => a
theorem proper_verify {k : PK} (h : ¬ Half k.rho) (msg : Bytes) {s : Sig} (l : s.ct.length = 64) :
    Proper good rare (verify hash k msg s) fun _ => True :=
  proper_bind (proper_recompute F h msg l) fun _ a => proper_bind (F _ (a.append _)) fun _ _ => trivial
theorem proper_pointOf {k : PK} (h : ¬ Half k.rho) (msg y : Bytes) : Proper good rare (pointOf hash k msg y) fun _ => True := by
  refine proper_elim (fun _ => trivial) fun s e => ?_
  have l : s.ct.length = 64 := by
    (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
    split_ifs at e with n
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [n]
  exact proper_bind (proper_verify F h msg l) fun _ _ => proper_bind (proper_recompute F h msg l) fun _ _ => trivial
theorem proper_verdict {G : Setting} (T : Signer G) (c) {k : PK} (h : ¬ Half k.rho) (l ctx M a b) :
    Proper good rare (verdict T c hash k l ctx M a b) fun _ => True :=
  proper_bind (proper_pointOf F h _ _) fun _ _ => proper_bind (proper_pointOf F h _ _) fun _ _ => trivial
omit F in
theorem fine_ask {G : Setting} {T : Signer G} (C : Coding T) :
    Fine (GoodAsk C) RareAsk fun y => (call (Ask.f y) : Prog _ (Mldsa87.Ask.Reply T.A) Out) :=
  fun _ h => proper_call h fun _ => Classical.em _
omit F

abbrev Safe (good : Q → Prop) (rare : (x : Q) → R x → Prop) (p : Prog Q R α) : Prop := Proper good rare p fun _ => True
theorem safe_then {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : Safe good rare p) (h' : ∀ a, Proper good rare (f a) P) :
    Proper good rare (p >>= f) P := proper_bind h fun a _ => h' a
theorem safe_call {x : Q} (h : good x) : Safe good rare (call x : Prog Q R (R x)) := proper_call h fun _ => .inr trivial
theorem safe_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Safe good rare (f i)) : Safe good rare (each n f) :=
  proper_mono (proper_each h) fun _ _ => trivial
theorem safe_map {p : Prog Q R α} (f : α → β) (h : Safe good rare p) : Safe good rare (f <$> p) := proper_map h
theorem plainly_of {G : Setting} {l : List (Note G)} (h : ∀ ct pts, .answer ct pts ∉ l) : Plainly l := fun ct pts e => (h ct pts e).elim
theorem plainly_give {G : Setting} {ct pts} (h : ∀ x ∈ pts, ¬ Headed (Prod.snd x)) : Plainly [(.answer ct pts : Note G)] := fun _ _ e => by
  obtain ⟨-, rfl⟩ := Note.answer.inj (List.mem_singleton.1 e); exact h

theorem flat_le_mem {α : Type} {f : α → Bytes} {m : ℕ} {l : List α} (h : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ m * l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have := h a (by simp); have := ih fun x e => h x (by simp [e])
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem frame_lt {s : String} {p : List Bytes} (hs : (padded s).length = 64) (hp : p.length ≤ 8) (h : ∀ x ∈ p, x.length ≤ 2 ^ 40) :
    (frame s p).length < 2 ^ 64 := by
  have := flat_le_mem (f := fun x => le64 x.length ++ x) (m := 2 ^ 41) (l := p) fun x e => by
    have := h x e; rw [List.length_append, le64_length]; omega
  rw [frame_eq, List.length_append, hs]; omega
theorem members_le {n : ℕ} (hn : n ≤ 8) (S : Finset (Fin n)) (d : S → Dig) : (members S d).length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := fun j => if h : j ∈ S then (d ⟨j, h⟩).bytes else []) (m := 64) (l := List.finRange n) fun j _ => by
    split_ifs <;> simp
  rw [List.length_finRange] at this; exact this.trans (by omega)
theorem cts_le {k : ℕ} (hk : k ≤ 1000) {c : Fin k → Bytes} (h : ∀ i, (c i).length = 64) : (List.ofFn c).flatten.length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := id) (m := 64) (l := List.ofFn c) fun x e => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 e; exact (h i).le
  rw [List.length_ofFn, List.flatMap_id] at this; exact this.trans (by omega)
end Rime.Mldsa87.Whole
