import Rime.Proof.HashBytes.Plan
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Common Rime.Encoding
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
theorem headed_take {y z : Bytes} (h : y.length = 64) : Headed (y ++ z) ↔ Headed y := by
  simp only [Headed, List.take_append_of_le_length h.ge]
theorem not_headed_short {y : Bytes} (h : y.length < 64) : ¬ Headed y := by
  rintro ⟨s, hs, e⟩
  have := congrArg List.length e
  rw [tags_length s hs, List.length_take] at this; omega
theorem take_length {m : ℕ} (o : Out) (h : m ≤ 256) : (take m o).length = m := by
  simp only [take, List.length_take, List.length_ofFn]; omega
theorem not_headed_take {o : Out} (h : ¬ Headed (B.bytes o)) (z : Bytes) : ¬ Headed (take 64 o ++ z) := by
  rw [headed_take (take_length o (by omega))]
  rintro ⟨s, hs, e⟩
  exact h ⟨s, hs, by rw [← e, take, List.take_take]; rfl⟩
theorem not_headed_key {k : PK} (h : ¬ Half k.rho) : ¬ Headed k.encode := by
  rintro ⟨s, hs, e⟩
  refine h ⟨s, hs, ?_⟩
  rw [← e, List.take_take, PK.encode_form, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]; rfl
def Bare (mu : Bytes) : Prop := mu.length = 64 ∧ ¬ Headed mu
theorem Bare.append {mu : Bytes} (h : Bare mu) (z : Bytes) : ¬ Headed (mu ++ z) := by rw [headed_take h.1]; exact h.2
theorem bare_take {o : Out} (h : ¬ Headed (B.bytes o)) : Bare (take 64 o) :=
  ⟨take_length o (by omega), by simpa using not_headed_take h []⟩

def Fine (good : Q → Prop) (rare : (x : Q) → R x → Prop) (hash : Bytes → Prog Q R Out) : Prop :=
  ∀ y, ¬ Headed y → Proper good rare (hash y) fun o => ¬ Headed (B.bytes o)
variable {hash : Bytes → Prog Q R Out} (F : Fine good rare hash)
include F
theorem proper_digest {k : PK} (h : ¬ Half k.rho) (msg : Bytes) : Proper good rare (digest hash k msg) Bare :=
  proper_bind (F _ (not_headed_key h)) fun _ a => proper_bind (F _ (not_headed_take a _)) fun _ b => bare_take b
theorem proper_recompute {k : PK} (h : ¬ Half k.rho) (msg : Bytes) {s : Sig} (l : s.ct.length = 48) :
    Proper good rare (recompute hash k msg s) fun r => Bare r.1 :=
  proper_bind (proper_digest F h msg) fun _ a => proper_bind (F _ (not_headed_short (by omega))) fun _ _ => a
theorem proper_verify {k : PK} (h : ¬ Half k.rho) (msg : Bytes) {s : Sig} (l : s.ct.length = 48) :
    Proper good rare (verify hash k msg s) fun _ => True :=
  proper_bind (proper_recompute F h msg l) fun _ a => proper_bind (F _ (a.append _)) fun _ _ => trivial
theorem proper_pointOf {k : PK} (h : ¬ Half k.rho) (msg y : Bytes) : Proper good rare (pointOf hash k msg y) fun _ => True := by
  refine proper_elim (fun _ => trivial) fun s e => ?_
  have l : s.ct.length = 48 := by
    (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
    split_ifs at e with n
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [n]
  exact proper_bind (proper_verify F h msg l) fun _ _ => proper_bind (proper_recompute F h msg l) fun _ _ => trivial
theorem proper_steer (A t hidden) {mu : Bytes} (h : Bare mu) (W) : Proper good rare (steer hash A t hidden mu W)
    fun o => ∀ p ∈ o, ¬ Headed p.point ∧ p.ctilde.length = 48 := by
  refine proper_bind (proper_each (P := fun _ c => List.length c = 48) fun j =>
    proper_map (proper_mono (F _ (h.append _)) fun o _ => take_length o (by omega))) fun ct l => ?_
  refine proper_bind (proper_each (P := fun _ _ => True) fun j =>
    proper_map (proper_mono (F _ (not_headed_short (by rw [l j]; omega))) fun _ _ => trivial)) fun c _ p hp => ?_
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact ⟨h.append _, l j⟩
theorem proper_verdict {G : Setting} (T : Signer G) (c) {k : PK} (h : ¬ Half k.rho) (l ctx M a b) :
    Proper good rare (verdict T c hash k l ctx M a b) fun _ => True :=
  proper_bind (proper_pointOf F h _ _) fun _ _ => proper_bind (proper_pointOf F h _ _) fun _ _ => trivial
theorem proper_heads {l : List Bytes} (h : ∀ x ∈ l, ¬ Headed x) : Proper good rare (Recorded.heads hash l) fun _ => True := by
  induction l with
  | nil => trivial
  | cons x l ih => exact proper_bind (F x (h x (by simp))) fun _ _ => proper_bind (ih fun y m => h y (by simp [m])) fun _ _ => trivial
omit F in
theorem fine_ask {G : Setting} {T : Signer G} (C : Coding T) :
    Fine (GoodAsk C) RareAsk fun y => (call (Rime.Ask.f y) : Prog _ (Rime.Ask.Reply T.A) Out) :=
  fun _ h => proper_call h fun _ => Classical.em _
end Rime.Whole
