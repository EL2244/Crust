import Refine.Yedoma.Statement.KeygenSafe
import Refine.Yedoma.Proof.Pieces.Return
/-! # Steps on a run that keep what it shows -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Play
open _root_.seed_engine.program (Wire Public Ring)
open Common (q Bytes)
variable [X : Engine] {E : Sight} {x : Seen} {α β γ : Type}

/-- The step returns a value with P, and the run still shows x. -/
def Stays (E : Sight) (x : Seen) (s : Plays α) (P : α → Prop) : Prop := E.Plays x s fun a r => P a ∧ E.Runs r x
namespace Stays
theorem pure {a : α} {P : α → Prop} (h : P a) : Stays E x (pure a) P := fun r hr => ⟨a, r, rfl, h, hr⟩
theorem bind {s : Plays α} {f : α → Plays β} {P Q} (h : Stays E x s P) (hf : ∀ a, P a → Stays E x (f a) Q) : Stays E x (s >>= f) Q := by
  intro r hr
  obtain ⟨a, r', e, ha, hr'⟩ := h r hr
  obtain ⟨b, r'', e', hb⟩ := hf a ha r' hr'
  exact ⟨b, r'', run_bind.2 ⟨a, r', e, e'⟩, hb⟩
theorem imp {s : Plays α} {P Q : α → Prop} (h : Stays E x s P) (k : ∀ a, P a → Q a) : Stays E x s Q := fun r hr =>
  let ⟨a, r', e, ha, hr'⟩ := h r hr; ⟨a, r', e, k a ha, hr'⟩
theorem map {s : Plays α} {f : α → β} {Q} (h : Stays E x s fun a => Q (f a)) : Stays E x (f <$> s) Q := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure
theorem read {s : Plays α} {P} (h : ∀ r, E.Runs r x → Reads s r P) : Stays E x s P := fun r hr =>
  let ⟨a, e, ha⟩ := h r hr; ⟨a, r, e, ha, hr⟩
theorem need {p : Prop} (h : p) : Stays E x (need p) fun _ => True := fun r hr => ⟨(), r, run_need.2 ⟨h, rfl⟩, trivial, hr⟩
theorem entry {l : List α} {i : ℕ} (h : i < l.length) : Stays E x (entry l i) (· = l[i]) := fun r hr => ⟨_, r, run_entry.2 ⟨h, rfl⟩, rfl, hr⟩
theorem lift {o : Option α} {P} (h : ∃ a ∈ o, P a) : Stays E x (liftM o) P := fun r hr => by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a, r, rfl, ha, hr⟩
theorem gives {s : Plays Unit} (h : E.Plays x s fun _ r => E.Runs r x) : Stays E x s fun _ => True := fun r hr =>
  let ⟨a, r', e, h⟩ := h r hr; ⟨a, r', e, trivial, h⟩
theorem foldlM {f : α → γ → Plays α} (P : ℕ → α → Prop) {l : List γ} {a : α} (h0 : P 0 a)
    (hs : ∀ i (h : i < l.length) a, P i a → Stays E x (f a l[i]) (P (i + 1))) : Stays E x (l.foldlM f a) (P l.length) :=
  Pieces.plays_foldlM P h0 hs
theorem mapM {g : γ → Plays β} (Q : ℕ → β → Prop) {l : List γ} (hs : ∀ i (h : i < l.length), Stays E x (g l[i]) (Q i)) :
    Stays E x (l.mapM g) fun m => m.length = l.length ∧ ∀ i (h : i < m.length), Q i m[i] := by
  rw [mapM_as_fold]
  refine foldlM (fun k (m : List β) => m.length = k ∧ ∀ i (h : i < m.length), Q i m[i]) ⟨rfl, nofun⟩ fun i hi m ⟨len, hm⟩ =>
    map ((hs i hi).imp fun b hb => ⟨by simp [len], fun j hj => ?_⟩)
  rw [List.getElem_append]
  split
  · exact hm j _
  · simp only [List.length_append, List.length_singleton] at hj
    obtain rfl : j = i := by omega
    simpa using hb
end Stays

/-- The replies of a run stand, and its residues are reduced. -/
def Standing (x : Seen) (y : Replies) : Prop := y.Stand x.net x.done ∧ ∀ m p v, y.residues m p = some v → ∀ a ∈ v, a < m
variable (S : Serves E) (hx : x.stage ≠ .joined)
include S hx
theorem stays_shown : Stays E x shown (Standing x) := fun r hr =>
  ⟨_, r, rfl, ⟨(S.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.2 hx, fun _ _ _ => Pieces.reduced⟩, hr⟩
theorem stays_residues {w ring c r made rule} (h : IsNode x.net w ring c r made rule) (hr : ring = .Residue ∨ ring = .Short)
    (hm : made = .drawn ∨ r ≤ x.done ∧ made = .kept) : Stays E x (residues (modulus ring) w) (Residues (modulus ring) c) := by
  obtain ⟨lt, y, e, rfl, rfl, rfl, rfl, -⟩ := h
  refine .read fun t ht => ?_
  obtain ⟨l, el, len⟩ := ((S.points t x w y ht e lt).2 ⟨hx, hm.imp id fun k => ⟨k.1, .inl k.2⟩⟩).1 hr
  refine ⟨l, el, len, ?_⟩
  simp only [residues, reads, someUnder, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at el
  obtain ⟨_, ⟨v, -, ⟨-, hq⟩, rfl⟩, rfl, -⟩ := el
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact hq b hb
theorem stays_number {digits : List Public} {c r lane} (len : digits.length ≤ 32) (h : ∀ u ∈ digits, IsReply x.net c r u) (hr : r ≤ x.done)
    (hl : lane < c) {f : ℕ → Plays β} {Q} (hf : ∀ k, Stays E x (f k) Q) :
    Stays E x (shown >>= fun y => liftM (Pieces.number y digits lane) >>= f) Q :=
  (stays_shown S hx).bind fun _ hy => (Stays.lift (Pieces.number_returns hy.1 len fun p m =>
    let ⟨lt, z, e, h1, h2, h3, h4⟩ := h p m; ⟨z, e, h1, h4, h3.trans hr, h2 ▸ hl, h2 ▸ lt⟩)).bind fun k _ => hf k
theorem stays_opened {count r l} (h : Pieces.Cover x.net count r l) (hr : r + 1 ≤ x.done) {f : List ℕ → Plays β} {Q}
    (hf : ∀ v, Residues q count v → Stays E x (f v) Q) : Stays E x (shown >>= fun y => liftM (Pieces.opened y l) >>= f) Q :=
  (stays_shown S hx).bind fun _ hy => (Stays.lift (Pieces.opened_returns hy.1 h hr (hy.2 q))).bind hf
theorem stays_words {u r} (h : IsReply x.net 256 r u) (hr : r ≤ x.done) {f : List U64 → Plays β} {Q}
    (hf : ∀ v : List U64, v.length = 4 → Stays E x (f v) Q) : Stays E x (shown >>= fun y => liftM (y.bits u) >>= f) Q := by
  obtain ⟨lt, z, e, h1, h2, h3, h4⟩ := h
  refine (stays_shown S hx).bind fun _ hy => (Stays.lift ((hy.1 u z e h4 (h3.trans hr) (h2 ▸ lt)).1 h1)).bind fun v hv => hf v ?_
  rw [hv.1, h2]
omit hx in
theorem stays_give {w ring c r rule l} (h : IsNode x.net w ring c r .given rule) (hr : ring = .Residue ∨ ring = .Short) (u : x.Until r)
    (hl : Residues (modulus ring) c l) : Stays E x (giveResidues w l) fun _ => True := by
  obtain ⟨lt, y, e, rfl, rfl, rfl, m, -⟩ := h
  exact .gives ((S.gives x w y e lt).2.1 l hr m u hl.1 hl.2)

omit X S hx
theorem Residues.append {m a b l l'} (h : Residues m a l) (h' : Residues m b l') : Residues m (a + b) (l ++ l') :=
  ⟨by simp [h.1, h'.1], fun c hc => (List.mem_append.1 hc).elim (h.2 c) (h'.2 c)⟩
theorem residues_map {m n} {f : ℕ → ℕ} (h : ∀ i, f i < m) : Residues m n ((List.range n).map f) :=
  ⟨by simp, fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact h i⟩
theorem forall_snoc {R : α → β → Prop} {l : List α} {m : List β} {i a} (hi : i < m.length) (h : List.Forall₂ R l (m.take i)) (ha : R a m[i]) :
    List.Forall₂ R (l ++ [a]) (m.take (i + 1)) := by
  rw [List.take_succ_eq_append_getElem hi]; exact List.rel_append h (.cons ha .nil)
theorem forall_get {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {i} (hi : i < m.length) :
    ∃ hl : i < l.length, R l[i] m[i] := ⟨h.length_eq ▸ hi, h.get _ _⟩
theorem bytes_tagOf {b : Bytes} (h : b.length = 64) : bytes (tagOf b).val = b := by
  have : bytes (tagOf b).val = List.ofFn (fix 64 b) := by
    simp only [tagOf, arr, Array.from_val, bytes_unbytes]; rfl
  rw [this]
  exact List.ext_getElem (by rw [List.length_ofFn, h]) fun i h1 h2 => by rw [List.getElem_ofFn]; simp [fix, h2]

end Refine.Yedoma.Keygen
