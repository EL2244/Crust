import Gyre.Keyed.Proof.FollowBlind
/-! # The translation as a function of the registry -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {α β : Type}

def Shadow.find (s : Shadow p π) (sid : Batch p π) (i : Party p) (w : Wires p π) : Option (Entry p π) :=
  s.entries.find? fun e => e.sid = sid ∧ e.i = i ∧ e.wires = w
def trHead (s : Shadow p π) (sid : Batch p π) (i : Party p) (k : Head p π) : Option (Header p) :=
  if i ∈ p.C then (s.find sid i k.wires).map fun e => ⟨some e.points, k.sigma, k.gamma, sid.rows⟩
  else if ∃ x ∈ s.dealer sid i, x.2.2 = some k then some ⟨none, k.sigma, k.gamma, sid.rows⟩ else none
def trView (s : Shadow p π) (sid : Batch p π) (V : Script p π) : Option (View p) :=
  if ∀ i, ∀ k ∈ V.heads i, (trHead s sid i k).isSome then some (.dealt V.D (fun i => (V.heads i).bind (trHead s sid i)) :: V.rest)
  else none
def trName (s : Shadow p π) (a : Label p π) : Option (Name p) :=
  (trView s (.keygen, a.members) a.script).map (⟨a.members, ·, a.rho, a.t⟩)
def trTask (s : Shadow p π) : Job p π → Option (Task p) | .keygen => some .keygen | .sign a w B => (trName s a).map (.sign · w B)
def trSid (s : Shadow p π) (sid : Batch p π) : Option (Sid p) := (trTask s sid.1).map (·, sid.2)
def trClaim (s : Shadow p π) (sid : Batch p π) : Claim p π → Option (Statement p)
  | .vouch V => (trView s sid V).map .vouch | .shares V v => (trView s sid V).map (.shares · v) | .vote => some .vote

/-- The registry has grown, and dealers stay. -/
def Wider (s s' : Shadow p π) : Prop := s.entries <+: s'.entries ∧ ∀ sid i, ∀ x ∈ s.dealer sid i, s'.dealer sid i = some x
theorem Wider.refl (s : Shadow p π) : Wider s s := ⟨List.prefix_refl _, fun _ _ _ h => h⟩
theorem Wider.trans {a b c : Shadow p π} (h : Wider a b) (h' : Wider b c) : Wider a c :=
  ⟨h.1.trans h'.1, fun sid i x hx => h'.2 sid i x (h.2 sid i x hx)⟩
section
variable {s s' : Shadow p π} (w : Wider s s')
include w
theorem Wider.find {sid i v e} (h : s.find sid i v = some e) : s'.find sid i v = some e := by
  obtain ⟨l, hl⟩ := w.1
  unfold Shadow.find at *; rw [← hl, List.find?_append, h]; rfl
theorem Wider.head {sid i k a} (h : trHead s sid i k = some a) : trHead s' sid i k = some a := by
  unfold trHead at *; split
  · rw [if_pos ‹_›] at h; obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; rw [w.find he]; rfl
  · rw [if_neg ‹_›] at h; split at h
    · obtain ⟨x, hx, e⟩ := ‹∃ _, _›; rw [if_pos ⟨x, w.2 _ _ x hx, e⟩]; exact h
    · cases h
theorem Wider.view {sid V a} (h : trView s sid V = some a) : trView s' sid V = some a := by
  unfold trView at *; split at h
  · rename_i h1
    have e (i) : (V.heads i).bind (trHead s' sid i) = (V.heads i).bind (trHead s sid i) := by
      cases e : V.heads i with
      | none => rfl
      | some k => obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h1 i k e); simp [ha, w.head ha]
    rw [if_pos fun i k e => by obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h1 i k e); simp [w.head ha], funext e]; exact h
  · cases h
theorem Wider.name {x a} (h : trName s x = some a) : trName s' x = some a := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trName, w.view he]
theorem Wider.task {x a} (h : trTask s x = some a) : trTask s' x = some a := by
  cases x with
  | keygen => exact h
  | sign n u B => obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trTask, w.name he]
theorem Wider.sid {x a} (h : trSid s x = some a) : trSid s' x = some a := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trSid, w.task he]
theorem Wider.claim {sid x a} (h : trClaim s sid x = some a) : trClaim s' sid x = some a := by
  cases x with
  | vote => exact h
  | vouch V => obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trClaim, w.view he]
  | shares V v => obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trClaim, w.view he]
end

/-- The entries on the tables `g`. -/
def digits (n : ℕ) : Rows p Fq := fun t => (n / q ^ t.val : ℕ)
def Entry.Ok (g : (x : Index p π) → x.Out) (s : Shadow p π) (n : ℕ) (e : Entry p π) : Prop :=
  (∀ l, e.points l = match e.keys l, e.wires l with
    | some k, some a => spread e.sid.rows (g (.inl (.inl (.stream k e.sid e.i l)))) + a.item
    | _, _ => if l = e.i then digits n else 0) ∧
  ∀ l, ∀ k ∈ e.keys l, l ∉ p.C ∧ ∃ a ∈ e.wires l, (k, e.sid, e.i, l, a.kappa) ∈ s.hashed
def Listed (g : (x : Index p π) → x.Out) (s : Shadow p π) : Prop := ∀ (n : ℕ) (e : Entry p π), s.entries[n]? = some e → e.i ∈ p.C ∧ e.Ok g s n
theorem digits_inj {a b : ℕ} (ha : a < q ^ 16) (hb : b < q ^ 16) (h : (digits a : Rows p Fq) = digits b) : a = b := by
  have key : ∀ n ≤ 16, a % q ^ n = b % q ^ n := fun n hn => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun h ⟨n, by omega⟩)
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega)]; exact congrArg (_ + _ * ·) this
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using key 16 le_rfl
section
variable {g : (x : Index p π) → x.Out} {s : Shadow p π} (L : Listed g s) (short : s.entries.length < q ^ 16)
include L short
theorem find_inj {sid sid' i v v' e e'} (h : s.find sid i v = some e) (h' : s.find sid' i v' = some e') (hp : e.points = e'.points) :
    sid = sid' ∧ v = v' := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some h)
  obtain ⟨m, hm⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some h')
  have a := List.find?_some h; have b := List.find?_some h'
  simp only [decide_eq_true_eq] at a b
  have own {n : ℕ} {e : Entry p π} (hn : s.entries[n]? = some e) : e.points e.i = digits n := by
    obtain ⟨c, o1, o2⟩ := L n e hn
    rw [o1]; cases hk : e.keys e.i with
    | none => simp
    | some k => exact absurd c (o2 _ k hk).1
  have : n = m := digits_inj ((List.getElem?_eq_some_iff.1 hn).1.trans short) ((List.getElem?_eq_some_iff.1 hm).1.trans short)
    (by rw [← own hn, ← own hm, hp, a.2.1, b.2.1])
  subst this; rw [hn] at hm; cases hm
  exact ⟨a.1.symm.trans b.1, a.2.2.symm.trans b.2.2⟩
theorem head_inj {sid i k k' a} (h : trHead s sid i k = some a) (h' : trHead s sid i k' = some a) : k = k' := by
  unfold trHead at *; split at h
  · rw [if_pos ‹_›] at h'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨e', he', E⟩ := Option.map_eq_some_iff.1 h'
    simp only [Header.mk.injEq, Option.some.injEq] at E
    have := (find_inj L short he he' E.1.symm).2
    cases k; cases k'; simp_all
  · rw [if_neg ‹_›] at h'
    split at h <;> [skip; cases h]; split at h' <;> [skip; cases h']
    rename_i h1 h2; obtain ⟨x, hx, e⟩ := h1; obtain ⟨y, hy, e'⟩ := h2
    rw [Option.mem_def, hx] at hy; cases hy; exact Option.some.inj (e.symm.trans e')
theorem view_inj {sid V V' a} (h : trView s sid V = some a) (h' : trView s sid V' = some a) : V = V' := by
  unfold trView at *
  split at h <;> [skip; cases h]; split at h' <;> [skip; cases h']
  rename_i h1 h2; rw [← h'] at h
  simp only [Option.some.injEq, List.cons.injEq, Event.dealt.injEq] at h
  have : V.heads = V'.heads := funext fun i => by
    have e := congrFun h.1.2 i
    cases a : V.heads i <;> cases b : V'.heads i <;> simp only [a, b, Option.bind_some, Option.bind_none] at e
    · rfl
    · have := h2 i _ b; simp [← e] at this
    · have := h1 i _ a; simp [e] at this
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h1 i _ a); rw [head_inj L short hc (e ▸ hc)]
  cases V; cases V'; simp_all
theorem name_inj {x x' a} (h : trName s x = some a) (h' : trName s x' = some a) : x = x' := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨e', he', E⟩ := Option.map_eq_some_iff.1 h'
  simp only [Name.mk.injEq] at E; obtain ⟨a1, rfl, a3, a4⟩ := E
  rw [a1] at he'; have := view_inj L short he he'
  cases x; cases x'; simp_all
theorem task_inj {x x' a} (h : trTask s x = some a) (h' : trTask s x' = some a) : x = x' := by
  cases x <;> cases x' <;> simp only [trTask, Option.map_eq_some_iff, Option.some.injEq] at h h'
  · rfl
  · obtain ⟨_, _, e⟩ := h'; cases h; cases e
  · obtain ⟨_, _, e⟩ := h; cases h'; cases e
  · obtain ⟨a, ha, rfl⟩ := h; obtain ⟨b, hb, e⟩ := h'; cases e; rw [name_inj L short ha hb]
theorem sid_inj {x x' a} (h : trSid s x = some a) (h' : trSid s x' = some a) : x = x' := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨e', he', E⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq] at E; obtain ⟨rfl, a⟩ := E
  exact Prod.ext (task_inj L short he he') a.symm
end
theorem trView_push {s : Shadow p π} {sid V a} (e : Event p) (h : trView s sid V = some a) : trView s sid (V.push e) = some (a ++ [e]) := by
  unfold trView at *; split at h
  · rw [if_pos (by assumption)]; cases h; rfl
  · cases h
end Gyre.Keyed
