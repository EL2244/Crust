import Gyre.Records.Proof.FollowBlind
import Gyre.Records.Proof.Number
/-! # The translation as a function of the registry -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type}

def Shadow.find (s : Shadow p π) (sid : Batch p π) (i : Party p) (w : Wires p π) : Option (Entry p π) :=
  s.entries.find? fun e => e.sid = sid ∧ e.i = i ∧ e.wires = w
def trHead (s : Shadow p π) (sid : Batch p π) (i : Party p) (k : Head p π) : Option (Header p) :=
  if i ∈ p.C then (s.find sid i k.wires).map fun e => ⟨some e.points, k.sigma, k.gamma, sid.rows⟩
  else if ∃ x ∈ s.dealer sid i, x.2.2 = some k then some ⟨none, k.sigma, k.gamma, sid.rows⟩ else none
def trView (s : Shadow p π) (sid : Batch p π) (V : Script p π) : Option (View p) :=
  if ∀ i, ∀ k ∈ V.heads i, (trHead s sid i k).isSome then some (.dealt V.D (fun i => (V.heads i).bind (trHead s sid i)) :: V.rest)
  else none
def trName (s : Shadow p π) : Label p π → Option (Name p)
  | .born R r M V rho t => (trView s (.keygen R r, M) V).map (.born R.com (Job.keygen R r).rows M · rho t)
  | .moved old R r M V => if π.slots ≤ old.depth then none else
    (trName s old).bind fun a => (trView s (.reshare old R r, M) V).map (.moved a R.com (Job.reshare old R r).rows M)
def trKind (s : Shadow p π) : Job p π → Option (Reshare.Kind p)
  | .keygen R _ => some (.keygen R.com) | .sign a w B _ => (trName s a).map (.sign · w B) | .reshare a R _ => (trName s a).map (.reshare · R.com)
def trTask (s : Shadow p π) (x : Job p π) : Option (Task p) := (trKind s x).map (⟨·, x.rows⟩)
def trSid (s : Shadow p π) (sid : Batch p π) : Option (Sid p) := (trTask s sid.1).map (·, sid.2)
def trClaim (s : Shadow p π) (sid : Batch p π) : Claim p π → Option (Statement p)
  | .vouch V => (trView s sid V).map .vouch | .shares V v => (trView s sid V).map (.shares · v) | .vote => some .vote

section
variable {s : Shadow p π}
theorem trName_born {R r M V rho t a} : trName s (.born R r M V rho t) = some a ↔
    ∃ W, trView s (.keygen R r, M) V = some W ∧ a = .born R.com (Nat.pair r R.number) M W rho t := by
  simp only [trName, Option.map_eq_some_iff, eq_comm (a := a)]; rfl
theorem trName_moved {old R r M V a} : trName s (.moved old R r M V) = some a ↔ old.depth < π.slots ∧ ∃ b W, trName s old = some b ∧
    trView s (.reshare old R r, M) V = some W ∧ a = .moved b R.com (Nat.pair r R.number) M W := by
  rw [trName]; split
  · exact ⟨nofun, fun h => by omega⟩
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, eq_comm (a := a)]
    exact ⟨fun ⟨b, h, W, e⟩ => ⟨by omega, b, W, h, e⟩, fun ⟨_, b, W, h, e⟩ => ⟨b, h, W, e⟩⟩
/-- The translation keeps the committee, the key, the bounds and the root. -/
theorem trName_com {a b} (h : trName s a = some b) : b.com = a.record.com := by
  cases a with
  | born => obtain ⟨_, -, rfl⟩ := trName_born.1 h; rfl
  | moved => obtain ⟨-, _, _, -, -, rfl⟩ := trName_moved.1 h; rfl
theorem trName_key {a b} (h : trName s a = some b) : b.key = a.bare.key := by
  induction a generalizing b with
  | born => obtain ⟨_, -, rfl⟩ := trName_born.1 h; rfl
  | moved _ _ _ _ _ ih => obtain ⟨-, _, _, hb, -, rfl⟩ := trName_moved.1 h; exact (ih hb :)
theorem trName_fit {a b} (h : trName s a = some b) : b.Fit ↔ a.bare.Fit := by
  induction a generalizing b with
  | born => obtain ⟨_, -, rfl⟩ := trName_born.1 h; rfl
  | moved _ _ _ _ _ ih => obtain ⟨-, _, _, hb, -, rfl⟩ := trName_moved.1 h; exact and_congr (ih hb) Iff.rfl
theorem trName_root {a b} (h : trName s a = some b) : trName s a.root = some b.root := by
  induction a generalizing b with
  | born => obtain ⟨_, -, e⟩ := trName_born.1 h; rw [e] at h ⊢; exact h
  | moved _ _ _ _ _ ih => obtain ⟨-, _, _, hb, -, rfl⟩ := trName_moved.1 h; exact (ih hb :)
theorem Label.bare_com (a : Label p π) : a.bare.com = a.record.com := by cases a <;> rfl
theorem Job.task_com (x : Job p π) : x.task.com = x.com := by cases x <;> first | rfl | exact Label.bare_com _
theorem trTask_keygen {R r} : trTask s (.keygen R r) = some ⟨.keygen R.com, Nat.pair r R.number⟩ := rfl
theorem trTask_sign {n w B r a} : trTask s (.sign n w B r) = some a ↔ ∃ b, trName s n = some b ∧ a = ⟨.sign b w B, Nat.pair r 0⟩ := by
  simp only [trTask, trKind, Option.map_map, Option.map_eq_some_iff, eq_comm (a := a)]; rfl
theorem trTask_reshare {n R r a} : trTask s (.reshare n R r) = some a ↔
    ∃ b, trName s n = some b ∧ a = ⟨.reshare b R.com, Nat.pair r R.number⟩ := by
  simp only [trTask, trKind, Option.map_map, Option.map_eq_some_iff, eq_comm (a := a)]; rfl
theorem trTask_rows {x a} (h : trTask s x = some a) : a.rows = x.rows := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem trTask_com {x a} (h : trTask s x = some a) : a.com = x.com := by
  cases x with
  | keygen => cases h; rfl
  | sign => obtain ⟨_, hb, rfl⟩ := trTask_sign.1 h; exact trName_com hb
  | reshare => obtain ⟨_, hb, rfl⟩ := trTask_reshare.1 h; exact trName_com hb
/-- The name that the task reads is the translated name. -/
theorem trTask_name {x a} (h : trTask s x = some a) : a.name = x.name.bind (trName s) ∧ ∀ n ∈ x.name, (trName s n).isSome := by
  cases x with
  | keygen => cases h; exact ⟨rfl, nofun⟩
  | sign => obtain ⟨_, hb, rfl⟩ := trTask_sign.1 h; exact ⟨hb.symm, fun n e => by cases e; simp [hb]⟩
  | reshare => obtain ⟨_, hb, rfl⟩ := trTask_reshare.1 h; exact ⟨hb.symm, fun n e => by cases e; simp [hb]⟩
theorem trSid_iff {sid a} : trSid s sid = some a ↔ trTask s sid.1 = some a.1 ∧ a.2 = sid.2 := by
  simp only [trSid, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ ⟨h, rfl⟩, fun ⟨h, e⟩ => ⟨_, h, by rw [← e]⟩⟩
end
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
  induction x generalizing a with
  | born => obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trName, w.view he]
  | moved old R r M V ih =>
    unfold trName at h ⊢; split at h; · cases h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [if_neg ‹_›, ih hb, Option.bind_some, w.view he]; rfl
theorem Wider.kind {x a} (h : trKind s x = some a) : trKind s' x = some a := by
  cases x with
  | keygen => exact h
  | sign => obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trKind, w.name he]
  | reshare => obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trKind, w.name he]
theorem Wider.task {x a} (h : trTask s x = some a) : trTask s' x = some a := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; simp [trTask, w.kind he]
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
variable [hc : Countable π.kem.EK]
theorem name_inj {x x' a} (h : trName s x = some a) (h' : trName s x' = some a) : x = x' := by
  induction x generalizing x' a with
  | born R r M V rho t =>
    obtain ⟨e, he, rfl⟩ := trName_born.1 h
    cases x' with
    | born R' r' M' V' rho' t' =>
      obtain ⟨e', he', E⟩ := trName_born.1 h'
      simp only [Name.born.injEq] at E; obtain ⟨-, a2, rfl, rfl, rfl, rfl⟩ := E
      obtain ⟨rfl, rfl⟩ := Record.pair_inj hc a2
      rw [view_inj L short he he']
    | moved => obtain ⟨-, _, _, -, -, E⟩ := trName_moved.1 h'; cases E
  | moved old R r M V ih =>
    obtain ⟨-, b, e, hb, he, rfl⟩ := trName_moved.1 h
    cases x' with
    | born => obtain ⟨_, -, E⟩ := trName_born.1 h'; cases E
    | moved old' R' r' M' V' =>
      obtain ⟨-, b', e', hb', he', E⟩ := trName_moved.1 h'
      simp only [Name.moved.injEq] at E; obtain ⟨rfl, -, a2, rfl, rfl⟩ := E
      obtain ⟨rfl, rfl⟩ := Record.pair_inj hc a2
      obtain rfl := ih hb hb'
      rw [view_inj L short he he']
theorem task_inj {x x' a} (h : trTask s x = some a) (h' : trTask s x' = some a) : x = x' := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨k', hk', E⟩ := Option.map_eq_some_iff.1 h'
  simp only [Task.mk.injEq] at E; obtain ⟨rfl, E⟩ := E
  cases x <;> cases x' <;> simp only [trKind, Option.map_eq_some_iff, Option.some.injEq] at hk hk'
  · obtain ⟨rfl, rfl⟩ := Record.pair_inj hc E; rfl
  · obtain ⟨_, _, e⟩ := hk'; cases hk; cases e
  · obtain ⟨_, _, e⟩ := hk'; cases hk; cases e
  · obtain ⟨_, _, e⟩ := hk; cases hk'; cases e
  · obtain ⟨a, ha, rfl⟩ := hk; obtain ⟨b, hb, e⟩ := hk'; cases e
    obtain ⟨rfl, -⟩ := Nat.pair_eq_pair.1 E; rw [name_inj L short ha hb]
  · obtain ⟨a, ha, rfl⟩ := hk; obtain ⟨b, hb, e⟩ := hk'; cases e
  · obtain ⟨_, _, e⟩ := hk; cases hk'; cases e
  · obtain ⟨a, ha, rfl⟩ := hk; obtain ⟨b, hb, e⟩ := hk'; cases e
  · obtain ⟨a, ha, rfl⟩ := hk; obtain ⟨b, hb, e⟩ := hk'
    obtain ⟨rfl, rfl⟩ := Record.pair_inj hc E; cases e; rw [name_inj L short ha hb]
theorem sid_inj {x x' a} (h : trSid s x = some a) (h' : trSid s x' = some a) : x = x' := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨e', he', E⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq] at E; obtain ⟨rfl, a⟩ := E
  exact Prod.ext (task_inj L short he he') a.symm
end
theorem trView_push {s : Shadow p π} {sid V a} (e : Event p) (h : trView s sid V = some a) : trView s sid (V.push e) = some (a ++ [e]) := by
  unfold trView at *; split at h
  · rw [if_pos (by assumption)]; cases h; rfl
  · cases h
end Gyre.Records
