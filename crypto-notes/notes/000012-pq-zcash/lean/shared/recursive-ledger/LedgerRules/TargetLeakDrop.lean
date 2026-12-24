import LedgerRules.ExtractFromClause
import LedgerRules.StrikeRepeats
/-! Drop for L0, on runs where showing again shows nothing new. -/
namespace LedgerRules.Law.RepeatShowDrop
open LedgerRules.AllowedLeakage LedgerRules.Exact List
variable (on : AllowedLeakage.On) (d : Decl)
def tab (x : List Ev) : AllowedLeakage.Tab := x.foldl (lowerEv on) { d }
def pick (tk : Nat → Bool) (x : LEv) (no : Nat) : LEv := if no = 0 || !on .verdict then x else if on .would then .both (if tk no then x else .no x.to) (.own (100 + no)) else .no x.to
def snd (t : AllowedLeakage.Tab) (v : Nat) (rs : List Role) : LEv := pick on t.takes (.both (.send rs (t.anc on (t.pack v).1)) (t.owed (t.pack v).1.forms)) (t.pack v).2
def inR (t : AllowedLeakage.Tab) (v : Nat) : Bool := v < t.packs.length && (t.pack v).1.anchor < t.nodes.length
/-- newest event first. No job, delivery or shown change; no seed shown after a send; blocks are honest, of honest packs -/
def still : List Ev → Bool
  | [] => true
  | e :: l => still l && match e with
    | .job .. | .deliver .. | .offer .. | .reveal (.note (.chg ..)) | .join _ _ (_ + 1) .. => false
    | .reveal (.seed _) => l.all fun | .send .. => false | _ => true
    | .send v _ => inR (tab on d l.reverse) v
    | .block _ _ _ vs _ hon _ => hon && (vs.map fun v => ((tab on d l.reverse).pack v).1).all (·.own.isEmpty)
    | _ => true
variable {on d}
theorem send_eq (t : AllowedLeakage.Tab) (v rs) : lowerEv on t (.send v rs) = t.emit (snd on t v rs) := rfl
structure Up (t u : AllowedLeakage.Tab) : Prop where
  d : u.d = t.d
  p : t.packs <+: u.packs
  n : t.nodes <+: u.nodes
theorem Up.snd {t u v} (h : Up t u) (b : u.bad = t.bad) (r : inR t v = true) : inR u v = true ∧ ∀ rs, snd on u v rs = snd on t v rs := by
  simp only [inR, Bool.and_eq_true, decide_eq_true_eq] at r ⊢
  obtain ⟨a, ⟨x, p⟩, y, n⟩ := h
  have k : u.pack v = t.pack v := by rw [AllowedLeakage.Tab.pack, ← p, getElem?_append_left r.1]; rfl
  have m : u.node (t.pack v).1.anchor = t.node (t.pack v).1.anchor := by rw [AllowedLeakage.Tab.node, ← n, getElem?_append_left r.2]; rfl
  refine ⟨⟨by rw [← p, length_append]; omega, by rw [k, ← n, length_append]; omega⟩, fun rs => ?_⟩
  rw [RepeatShowDrop.snd, k, AllowedLeakage.Tab.anc, m, AllowedLeakage.Tab.owed, b, show u.takes = t.takes from funext fun _ => by rw [AllowedLeakage.Tab.takes, a]; rfl]; rfl
theorem one (t : AllowedLeakage.Tab) (e) : (∃ z, (lowerEv on t e).out = z :: t.out) ∧ ((∀ a n k, e ≠ .deliver a n k) → Up t (lowerEv on t e)) ∧ ((∀ p, e ≠ .reveal (.seed p)) → (lowerEv on t e).bad = t.bad) := by
  have r := @prefix_rfl; have a := @prefix_append
  cases e with
  | block _ _ _ _ _ hon ok => cases hon <;> cases ok <;> first | exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, r, r⟩, fun _ => rfl⟩ | exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, r, a ..⟩, fun _ => rfl⟩
  | absorb _ _ _ b => cases b; exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, r, r⟩, fun _ => rfl⟩; exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, a .., r⟩, fun _ => rfl⟩
  | reveal x => cases x <;> first | exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, r, r⟩, fun _ => rfl⟩ | exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, r, r⟩, fun h => absurd rfl (h _)⟩
  | credit =>
    have : ∀ (c : Prop) [Decidable c] q n k z, let u := ((if c then { t with credits := q } else t).mark n k).emit z; (∃ z, u.out = z :: t.out) ∧ Up t u ∧ u.bad = t.bad := by
      intro c _ _ _ _ _; split <;> exact ⟨⟨_, rfl⟩, ⟨rfl, r, r⟩, rfl⟩
    exact ⟨(this ..).1, fun _ => (this ..).2.1, fun _ => (this ..).2.2⟩
  | prove | agg | offer => exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, a .., r⟩, fun _ => rfl⟩
  | deliver => exact ⟨⟨_, rfl⟩, fun h => absurd rfl (h _ _ _), fun _ => rfl⟩
  | _ => exact ⟨⟨_, rfl⟩, fun _ => ⟨rfl, r, r⟩, fun _ => rfl⟩
theorem tab_snoc (x e) : tab on d (x ++ [e]) = lowerEv on (tab on d x) e := by simp [tab]
theorem out_len : ∀ l : List Ev, (tab on d l.reverse).out.length = l.length
  | [] => rfl | e :: l => by obtain ⟨z, a⟩ := (one (on := on) (tab on d l.reverse) e).1; rw [reverse_cons, tab_snoc, a, length_cons, out_len l]; rfl
theorem low_snoc {x e z} (a : (lowerEv on (tab on d x) e).out = z :: (tab on d x).out) : lower on (x ++ [e]) d = lower on x d ++ [.both z (.own (kind e))] := by
  have l := out_len (on := on) (d := d) x.reverse; rw [reverse_reverse, length_reverse] at l
  show map _ ((tab on d _).out.reverse.zip _) = _; rw [tab_snoc, a, reverse_cons, zip_append (by rw [length_reverse, l]), map_append]; rfl
theorem sent : ∀ l, still on d l = true → ∀ v rs, .send v rs ∈ l → inR (tab on d l.reverse) v = true ∧ .both (snd on (tab on d l.reverse) v rs) (.own 7) ∈ lower on l.reverse d
  | e :: l, h, v, rs, m => by
    obtain ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨⟨z, a⟩, b, c⟩ := one (on := on) (tab on d l.reverse) e
    have u := fun r => (b (by rintro _ _ _ rfl; cases k)).snd (on := on) (v := v) (c (by
      rintro _ rfl; cases m with | tail _ m => cases all_eq_true.1 k _ m)) r
    rw [reverse_cons, low_snoc a, tab_snoc]
    cases m with
    | head => cases a; exact ⟨(u k).1, (u k).2 rs ▸ mem_append_right _ (.head _)⟩
    | tail _ m => have i := sent l h v rs m; exact ⟨(u i.1).1, (u i.1).2 rs ▸ mem_append_left _ i.2⟩
theorem more (x : List Ev) : ∀ m : List Ev, (∀ e ∈ m, e = .nop ∨ ∃ v rs, e = .send v rs ∧ .both (snd on (tab on d x) v rs) (.own 7) ∈ lower on x d) →
    ∃ M o, tab on d (x ++ m.reverse) = { tab on d x with out := o } ∧ lower on (x ++ m.reverse) d = lower on x d ++ M ∧ M.length = m.length ∧ Rep (lower on x d) M []
  | [], _ => ⟨[], (tab on d x).out, by simp, by simp, rfl, nofun, nofun⟩
  | e :: m, h => by
    obtain ⟨M, o, a, b, c, r⟩ := more x m fun y u => h y (.tail _ u)
    have k : ∀ z, pl z = true → (z ∈ lower on x d ∨ z = .both .hid (.own 15) ∨ z = .hid ∨ ∃ t, z = .no t) → Rep (lower on x d) (M ++ [z]) [] := fun z p q =>
      ⟨by simpa [or_imp, forall_and, p] using r.pl, forall_mem_append.2 ⟨r.old, forall_mem_singleton.2 q⟩⟩
    rw [reverse_cons, ← append_assoc]
    rcases h e (.head _) with rfl | ⟨v, rs, rfl, s⟩
    · exact ⟨_, _, by rw [tab_snoc, a]; rfl, by rw [low_snoc rfl, b, append_assoc]; rfl, by simp [c], k _ rfl (.inr (.inl rfl))⟩
    · refine ⟨_, _, by rw [tab_snoc, a]; rfl, by rw [low_snoc (congrArg AllowedLeakage.Tab.out (send_eq ..)), b, append_assoc, a]; rfl, by simp [c], k _ ?_ (.inl s)⟩
      unfold snd pick; split; rfl; split <;> rfl
theorem still_mem : ∀ {l}, still on d l = true → ∀ e ∈ l, (∀ a b c f g, e ≠ .job a b c f g) ∧ ∀ a b, e ≠ .reveal (.note (.chg a b))
  | [], _ => nofun
  | _ :: _, h => let ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; forall_mem_cons.2 ⟨⟨(by rintro _ _ _ _ _ rfl; cases k), (by rintro _ _ rfl; cases k)⟩, still_mem h⟩
theorem shape {x a} (h : still on d x.reverse = true) (b : x.getLast?.bind Ev.blank = some a) : ∃ A M z, lower on x d = A ++ [z] ∧
    lower on (again x.dropLast ++ [a]) d = A ++ (M ++ [z]) ∧ M.length = A.length ∧ Rep A M [z] := by
  obtain rfl | ⟨x, e, rfl⟩ := eq_nil_or_concat x; cases b
  simp only [concat_eq_append, getLast?_concat, dropLast_concat, reverse_append, reverse_singleton, singleton_append, Option.bind_some] at h b ⊢
  obtain ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; have s := sent _ h; have n := still_mem h; rw [reverse_reverse] at s k
  unfold again; generalize hm : map _ x = m
  obtain ⟨M, o, p, q, l, r⟩ := more (on := on) (d := d) x m.reverse fun y u => by
    obtain ⟨e, u0, rfl⟩ := mem_map.1 (hm ▸ mem_reverse.1 u); replace u := mem_reverse.2 u0
    split; exact .inr ⟨_, _, rfl, (s _ _ u).2⟩; exact absurd rfl ((n _ u).1 _ _ _ _ _); exact absurd rfl ((n _ u).2 _ _); exact .inl rfl
  rw [reverse_reverse] at p q
  have ln : M.length = (lower on x d).length := by
    have := out_len (on := on) (d := d) x.reverse; rw [reverse_reverse] at this; simp [l, ← hm, lower, show (foldl (lowerEv on) { d } x).out.length = _ from this]
  unfold Ev.blank at b; split at b <;> cases b <;> try cases k
  rename_i i par ep vs fs hon ok; obtain ⟨rfl, k⟩ := Bool.and_eq_true_iff.1 k
  obtain ⟨z, c⟩ := (one (on := on) (tab on d x) (.block i par ep vs fs true ok)).1
  have c' : (lowerEv on (tab on d (x ++ m)) (.block i par ep vs [] true (true && ok))).out = z :: (tab on d (x ++ m)).out ∧ pl (.both z (.own 11)) = true := by
    rw [p]; generalize tab on d x = t at c k
    have k' : (vs.map fun v => (AllowedLeakage.Tab.pack { t with out := o } v).1).all (·.own.isEmpty) = true := k
    simp only [lowerEv, k, k', Bool.and_self, ite_true, Bool.true_and, AllowedLeakage.Tab.emit?, AllowedLeakage.Tab.emit, AllowedLeakage.Tab.mark] at c ⊢
    cases ok <;> cases c <;> refine ⟨rfl, ?_⟩ <;> (split; rfl; split <;> rfl)
  exact ⟨_, M, _, low_snoc c, by rw [low_snoc c'.1, q, append_assoc]; rfl, ln, by simpa [or_imp, forall_and, kind, c'.2] using r.pl, r.old⟩
theorem drop (S : Exact.Std on) (C) : Drop (fun x => still on d x.reverse) (leakOf on d) C := fun x y a b u v p q e => by
  obtain ⟨A, M, z, a1, a2, a3, a4⟩ := shape u p; obtain ⟨A', M', z', b1, b2, b3, b4⟩ := shape v q
  simp only [leakOf, leakNm, a1, a2, b1, b2] at e ⊢; exact strike S a4 b4 a3 b3 rfl e
abbrev onD : AllowedLeakage.On := fun i => onCore i || i = .ord
theorem drop_0 (d C) : Drop (fun x => still onD d x.reverse) (leakBaseD d) C := drop ⟨by decide, by decide⟩ C
end LedgerRules.Law.RepeatShowDrop
#print axioms LedgerRules.Law.RepeatShowDrop.drop_0
