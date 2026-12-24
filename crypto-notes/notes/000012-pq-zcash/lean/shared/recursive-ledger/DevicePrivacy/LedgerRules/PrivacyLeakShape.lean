import DevicePrivacy.LedgerRules.PrivacyStrangerPublic
import LedgerRules.IsoToDocuments
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The leak shape, entry by entry, and what an isomorphism of two shapes says of events at equal places. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.Priv.TallyMatch
section
variable (C : List Role) (x : List Ev)
def shOrd (r : Nat) : List Nat := (x.findSome? fun | .join r' _ _ o _ => if r == r' then some o else none | _ => none).getD []
def shHk (r i : Nat) : Doc Nat := .n ((x.findSome? fun | .plan r' _ _ _ _ _ _ _ _ _ _ h .. => if r == r' then h[i]? else none | _ => none).getD 0 : Nat)
def shPlan (r : Nat) := x.findSome? fun
  | .plan r' _ _ i o pub cap chg _ len e .. => if r == r' then some (i, o, pub, cap, chg, len, e, shOrd x r) else none | _ => none
def keyN (a : Acct) : Nat := 3 * ((a.1 + a.2) * (a.1 + a.2 + 1) + 2 * a.2) + 1
def shKey : Option Acct → Doc Nat | some a => .w (keyN a) | none => .nil
def packD (r fee an : Nat) : List (Acct × NRef) × List (Option Acct × Nat × Nat) × Int × Nat × Option Acct × Nat × Ext × List Nat → Doc Nat
  | (i, o, pub, cap, chg, len, e, pm) => .list [.w (3 * r), .n (i.length + o.length), .n pub,
    .n fee, .n len, .n e.coin, .n e.till, .n an, .list ((o.zipIdx.filter (·.1.1.isNone)).map fun y =>
      .list [shHk x r y.2, .n y.1.2.1, .n (pm.idxOf (i.length + y.2))]), if chg.isNone then .list [shHk x r o.length, .n cap] else .nil]
def shPack (v : Nat) : Doc Nat := (x.findSome? fun
  | .prove v' r fee _ an .. => if v == v' then (shPlan x r).map (packD x r fee an) else none | _ => none).getD (.w (3 * v + 2))
def shOut (r i : Nat) : Doc Nat := ((shPlan x r).bind fun p => p.2.1[i]?.map fun y =>
  .list [shKey y.1, shHk x r i, .n y.2.1, .n (p.2.2.2.2.2.2.2.idxOf (p.1.length + i))]).getD .nil
def shRoles (to : List Role) : Doc Nat := .list ((to.filter C.contains).map Role.doc)
def shEnt : Ev → Doc Nat
  | .send v to => if to.any C.contains then .cons (.n 1) (.cons (shRoles C to) (shPack x v)) else .nil
  | .block _ par _ vs fs hon _ => .cons (.n 2) (.cons (.bag (fs.filterMap fun f => f.plan.map fun r => .w (3 * r)))
      (if hon then .cons (.n par) (.list (vs.map (shPack x))) else .nil))
  | .credit _ (.got k) _ _ => .cons (.n 3) (.n k)
  | .offer v _ => .cons (.n 4) (.w (3 * v + 2))
  | .deliver a _ _ => .cons (.n 5) (.w (keyN a))
  | .reveal (.pk a) => .cons (.n 6) (.w (keyN a))
  | .reveal (.note (.got k)) => .cons (.n 7) (.n k)
  | .reveal (.note (.out r i)) => .cons (.n 7) (.cons (.w (3 * r)) (shOut x r i))
  | .ask _ _ _ _ pol to _ => if to.any C.contains then .cons (.n 8) (.list [shRoles C to, .n pol.lo, .n pol.hi, .n pol.sess]) else .nil
  | .agg v _ tip op args _ => .cons (.n 9) (.list [.w (3 * v + 2), match op with | .merge => .n 0 | .cut => .n 1 | .lift d => .list [.n tip, .n d],
      .list (args.map (shPack x))])
  | _ => .nil
/-- the shape: one row for each event of the trace, as the coalition with the chain sees it: what it does, to which packs, and for a lift its tip and depth -/
def shapeM : Leak := fun C x => .list (x.map (shEnt (.chain :: C) x))
def noAgg : Bool := x.all fun | .agg .. => false | _ => true
theorem shape_eq (h : noAgg x = true) : shape C x = shapeM C x := by
  unfold shape; refine congrArg _ (List.map_congr_left fun e m => ?_)
  cases e with
  | agg => exact nomatch List.all_eq_true.1 h _ m
  | send v to => simp only [shEnt]; split <;> rfl
  | ask _ _ _ _ _ to => simp only [shEnt]; split <;> rfl
  | credit _ n => cases n <;> rfl
  | reveal y => cases y with | note n => cases n <;> rfl | _ => rfl
  | _ => rfl
end
theorem keyN_inj {a b : Acct} (e : keyN a = keyN b) : a = b := by
  obtain ⟨p, j⟩ := a; obtain ⟨q, i⟩ := b
  have key : ∀ s t j i : Nat, j ≤ s → s < t → s * (s + 1) + 2 * j ≠ t * (t + 1) + 2 * i := fun s t j i a b e => by
    have := Nat.mul_le_mul b (Nat.succ_le_succ b); simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add] at this e; omega
  have e : (p + j) * (p + j + 1) + 2 * j = (q + i) * (q + i + 1) + 2 * i := by simp only [keyN] at e; omega
  rcases Nat.lt_trichotomy (p + j) (q + i) with h | h | h
  · exact absurd e (key _ _ _ _ (by omega) h)
  · rw [h] at e; exact Prod.ext (by show p = q; omega) (by show j = i; omega)
  · exact absurd e.symm (key _ _ _ _ (by omega) h)
variable {π : Nat → Nat → Prop}
theorem dm_cons {a b a' b' : Doc Nat} : DM π (.cons a b) (.cons a' b') ↔ DM π a a' ∧ DM π b b' :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩
theorem dm_n {a b} : DM π (.n a) (.n b) ↔ a = b := ⟨fun h => by cases h; rfl, fun h => h ▸ .n _⟩
theorem dm_w {a b} : DM π (.w a) (.w b) ↔ π a b := ⟨fun h => by cases h; assumption, .w⟩
theorem dm_map {α β} {f : α → Doc Nat} {g : β → Doc Nat} : ∀ {l : List α} {l' : List β}, DM π (.list (l.map f)) (.list (l'.map g)) →
    l.length = l'.length ∧ ∀ (k : Nat) a, l[k]? = some a → ∃ b, l'[k]? = some b ∧ DM π (f a) (g b)
  | [], [], _ => ⟨rfl, nofun⟩
  | [], _ :: _, h => nomatch h | _ :: _, [], h => nomatch h
  | a :: l, b :: l', h => by
    obtain ⟨u, v⟩ := dm_cons.1 h; obtain ⟨s, t⟩ := dm_map v
    refine ⟨congrArg (· + 1) s, fun k c m => ?_⟩
    cases k with
    | zero => cases m; exact ⟨b, rfl, u⟩
    | succ k => exact t k c m
theorem dm_roles {C to to'} (h : DM π (shRoles C to) (shRoles C to')) : to.filter C.contains = to'.filter C.contains := by
  obtain ⟨s, t⟩ := dm_map h
  refine List.ext_getElem? fun k => ?_
  cases e : (to.filter C.contains)[k]? with
  | none => exact (List.getElem?_eq_none (s ▸ List.getElem?_eq_none_iff.1 e)).symm
  | some a =>
    obtain ⟨b, e', d⟩ := t k a e
    rw [e']; cases a <;> cases b <;> simp [Role.doc, Doc.tup, Doc.list, dm_cons, dm_n, Int.natCast_inj] at d ⊢ <;> exact d.1
/-- events whose shape is empty -/
def Quiet (C : List Role) : Ev → Prop
  | .send _ to | .ask _ _ _ _ _ to _ => to.any C.contains = false
  | .agg .. | .block .. | .credit _ (.got _) .. | .offer .. | .deliver .. | .reveal (.pk _) | .reveal (.note (.got _)) | .reveal (.note (.out ..)) => False
  | _ => True
inductive EvM (π : Nat → Nat → Prop) (C : List Role) (x x' : List Ev) : Ev → Ev → Prop
  | quiet {e e'} : Quiet C e → Quiet C e' → EvM π C x x' e e'
  | send {v to v' to'} : to.any C.contains = true → to'.any C.contains = true → to.filter C.contains = to'.filter C.contains →
      DM π (shPack x v) (shPack x' v') → EvM π C x x' (.send v to) (.send v' to')
  | mine {b par e vs fs ok b' e' vs' fs' ok'} : DM π (.list (vs.map (shPack x))) (.list (vs'.map (shPack x'))) →
      EvM π C x x' (.block b par e vs fs true ok) (.block b' par e' vs' fs' true ok')
  | forge {b par e vs fs ok b' par' e' vs' fs' ok'} : EvM π C x x' (.block b par e vs fs false ok) (.block b' par' e' vs' fs' false ok')
  | credit {a i t ok a' t' ok'} : EvM π C x x' (.credit a (.got i) t ok) (.credit a' (.got i) t' ok')
  | offer {v l v' l'} : π (3 * v + 2) (3 * v' + 2) → EvM π C x x' (.offer v l) (.offer v' l')
  | deliver {a n t a' n' t'} : EvM π C x x' (.deliver a n t) (.deliver a' n' t')
  | pk {a a'} : π (keyN a) (keyN a') → EvM π C x x' (.reveal (.pk a)) (.reveal (.pk a'))
  | got {i} : EvM π C x x' (.reveal (.note (.got i))) (.reveal (.note (.got i)))
  | out {r i r' i'} : π (3 * r) (3 * r') → DM π (shOut x r i) (shOut x' r' i') →
      EvM π C x x' (.reveal (.note (.out r i))) (.reveal (.note (.out r' i')))
  | ask {s a t n pol to ok s' a' t' n' pol' to' ok'} : to.any C.contains = true → to'.any C.contains = true →
      to.filter C.contains = to'.filter C.contains → pol.lo = pol'.lo → pol.hi = pol'.hi →
      EvM π C x x' (.ask s a t n pol to ok) (.ask s' a' t' n' pol' to' ok')
  | agg {v a t op l ok v' a' t' l' ok'} : π (3 * v + 2) (3 * v' + 2) → (∀ d, op = .lift d → t = t') →
      DM π (.list (l.map (shPack x))) (.list (l'.map (shPack x'))) → EvM π C x x' (.agg v a t op l ok) (.agg v' a' t' op l' ok')
theorem quiet_or (C x e) : (Quiet C e ∧ shEnt C x e = .nil) ∨ ∃ k d, shEnt C x e = .cons (.n k) d ∧ match e with
    | .send _ to => k = 1 ∧ to.any C.contains = true | .block .. => k = 2 | .credit _ (.got _) .. => k = 3 | .offer .. => k = 4
    | .deliver .. => k = 5 | .reveal (.pk _) => k = 6 | .reveal (.note (.got _)) | .reveal (.note (.out ..)) => k = 7
    | .ask _ _ _ _ _ to _ => k = 8 ∧ to.any C.contains = true | .agg .. => k = 9 | _ => False := by
  cases e with
  | send v to => cases h : to.any C.contains; exact .inl ⟨h, by simp [shEnt, h]⟩; exact .inr ⟨_, _, by simp only [shEnt, h]; rfl, rfl, h⟩
  | ask _ _ _ _ _ to => cases h : to.any C.contains; exact .inl ⟨h, by simp [shEnt, h]⟩; exact .inr ⟨_, _, by simp only [shEnt, h]; rfl, rfl, h⟩
  | credit _ n => cases n <;> first | exact .inl ⟨trivial, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩
  | reveal y => cases y with
    | note n => cases n <;> first | exact .inl ⟨trivial, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩
    | _ => first | exact .inl ⟨trivial, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩
  | _ => first | exact .inl ⟨trivial, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩
theorem evM_of {C x x' e e'} (h : DM π (shEnt C x e) (shEnt C x' e')) : EvM π C x x' e e' := by
  rcases quiet_or C x e with ⟨a, b⟩ | ⟨k, d, a, b⟩ <;> rcases quiet_or C x' e' with ⟨a', b'⟩ | ⟨k', d', a', b'⟩
  · exact .quiet a a'
  · rw [b, a'] at h; cases h
  · rw [a, b'] at h; cases h
  have ek : k = k' := by rw [a, a'] at h; exact dm_n.1 (dm_cons.1 h).1
  subst ek
  split at b <;> split at b' <;> try (exfalso; omega)
  · simp only [shEnt, b.2, b'.2, ite_true, dm_cons] at h; exact .send b.2 b'.2 (dm_roles h.2.1) h.2.2
  · rename_i hon _ _ _ _ _ _ _ hon' _
    have := (dm_cons.1 (dm_cons.1 h).2).2
    cases hon <;> cases hon'
    · exact .forge
    · cases this
    · cases this
    · obtain ⟨u, v⟩ := dm_cons.1 this; cases Int.natCast_inj.1 (dm_n.1 u); exact .mine v
  · cases Int.natCast_inj.1 (dm_n.1 (dm_cons.1 h).2); exact .credit
  · exact .offer (dm_w.1 (dm_cons.1 h).2)
  · exact .deliver
  · exact .pk (dm_w.1 (dm_cons.1 h).2)
  · cases Int.natCast_inj.1 (dm_n.1 (dm_cons.1 h).2); exact .got
  · exact nomatch (dm_cons.1 h).2
  · exact nomatch (dm_cons.1 h).2
  · obtain ⟨u, v⟩ := dm_cons.1 (dm_cons.1 h).2; exact .out (dm_w.1 u) v
  · simp only [shEnt, b.2, b'.2, ite_true, dm_cons, Doc.list, dm_n, Int.natCast_inj] at h
    exact .ask b.2 b'.2 (dm_roles h.2.1) h.2.2.1 h.2.2.2.1
  · rename_i op _ _ _ _ _ _ op' _ _
    obtain ⟨u, v⟩ := dm_cons.1 (dm_cons.1 h).2; obtain ⟨v, w⟩ := dm_cons.1 v
    cases op <;> cases op' <;> simp only [Doc.list, dm_cons, dm_n, Int.natCast_inj] at v <;> try (cases v; done)
    · cases v.2.1; exact .agg (dm_w.1 u) (fun _ _ => v.1) (dm_cons.1 w).1
    all_goals exact .agg (dm_w.1 u) nofun (dm_cons.1 w).1
theorem ent_down {C x x' e e'} (h : DM π (shEnt (.chain :: C) x e) (shEnt (.chain :: C) x' e')) : DM π (shEnt C x e) (shEnt C x' e') := by
  have f : ∀ t : List Role, t.filter C.contains = (t.filter (Role.chain :: C).contains).filter C.contains := fun t => by
    rw [List.filter_filter]; exact List.filter_congr fun r _ => by cases z : C.contains r <;> simp_all
  have g : ∀ {t t' : List Role}, t.filter (Role.chain :: C).contains = t'.filter (Role.chain :: C).contains →
      t.any C.contains = t'.any C.contains ∧ DM π (shRoles C t) (shRoles C t') := fun {t t'} q => by
    have q : t.filter C.contains = t'.filter C.contains := by rw [f t, f t', q]
    have a : ∀ t : List Role, t.any C.contains = !(t.filter C.contains).isEmpty := fun t => by induction t <;> simp_all [List.filter_cons] <;> split <;> simp_all
    refine ⟨by rw [a, a, q], ?_⟩
    rw [shRoles, shRoles, q]; generalize List.filter _ _ = l
    induction l with | nil => exact .nil | cons r _ i => exact .cons (by cases r <;> repeat constructor) i
  have n : ∀ {x e}, Quiet (.chain :: C) e → shEnt C x e = .nil := fun {x e} q => by
    have z : ∀ {t : List Role}, t.any (Role.chain :: C).contains = false → t.any C.contains = false := fun q => (g (t' := []) (List.filter_eq_nil_iff.2 (List.any_eq_false.1 q))).1
    rcases quiet_or C x e with a | ⟨_, _, _, b⟩; exact a.2
    split at b <;> first | exact q.elim | exact nomatch (z q).symm.trans b.2 | exact b.elim
  cases evM_of h with
  | quiet a b => rw [n a, n b]; exact .nil
  | send a b q d => simp only [shEnt, (g q).1]; split; exact .cons (.n _) (.cons (g q).2 d); exact .nil
  | ask a b q =>
    simp only [shEnt, a, b, ite_true, (g q).1] at h ⊢; split
    · exact .cons (.n _) (.cons (g q).2 (dm_cons.1 (dm_cons.1 h).2).2)
    · exact .nil
  | _ => exact h
theorem shape_inv {C x x'} (h : LeakEq (shapeM C x) (shapeM C x')) : ∃ π, Bij π ∧ x.length = x'.length ∧
    ∀ (k : Nat) e e', x[k]? = some e → x'[k]? = some e' → DM π (shEnt C x e) (shEnt C x' e') := by
  obtain ⟨π, b, m⟩ := dm_iso h
  obtain ⟨s, t⟩ := dm_map m
  exact ⟨π, b, s, fun k e e' u v => let ⟨_, w, d⟩ := t k e u; ent_down (Option.some.inj (w.symm.trans v) ▸ d)⟩
end DevicePrivacy.LedgerRules.Criterion
