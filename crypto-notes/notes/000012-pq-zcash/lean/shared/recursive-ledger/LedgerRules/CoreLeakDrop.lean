import LedgerRules.TargetLeakDrop
import LedgerRules.CoreLeak
/-! Drop for the recursive design's own leak. -/
namespace LedgerRules.Law.OwnLeakDrop
open LedgerRules.AllowedLeakage LedgerRules.Priv LedgerRules.Priv.TallyMatch LedgerRules.Exact LedgerRules.Exact.LeakUnfold LedgerRules.Law.RepeatShowDrop List
variable (g : CoreLeakView.Dial)
def snd (s : CoreLeakView.S) (v : Nat) (rs : List Role) : LEv × CoreLeakView.Ex := if (s.t.pack v).2 = 0 then (.both (.send rs (CoreLeakView.shownPack g s v)) (CoreLeakView.owed s (s.t.pack v).1.forms), .nil) else (.no rs, .why 2)
def inR (s : CoreLeakView.S) (v : Nat) : Bool := v < s.t.packs.length && v < s.anc.length
/-- newest event first. No delivery, offer or shown change; no seed shown after a send; blocks are honest, of honest packs -/
def still : List Ev → Bool
  | [] => true
  | e :: l => still l && match e with
    | .deliver .. | .offer .. | .reveal (.note (.chg ..)) | .join _ _ (_ + 1) .. => false
    | .reveal (.seed _) => l.all fun | .send .. => false | _ => true
    | .send v _ => inR (CoreLeakView.run g l.reverse) v
    | .block _ _ _ vs _ hon _ => hon && (vs.map fun v => ((CoreLeakView.run g l.reverse).t.pack v).1).all (·.own.isEmpty)
    | _ => true
variable {g}
theorem send_eq (s : CoreLeakView.S) (v rs) : CoreLeakView.lowerEv g s (.send v rs) = CoreLeakView.put s (snd g s v rs).1 (snd g s v rs).2 := by
  simp only [CoreLeakView.lowerEv, CoreLeakView.put?, snd]; split <;> rfl
def One (s u : CoreLeakView.S) : Prop := (∃ z y, u.t.out = z :: s.t.out ∧ u.ex = y :: s.ex) ∧ s.t.packs <+: u.t.packs ∧ s.anc <+: u.anc
theorem one (s : CoreLeakView.S) (e) : One s (CoreLeakView.lowerEv g s e) ∧ ((∀ p, e ≠ .reveal (.seed p)) → (CoreLeakView.lowerEv g s e).t.bad = s.t.bad) := by
  have r := @prefix_rfl; have a := @prefix_append
  have q : ∀ (u : CoreLeakView.S) k x n y o, u.t.out = s.t.out → u.ex = s.ex → u.t.packs = s.t.packs → u.anc = s.anc → u.t.bad = s.t.bad → One s (CoreLeakView.put? u k x n y o) ∧ (CoreLeakView.put? u k x n y o).t.bad = s.t.bad :=
    fun u k x n y o a b c d e => by unfold CoreLeakView.put?; split <;> exact ⟨⟨⟨_, _, congrArg _ a, congrArg _ b⟩, c ▸ r, d ▸ r⟩, e⟩
  cases e with
  | block _ _ _ _ _ hon ok => cases hon <;> cases ok <;> first | exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, fun _ => rfl⟩ | exact (q _ _ _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)).imp_right fun h _ => h
  | absorb _ _ _ b => cases b; exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, fun _ => rfl⟩; exact ⟨⟨⟨_, _, rfl, rfl⟩, a .., a ..⟩, fun _ => rfl⟩
  | reveal x => cases x <;> first | exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, fun _ => rfl⟩ | exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, fun h => absurd rfl (h _)⟩ | exact (q _ _ _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)).imp_right fun h _ => h
  | credit =>
    have : ∀ (c : Prop) [Decidable c] w z y o, let u := CoreLeakView.put (if c then { s with t.credits := w } else s) z y o; One s u ∧ u.t.bad = s.t.bad := by
      intro c _ _ _ _ _; split <;> exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, rfl⟩
    exact (this ..).imp_right fun h _ => h
  | prove | agg | offer => exact ⟨⟨⟨_, _, rfl, rfl⟩, a .., a ..⟩, fun _ => rfl⟩
  | job => simp only [CoreLeakView.lowerEv]; split; exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, fun _ => rfl⟩; exact (q _ _ _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)).imp_right fun h _ => h
  | press | send | ask => exact (q _ _ _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)).imp_right fun h _ => h
  | _ => exact ⟨⟨⟨_, _, rfl, rfl⟩, r, r⟩, fun _ => rfl⟩
theorem One.snd {s u v} (h : One s u) (b : u.t.bad = s.t.bad) (r : inR s v = true) : inR u v = true ∧ ∀ rs, snd g u v rs = snd g s v rs := by
  simp only [inR, Bool.and_eq_true, decide_eq_true_eq] at r ⊢
  obtain ⟨_, ⟨x, p⟩, y, n⟩ := h
  have k : u.t.pack v = s.t.pack v := by rw [AllowedLeakage.Tab.pack, ← p, getElem?_append_left r.1]; rfl
  have m : u.anc.getD v [] = s.anc.getD v [] := by rw [getD_eq_getElem?_getD, ← n, getElem?_append_left r.2, ← getD_eq_getElem?_getD]
  refine ⟨⟨by rw [← p, length_append]; omega, by rw [← n, length_append]; omega⟩, fun rs => ?_⟩
  rw [OwnLeakDrop.snd, CoreLeakView.shownPack, CoreLeakView.ents, k, m, CoreLeakView.owed, AllowedLeakage.Tab.owed, b]; rfl
theorem run_snoc (x e) : CoreLeakView.run g (x ++ [e]) = CoreLeakView.lowerEv g (CoreLeakView.run g x) e := by simp [CoreLeakView.run]
theorem lens : ∀ l : List Ev, (CoreLeakView.run g l.reverse).t.out.length = l.length ∧ (CoreLeakView.run g l.reverse).ex.length = l.length
  | [] => ⟨rfl, rfl⟩ | e :: l => by
    obtain ⟨_, _, a, b⟩ := (one (g := g) (CoreLeakView.run g l.reverse) e).1.1; rw [reverse_cons, run_snoc, a, b]; exact (lens l).imp (congrArg (· + 1)) (congrArg (· + 1))
theorem sent : ∀ l, still g l = true → ∀ v rs, .send v rs ∈ l → inR (CoreLeakView.run g l.reverse) v = true ∧ (snd g (CoreLeakView.run g l.reverse) v rs).1 ∈ (CoreLeakView.run g l.reverse).t.out
  | e :: l, h, v, rs, m => by
    obtain ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨b, c⟩ := one (g := g) (CoreLeakView.run g l.reverse) e
    have u := fun r => b.snd (g := g) (v := v) (c (by rintro _ rfl; cases m with | tail _ m => cases all_eq_true.1 k _ m)) r
    rw [reverse_cons, run_snoc]
    cases m with
    | head => exact ⟨(u k).1, by rw [(u k).2, send_eq]; exact .head _⟩
    | tail _ m => have i := sent l h v rs m; obtain ⟨_, _, a, _⟩ := b.1; exact ⟨(u i.1).1, by rw [(u i.1).2, a]; exact .tail _ i.2⟩
def mute : CoreLeakView.Ex → Bool | .nil | .why _ => true | _ => false
def up (s : CoreLeakView.S) (M : List (LEv × CoreLeakView.Ex)) (o : List (Option Bool)) : CoreLeakView.S := { s with t.out := M.map (·.1) ++ s.t.out, ex := M.map (·.2) ++ s.ex, ok := o }
theorem more (x : List Ev) : ∀ m : List Ev, (∀ e ∈ m, e = .nop ∨ (∃ r t, e = .part r t) ∨ ∃ v rs, e = .send v rs ∧ (snd g (CoreLeakView.run g x) v rs).1 ∈ (CoreLeakView.run g x).t.out) →
    ∃ M o, CoreLeakView.run g (x ++ m.reverse) = up (CoreLeakView.run g x) M o ∧ M.length = m.length ∧ ∀ y ∈ M, mute y.2 = true ∧ pl y.1 = true ∧ (y.1 ∈ (CoreLeakView.run g x).t.out ∨ y.1 = .hid ∨ ∃ t, y.1 = .no t)
  | [], _ => ⟨[], _, by rw [reverse_nil, append_nil]; rfl, rfl, nofun⟩
  | e :: m, h => by
    obtain ⟨M, o, a, c, r⟩ := more x m fun y u => h y (.tail _ u)
    rw [reverse_cons, ← append_assoc, run_snoc, a]
    rcases h e (.head _) with rfl | ⟨_, t, rfl⟩ | ⟨v, rs, rfl, s⟩
    · exact ⟨(.hid, .nil) :: M, _, rfl, congrArg (· + 1) c, forall_mem_cons.2 ⟨⟨rfl, rfl, .inr (.inl rfl)⟩, r⟩⟩
    · exact ⟨(.no t, .nil) :: M, _, rfl, congrArg (· + 1) c, forall_mem_cons.2 ⟨⟨rfl, rfl, .inr (.inr ⟨_, rfl⟩)⟩, r⟩⟩
    · refine ⟨snd g (CoreLeakView.run g x) v rs :: M, _, send_eq .., congrArg (· + 1) c, forall_mem_cons.2 ⟨⟨?_, ?_, .inl s⟩, r⟩⟩ <;> unfold snd <;> split <;> rfl
theorem still_mem : ∀ {l}, still g l = true → ∀ e ∈ l, ∀ a b, e ≠ .reveal (.note (.chg a b))
  | [], _ => nofun
  | _ :: _, h => let ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; forall_mem_cons.2 ⟨(by rintro _ _ rfl; cases k), still_mem h⟩
theorem shape {x a} (h : still g x.reverse = true) (b : x.getLast?.bind Ev.blank = some a) : ∃ s M z o o', CoreLeakView.run g x = up s [z] o ∧ CoreLeakView.run g (again x.dropLast ++ [a]) = up s (z :: M) o' ∧
    M.length = s.t.out.length ∧ s.ex.length = s.t.out.length ∧ pl z.1 = true ∧ ∀ y ∈ M, mute y.2 = true ∧ pl y.1 = true ∧ (y.1 ∈ s.t.out ∨ y.1 = .hid ∨ ∃ t, y.1 = .no t) := by
  obtain rfl | ⟨x, e, rfl⟩ := eq_nil_or_concat x; cases b
  simp only [concat_eq_append, getLast?_concat, dropLast_concat, reverse_append, reverse_singleton, singleton_append, Option.bind_some] at h b ⊢
  obtain ⟨h, k⟩ := Bool.and_eq_true_iff.1 h; have s := sent _ h; have n := still_mem h; have ln := lens (g := g) x.reverse; rw [reverse_reverse] at s k ln
  unfold again; generalize hm : map _ x = m
  obtain ⟨M, o, p, l, r⟩ := more (g := g) x m.reverse fun y u => by
    obtain ⟨e, u0, rfl⟩ := mem_map.1 (hm ▸ mem_reverse.1 u); replace u := mem_reverse.2 u0
    split; exact .inr (.inr ⟨_, _, rfl, (s _ _ u).2⟩); exact .inr (.inl ⟨_, _, rfl⟩); exact absurd rfl (n _ u _ _); exact .inl rfl
  rw [reverse_reverse] at p
  replace l : M.length = (CoreLeakView.run g x).t.out.length := by simp [l, ← hm, ln.1]
  replace ln := ln.2.trans ln.1.symm
  unfold Ev.blank at b; split at b <;> cases b <;> try cases k
  rename_i i par ep vs fs hon ok; obtain ⟨rfl, k⟩ := Bool.and_eq_true_iff.1 k
  rw [run_snoc, run_snoc, p]; generalize CoreLeakView.run g x = t at k l ln r
  have k' : (vs.map fun v => ((up t M o).t.pack v).1).all (·.own.isEmpty) = true := k
  have q : ∀ u c y n w, CoreLeakView.put? u c y n .nil w = up u [if n = 0 then (y, .nil) else (.no y.to, .why c)] (w :: u.ok) := fun u c y n w => by unfold CoreLeakView.put?; split <;> rfl
  simp only [CoreLeakView.lowerEv, k, k', Bool.and_self, ite_true, Bool.true_and, q]
  cases ok <;> refine ⟨_, M, _, _, _, rfl, rfl, l, ln, ?_, r⟩ <;> split <;> rfl
theorem std : Exact.Std (CoreLeakView.on g) := ⟨fun i m => by simp [CoreLeakView.on, onCore, m], by simp [CoreLeakView.on]; decide⟩
theorem del_list {α} (m r : List (Doc α)) : ∀ a : List (Doc α), del a.length m.length (.list (a ++ (m ++ r))) = .list (a ++ r)
  | [] => by induction m with | nil => simp only [length_nil, nil_append]; unfold del; rfl | cons _ _ i => exact i
  | x :: a => congrArg (Doc.cons x) (del_list m r a)
theorem ex_ok (s C v) : proper (CoreLeakView.extras g s C v) = true ∧ ∀ y ∈ (CoreLeakView.extras g s C v).words, isF y = false := by
  unfold CoreLeakView.extras
  refine ⟨?_, fun y m => ?_⟩
  · simp only [proper, proper_bag, proper_list, all_map, Bool.and_eq_true, all_eq_true, Function.comp]
    refine ⟨fun _ _ => proper_ws _, fun e _ => ?_⟩
    generalize (if seen C e.1 = true then e.2 else CoreLeakView.Ex.nil) = e
    cases e <;> simp [proper, apply_ite proper]
  · rcases mem_append.1 m with m | m <;> obtain ⟨_, u, m⟩ := LedgerRules.Law.wl.1 m <;> obtain ⟨e, _, rfl⟩ := mem_map.1 u
    · simp [Doc.ws, Doc.list, Doc.words] at m; rcases m with rfl | rfl <;> rfl
    · cases e <;> simp [Doc.list, Doc.words, apply_ite Doc.words, LedgerRules.Law.wws] at m
      · obtain ⟨_, rfl⟩ := m; rfl
      · rcases m with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
theorem parts {x a} (C) (h : still g x.reverse = true) (b : x.getLast?.bind Ev.blank = some a) : ∃ A M r e p q w, Rep A M r ∧ M.length = A.length ∧ r.length = 2 ∧ p.length = A.length ∧ q.length = A.length ∧
    CoreLeakView.leakNm g C x = .cons (leakN (CoreLeakView.on g) (.chain :: C) (A ++ r)) (.cons e (.list (p ++ w))) ∧
    CoreLeakView.leakNm g C (again x.dropLast ++ [a]) = .cons (leakN (CoreLeakView.on g) (.chain :: C) (A ++ (M ++ r))) (.cons e (.list (p ++ (q ++ w)))) := by
  obtain ⟨s, M, z, o, o', a1, a2, l, ln, pz, r⟩ := shape h b
  have rp : ∀ n, (∀ y ∈ n, pl y = true) → Rep s.t.out.reverse (M.map (·.1)).reverse (z.1 :: n) := fun n k =>
    ⟨forall_mem_append.2 ⟨fun y m => let ⟨c, u, e⟩ := mem_map.1 (mem_reverse.1 m); e ▸ (r c u).2.1, forall_mem_cons.2 ⟨pz, k⟩⟩,
     fun y m => let ⟨c, u, e⟩ := mem_map.1 (mem_reverse.1 m); e ▸ (r c u).2.2.imp mem_reverse.2 .inr⟩
  unfold CoreLeakView.leakNm; rw [a1, a2]; generalize Role.chain :: C = C; dsimp only
  obtain ⟨n, b1, b2⟩ : ∃ n, CoreLeakView.lower g (up s [z] o) C = s.t.out.reverse ++ [z.1, .notes n] ∧ CoreLeakView.lower g (up s (z :: M) o') C = s.t.out.reverse ++ ((M.map (·.1)).reverse ++ [z.1, .notes n]) := by
    have k := fun y => (rp [] nofun).has (C := C) (std (g := g)) (y := y)
    simp only [CoreLeakView.lower, up, map_cons, map_nil, reverse_append, reverse_cons, nil_append, append_assoc, cons_append, k (.rcm _) rfl, k (.pad _) rfl, k (.key ..) rfl, k (.party _) rfl]
    exact ⟨_, rfl, rfl⟩
  have R := rp [.notes n] (forall_mem_singleton.2 rfl); have k := fun y => R.has (C := C) (std (g := g)) (y := y)
  rw [b1, b2]; refine ⟨_, _, _, ?_, ?_, ?_, ?_, R, by simp [l], rfl, ?_, ?_, ?_, ?_⟩; rotate_right 2
  · simp only [CoreLeakView.extras, up, map_cons, map_nil, cons_append, nil_append, zip_cons_cons, reverse_cons, map_append, filterMap_append, all_map, Function.comp_def]; rfl
  · have mu : ∀ F : CoreLeakView.Ex → Option Nat, F .nil = none → (∀ c, F (.why c) = none) → (((M.map (·.1)).zip (M.map (·.2))).reverse.map fun y => if seen C y.1 then y.2 else .nil).filterMap F = [] := fun F u v =>
      filterMap_eq_nil_iff.2 fun y m => by
        obtain ⟨c, w, rfl⟩ := mem_map.1 m; obtain ⟨e, w, q⟩ := mem_map.1 (of_mem_zip (mem_reverse.1 w)).2; have := (r e w).1
        split; rw [← q]; generalize e.2 = e at this; cases e <;> first | exact u | exact v _ | cases this
        exact u
    simp only [CoreLeakView.extras, up, map_cons, map_nil, cons_append, zip_cons_cons, reverse_cons, zip_append (show (M.map (·.1)).length = (M.map (·.2)).length by simp), reverse_append, map_append, filterMap_append,
      append_assoc, all_map, Function.comp_def, k (.rcm _) rfl, k (.clW _) rfl, k (.memo ..) rfl, k (.party _) rfl]
    rw [mu _ rfl fun _ => rfl]; rfl
  · simp [ln]
  · simp [l]
theorem drop_K (g C) : Drop (fun x => still g x.reverse) (leakK g) C := fun x y a b u v p q e => by
  have e1 := ex_ok (g := g) (CoreLeakView.run g x) (.chain :: C) (leakN (CoreLeakView.on g) (.chain :: C) (CoreLeakView.lower g (CoreLeakView.run g x) (.chain :: C))).words
  have e2 := ex_ok (g := g) (CoreLeakView.run g y) (.chain :: C) (leakN (CoreLeakView.on g) (.chain :: C) (CoreLeakView.lower g (CoreLeakView.run g y) (.chain :: C))).words
  obtain ⟨A, M, r, c, i, j, w, R, l1, l2, l3, l4, a1, a2⟩ := parts C u p; obtain ⟨A', M', r', c', i', j', w', R', m1, m2, m3, m4, b1, b2⟩ := parts C v q
  rw [(Doc.cons.inj a1).2] at e1; rw [(Doc.cons.inj b1).2] at e2
  simp only [leakK, a1, a2, b1, b2] at e ⊢
  obtain ⟨π, B, e⟩ := dm_number e
  have .cons h (.cons h1 h2) := e
  obtain ⟨la, pr, ρ, B', s, d⟩ := strike0 std R R' l1 m1 (m2.trans l2.symm) B h
  have h3 := dm_del h2 i.length j.length; rw [del_list, show i.length = i'.length by omega, show j.length = j'.length by omega, del_list] at h3
  exact same_of_bij B' (dq_of_dm (.cons d ((DM.cons h1 h3).mono fun a m b n => s a b (e1.2 a m) (e2.2 b n))) (Bool.and_eq_true_iff.2 ⟨pr _, e1.1⟩) (Bool.and_eq_true_iff.2 ⟨pr _, e2.1⟩))
end LedgerRules.Law.OwnLeakDrop
#print axioms LedgerRules.Law.OwnLeakDrop.drop_K
