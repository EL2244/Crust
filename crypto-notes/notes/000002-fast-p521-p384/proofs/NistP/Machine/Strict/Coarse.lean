import NistP.Machine.Strict.OrderCheck
import Batteries.Tactic.Init
import Batteries.Data.List.Basic
/-! # What the check passes knowing less, it passes knowing more -/
namespace Isa.Strict
open Isa.Core X86

def LeV (a b : V) : Prop := a = b ∨ b = .junk ∨ b = .same ∧ a ≠ .junk
def LeC (a b : Cell) : Prop := a = b ∨ b = .junk ∨ b = .same ∧ a.firm = true

theorem LeV.c {a w} (h : LeV a (.c w)) : a = .c w := by simpa [LeV] using h
theorem LeV.p {a b o} (h : LeV a (.p b o)) : a = .p b o := by simpa [LeV] using h
theorem LeV.solid {a b} (h : LeV a b) (k : b.isJunk = false) : a.isJunk = false := by
  rcases h with rfl | rfl | ⟨rfl, h⟩
  exacts [k, (nomatch k), by cases a <;> simp_all [V.isJunk]]
theorem LeV.same {a : V} (h : a.isJunk = false) : LeV a .same := .inr (.inr ⟨rfl, fun e => by subst e; cases h⟩)
theorem LeV.trans {a b c} (h : LeV a b) (k : LeV b c) : LeV a c := by
  rcases k with rfl | rfl | ⟨rfl, k⟩
  exacts [h, .inr (.inl rfl), .same (h.solid (by cases b <;> simp_all [V.isJunk]))]
theorem LeC.firm {a b} (h : LeC a b) (k : b.firm = true) : a.firm = true := by
  rcases h with rfl | rfl | ⟨rfl, h⟩
  exacts [k, (nomatch k), h]
theorem LeC.trans {a b c} (h : LeC a b) (k : LeC b c) : LeC a c := by
  rcases k with rfl | rfl | ⟨rfl, k⟩
  exacts [h, .inr (.inl rfl), .inr (.inr ⟨rfl, h.firm k⟩)]

variable {C : Cfg}

theorem ptrOp_solid {o a b c v} (h : ptrOp C o a b c = some v) : v.isJunk = false := by
  unfold ptrOp at h
  repeat' split at h
  all_goals first | cases h <;> rfl | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)

theorem ptrOp_le {o a b c a' b' c' v} (ha : LeV a a') (hb : LeV b b') (hc : LeV c c') (h : ptrOp C o a' b' c' = some v) : ptrOp C o a b c = some v := by
  unfold ptrOp at h
  split at h
  any_goals (first | cases ha.p | cases ha.c)
  any_goals (first | cases hb.p | cases hb.c)
  any_goals exact h
  · split at h
    · cases hc.c; exact h
    · cases h
  · split at h
    · rename_i k; rw [k.2.2.1] at hc; cases hc.c; obtain ⟨rfl, rfl, -, k⟩ := k; simpa [ptrOp, k] using h
    · cases h
  · cases h

theorem opV_eq (o a b c) : opV C o a b c = match a, b, c with
    | .c x, .c y, .c z => .c (o.eval x y z)
    | _, _, _ => (ptrOp C o a b c).getD (if (o = .and ∨ o = .mul) ∧ (a = .c 0 ∨ b = .c 0) then .c 0 else if a.isJunk || b.isJunk || c.isJunk then .junk else .same) := by
  unfold opV
  split
  · rfl
  · split <;> simp_all

theorem opV_solid {o a b c} (h : (a.isJunk || b.isJunk || c.isJunk) = false) : (opV C o a b c).isJunk = false := by
  unfold opV
  repeat' split
  exacts [rfl, ptrOp_solid ‹_›, rfl, by simp_all, rfl]

theorem opV_le {o a b c a' b' c'} (ha : LeV a a') (hb : LeV b b') (hc : LeV c c') : LeV (opV C o a b c) (opV C o a' b' c') := by
  conv => rhs; unfold opV
  split
  · cases ha.c; cases hb.c; cases hc.c; exact .inl rfl
  split
  · rename_i v e
    have := ptrOp_le ha hb hc e
    unfold opV
    split
    · unfold ptrOp at this; split at this <;> simp_all
    · rw [this]; exact .inl rfl
  split
  · rename_i k
    have k' : a = .c 0 ∨ b = .c 0 := k.2.imp (fun e => (e ▸ ha).c) fun e => (e ▸ hb).c
    left; unfold opV
    split
    · rcases k.1 with rfl | rfl <;> rcases k' with e | e <;> cases e <;> simp [Op.eval]
    split
    · rename_i v e
      rcases k.1 with rfl | rfl <;> rcases k' with rfl | rfl
      · cases b <;> cases e
      · rcases a with _ | ⟨_ | _ | _ | _ | _, _⟩ | _ | _ <;> cases e
      · cases b <;> cases e
      · cases a <;> cases e
    · rw [if_pos ⟨k.1, k'⟩]
  split
  · exact .inr (.inl rfl)
  · rename_i k
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at k
    exact .same (opV_solid (by rw [ha.solid k.1.1, hb.solid k.1.2, hc.solid k.2]; rfl))

def LeA {α : Type} (r : α → α → Prop) (a b : Array α) : Prop := a.size = b.size ∧ ∀ (i : Nat) x y, a[i]? = some x → b[i]? = some y → r x y

theorem LeA.getD {α : Type} {r : α → α → Prop} {a b} (h : LeA r a b) (i : Nat) {d} (k : r d d) : r (a.getD i d) (b.getD i d) := by
  by_cases c : i < a.size
  · have c' := h.1 ▸ c
    simpa [c, c'] using h.2 i _ _ (Array.getElem?_eq_getElem c) (Array.getElem?_eq_getElem c')
  · have c' := h.1 ▸ c
    simpa [Array.getD, c, c'] using k

theorem LeA.set {α : Type} {r : α → α → Prop} {a b} (h : LeA r a b) (i : Nat) {x y} (k : r x y) : LeA r (a.set! i x) (b.set! i y) :=
  ⟨by simpa using h.1, fun j u v e f => by
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at e f
    split at e
    · split at e <;> split at f <;> simp_all
    · rw [if_neg ‹_›] at f; exact h.2 j u v e f⟩

theorem LeA.modify {α : Type} {r : α → α → Prop} {a b} (h : LeA r a b) (i : Nat) {f} (k : ∀ x y, r x y → r (f x) (f y)) : LeA r (a.modify i f) (b.modify i f) :=
  ⟨by simpa using h.1, fun j u v e g => by
    simp only [Array.getElem?_modify] at e g
    split at e
    · rw [if_pos ‹_›] at g
      obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, g', rfl⟩ := Option.map_eq_some_iff.1 g
      exact k _ _ (h.2 j x y e' g')
    · rw [if_neg ‹_›] at g; exact h.2 j u v e g⟩

theorem LeA.refl {α : Type} {r : α → α → Prop} (k : ∀ x, r x x) (a : Array α) : LeA r a a := ⟨rfl, fun _ x _ e f => by cases e.symm.trans f; exact k x⟩

theorem LeA.trans {α : Type} {r : α → α → Prop} (k : ∀ {x y z}, r x y → r y z → r x z) {a b c} (h : LeA r a b) (g : LeA r b c) : LeA r a c :=
  ⟨h.1.trans g.1, fun i x z e f => have l : i < b.size := h.1 ▸ (Array.getElem?_eq_some_iff.1 e).1
    k (h.2 i x _ e (Array.getElem?_eq_getElem l)) (g.2 i _ z (Array.getElem?_eq_getElem l) f)⟩

theorem LeA.fold {α β : Type} {r : α → α → Prop} {f g : Array α → β → Array α} (k : ∀ a b j, LeA r a b → LeA r (f a j) (g b j)) : ∀ (l : List β) {a b}, LeA r a b → LeA r (l.foldl f a) (l.foldl g b)
  | [], _, _, h => h
  | j :: l, _, _, h => LeA.fold k l (k _ _ j h)

section
variable {i : Nat} {regs regs' ld ld' : Array V} (hr : LeA LeV regs regs') (hl : LeA LeV ld ld')
include hr hl

theorem srcV_le : ∀ s, LeV (srcV regs ld s) (srcV regs' ld' s)
  | .loc l => hr.getD l (.inl rfl) | .m i => hl.getD i (.inl rfl) | .c _ => .inl rfl

theorem evalV_le : ∀ e, LeV (evalV C i regs ld e) (evalV C i regs' ld' e)
  | .src s => srcV_le hr hl s
  | .sym _ | .next => .inl rfl
  | .op o a b c => by
    have ha := evalV_le a; have hb := evalV_le b; have hc := evalV_le c
    simp only [evalV]
    split
    · exact opV_le (srcV_le hr hl _) (.inl rfl) (.inl rfl)
    split
    · exact opV_le (.inl rfl) (.inl rfl) hc
    generalize evalV C i regs ld a = x, evalV C i regs' ld' a = x', evalV C i regs ld b = y, evalV C i regs' ld' b = y', evalV C i regs ld c = z, evalV C i regs' ld' c = z' at *
    by_cases m : o = .mux
    case neg => simp only [muxConst, m, if_false]; exact opV_le ha hb hc
    subst m
    cases x with
    | c w =>
      rcases ha with rfl | rfl | ⟨rfl, -⟩ <;> simp only [muxConst, V.const?, if_true]
      · split <;> assumption
      · exact .inr (.inl rfl)
      · have : opV C .mux .same y' z' = if y'.isJunk || z'.isJunk then .junk else .same := by cases y' <;> cases z' <;> rfl
        rw [this]
        by_cases k : (y'.isJunk || z'.isJunk) = true
        · rw [if_pos k]; exact .inr (.inl rfl)
        · rw [if_neg k]
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at k
          split; exacts [.same (hc.solid k.2), .same (hb.solid k.1)]
    | _ =>
      have : muxConst .mux x' = none := by rcases ha with rfl | rfl | ⟨rfl, -⟩ <;> rfl
      rw [this]; exact opV_le ha hb hc
  | .sel x alts => by
    have hx := evalV_le x
    simp only [evalV]
    generalize evalV C i regs ld x = u, evalV C i regs' ld' x = u' at *
    have all (k : (alts.any fun s => (srcV regs' ld' s).isJunk) = false) (s) (h : s ∈ alts) : (srcV regs ld s).isJunk = false :=
      (srcV_le hr hl s).solid (by simpa using List.any_eq_false.1 k s h)
    cases e : u'.const? with
    | some v => cases u' <;> cases e; cases hx.c; exact srcV_le hr hl _
    | none =>
      dsimp only
      by_cases k : (u'.isJunk || alts.any fun s => (srcV regs' ld' s).isJunk) = true
      · rw [if_pos k]; exact .inr (.inl rfl)
      rw [if_neg k]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at k
      refine .same ?_
      split
      · rename_i w _
        rw [List.getD_eq_getElem?_getD]
        cases f : alts[w.toNat]? with
        | none => rfl
        | some s => exact all k.2 s (List.mem_of_getElem? f)
      · rw [hx.solid k.1, List.any_eq_false.2 fun s h => by simp [all k.2 s h]]; rfl

theorem setsV_le : ∀ l {out out' q'}, LeA LeV out out' → setsV C i regs' ld' l out' = some q' → ∃ q, setsV C i regs ld l out = some q ∧ LeA LeV q q'
  | [], _, _, _, h, e => by cases e; exact ⟨_, rfl, h⟩
  | (l, x) :: r, _, _, _, h, e => by
    simp only [setsV, h.1] at e ⊢
    split at e
    · rw [if_pos ‹_›]; exact setsV_le r (h.set l (evalV_le hr hl x)) e
    · cases e
end

theorem undefV_le : ∀ l {out out' q'}, LeA LeV out out' → undefV l out' = some q' → ∃ q, undefV l out = some q ∧ LeA LeV q q'
  | [], _, _, _, h, e => by cases e; exact ⟨_, rfl, h⟩
  | l :: r, _, _, _, h, e => by
    simp only [undefV, h.1] at e ⊢
    split at e
    · rw [if_pos ‹_›]; exact undefV_le r (h.set l (.inl rfl)) e
    · cases e

theorem wordOf_solid {l : List Cell} (h : l.all Cell.firm = true) : (wordOf l).isJunk = false := by
  unfold wordOf wordBytes
  repeat' split
  all_goals first | rfl | simp_all

theorem wordOf_le {l l'} (h : List.Forall₂ LeC l l') : LeV (wordOf l) (wordOf l') := by
  have firm (k : l'.all Cell.firm = true) : l.all Cell.firm = true := by
    induction h with
    | nil => rfl
    | cons a _ ih => simp only [List.all_cons, Bool.and_eq_true] at k ⊢; exact ⟨a.firm k.1, ih k.2⟩
  have eq (k : ∀ c ∈ l', c ≠ .same ∧ c ≠ .junk) : l = l' := by
    clear firm
    induction h with
    | nil => rfl
    | cons a _ ih =>
      rw [ih fun c m => k c (.tail _ m)]
      rcases a with rfl | e | ⟨e, -⟩
      exacts [rfl, absurd e (k _ (.head _)).2, absurd e (k _ (.head _)).1]
  have rest : LeV (wordOf l) (if l'.all Cell.firm then .same else .junk) := by
    split; exacts [.same (wordOf_solid (firm ‹_›)), .inr (.inl rfl)]
  have bytes : ∀ {l : List Cell} {n}, bytesNat l = some n → ∀ c ∈ l, c ≠ .same ∧ c ≠ .junk := by
    intro l; induction l with
    | nil => nofun
    | cons a l ih =>
      intro n e c m
      cases a <;> simp only [bytesNat, Option.map_eq_some_iff, reduceCtorEq] at e
      obtain ⟨_, e, -⟩ := e
      cases m with | head => exact ⟨nofun, nofun⟩ | tail _ m => exact ih e c m
  by_cases e : l = l'
  · exact .inl (e ▸ rfl)
  conv => rhs; unfold wordOf wordBytes
  repeat' split
  · rename_i k
    refine absurd (eq fun c m => ?_) e
    rw [eq_of_beq k] at m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact ⟨nofun, nofun⟩
  · simpa [*] using rest
  · exact .inr (.inl rfl)
  · exact absurd (eq (bytes ‹_›)) e
  · simpa [*] using rest
  · exact .inr (.inl rfl)

theorem cellsAt_le {a b} (h : LeA LeC a b) : ∀ n o, List.Forall₂ LeC (cellsAt a o n) (cellsAt b o n)
  | 0, _ => .nil
  | n + 1, o => .cons (h.getD o (.inl rfl)) (cellsAt_le h n (o + 1))

theorem map_le {α : Type} {f g : α → V} (h : ∀ x, LeV (f x) (g x)) (l : List α) : LeA LeV (l.map f).toArray (l.map g).toArray :=
  ⟨by simp, fun i x y e k => by
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at e k
    obtain ⟨u, e, rfl⟩ := e; obtain ⟨v, k, rfl⟩ := k
    cases e.symm.trans k; exact h u⟩

theorem cellOf_le {a b} (h : LeV a b) (k) : LeC (cellOf a k) (cellOf b k) := by
  rcases h with rfl | rfl | ⟨rfl, h⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨rfl, by cases a <;> first | rfl | exact absurd rfl h⟩)]

/-- S knows what T knows. -/
def Le (S T : St) : Prop := LeA LeV S.regs T.regs ∧ LeA LeC S.stk T.stk ∧ S = { T with regs := S.regs, stk := S.stk }

theorem Le.refl (S : St) : Le S S := ⟨.refl (fun _ => .inl rfl) _, .refl (fun _ => .inl rfl) _, rfl⟩
theorem Le.trans {S T U} (h : Le S T) (k : Le T U) : Le S U := ⟨LeA.trans (r := LeV) LeV.trans h.1 k.1, LeA.trans (r := LeC) LeC.trans h.2.1 k.2.1, by rw [h.2.2, k.2.2]⟩

theorem Le.sp {S T n} (h : Le S T) (e : T.sp = some n) : S.sp = some n := by
  unfold St.sp at e ⊢
  have := h.1.getD Isa.rsp (d := .same) (.inl rfl)
  split at e
  · rename_i k; rw [getReg] at k; rw [k] at this; rw [getReg, this.p]; exact e
  · cases e

theorem access_le {regs stk T sp i x r'} (hr : LeA LeV regs T.regs) (hs : LeA LeC stk T.stk) (e : access C T sp i x = some r') :
    ∃ ld k, access C { T with regs, stk } sp i x = some (ld, k, r'.2.2) ∧ LeA LeV ld r'.1 ∧ LeA LeC k r'.2.1 := by
  have rv (a : Array V) := LeA.refl (r := LeV) (fun _ => .inl rfl) a
  cases x with
  | none => cases e; exact ⟨_, _, rfl, rv _, hs⟩
  | some x =>
    have a := evalV_le (C := C) (i := T.pc) hr (rv #[]) x.addr
    have solid (ld) (k : (storesV C T x ld).all (!·.isJunk) = true) : (storesV C { T with regs, stk } x ld).all (!·.isJunk) = true := by
      simp only [storesV, List.all_map, List.all_eq_true, Function.comp, Bool.not_eq_true'] at k ⊢
      exact fun y m => (evalV_le hr (rv ld) y).solid (k y m)
    simp only [access] at e ⊢
    split at e <;> rename_i k
    case h_4 => cases e
    all_goals rw [k] at a; rw [a.p]; dsimp only
    · simp only [accStk] at e ⊢
      obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      rw [if_pos c]
      have l {o} : LeA LeV (if x.load then loadStk stk o x.size else #[]) (if x.load then loadStk T.stk o x.size else #[]) := by
        split; exacts [map_le (fun _ => wordOf_le (cellsAt_le hs _ _)) _, rv _]
      refine ⟨_, _, rfl, l, ?_⟩
      dsimp only; split
      · exact hs
      · unfold storeStk
        refine LeA.fold (fun _ _ j h => ?_) _ hs
        refine h.set _ (cellOf_le ?_ _)
        have {o} := (map_le (evalV_le (C := C) (i := T.pc) hr (l (o := o))) x.store).getD (j / 8) (d := .c 0) (.inl rfl)
        simpa [storesV] using this
    · simp only [accDat] at e ⊢
      split at e
      · split at e <;> cases e; rw [if_pos ‹_›]; exact ⟨_, _, rfl, rv _, hs⟩
      · cases e
    · simp only [accArg] at e ⊢
      split at e
      case h_2 => cases e
      obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      rw [if_pos c]
      split at e
      · obtain ⟨k, e⟩ := Option.ite_none_right_eq_some.1 e
        cases e; rw [if_pos ‹_›, if_pos ⟨solid _ k.1, k.2⟩]; exact ⟨_, _, rfl, rv _, hs⟩
      rw [if_neg ‹_›]
      split at e <;> obtain ⟨k, e⟩ := Option.ite_none_right_eq_some.1 e <;> cases e
      · rw [if_pos ‹_›, if_pos ⟨k.1, k.2.1, solid _ k.2.2.1, k.2.2.2⟩]; exact ⟨_, _, rfl, rv _, hs⟩
      · rw [if_neg ‹_›, if_pos k]; exact ⟨_, _, rfl, rv _, hs⟩

theorem nextV_le {regs stk T ld ld' i x r} (hr : LeA LeV regs T.regs) (hl : LeA LeV ld ld') (e : nextV C T ld' i x = some r) : nextV C { T with regs, stk } ld i x = some r := by
  have v {x b o} (k : evalV C T.pc T.regs ld' x = .p b o) : evalV C T.pc regs ld x = .p b o := (k ▸ evalV_le hr hl x).p
  cases x with
  | fall => exact e
  | jump t =>
    simp only [nextV] at e ⊢
    split at e <;> rename_i k
    · rw [v k]; exact e
    · rw [v k]; exact e
    · cases e
  | branch c t =>
    simp only [nextV] at e ⊢
    split at e
    · cases e
    rw [if_neg ‹_›]
    split at e <;> rename_i k
    · rw [show evalV C T.pc regs ld c = _ from (k ▸ evalV_le hr hl c).c]
      dsimp only
      split at e
      · rw [if_pos ‹_›]; exact e
      rw [if_neg ‹_›]
      split at e <;> rename_i k
      · rw [v k]; exact e
      · cases e
    · cases e

theorem step_le {S T T'} (h : Le S T) (e : step C T = some T') : ∃ S', step C S = some S' ∧ Le S' T' := by
  have hsp {n} := h.sp (n := n)
  obtain ⟨regs, stk, rfl⟩ : ∃ regs stk, S = { T with regs, stk } := ⟨_, _, h.2.2⟩
  have hr : LeA LeV regs T.regs := h.1
  have hs : LeA LeC stk T.stk := h.2.1
  clear h
  unfold step at e ⊢
  split at e
  case h_2 => cases e
  rename_i i μ sp e1 e2 e3
  simp only [e1, e2, hsp e3]
  split at e
  · cases e
  rw [if_neg ‹_›]
  obtain ⟨o, e, f⟩ := Option.bind_eq_some_iff.1 e
  unfold stepCore at e
  split at e
  · cases e
  rename_i a
  obtain ⟨ld, k, a, hl, hk⟩ := access_le hr hs a
  split at e
  · cases e
  rename_i leak
  split at e
  case h_2 => cases e
  rename_i s n
  obtain ⟨q, s, hq⟩ := setsV_le hr hl _ hr s
  obtain ⟨u', e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨u, e, hu⟩ := undefV_le _ hq e'
  have leak' : ¬ ((μ.leaks ++ μ.require).any fun x => (evalV C T.pc regs ld x).isJunk) = true := by
    simp only [Bool.not_eq_true, List.any_eq_false] at leak ⊢
    exact fun x m => by simpa using (evalV_le hr hl x).solid (by simpa using leak x m)
  simp only [stepCore, a, if_neg leak', s, nextV_le hr hl n, e, Option.map_some, Option.bind_some]
  unfold after at f ⊢
  split at f
  case h_2 => cases f
  rename_i t
  have L {z k'} (hk : LeA LeC k k') : Le (stOf { T with regs, stk } i μ (u, k, z)) (stOf T i μ (u', k', z)) := ⟨hu, hk, rfl⟩
  rw [(L hk).sp t]
  dsimp only at f ⊢
  repeat' split at f
  all_goals cases f
  all_goals simp only [*, if_true, if_false]
  · exact ⟨_, rfl, L hk⟩
  · refine ⟨_, rfl, hu, ?_, rfl⟩
    simp only [St.withStk, staleFrom]
    refine LeA.fold (fun _ _ _ h => ?_) _ hk
    refine h.modify _ fun x y r => ?_
    rcases r with rfl | rfl | ⟨rfl, r⟩
    exacts [.inl rfl, .inr (.inl rfl), by cases x <;> first | exact .inl rfl | cases r]

/-- The return address is in its place. -/
def Top (C : Cfg) (S : St) : Prop := ∀ j < 8, S.stk[C.g.stack + j]? = some (.part .ret 0 j)

theorem fold_above {f : Array Cell → Nat → Array Cell} {i n : Nat} (h : ∀ a j, j < n → (f a j)[i]? = a[i]?) (a) : ((List.range n).foldl f a)[i]? = a[i]? := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h _ _ (by omega), ih fun a j l => h a j (by omega)]

theorem step_top {S S'} (e : step C S = some S') (h : Top C S) : Top C S' := fun j hj => by
  rw [← h j hj]
  unfold step at e
  split at e
  case h_2 => cases e
  obtain ⟨c, e⟩ := Option.ite_none_left_eq_some.1 e
  obtain ⟨o, e, f⟩ := Option.bind_eq_some_iff.1 e
  have a : o.2.1[C.g.stack + j]? = S.stk[C.g.stack + j]? := by
    unfold stepCore at e
    split at e
    · cases e
    rename_i a
    repeat' split at e
    all_goals try cases e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold access at a
    split at a
    · cases a; rfl
    split at a
    · obtain ⟨k, a⟩ := Option.ite_none_right_eq_some.1 a
      cases a; dsimp only; split
      · rfl
      · rw [if_neg ‹_›] at k
        exact fold_above (fun a i l => by rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (by omega)]) _
    · unfold accDat at a
      repeat' split at a
      all_goals cases a <;> rfl
    · unfold accArg at a
      repeat' split at a
      all_goals cases a <;> rfl
    · cases a
  unfold after at f
  repeat' split at f
  all_goals cases f
  · exact a
  · rw [← a]
    exact fold_above (fun a i l => by rw [Array.getElem?_modify, if_neg (by unfold redLine at l ⊢; omega)]) _

theorem final_le {S T} (h : Le S T) (e : T.final C = true) : S.final C = true := by
  obtain ⟨hr, hs, k⟩ := h
  rw [k]
  simp only [St.final, Bool.and_eq_true, Array.all_eq_true] at e ⊢
  refine ⟨⟨e.1.1, fun i l => ?_⟩, fun i l => ?_⟩
  · have := hr.2 i _ _ (Array.getElem?_eq_getElem l) (Array.getElem?_eq_getElem (hr.1 ▸ l))
    simpa using this.solid (by simpa using e.1.2 i _)
  · have := hs.2 i _ _ (Array.getElem?_eq_getElem l) (Array.getElem?_eq_getElem (hs.1 ▸ l))
    have f := e.2 i (hs.1 ▸ l)
    rcases this with g | g | ⟨-, g⟩
    · rw [g]; exact f
    · simp [g] at f
    · generalize S.stk[i] = c at g ⊢; cases c <;> first | rfl | cases g | simp

end Isa.Strict
