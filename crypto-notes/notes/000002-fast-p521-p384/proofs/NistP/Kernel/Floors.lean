import NistP.Kernel.Blocks
/-! # One run for all floors of the stack

Up to the first instruction that rounds the stack pointer, and after the return, a run does not depend on where the stack lies.  These parts are checked once, knowing nothing of the floor. -/
namespace Isa.Strict
open NistP
open Isa.Core X86

/-- Nothing is known of the floor of the stack. -/
abbrev Cfg.loose (C : Cfg) : Cfg := { C with m := 1, r := 0 }

variable {C : Cfg}

theorem res_loose {k v} (h : C.loose.res k = some v) : C.res k = some v := by
  unfold Cfg.res at h ⊢
  obtain ⟨⟨a, b⟩, e⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl : k = 0 := by
    cases k with
    | zero => rfl
    | succ k => rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at b; cases b
  cases e; simp [Nat.mod_one]

theorem ptrOp_loose {o a b c v} (h : ptrOp C.loose o a b c = some v) : ptrOp C o a b c = some v := by
  unfold ptrOp at h ⊢
  split at h
  any_goals exact h
  split at h
  · split at h <;> obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h <;> simp [*, res_loose e]
  · cases h

theorem opV_loose {o a b c a' b' c'} (ha : LeV a a') (hb : LeV b b') (hc : LeV c c') : LeV (opV C o a b c) (opV C.loose o a' b' c') := by
  refine (opV_le ha hb hc).trans ?_
  unfold opV
  split
  · exact .inl rfl
  cases e : ptrOp C.loose o a' b' c' with
  | some v => rw [ptrOp_loose e]; exact .inl rfl
  | none =>
    cases f : ptrOp C o a' b' c' with
    | none => exact .inl rfl
    | some v =>
      dsimp only
      split
      · rename_i k
        rcases k.1 with rfl | rfl <;> rcases k.2 with rfl | rfl
        · cases b' <;> cases f
        · rcases a' with _ | ⟨_ | _ | _ | _ | _, _⟩ | _ | _ <;> cases f
        · cases b' <;> cases f
        · cases a' <;> cases f
      split
      exacts [.inr (.inl rfl), .same (ptrOp_solid f)]

section
variable {i : Nat} {regs regs' ld ld' : Array V} (hr : LeA LeV regs regs') (hl : LeA LeV ld ld')
include hr hl

theorem evalV_loose : ∀ e, LeV (evalV C i regs ld e) (evalV C.loose i regs' ld' e)
  | .src s => srcV_le hr hl s
  | .sym _ | .next => .inl rfl
  | .op o a b c => by
    have ha := evalV_loose a; have hb := evalV_loose b; have hc := evalV_loose c
    simp only [evalV]
    split
    · exact opV_loose (srcV_le hr hl _) (.inl rfl) (.inl rfl)
    split
    · exact opV_loose (.inl rfl) (.inl rfl) hc
    generalize evalV C i regs ld a = x, evalV C.loose i regs' ld' a = x', evalV C i regs ld b = y, evalV C.loose i regs' ld' b = y', evalV C i regs ld c = z, evalV C.loose i regs' ld' c = z' at *
    by_cases m : o = .mux
    case neg => simp only [muxConst, m, if_false]; exact opV_loose ha hb hc
    subst m
    cases x with
    | c w =>
      rcases ha with rfl | rfl | ⟨rfl, -⟩ <;> simp only [muxConst, V.const?, if_true]
      · split <;> assumption
      · exact .inr (.inl rfl)
      · have : opV C.loose .mux .same y' z' = if y'.isJunk || z'.isJunk then .junk else .same := by cases y' <;> cases z' <;> rfl
        rw [this]
        by_cases k : (y'.isJunk || z'.isJunk) = true
        · rw [if_pos k]; exact .inr (.inl rfl)
        · rw [if_neg k]
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at k
          split; exacts [.same (hc.solid k.2), .same (hb.solid k.1)]
    | _ =>
      have : muxConst .mux x' = none := by rcases ha with rfl | rfl | ⟨rfl, -⟩ <;> rfl
      rw [this]; exact opV_loose ha hb hc
  | .sel x alts => by
    have hx := evalV_loose x
    simp only [evalV]
    generalize evalV C i regs ld x = u, evalV C.loose i regs' ld' x = u' at *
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

theorem setsV_loose : ∀ l {out out' q'}, LeA LeV out out' → setsV C.loose i regs' ld' l out' = some q' → ∃ q, setsV C i regs ld l out = some q ∧ LeA LeV q q'
  | [], _, _, _, h, e => by cases e; exact ⟨_, rfl, h⟩
  | (l, x) :: r, _, _, _, h, e => by
    simp only [setsV, h.1] at e ⊢
    split at e
    · rw [if_pos ‹_›]; exact setsV_loose r (h.set l (evalV_loose hr hl x)) e
    · cases e
end

theorem access_loose {regs stk T sp i x r'} (hr : LeA LeV regs T.regs) (hs : LeA LeC stk T.stk) (e : access C.loose T sp i x = some r') :
    ∃ ld k, access C { T with regs, stk } sp i x = some (ld, k, r'.2.2) ∧ LeA LeV ld r'.1 ∧ LeA LeC k r'.2.1 := by
  have rv (a : Array V) := LeA.refl (r := LeV) (fun _ => .inl rfl) a
  cases x with
  | none => cases e; exact ⟨_, _, rfl, rv _, hs⟩
  | some x =>
    have a := evalV_loose (C := C) (i := T.pc) hr (rv #[]) x.addr
    have solid (ld) (k : (storesV C.loose T x ld).all (!·.isJunk) = true) : (storesV C { T with regs, stk } x ld).all (!·.isJunk) = true := by
      simp only [storesV, List.all_map, List.all_eq_true, Function.comp, Bool.not_eq_true'] at k ⊢
      exact fun y m => (evalV_loose hr (rv ld) y).solid (k y m)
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
        have {o} := (map_le (evalV_loose (C := C) (i := T.pc) hr (l (o := o))) x.store).getD (j / 8) (d := .c 0) (.inl rfl)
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

theorem nextV_loose {regs stk T ld ld' i x r} (hr : LeA LeV regs T.regs) (hl : LeA LeV ld ld') (e : nextV C.loose T ld' i x = some r) : nextV C { T with regs, stk } ld i x = some r := by
  have v {x b o} (k : evalV C.loose T.pc T.regs ld' x = .p b o) : evalV C T.pc regs ld x = .p b o := (k ▸ evalV_loose hr hl x).p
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
    · rw [show evalV C T.pc regs ld c = _ from (k ▸ evalV_loose hr hl c).c]
      dsimp only
      split at e
      · rw [if_pos ‹_›]; exact e
      rw [if_neg ‹_›]
      split at e <;> rename_i k
      · rw [v k]; exact e
      · cases e
    · cases e

theorem step_loose {S T T'} (h : Le S T) (e : step C.loose T = some T') : ∃ S', step C S = some S' ∧ Le S' T' := by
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
  obtain ⟨ld, k, a, hl, hk⟩ := access_loose hr hs a
  split at e
  · cases e
  rename_i leak
  split at e
  case h_2 => cases e
  rename_i s n
  obtain ⟨q, s, hq⟩ := setsV_loose hr hl _ hr s
  obtain ⟨u', e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨u, e, hu⟩ := undefV_le _ hq e'
  have leak' : ¬ ((μ.leaks ++ μ.require).any fun x => (evalV C T.pc regs ld x).isJunk) = true := by
    simp only [Bool.not_eq_true, List.any_eq_false] at leak ⊢
    exact fun x m => by simpa using (evalV_loose hr hl x).solid (by simpa using leak x m)
  simp only [stepCore, a, if_neg leak', s, nextV_loose hr hl n, e, Option.map_some, Option.bind_some]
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

end Isa.Strict

namespace NistP.Kernel.Flat
open Isa.Kernel
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Strict

variable {p : Program} {g : Sig} {m r a b : Nat} {isF : Instr → Bool} {H : Trie Nat} {L : Trie (List (Bool × Line))} {y : X}

/-- Steps on the tables for the floor b modulo a are steps for r modulo m. -/
def Lifts (p : Program) (g : Sig) (a b m r : Nat) : Prop :=
  ∀ S T T', Le S T → step (Cfg.of p g a b) T = some T' → ∃ S', step (Cfg.of p g m r) S = some S' ∧ Le S' T'

abbrev RowsAt (p : Program) (g : Sig) (a b : Nat) (isF : Instr → Bool) (L : Trie (List (Bool × Line))) : Prop :=
  ∀ pc, RowsB (Trie.ofList p.code) (wordsOf p.data) (light p.data g a b) isF pc ((Trie.get L pc).getD [])
abbrev FitAt (p : Program) (g : Sig) (a b : Nat) (isF : Instr → Bool) := FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g a b) isF

theorem backB (up : Lifts p g a b m r) (hL : RowsAt p g a b isF L) {fuel} : ∀ {n x w}, FitAt p g a b isF x →
    iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF) n x = some w →
    (FitAt p g a b isF w → Ends p g m r isF y fuel w.1) → Ends p g m r isF y (fuel + n) x.1
  | 0, _, _, hx, h, e => by cases h; exact e hx
  | n + 1, x, w, hx, h, e => fun S le t => by
    rw [iter] at h
    cases hz : stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF x <;> rw [hz] at h
    · cases h
    obtain ⟨k, dn, ⟨U, s, le'⟩, i, hi, c, d⟩ := stepB_sound hL hx le t hz
    obtain ⟨V, s, le''⟩ := up _ _ _ (.refl S) s
    obtain ⟨S', ps, e1, e0, e2, e3⟩ := backB up hL k h e V (le''.trans le') (step_top s t)
    have pc : S.pc = x.1.1.pc := congrArg St.pc le.2.2
    replace dn : S.done = false := (congrArg St.done le.2.2).trans dn
    refine ⟨S', x.1.1.pc :: ps, ?_, e0, ?_, ?_⟩
    · rw [← Nat.add_assoc, runPcs, if_neg (by simp [dn]), s]; simp only [e1, pc]; rfl
    · simp only [List.filterMap_cons, hi, List.foldlM_cons, c]; exact e2
    · simp only [List.filterMap_cons, hi, List.map_cons, List.foldlM_cons, d]; exact e3

/-- A step with blocks is some steps with rows. -/
theorem stepC_rows {K x w} (hL : RowsAt p g a b isF L) (hK : Made L K) (hx : FitAt p g a b isF x.1)
    (hz : stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF x = some w) :
    ∃ l k, FitAt p g a b isF (x.1.1, x.1.2.1, l) ∧ iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF) k (x.1.1, x.1.2.1, l) = some w.1 ∧ w.2 = x.2 + k := by
  have single (h : (match stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF x.1 with
      | some z => force (x.2 + 1) fun n => some (z, n) | none => none) = some w) : ∃ l k, FitAt p g a b isF (x.1.1, x.1.2.1, l) ∧
      iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF) k (x.1.1, x.1.2.1, l) = some w.1 ∧ w.2 = x.2 + k := by
    split at h
    · rename_i z e; rw [force_eq] at h; cases h; exact ⟨x.1.2.2, 1, hx, by simp only [iter]; rw [show (x.1.1, x.1.2.1, x.1.2.2) = x.1 from rfl, e], rfl⟩
    · cases h
  simp only [stepC] at hz
  split at hz
  case h_2 => exact single hz
  rename_i ne
  split at hz
  case h_2 => exact single hz
  rename_i B rest e
  split at hz
  case h_2 => exact single hz
  rename_i u run
  rw [force_eq] at hz; cases hz
  obtain ⟨k, as, t⟩ := hK _ _ e
  exact ⟨(L.get x.1.1.1.pc).getD [], B.k, ⟨hx.1, hL _, fun _ => hx.2.2 (by rw [ne]; exact nofun)⟩, block_steps t run, rfl⟩

theorem backC {K} (up : Lifts p g a b m r) (hL : RowsAt p g a b isF L) (hK : Made L K) {fuel} : ∀ {n x w}, FitAt p g a b isF x.1 →
    iter (stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF) n x = some w →
    (FitAt p g a b isF w.1 → Ends p g m r isF y fuel w.1.1) → ∃ k, w.2 = x.2 + k ∧ Ends p g m r isF y (fuel + k) x.1.1
  | 0, _, _, hx, h, e => by cases h; exact ⟨0, rfl, e hx⟩
  | n + 1, x, w, hx, h, e => by
    rw [iter] at h
    cases hz : stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF x <;> rw [hz] at h
    · cases h
    rename_i u
    obtain ⟨l, k, fit, s, c⟩ := stepC_rows hL hK hx hz
    have n' : ∀ {n x}, iter (stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g a b) isF) n x = some w → x.2 ≤ w.2 := fun {n} => by
      induction n with
      | zero => rintro _ ⟨⟩; exact Nat.le_refl _
      | succ n ih =>
        intro x h
        rw [iter] at h
        split at h
        case h_2 => cases h
        rename_i z e
        refine Nat.le_trans ?_ (ih h)
        simp only [stepC, force_eq] at e
        repeat' split at e
        all_goals cases e
        all_goals exact Nat.le_add_right ..
    have le := n' h
    refine ⟨w.2 - u.2 + k, by omega, ?_⟩
    rw [← Nat.add_assoc]
    refine backB (x := (x.1.1, x.1.2.1, l)) up hL fit s fun f => ?_
    obtain ⟨j, q, z⟩ := backC up hL hK f h e
    rwa [show w.2 - u.2 = j by omega]

/-- Not trusted: the number of steps up to a state that stops, or from which no step leads on. -/
def stepsUntil {σ : Type} (f : σ → Option σ) (stop : σ → Bool) (x : σ) : Nat := Id.run do
  let mut x := x
  for n in [0:100000000] do
    if stop x then return n
    let some y := f x | return n
    x := y
  return 0

/-- The run up to w and the run from u on are made once, the steps between them for this floor. -/
theorem floor_rule {fuel code ms D S K n k l w u} {y : Z × Nat} {ps : List (Nat × Nat × Bool)} {bs}
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : wordsOf p.data = D) (hs : startB g = S)
    (hl : ps.foldl (addB code ms D (light p.data g 1 0) isF) .nil = L) (hk : List.foldl (addBlock L) .nil bs = K) (h0 : g.mx.isNone = true)
    (h1 : iter (stepC K H L code ms D (light p.data g 1 0) isF) n (((S, (true, false), 0), 0, []), 0) = some w)
    (h2 : iter (stepB H .nil code ms D (light p.data g m r) isF) k (w.1.1, 0, []) = some u)
    (h3 : iter (stepC K H L code ms D (light p.data g 1 0) isF) l ((u.1, 0, []), 0) = some y)
    (hn : Nat.ble (y.2 + k + w.2) fuel = true) (hf : finalT g y.1.1.1 = true) : checkOrderAt isF p g m r fuel true = true := by
  subst hc hm hw hs hl hk
  refine blind_of h0 hf fun s le t => ?_
  simp only [finalT, Bool.and_eq_true] at hf
  have up : Lifts p g 1 0 m r := fun _ _ _ => step_loose (C := Cfg.of p g m r)
  have hL := good_rows (code := Trie.ofList p.code) (D := wordsOf p.data) (C := light p.data g 1 0) (isF := isF) ps .nil fun _ => trivial
  have hK := made (L := ps.foldl (addB (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g 1 0) isF) .nil) bs .nil nofun
  have last (f) : Ends p g m r isF y.1.1 f y.1.1 := fun S le _ => ⟨S, [], by
    cases f with
    | zero => rfl
    | succ k => exact if_pos ((congrArg St.done le.2.2).trans hf.1.1.1.1), le, rfl, rfl⟩
  obtain ⟨j, e, z⟩ := backC (fuel := fuel - (y.2 + k + w.2) + y.2 + k) up hL hK (x := (((startB g, (true, false), 0), 0, []), 0)) ⟨s, trivial, fun n => absurd rfl n⟩ h1 fun a =>
    backB (L := .nil) (x := (w.1.1, 0, [])) (fun _ _ _ => step_le) (fun _ => trivial) ⟨a.1, trivial, fun n => absurd rfl n⟩ h2 fun b => by
      obtain ⟨j, e, z⟩ := backC (x := ((u.1, 0, []), 0)) up hL hK ⟨b.1, trivial, fun n => absurd rfl n⟩ h3 fun _ => last (fuel - (y.2 + k + w.2))
      rwa [show j = y.2 by omega] at z
  have := Nat.le_of_ble_eq_true hn
  rw [show fuel - (y.2 + k + w.2) + y.2 + k + j = fuel by omega] at z
  exact z _ le t

end NistP.Kernel.Flat
