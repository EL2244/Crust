import MoulinMajority.Sealed.Identify.Witness.PairStatement
import MoulinMajority.Sealed.Identify.Witness.Beside
import MoulinMajority.Sealed.Identify.Witness.BesideTop
/-! # A false view tag leads to a pair -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_via)
open MoulinMajority.Sealed.Seen
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {D : Form G V} {o : Tables G} {B : Cheaters D}

theorem xor_cancel {a b c : Fin 256} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (fun x => (x ^^^ c).val) h
  simp only [Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  exact Fin.ext this
theorem xor_swap (a b : Fin 256) : a ^^^ b = b ^^^ a := Fin.ext (by simp only [Fin.xor_val_of_two_pow (w := 8), Nat.xor_comm])
/-- Two sums whose tags agree but for one party give equal tags of this party. -/
theorem total_one {l : List (Party G)} (nd : l.Nodup) {j} (m : j ∈ l) {f f' : Party G → Mark} (off : ∀ k ≠ j, f k = f' k) (e : total (l.map f) = total (l.map f')) :
    f j = f' j := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    have e' (n) : f k n ^^^ total (l.map f) n = f' k n ^^^ total (l.map f') n := congrFun e n
    by_cases u : k = j
    · subst u
      rw [List.map_congr_left fun x v => off x fun w => (List.nodup_cons.1 nd).1 (w ▸ v)] at e'
      exact funext fun n => xor_cancel (e' n)
    · refine ih (List.nodup_cons.1 nd).2 ((List.mem_cons.1 m).resolve_left (Ne.symm u)) (funext fun n => xor_cancel (c := f k n) ?_)
      rw [xor_swap, e', xor_swap, off k u]
theorem zeros_same {s s' : Stream} {m : Bytes} (e : (under s (under s' (List.replicate 48 0 ++ m))).take 48 = List.replicate 48 0) (k) (u : k < 48) : nth s k = nth s' k := by
  have := congrArg (·[k]?) e
  simp only [under, List.getElem?_take_of_lt u, List.getElem?_mapIdx, List.getElem?_append_left (show k < (List.replicate 48 (0 : Fin 256)).length by simpa using u),
    List.getElem?_replicate, if_pos u, Option.map_some, Option.some.injEq] at this
  have := congrArg Fin.val this
  simp only [Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.zero_xor, Nat.xor_eq_zero_iff] at this
  exact (Fin.ext this).symm
theorem eval_handed {a : Proc G} {i j s marks} (m : j ∈ others (taggers a.t a.depth) i)
    (h : ∀ k ∈ others (taggers a.t a.depth) i, wants o i s (.expects a.th k (marks k)) = decide (k ≠ j)) :
    eval (wants o i s) (a.handed i marks) = some (.complaint j, { a with live := false }) := by
  have find (l : List (Party G)) (m : j ∈ l) : ((l.zip (l.map fun k => decide (k ≠ j))).find? (!·.2)).elim Word.nothing (.complaint ·.1) = .complaint j := by
    induction l with
    | nil => cases m
    | cons k l ih =>
      by_cases e : k = j
      · simp [e]
      · simpa [e] using ih ((List.mem_cons.1 m).resolve_left (Ne.symm e))
  rw [Proc.handed, eval_bind, eval_mapM, List.map_congr_left (f := fun k => eval (wants o i s) (want (.expects a.th k (marks k)))) (g := fun k => decide (k ≠ j)) h,
    find _ m]; rfl
attribute [local irreducible] Goes
/-- The message of i alone stays shut, so i gets its tags. -/
theorem one_shut {v} {s S : Finset (Party G)} {last : Party G → Prop} (nl : ∀ j, ¬ last j) {c} {w : Party G → Word G} {tag : Party G → Party G → Mark} {due : Party G → Mark}
    {m : Party G → Bytes} {i} (mi : i ∈ s)
    (e : ∀ j ∈ s, w j = .sealed ((others s j).map (tag j), [], under (o (.inr (.cover .view (due j) v j))) (List.replicate 48 0 ++ m j)))
    (good : ∀ j ∈ s.erase i, total ((others s j).map (tag · j)) = due j)
    (bad : ¬ ∀ k < 48, nth (o (.inr (.cover .view (total ((others s i).map (tag · i))) v i))) k = nth (o (.inr (.cover .view (due i) v i))) k) (h z) :
    ∃ h₁ : Held G, h₁.missed = h.missed ∧ ∀ w' h' z', Goes o B (give {i} false c fun i => .handed (markIn s w · i)) h₁ z w' h' z' →
      Goes o B (unwrapped .view v s S last c w) h z (.inl (sorted {i} S w' fun _ _ => False)) h' z' := by
  have sum (j) (u : j ∈ s) : total ((others s j).map (markIn s w · j)) = total ((others s j).map (tag · j)) := by
    refine congrArg total (List.map_congr_left fun k q => ?_)
    have q := mem_erase.1 ((mem_sort _).1 q)
    simp only [markIn, e k q.2, Word.closed]
    rw [lookup_zip (l := others s k) _ ((mem_sort _).2 (mem_erase.2 ⟨q.1.symm, u⟩))]; rfl
  let y (j : Party G) : Bytes := if j ∈ s then under (o (.inr (.cover .view (total ((others s j).map (markIn s w · j))) v j))) (Word.closed (w j)).2.2 else []
  have shut : ({j ∈ s | (y j).take 48 ≠ List.replicate 48 0} : Finset (Party G)) = {i} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mi, fun u => bad ?_⟩, fun j u => by_contra fun n => (mem_filter.1 u).2 ?_⟩
    · simp only [y, if_pos mi] at u
      rw [sum i mi, e i mi] at u
      dsimp only [Word.closed] at u
      exact zeros_same u
    · have q := (mem_filter.1 u).1
      simp only [y, if_pos q]
      rw [sum j q, good j (mem_erase.2 ⟨n, q⟩), e j q]
      dsimp only [Word.closed]
      rw [under_under, List.take_left' List.length_replicate]
  refine ⟨{ h with read := (honest s).flatMap (fun i => .sum .view v s i (total ((others s i).map (markIn s w · i))) ::
    (others s i).map fun j => .tag .view v j i (markIn s w j i)) ++ h.read }, rfl, fun w' h' z' g => ?_⟩
  unfold unwrapped
  dsimp only
  rw [if_neg (sorted_none fun j u => by rw [e j u]; exact ⟨⟨_, rfl, by simp, by simp [nl j], by simp [under]⟩, nofun, nofun⟩)]
  refine (Goes.modify _).bind ((Finds.each (v := y) (fun j => ?_) _ _).bind ((Finds.each (v := fun _ => []) (fun j => ?_) _ _).bind ?_))
  · unfold y; split_ifs
    exacts [(Finds.point _).map _, .pure _]
  · rw [if_neg fun u => nl j u.2]; exact .pure _
  · simp only [shut, nl, filter_false, sort_empty, ne_eq, not_true, if_false, singleton_ne_empty]
    exact g.bind (.pure _)

theorem paired : Paired := by
  obtain ⟨key, D, dec, st, pub, g, home, -, pre, kept, zero, adm, top⟩ := beside_top
  let a : Answer four := ⟨fun _ => .nothing, ∅, fun _ => 0, fun _ => (0, 0), key, 4, none, false, textSearch, 0⟩
  refine ⟨four, D, _, a, g, left, liar, rfl, rfl, by decide, pre a, ⟨fun
    | .inl z => g z
    | .inr (.cover _ u _ _) => fun k => nth u k
    | .inr x => x.law.support_nonempty.some, fun _ => rfl, fun v => ⟨0, 1, 0, by decide, by simp [nth]⟩⟩, fun o ho => ?_⟩
  let S := chosen.toFinset
  let t : Task four := .batch S key (4 : ℕ)
  let K : Party four × Party four → Dig := fun _ => 0
  have hK : Seen.Keyed K st := fun i j => by rw [zero i]
  let y (j : Party four) : Message four × List Bind × List Bind := ({}, (places t j).map fun _ => 0, (partners t j).map fun _ => 0)
  let v := secondAt o st t y
  obtain ⟨u₀, hu⟩ : ∃ u, ¬ ∀ k < 48, nth (o (.inr (.cover .view u v left))) k = nth (o (.inr (.cover .view (dueAt o K .view v S left) v left))) k := by
    by_contra! all
    obtain ⟨u, u', k, lt, ne⟩ := ho.2 v
    exact ne ((all u k lt).trans (all u' k lt).symm)
  let tags (x : Mark) (j k : Party four) : Mark := if j = liar ∧ k = left then x else markAt o K .view j k v
  obtain ⟨bad, hs⟩ := (Finite.injective_iff_surjective (f := fun x => total ((others S left).map (tags x · left)))).1 (fun x x' e => by
    simpa [tags] using total_one (l := others S left) (j := liar) (f := (tags x · left)) (f' := (tags x' · left)) (sort_nodup ..) ((mem_sort _).2 (by decide))
      (fun k n => by simp [tags, n]) e) u₀
  have hb : bad ≠ markAt o K .view liar left v := fun e => hu fun k _ => by
    rw [← hs]
    exact congrArg (fun u => nth (o (.inr (.cover .view (total u) v left))) k) (List.map_congr_left fun j _ => by
      simp only [tags, e]; split_ifs with q; exacts [by rw [q.1], rfl])
  let tag := tags bad
  let m (j : Party four) : Bytes := if j = liar then [] else bytesAt D o K st t y j
  let w (j : Party four) : Word four := .sealed ((others S j).map (tag j), [], under (o (.inr (.cover .view (dueAt o K .view v S j) v j))) (List.replicate 48 0 ++ m j))
  let W : Words four := ⟨fun j => .deal (y j).1 (y j).2.1 (y j).2.2, w, fun _ => .nothing, fun _ => .nothing⟩
  have ml : left ∈ S \ four.corrupt := by decide
  have tg (d) : taggers t d = S := by unfold taggers; split_ifs <;> rfl
  obtain ⟨c₂, p₂, s₂, go⟩ := opening_rounds (a := a) (o := o) rfl rfl rfl rfl adm y (fun j _ => ⟨List.length_map _, List.length_map _⟩) pub
  obtain ⟨h₂, m₂, go⟩ := go W rfl (fun _ _ _ m => some (dec m)) pub.1 liar 0 {}
  obtain ⟨c₃, g₃, p₃, s₃⟩ := s₂.give (a := a) (o := o) rfl (s := S) subset_rfl (replyAt o st t y) w (fun j => { sealer o st t y j with age := 1 }) fun j u =>
    ⟨(third hK (by decide) u y).trans (by
      have n : j ≠ liar := fun e => (mem_sdiff.1 u).2 (e ▸ mem_singleton_self _)
      simp only [w, tag, tags, m, n, false_and, if_false]; rfl), rfl, two_ne_zero⟩
  let w₃ (j : Party four) : Word four := if j ∈ four.corrupt then W.say ({ given := fun j => if j ∈ S then some (replyAt o st t y j) else none } : Seen four Unit) j
    else if j ∈ S then w j else .nothing
  have e₃ (j) (u : j ∈ S) : w₃ j = w j := by simp only [w₃, u, if_true, Words.say, replyAt, W, ite_self]
  have mark (k) (u : k ∈ S.erase left) : markIn S w₃ k left = tag k left := by
    simp only [markIn, e₃ k (mem_erase.1 u).2, w, Word.closed]
    rw [lookup_zip (l := others S k) _ ((mem_sort _).2 (mem_erase.2 ⟨(mem_erase.1 u).1.symm, (mem_sdiff.1 ml).1⟩))]; rfl
  obtain ⟨c₄, g₄, p₄, s₄, ev⟩ := s₃.gives (a := a) (o := o) rfl (s := {left}) (singleton_subset_iff.2 (mem_sdiff.1 ml).1) (fun i => .handed (markIn S w₃ · i)) (fun _ => .complaint liar)
    (fun j => { sealer o st t y j with live := false }) fun j u => by
      obtain rfl : j = left := mem_singleton.1 (mem_sdiff.1 u).1
      refine ⟨?_, rfl, two_ne_zero⟩
      rw [if_pos (mem_sdiff.1 ml).1]
      refine Eq.trans ?_ (eval_handed (o := o) (s := st left) (a := sealer o st t y left) (marks := (markIn S w₃ · left)) (tg _ ▸ (mem_sort _).2 (by decide : liar ∈ S.erase left))
        fun k q => ?_)
      · unfold Proc.take
        rw [if_neg (not_not.2 (by rfl))]
        exact congrArg _ (if_pos ⟨rfl, le_rfl⟩)
      · have q : k ∈ S.erase left := tg _ ▸ (mem_sort _).1 q
        show decide (markIn S w₃ k left = o (.inr (.keyed ((st left).2.1 k) (.mark .view k left v)))) = _
        rw [mark k q, zero]
        refine decide_eq_decide.2 ⟨fun e n => hb ?_, fun n => if_neg fun e => n e.1⟩
        subst n; exact (if_pos ⟨rfl, rfl⟩ : tag liar left = bad).symm.trans e
  obtain ⟨h₃, m₃, un⟩ := one_shut (o := o) (B := beside D a W) (v := v) (s := S) (S := S) (last := fun j => j ∉ t.signers ∧ (thirdStep t liar).step matches .commit) (fun j u => nomatch u.2)
    (c := fun _ => 0) (w := w₃) (tag := tag) (due := dueAt o K .view v S) (m := m) (mem_sdiff.1 ml).1 e₃
    (fun j u => congrArg total (List.map_congr_left fun k _ => if_neg fun q => (mem_erase.1 u).1 q.2))
    (by subst hs; exact hu) h₂ ((), c₃)
  have un := un _ _ _ (g₄ W h₃)
  rw [show sorted {left} S _ _ = { disputes := [{left, liar}] } by
    have lS : liar ∈ S := by decide
    simp [sorted, sort_singleton, show left ∉ four.corrupt by decide, lS, show liar ≠ left by decide]] at un
  have run := top o (funext ho.1) a W rfl rfl { disputes := [{left, liar}] } h₃ c₄ (go _ _ _ (by
    rw [engine_third, early]
    refine (tg _).symm ▸ (g₃ W h₂).bind ?_
    dsimp only
    rw [if_neg (by show ¬ 2 = 1; omega)]
    refine Goes.bind (a := .inl { disputes := [{left, liar}] }) (Goes.map (Sum.map id _) (a := .inl _) ?_) (.pure _)
    unfold Record.opened
    exact un.bind (.pure _)))
  refine ⟨W, _, run, by rw [p₄, p₃, p₂]; exact kept, s₄.budget (g := left) (mem_sdiff.1 ml).1 ml, ?_, chosen, rfl, by decide, by decide, rfl, _, _,
    ev left (by decide)⟩
  exact m₃ ▸ m₂.trans (empty_union _).subset
end MoulinMajority.Sealed.Identify
