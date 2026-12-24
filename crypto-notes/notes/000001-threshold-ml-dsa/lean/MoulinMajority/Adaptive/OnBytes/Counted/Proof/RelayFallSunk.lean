import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFallBase
/-! # The host is down, and its encapsulations are shown -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {Q : Type} {R : Q → Type} {J : Port Q R} {h : Party G} {l : List Fact} {n' : ℕ}

theorem reveal_made : Made 400 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (n : ℕ) w u, store β j p s w → hid n u → n < s.cts.length →
    n ∉ s.shownKems → Ev E (pair w u) { s with shownKems := s.shownKems ++ [n] } (store β j p) g (2 ^ 17) := by
  apply Exists.intro; refine ⟨fun G E β j p s n w u g g' l o => ?_, ?_⟩
  · have : Has _ s w := ⟨g⟩; have : Has _ n u := ⟨g'⟩
    have k := g.1
    have l' : n < s.caps.length := k.lens.1 ▸ l
    have e : (s.caps.zip s.cts)[n]? = some (s.caps[n], s.cts[n]) := List.getElem?_zip_eq_some.2 ⟨by simp, by simp⟩
    have a : (s.shownKems ++ [n]).Nodup ∧ ∀ c ∈ s.shownKems ++ [n], c < s.cts.length :=
      ⟨List.nodup_append.2 ⟨k.shown.1, by simp, fun x q y q' r => o (List.mem_singleton.1 q' ▸ r ▸ q)⟩,
        fun c q => (List.mem_append.1 q).elim (k.shown.2 c) fun q => List.mem_singleton.1 q ▸ l⟩
    have a' : s.shownKems.length < j := by
      have := (List.subperm_of_subset a.1 fun c q => List.mem_range.2 (a.2 c q)).length_le
      have := (g.2.2 5).2
      simp only [List.length_append, List.length_singleton, List.length_range] at *; omega
    apply Ev.le
    · apply Ev.keep ((inferInstance : Ev E (pair w u) (s.caps.zip s.cts)[n]? _ _ _).comp (c' := .snd) (m' := 1) (e' := (s.caps[n].2, s.cts[n].2))
        (r' := fun x t => sized 520 x.1 t.fst.snd ∧ sized (2 ^ 14) x.2 t.snd.snd) fun t q => ⟨_, _, rfl, by rw [e] at q; exact ⟨q.2.1.2, q.2.2.2⟩, le_rfl⟩)
      intro t q
      have S : Ev E (pair (pair w u) t) s (store β j p) _ _ := inferInstance
      have X : Ev E (pair (pair w u) t) (s.caps[n].2, s.cts[n].2) (sized 17000) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd (.comp .snd .snd))) 11 :=
        ⟨_, _, rfl, ⟨by change pair t.fst.snd t.snd.snd = _; rw [q.1.1, q.2.1]; rfl, by
          have := q.1.2; have := q.2.2; change t.fst.snd.size + t.snd.snd.size + 1 ≤ _; omega⟩, le_rfl⟩
      have Y := Ev.caseOption (r' := maybe (Cost.both cnt cnt)) (fun o : Option (ℕ × ℕ) => o.or (some (n, s.shownKems.length)))
        (ev_read (h := S) 2 X fun _ => id)
        (evAs (some (n, s.shownKems.length)) (h := Ev.want (r := maybe (Cost.both hid hid)))
          fun _ e => ⟨e.1, sized_le (by decide) e.2.1, sized_le (by decide) e.2.2⟩) fun z => evSome z.ok
      have I := Ev.insert (E := E) (v := pair (pair w u) t) (x := n) (s := s.shownKems) (s' := s.shownKems ++ [n]) inferInstance inferInstance
        (by simp [or_comm])
      refine ev_done (ev_put 23 (ev_put 22 (ev_put 2 (ev_begin _ S) ((ev_write ((ev_slot 2 S).as fun _ => id) X Y fun z => ?_).as fun _ => id))
        (I.as fun _ => id)) ((ev_next inferInstance a').as fun _ r => show upto j (s.shownKems ++ [n]).length _ by simpa using r))
        { k with shown := a } g.2.1
      simp only [List.zipIdx_append, List.find?_append, HiddenStore.secret]
      split_ifs with r
      · subst r; congr 1; simp [l, l', Prod.ext_iff]
      · refine (congrArg _ (List.find?_cons_of_neg fun e => r ?_)).trans (Option.or_none ..)
        obtain ⟨x, q, e⟩ := of_decide_eq_true e
        rw [List.getElem?_eq_getElem l'] at e; rw [List.getElem?_eq_getElem l] at q; cases q
        exact Prod.ext e.1.symm e.2.symm
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem weight_down (o : h ∉ s.down) : weight { s with down := s.down ++ [h], pos := 2 ^ 25 } + mass s h = weight s := by
  rw [show weight s = _ from (Finset.sum_erase_add (a := h) _ _ (by simpa using o)).symm]
  exact congrArg (· + _) (Finset.sum_congr (by ext x; simp [and_comm]) fun _ _ => rfl)
theorem sunk_made : Made 1500 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (h : Party G) w u, store β j p s w → seat h u → h ∉ s.down →
    Ev E (pair w u) (sunk s h) (store β j (p - mass s h)) g ((encsOf s h).length * 2 ^ 18 + 2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E β j p s h w u g g' o => ?_, ?_⟩
  · have : Has _ s w := ⟨g⟩; have : Has _ h u := ⟨g'⟩
    have few : (encsOf s h).length < 2 ^ 330 := by
      have := (List.length_filter_le ..).trans_eq List.length_range (a := (encsOf s h).length)
      have := (g.2.2 5).2; have := g.1.cap; omega
    have S : Ev E (pair w u) s (store β j p) _ _ := inferInstance
    let t (d : List ℕ) : HiddenStore G := { s with shownKems := s.shownKems ++ d.filter (· ∉ s.shownKems) }
    have e : (encsOf s h).filter (· ∉ s.shownKems) = s.falling h := by
      simp only [encsOf, HiddenStore.falling, List.filter_filter, Ends]; congr 1; funext x; simp
    have A := Ev.walk (e := t (encsOf s h)) (s₁ := store β j p) (m'' := 2 ^ 17 + 700) (r := hid) (k := (encsOf s h).length) (fun d => store β j p (t d))
      ((ev_back (ev_read (h := S) 29 (g := fun h => (encsOf s h).reverse) inferInstance fun _ => id) few).as fun _ => id) S (fun _ q => by simpa [t] using q)
      (fun d y l q a b r r' => by
        have : Has _ y a := ⟨r⟩
        have n : (encsOf s h).Nodup := List.nodup_range.filter _
        have i : y < s.cts.length := List.mem_range.1 (List.mem_filter.1 (q ▸ by simp : y ∈ encsOf s h)).1
        refine ((inferInstance : Ev E _ (y ∈ s.shownKems) _ _ _).branch (fun _ => test_zero) (fun x => Ev.soFar (by simpa [t, x] using r'))
          fun x => (((Ev.soFar r').two (ev_snd r)).comp fun _ ⟨_, _, z, k, k'⟩ => z ▸ reveal_made.spec G E β j p (t d) y _ _ k k' i ?_).as
            fun _ k => by simpa [t, x] using k).le (by decide +kernel)
        rw [q] at n
        simp only [t, List.mem_append, List.mem_filter, not_or]
        exact ⟨x, fun z => (List.nodup_append.1 n).2.2 y z.1 y (by simp) rfl⟩) fun _ => id
    apply Ev.le
    · apply Ev.keep A
      intro a r
      rw [show t (encsOf s h) = { s with shownKems := s.shownKems ++ s.falling h } by simp only [t, e]] at r
      have T : Ev E (pair (pair w u) a) _ (store β j p) _ _ := ev_snd r
      have I := Ev.insert (x := h) (s := s.down) (s' := s.down ++ [h]) ((ev_slot 21 T).as fun _ => id) inferInstance (by simp [or_comm])
      exact ev_done (ev_put 27 (ev_put 21 (ev_begin (sunk s h) T) (I.as fun _ => id)) (((ev_num (2 ^ 25) 27).upto le_rfl).as fun _ => id))
        { r.1 with last := fun x => absurd x (lt_irrefl _), coins := fun x q z =>
          let ⟨y, q, z⟩ := r.1.coins x q z; ⟨y, List.mem_append_left _ q, z⟩ }
        (Nat.le_sub_of_add_le ((weight_down (s := { s with shownKems := s.shownKems ++ s.falling h }) o).trans_le r.2.1))
    · have := Nat.mul_le_mul_left (encsOf s h).length (Nat.size_le.2 few)
      simp only [Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
