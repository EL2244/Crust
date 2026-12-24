import Glaze.Game.Quantum.Proof.Tosses.KeysAllBase
/-! # Hidden names on any set of rests: the two worlds are the two games -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
namespace Names
open Common Common.Hop Common.Hop.Key Common.Hop.Keyed Classical Function
open scoped ENNReal
variable {N X : Type} {Y : X → Type} [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))

/-! ## World false is the late world -/
theorem late_all (p : Prog _ (Keyed.Call.Reply (N := N) Y (Eq (α := X))) Bool) : ∀ (s : Set X) (l : List (X × N)) T T',
    (∀ x, T (.name x) = (l.find? (·.1 = x)).map (·.2)) → (∀ x, x ∈ s ↔ T (.name x) ≠ none) → (∀ a ∈ l, T (.name a.1) = some a.2) →
    (∀ n x o, Key.held T n x o = Key.held T' n x o) →
    lv (Cell.law ν) (callAll false) (fun a _ => indB a) p s T = lv (Cell.law ν) (lateCall Eq) (fun a _ => indB a) p l T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ _ => by rw [lv_ret, lv_ret]
  | draw q k ih => exact fun s l T T' a b c d => by rw [lv_draw, lv_draw]; exact congrArg _ (funext fun y => ih y s l T T' a b c d)
  | ask c k ih =>
    intro s l T T' names mem fit cells
    have one {n : N} {x : X} (o : Option X) (k : Y x → Prog _ (Keyed.Call.Reply (N := N) Y (Eq (α := X))) Bool)
        (ih : ∀ y T T', (∀ h, T (.name h) = (l.find? (·.1 = h)).map (·.2)) → (∀ x, x ∈ s ↔ T (.name x) ≠ none) → (∀ a ∈ l, T (.name a.1) = some a.2) →
          (∀ n x o, Key.held T n x o = Key.held T' n x o) →
          lv (Cell.law ν) (callAll false) (fun a _ => indB a) (k y) s T = lv (Cell.law ν) (lateCall Eq) (fun a _ => indB a) (k y) l T') :
        onward (Cell.law ν) (callAll false) (fun a _ => indB a) k (rd n x s o) T =
          onward (Cell.law ν) (lateCall Eq) (fun a _ => indB a) k (rd n x l o) T' := by
      rw [onward_rd, onward_rd, cells]
      cases Key.held T' n x o with
      | some y => exact ih y T T' names mem fit cells
      | none =>
        refine congrArg (Common.avg (ν x)) (funext fun y => ih y _ _ (by simpa only [put_name] using names) (by simpa only [put_name] using mem)
          (by simpa only [put_name] using fit) fun n' x' o' => ?_)
        have := cells n' x' o'
        cases o <;> cases o' <;> simp only [Key.held, put] at this ⊢ <;> simp only [update_apply_equiv_apply, Function.update, this]
    rcases c with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · rw [lv_on k s (q := look false s n x s) rfl, lv_on k l (q := rd n x l (shownAt Eq l n x)) rfl]
      unfold look
      cases e : T (.name x) with
      | none =>
        rw [if_neg (by simp [mem, e]), show shownAt Eq l n x = none by
          simp only [shownAt, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
          exact fun a m c => by have := fit a m; rw [c.2, e] at this; cases this]
        exact one none k fun y => ih y s l
      | some m =>
        rw [if_pos (by simp [mem, e]), onward_some e, show shownAt Eq l n x = pick m n x from ?_]
        · exact one _ k fun y => ih y s l
        unfold shownAt pick
        cases o : l.find? fun p => p.2 = n ∧ p.1 = x with
        | some a =>
          have c := List.find?_some o
          simp only [decide_eq_true_eq] at c
          have := fit a (List.mem_of_find?_eq_some o)
          rw [c.2, e, c.1] at this
          rw [if_pos (Option.some.inj this), ← c.2]; rfl
        | none =>
          simp only [List.find?_eq_none, decide_eq_true_eq] at o
          rw [names] at e
          obtain ⟨a, f, rfl⟩ := Option.map_eq_some_iff.1 e
          have c := List.find?_some f
          rw [if_neg fun u => o a (List.mem_of_find?_eq_some f) ⟨u, by simpa using c⟩]; rfl
    · exact one (n := Classical.arbitrary N) (some h) k fun y => ih y s l
    · cases o : l.find? (·.1 = h) with
      | some a =>
        have e : T (.name h) = some a.2 := by rw [names, o]; rfl
        rw [lv_now (h := lateCall Eq) (r := (a.2, l)) k (by simp only [lateCall, o])]
        rw [lv_on k s (q := .ask (.name h) fun n => .ret (n, insert h s)) rfl, onward_some e, onward_ret]
        refine ih a.2 _ l T T' names (fun x => ?_) fit cells
        rw [← mem, Set.mem_insert_iff]
        exact ⟨fun c => c.elim (fun c => by rw [c, mem, e]; simp) id, .inr⟩
      | none =>
        have e : T (.name h) = none := by rw [names, o]; rfl
        rw [lv_coin (h := lateCall Eq) (p := Common.unif N) (g := fun n => (n, l ++ [(h, n)])) k (by simp only [lateCall, o])]
        rw [lv_on k s (q := .ask (.name h) fun n => .ret (n, insert h s)) rfl, onward_none e]
        refine congrArg (Common.avg _) (funext fun n => ih n (insert h s) _ _ T' (fun x => ?_) (fun x => ?_) (fun a m => ?_) fun n' x o' => ?_)
        · by_cases c : x = h
          · subst c; simp [List.find?_append, o]
          · rw [update_of_ne (by simpa using c), names]; simp [List.find?_append, Ne.symm c]
        · by_cases c : x = h
          · subst c; simp
          · rw [update_of_ne (by simpa using c), ← mem]; simp [c]
        · rcases List.mem_append.1 m with m | m
          · have f := fit a m
            rw [update_of_ne (fun u => by rw [Cell.name.inj u, e] at f; cases f), f]
          · rw [List.mem_singleton.1 m]; simp
        · rw [← cells]; cases o' <;> simp [Key.held]

/-! ## The early world is world true -/
structure Tie (T T' : Tab (Cell.Ans (N := N) (H := X) Y)) : Prop where
  names : ∀ x, T (.name x) = T' (.name x)
  known : ∀ x m n, T' (.name x) = some m → T (.base n x) = Key.held T' n x (pick m n x)
  blank : ∀ x n, T' (.name x) = none → T (.base n x) = none ∧ T' (.base n x) = none ∧ T' (.own x x) = none
theorem early_all (p : Prog _ (Keyed.Call.Reply (N := N) Y (Eq (α := X))) Bool) : ∀ (s : Set X) T T', Tie T T' →
    lv (Cell.law ν) (earlyCall Eq) (fun a _ => indB a) p () T = lv (Cell.law ν) (callAll true) (fun a _ => indB a) p s T' := by
  induction p with
  | ret a => exact fun _ _ _ _ => by rw [lv_ret, lv_ret]
  | draw q k ih => exact fun s T T' r => by rw [lv_draw, lv_draw]; exact congrArg _ (funext fun y => ih y s T T' r)
  | ask c k ih =>
    intro s T T' r
    have named (x : X) (u : ∀ T T' m, Tie T T' → T' (.name x) = some m → lv (Cell.law ν) (earlyCall Eq) (fun a _ => indB a) (.ask c k) () T =
        lv (Cell.law ν) (callAll true) (fun a _ => indB a) (.ask c k) s T') : lv (Cell.law ν) (earlyCall Eq) (fun a _ => indB a) (.ask c k) () T =
        lv (Cell.law ν) (callAll true) (fun a _ => indB a) (.ask c k) s T' := by
      cases e : T' (.name x) with
      | some m => exact u T T' m r e
      | none =>
        rw [lv_fill ((r.names x).trans e), lv_fill e]
        refine congrArg _ (funext fun m => u _ _ m ⟨fun x' => ?_, fun x' m' n a => ?_, fun x' n a => ?_⟩ (by simp))
        · simp only [Function.update, r.names]
        · have : ∀ o, Key.held (update T' (.name x) (some m)) n x' o = Key.held T' n x' o := fun o => by cases o <;> simp [Key.held]
          rw [update_of_ne (by simp), this]
          by_cases c : x' = x
          · subst c; have b := r.blank x' n e; rw [b.1, pick]; split_ifs; exacts [b.2.2.symm, b.2.1.symm]
          · exact r.known x' m' n (by rwa [update_of_ne (by simpa using c)] at a)
        · have c : x' ≠ x := fun c => by subst c; simp at a
          rw [update_of_ne (by simpa using c)] at a
          simpa using r.blank x' n a
    have one {n m : N} {x : X} {T T'} (r : Tie T T') (e : T' (.name x) = some m) (k : Y x → Prog _ (Keyed.Call.Reply (N := N) Y (Eq (α := X))) Bool)
        (ih : ∀ y T T', Tie T T' → lv (Cell.law ν) (earlyCall Eq) (fun a _ => indB a) (k y) () T = lv (Cell.law ν) (callAll true) (fun a _ => indB a) (k y) s T') :
        onward (Cell.law ν) (earlyCall Eq) (fun a _ => indB a) k (rd n x () none) T =
          onward (Cell.law ν) (callAll true) (fun a _ => indB a) k (rd n x s (pick m n x)) T' := by
      rw [onward_rd, onward_rd, Key.held, r.known x m n e]
      cases Key.held T' n x (pick m n x) with
      | some y => exact ih y T T' r
      | none =>
        refine congrArg (Common.avg (ν x)) (funext fun y => ih y _ _ ⟨by simpa only [put_name] using r.names, fun x' m' n' a => ?_, fun x' n' a => ?_⟩)
        · rw [put_name] at a
          have b := r.known x' m' n' a
          by_cases c : x' = x
          · subst c
            obtain rfl : m' = m := Option.some.inj (a.symm.trans e)
            by_cases d : n' = n
            · subst d; unfold pick; split_ifs <;> simp [put, Key.held]
            · rw [put, update_of_ne (by simpa using d), b]
              unfold pick; split_ifs with u v v
              · exact absurd (u.symm.trans v) d
              all_goals simp [put, Key.held, d]
          · rw [put, update_of_ne (by simp [c]), b]
            unfold pick; split_ifs <;> simp [put, Key.held, c]
        · rw [put_name] at a
          have c : x' ≠ x := fun c => by subst c; rw [e] at a; cases a
          have b := r.blank x' n' a
          unfold pick; split_ifs <;> simpa [put, c] using b
    rcases c with ⟨n, x⟩ | ⟨h, x, rfl⟩ | h
    · refine named x fun T T' m r e => ?_
      rw [lv_on k () (q := rd n x () none) rfl, lv_on k s (q := look true s n x s) rfl, look, if_pos (.inl rfl), onward_some e]
      exact one r e k fun y => ih y s
    · refine named h fun T T' m r e => ?_
      rw [lv_on k () (q := .ask (.name h) fun n => rd n h () none) rfl, onward_some ((r.names h).trans e),
        lv_on k s (q := rd m h s (pick m m h)) (by rw [pick, if_pos rfl]; rfl)]
      exact one r e k fun y => ih y s
    · refine named h fun T T' m r e => ?_
      rw [lv_on k () (q := .ask (.name h) fun n => .ret (n, ())) rfl, onward_some ((r.names h).trans e),
        lv_on k s (q := .ask (.name h) fun n => .ret (n, insert h s)) rfl, onward_some e]
      exact ih m _ T T' r
end Names

open Common Common.Hop Common.Hop.Key Common.Hop.Keyed Names in
theorem keysAll : KeysAll := fun N X Y _ _ _ ν B v bounds => by
  intro μ
  have near := ((bounds 1 0).1 μ (by positivity)).1 _ _ _ _ (Key.relay Eq)
    (relay_fits Eq B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (hostAll ν)
    (fun a _ => .ret a) (hostAll_ok ν) (hiddenAll ν)
  rw [relay_run, chanceAll, chanceAll] at near
  have e : early Eq ν = Hop.box (Cell.law ν) () (earlyCall (N := N) Eq) fun _ => True := by
    unfold early; congr 1
  have e' : late Eq ν = Hop.box (Cell.law ν) [] (lateCall (N := N) Eq) fun _ => True := by
    unfold late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, e', box_eq, box_eq, early_all ν (B ()) ∅ _ (fun _ => none) ⟨fun _ => rfl, nofun, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩,
    ← late_all ν (B ()) ∅ [] (fun _ => none) _ (fun _ => rfl) (by simp) nofun fun _ _ _ => rfl]
  exact near
end Glaze.Game.Quantum.Tossing
