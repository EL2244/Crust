import MoulinMajority.Proof.ByteGauss
import MoulinMajority.Proof.LinkHideLayer
import MoulinMajority.Proof.LinkHideRest
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
variable {G : Setup} {M : ℕ}

abbrev KC (M : ℕ) := Keyed.Cell Common.Dig (Hd M) Rest
abbrev KA (M : ℕ) : KC M → Type := Keyed.Cell.Ans fun _ : Rest => Stream
abbrev LA := Two Cell.Ans Names.Ans
abbrev BA (M : ℕ) := Two LA (KA M)
abbrev νL := laws Cell.law Names.law
abbrev νK (M : ℕ) : (c : KC M) → PMF (KA M c) := Keyed.Cell.law fun _ : Rest => unif Stream
abbrev νB (M : ℕ) := laws νL (νK M)
scoped instance : DecidableEq (Cell ⊕ Names) := fun a b => propDecidable (a = b)
scoped instance : DecidableEq ((Cell ⊕ Names) ⊕ KC M) := fun a b => propDecidable (a = b)
def Alike (z : Cell ⊕ Names) : Prop := Free z ∨ ∃ w y, z = .inl (.pub (.g w y)) ∧ ¬ Led y
abbrev ledAt (n : Common.Dig) (x : Rest) : Cell ⊕ Names := .inl (.pub (.g x.1 (encode [List.ofFn n] ++ x.2)))
theorem ledAt_inj {n n' x x'} (h : ledAt n x = ledAt n' x') : n = n' ∧ x = x' := by
  simp only [ledAt, Sum.inl.injEq, Cell.pub.injEq, Fun.g.injEq] at h
  exact ⟨(led_inj h.2).1, Prod.ext h.1 (led_inj h.2).2⟩
theorem Alike.ne_led {z} (h : Alike z) (n x) : z ≠ ledAt n x := by
  rintro rfl; rcases h with h | ⟨w, y, e, h⟩
  · exact h
  · cases e; exact h ⟨n, List.prefix_append ..⟩
abbrev runAt (x : ℕ × Bytes) : Cell ⊕ Names := .inl (.own (1, x.1, label "run", x.2))
theorem Alike.ne_run {z} (h : Alike z) (x) : z ≠ runAt x := by
  rintro rfl; rcases h with (h | h) | ⟨w, y, e, -⟩
  exacts [absurd h (show (1 : Fin 3) ≠ 0 by decide), h.2 rfl, by cases e]
theorem Alike.ne_name {z} (h : Alike z) (c) : z ≠ .inr (.name c) := by
  rintro rfl; rcases h with h | ⟨w, y, e, -⟩
  exacts [h, by cases e]
def head (u : Stream) : Common.Dig := fun i => u (i.castLE (by decide))
theorem head_law : (unif Stream).map head = unif Common.Dig := Byte.marginal _ (Fin.castLE_injective _)
theorem read_head (u : Stream) : u.read 0 64 = List.ofFn (head u) := by
  refine List.ext_getElem (by simp [Stream.read]) fun i h _ => ?_
  have l : i < 64 := by simpa [Stream.read] using h
  simp only [Stream.read, List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add, nth, head]
  rw [dif_pos (by omega)]; rfl
def nameVal (s : HiddenStore G) (T : Tab LA) (c : ℕ) : Option Common.Dig :=
  (s.made.find? (·.2 = c)).elim (T (.inr (.name c))) fun x => (T (runAt x.1)).map head
structure Early (s : HiddenStore G) (w : ℕ) (T : Tab LA) (T' : Tab (BA M)) : Prop where
  alike : ∀ z, Alike z → T' (.inl z) = T z
  base : ∀ n x, T' (.inr (.base n x)) = T (ledAt n x)
  name : ∀ h : Fin M, T' (.inr (.name (h, false))) = nameVal s T h
  wide : ∀ h : Fin M, w ≤ h → T' (.inr (.name (h, true))) = none
  runs : ∀ x, x ∉ s.made.map (·.1) → T (runAt x) = none
  seeds : ∀ c, s.names.length ≤ c → T (.inr (.name c)) = none
variable {s s' : HiddenStore G} {w : ℕ} {T : Tab LA} {T' : Tab (BA M)}
theorem nameVal_update {z} (v) (a : ∀ x, z ≠ runAt x) (b : ∀ c, z ≠ .inr (.name c)) (c) : nameVal s (update T z v) c = nameVal s T c := by
  unfold nameVal; cases s.made.find? (·.2 = c) with
  | none => exact update_of_ne (b c).symm ..
  | some x => exact congrArg (Option.map head) (update_of_ne (a x.1).symm ..)
theorem Early.put_alike (j : Early s w T T') {z} (h : Alike z) (v) : Early s w (update T z v) (update T' (.inl z) v) := by
  refine ⟨fun z' h' => ?_, fun n x => ?_, fun c => ?_, fun c l => ?_, fun x m => ?_, fun c l => ?_⟩
  · by_cases e : z' = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (by simpa using e), j.alike z' h']
  · rw [update_of_ne (by simp), update_of_ne (h.ne_led n x).symm, j.base]
  · rw [update_of_ne (by simp), nameVal_update _ h.ne_run h.ne_name, j.name]
  · rw [update_of_ne (by simp), j.wide c l]
  · rw [update_of_ne (h.ne_run x).symm, j.runs x m]
  · rw [update_of_ne (h.ne_name c).symm, j.seeds c l]
theorem Early.put_base (j : Early s w T T') (n x) (v : Option Stream) :
    Early s w (update T (ledAt n x) v) (update T' (.inr (.base n x)) v) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c => ?_, fun c l => ?_, fun y m => ?_, fun c l => ?_⟩
  · rw [update_of_ne (by simp), update_of_ne (h'.ne_led n x), j.alike z' h']
  · by_cases e : n' = n ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne fun u => e (ledAt_inj u), j.base]
  · rw [update_of_ne (by simp), nameVal_update _ (by simp [ledAt, runAt]) (by simp [ledAt]), j.name]
  · rw [update_of_ne (by simp), j.wide c l]
  · rw [update_of_ne (by simp [ledAt, runAt]), j.runs y m]
  · rw [update_of_ne (by simp [ledAt]), j.seeds c l]
theorem find_made (v : Valid s) {c : ℕ} {x} (h : s.made.find? (·.2 = c) = some x) : x ∈ s.made ∧ x.2 = c :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem Early.put_seed (j : Early s w T T') (h : Fin M) (l : h.val < s.names.length) (e : s.made.find? (·.2 = h.val) = none)
    (v : Option Common.Dig) : Early s w (update T (.inr (.name h)) v) (update T' (.inr (.name (h, false))) v) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c => ?_, fun c l => ?_, fun y m => ?_, fun c l' => ?_⟩
  · rw [update_of_ne (by simp), update_of_ne (h'.ne_name _), j.alike z' h']
  · rw [update_of_ne (by simp), update_of_ne (by simp [ledAt]), j.base]
  · by_cases u : c = h
    · subst u; rw [update_self, nameVal, e, Option.elim_none, update_self]
    · rw [update_of_ne (by simpa using u), j.name]; unfold nameVal
      cases s.made.find? (·.2 = c.val) with
      | none => rw [Option.elim_none, Option.elim_none, update_of_ne (by simpa [Fin.val_inj] using u)]
      | some x => exact congrArg (Option.map head) (update_of_ne (by simp [runAt]) ..).symm
  · rw [update_of_ne (by simp), j.wide c l]
  · rw [update_of_ne (by simp [runAt]), j.runs y m]
  · rw [update_of_ne (by simp; omega), j.seeds c l']
theorem Early.put_run (j : Early s w T T') (val : Valid s) (h : Fin M) {x} (e : s.made.find? (·.2 = h.val) = some x) (u : Stream) :
    Early s w (update T (runAt x.1) (some u)) (update T' (.inr (.name (h, false))) (some (head u))) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c => ?_, fun c l => ?_, fun y m => ?_, fun c l' => ?_⟩
  · rw [update_of_ne (by simp), update_of_ne (h'.ne_run _), j.alike z' h']
  · rw [update_of_ne (by simp), update_of_ne (by simp [ledAt, runAt]), j.base]
  · by_cases a : c = h
    · subst a; rw [update_self, nameVal, e, Option.elim_some, update_self]; rfl
    · rw [update_of_ne (by simpa using a), j.name]; unfold nameVal
      cases f : s.made.find? (·.2 = c.val) with
      | none => rw [Option.elim_none, Option.elim_none, update_of_ne (by simp)]
      | some x' =>
        refine congrArg (Option.map head) (update_of_ne (fun q => a (Fin.ext ?_)) ..).symm
        simp only [runAt, Sum.inl.injEq, Cell.own.injEq, Prod.mk.injEq, true_and] at q
        rw [← (find_made val f).2, ← (find_made val e).2]
        exact ((val.2 _ (find_made val f).1).2 _ (find_made val e).1).1 (Prod.ext q.1 q.2)
  · rw [update_of_ne (by simp), j.wide c l]
  · refine (update_of_ne (fun q => m ?_) ..).trans (j.runs y m)
    simp only [runAt, Sum.inl.injEq, Cell.own.injEq, Prod.mk.injEq, true_and] at q
    exact List.mem_map.2 ⟨x, (find_made val e).1, (Prod.ext q.1 q.2).symm⟩
  · rw [update_of_ne (by simp [runAt]), j.seeds c l']
theorem Early.put_wide (j : Early s w T T') (h : Fin M) (e : h.val = w) (v) :
    Early s (w + 1) T (update T' (.inr (.name (h, true))) v) :=
  ⟨fun z a => by rw [update_of_ne (by simp), j.alike z a], fun n x => by rw [update_of_ne (by simp), j.base],
    fun c => by rw [update_of_ne (by simp), j.name],
    fun c l => by rw [update_of_ne (by simp [Fin.ext_iff]; omega), j.wide c (by omega)], j.runs, j.seeds⟩
theorem Early.next (j : Early s w T T') (val : Valid s) (n : Next s s') : Early s' w T T' := by
  have len : s.names.length ≤ s'.names.length := by
    obtain ⟨-, -, ⟨a, -⟩ | ⟨e, a, -⟩ | ⟨key, a, -⟩⟩ := n <;> simp [a]
  refine ⟨j.alike, j.base, fun h => (j.name h).trans ?_, j.wide, fun x m => j.runs x fun q => m ?_, fun c l => j.seeds c (len.trans l)⟩
  · obtain ⟨-, -, ⟨-, b⟩ | ⟨e, -, b, -⟩ | ⟨key, -, b⟩⟩ := n
    · simp only [nameVal, b]
    · simp only [nameVal, b]
    · unfold nameVal; rw [b, List.find?_append]
      cases f : s.made.find? (·.2 = h.val) with
      | some x => rfl
      | none =>
        simp only [Option.none_or, List.find?_singleton]; split
        · next q =>
          cases o : s.made.lookup key with
          | some c => rw [o] at q; exact absurd q (List.find?_eq_none.1 f _ (lookup_mem o))
          | none =>
            rw [o] at q
            rw [Option.elim_none, Option.elim_some, j.seeds _ (of_decide_eq_true q).le, j.runs key fun m => ?_]; · rfl
            obtain ⟨y, m, e⟩ := List.mem_map.1 m; exact lookup_none o y m e
        · rfl
  · obtain ⟨-, -, ⟨-, b⟩ | ⟨e, -, b, -⟩ | ⟨key, -, b⟩⟩ := n <;> rw [b]
    exacts [q, q, by rw [List.map_append]; exact List.mem_append_left _ q]
end MoulinMajority.Linking.Hide
