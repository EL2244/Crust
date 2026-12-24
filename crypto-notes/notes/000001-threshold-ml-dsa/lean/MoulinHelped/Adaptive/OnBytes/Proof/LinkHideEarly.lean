import MoulinHelped.Proof.LinkPlaceBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideCells
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
variable {G : Setup} {M : ℕ}

theorem head_headed (u : Stream) (n : Common.Dig) : head (headed u (List.ofFn n)) = n := by
  funext i; unfold head headed; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (show ((i.castLE (by decide) : Fin (2 ^ 25)) : ℕ) < 64 from i.2)]; rfl
theorem headed_head (u : Stream) : headed u (List.ofFn (head u)) = u := by
  funext p; unfold headed; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split <;> simp [head]
theorem headed_twice (u : Stream) (n n' : Common.Dig) : headed (headed u (List.ofFn n')) (List.ofFn n) = headed u (List.ofFn n) := by
  funext p; unfold headed; simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split <;> simp
theorem headed_law : unif Stream = (unif Stream).bind fun u => (unif Common.Dig).map fun n => headed u (List.ofFn n) :=
  (MoulinHelped.Linking.Place.unif_lens head (fun n u => headed u (List.ofFn n)) headed_head (fun n u => head_headed u n) fun n n' u => headed_twice u n n').symm
theorem runAt_inj {x y} (h : runAt x = runAt y) : x = y := by
  simp only [runAt, Sum.inl.injEq, Cell.own.injEq, Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2
def nameVal (s : HiddenStore G) (T : Tab LA) (c : ℕ) : Option Common.Dig :=
  (s.made.find? (·.2 = c)).elim (T (.inr (.name c))) fun x => (T (runAt x.1)).map head
/-- The tables of level 5 and of the box with early names. K holds the heads that have been read. -/
structure Early (s : HiddenStore G) (K : ℕ × Bytes → Bytes → Prop) (T : Tab LA) (T' : Tab (BA M)) : Prop where
  alike : ∀ z, Alike z → (∀ x, z ≠ runAt x) → T' (.inl z) = T z
  base : ∀ n x, T' (.inr (.base n x)) = T (ledAt n x)
  name : ∀ h : Fin M, T' (.inr (.name (h, false))) = nameVal s T h
  free : ∀ x, x ∉ s.made.map (·.1) → T' (.inl (runAt x)) = T (runAt x) ∧ (x.1 ∉ keysOf s → T (runAt x) = none)
  tail : ∀ x ∈ s.made.map (·.1), T (runAt x) = none ∧ T' (.inl (runAt x)) = none ∨
    ∃ u u' : Stream, T (runAt x) = some u ∧ T' (.inl (runAt x)) = some u' ∧ headed u' (u.read 0 64) = u
  known : ∀ x b, K x b → ∃ u : Stream, T (runAt x) = some u ∧ u.read 0 64 = b
  seeds : ∀ c, s.names.length ≤ c → T (.inr (.name c)) = none
variable {s s' : HiddenStore G} {K K' : ℕ × Bytes → Bytes → Prop} {T : Tab LA} {T' : Tab (BA M)}
theorem nameVal_update {z} (v) (a : ∀ x ∈ s.made, z ≠ runAt x.1) (b : ∀ c, z ≠ .inr (.name c)) (c) : nameVal s (update T z v) c = nameVal s T c := by
  unfold nameVal; cases e : s.made.find? (·.2 = c) with
  | none => exact update_of_ne (b c).symm ..
  | some x => exact congrArg (Option.map head) (update_of_ne (a x (List.mem_of_find?_eq_some e)).symm ..)
theorem Early.weaken (j : Early s K T T') (h : ∀ x b, K' x b → ∃ u : Stream, T (runAt x) = some u ∧ u.read 0 64 = b) : Early s K' T T' :=
  { j with known := h }
/-- An update of two cells that are no cells of run keys. -/
theorem Early.other (j : Early s K T T') {z z'} (v v') (a : ∀ x, z ≠ runAt x) (a' : ∀ x, z' ≠ .inl (runAt x)) :
    (∀ x, x ∉ s.made.map (·.1) → update T' z' v' (.inl (runAt x)) = update T z v (runAt x) ∧ (x.1 ∉ keysOf s → update T z v (runAt x) = none)) ∧
    (∀ x ∈ s.made.map (·.1), update T z v (runAt x) = none ∧ update T' z' v' (.inl (runAt x)) = none ∨
      ∃ u u' : Stream, update T z v (runAt x) = some u ∧ update T' z' v' (.inl (runAt x)) = some u' ∧ headed u' (u.read 0 64) = u) ∧
    ∀ x b, K x b → ∃ u : Stream, update T z v (runAt x) = some u ∧ u.read 0 64 = b := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [update_of_ne (a x).symm, update_of_ne (a' x).symm]; exact j.free x
  · rw [update_of_ne (a x).symm, update_of_ne (a' x).symm]; exact j.tail x
  · rw [update_of_ne (a x).symm]; exact j.known x
theorem Early.put_alike (j : Early s K T T') {z} (h : Alike z) (r : ∀ x, z ≠ runAt x) (v) : Early s K (update T z v) (update T' (.inl z) v) := by
  obtain ⟨o1, o2, o3⟩ := j.other (z := z) (z' := .inl z) v v r fun x e => r x (Sum.inl.inj e)
  refine ⟨fun z' h' r' => ?_, fun n x => ?_, fun c => ?_, o1, o2, o3, fun c l => ?_⟩
  · by_cases e : z' = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (by simpa using e), j.alike z' h' r']
  · rw [update_of_ne (by simp), update_of_ne (h.ne_led n x).symm, j.base]
  · rw [update_of_ne (by simp), nameVal_update _ (fun x _ => r _) h.ne_name, j.name]
  · rw [update_of_ne (h.ne_name c).symm, j.seeds c l]
theorem Early.put_base (j : Early s K T T') (n x) (v : Option Stream) :
    Early s K (update T (ledAt n x) v) (update T' (.inr (.base n x)) v) := by
  obtain ⟨o1, o2, o3⟩ := j.other (z := ledAt n x) (z' := .inr (.base n x)) v v (by simp [ledAt, runAt]) (by simp)
  refine ⟨fun z' h' r' => ?_, fun n' x' => ?_, fun c => ?_, o1, o2, o3, fun c l => ?_⟩
  · rw [update_of_ne (by simp), update_of_ne (h'.ne_led n x), j.alike z' h' r']
  · by_cases e : n' = n ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne fun u => e (ledAt_inj u), j.base]
  · rw [update_of_ne (by simp), nameVal_update _ (by simp [ledAt, runAt]) (by simp [ledAt]), j.name]
  · rw [update_of_ne (by simp [ledAt]), j.seeds c l]
theorem find_made (v : Valid s) {c : ℕ} {x} (h : s.made.find? (·.2 = c) = some x) : x ∈ s.made ∧ x.2 = c :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem Early.put_seed (j : Early s K T T') (h : Fin M) (l : h.val < s.names.length) (e : s.made.find? (·.2 = h.val) = none)
    (v : Option Common.Dig) : Early s K (update T (.inr (.name h)) v) (update T' (.inr (.name (h, false))) v) := by
  obtain ⟨o1, o2, o3⟩ := j.other (z := .inr (.name h)) (z' := .inr (.name (h, false))) v v (by simp [runAt]) (by simp)
  refine ⟨fun z' h' r' => ?_, fun n' x' => ?_, fun c => ?_, o1, o2, o3, fun c l' => ?_⟩
  · rw [update_of_ne (by simp), update_of_ne (h'.ne_name _), j.alike z' h' r']
  · rw [update_of_ne (by simp), update_of_ne (by simp [ledAt]), j.base]
  · by_cases u : c = h
    · subst u; rw [update_self, nameVal, e, Option.elim_none, update_self]
    · rw [update_of_ne (by simpa using u), j.name]; unfold nameVal
      cases s.made.find? (·.2 = c.val) with
      | none => rw [Option.elim_none, Option.elim_none, update_of_ne (by simpa [Fin.val_inj] using u)]
      | some x => exact congrArg (Option.map head) (update_of_ne (by simp [runAt]) ..).symm
  · rw [update_of_ne (by simp; omega), j.seeds c l']
theorem Early.keep (j : Early s K T T') {x} (no : T (runAt x) = none) (v) :
    ∀ y b, K y b → ∃ u : Stream, update T (runAt x) v (runAt y) = some u ∧ u.read 0 64 = b := fun y b q => by
  obtain ⟨u, e, w⟩ := j.known y b q
  exact ⟨u, (update_of_ne (fun r => by rw [runAt_inj r, no] at e; cases e) ..).trans e, w⟩
theorem Early.put_free (j : Early s K T T') {x} (m : x ∉ s.made.map (·.1)) (sh : x.1 ∈ keysOf s) (no : T (runAt x) = none) (v : Option Stream) :
    Early s K (update T (runAt x) v) (update T' (.inl (runAt x)) v) := by
  refine ⟨fun z' h' r' => ?_, fun n' x' => ?_, fun c => ?_, fun y q => ?_, fun y q => ?_, j.keep no v, fun c l' => ?_⟩
  · rw [update_of_ne (by simpa using r' x), update_of_ne (r' x), j.alike z' h' r']
  · rw [update_of_ne (by simp), update_of_ne (by simp [ledAt, runAt]), j.base]
  · rw [update_of_ne (by simp), nameVal_update _ (fun y q r => m (List.mem_map.2 ⟨y, q, (runAt_inj r).symm⟩)) (by simp [runAt]), j.name]
  · by_cases e : y = x
    · subst e; rw [update_self, update_self]; exact ⟨rfl, fun u => absurd sh u⟩
    · rw [update_of_ne fun r => e (runAt_inj (Sum.inl.inj r)), update_of_ne fun r => e (runAt_inj r)]; exact j.free y q
  · have e : y ≠ x := fun e => m (e ▸ q)
    rw [update_of_ne fun r => e (runAt_inj (Sum.inl.inj r)), update_of_ne fun r => e (runAt_inj r)]; exact j.tail y q
  · rw [update_of_ne (by simp [runAt]), j.seeds c l']
theorem Early.put_run (j : Early s K T T') (val : Valid s) (h : Fin M) {x} (e : s.made.find? (·.2 = h.val) = some x) (no : T (runAt x.1) = none)
    (u' : Stream) (n : Common.Dig) : Early s K (update T (runAt x.1) (some (headed u' (List.ofFn n))))
      (update (update T' (.inl (runAt x.1)) (some u')) (.inr (.name (h, false))) (some n)) := by
  have mx : x.1 ∈ s.made.map (·.1) := List.mem_map.2 ⟨x, (find_made val e).1, rfl⟩
  refine ⟨fun z' h' r' => ?_, fun n' x' => ?_, fun c => ?_, fun y m => ?_, fun y m => ?_, j.keep no _, fun c l' => ?_⟩
  · rw [update_of_ne (by simp), update_of_ne (by simpa using r' _), update_of_ne (r' _), j.alike z' h' r']
  · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp [ledAt, runAt]), j.base]
  · by_cases a : c = h
    · subst a; rw [update_self, nameVal, e, Option.elim_some, update_self]; exact congrArg some (head_headed ..).symm
    · rw [update_of_ne (by simpa using a), update_of_ne (by simp), j.name]; unfold nameVal
      cases f : s.made.find? (·.2 = c.val) with
      | none => rw [Option.elim_none, Option.elim_none, update_of_ne (by simp)]
      | some x' =>
        refine congrArg (Option.map head) (update_of_ne (fun q => a (Fin.ext ?_)) ..).symm
        rw [← (find_made val f).2, ← (find_made val e).2]
        exact ((val.2 _ (find_made val f).1).2 _ (find_made val e).1).1 (runAt_inj q)
  · have ne : y ≠ x.1 := fun q => m (q ▸ mx)
    rw [update_of_ne (by simp), update_of_ne fun r => ne (runAt_inj (Sum.inl.inj r)), update_of_ne fun r => ne (runAt_inj r)]; exact j.free y m
  · by_cases q : y = x.1
    · subst q; rw [update_self, update_of_ne (by simp), update_self]
      exact .inr ⟨_, _, rfl, rfl, by rw [read_head, head_headed]⟩
    · rw [update_of_ne fun r => q (runAt_inj r), update_of_ne (by simp), update_of_ne fun r => q (runAt_inj (Sum.inl.inj r))]; exact j.tail y m
  · rw [update_of_ne (by simp [runAt]), j.seeds c l']
theorem Early.next (j : Early s K T T') (n : Next s s') : Early s' K T T' := by
  have len : s.names.length ≤ s'.names.length := by
    obtain ⟨-, -, ⟨a, -⟩ | ⟨e, a, -⟩ | ⟨key, a, -⟩⟩ := n <;> simp [a]
  have ks : keysOf s' = keysOf s := congrArg (List.map _) n.2.1.2.1
  refine ⟨j.alike, j.base, fun h => (j.name h).trans ?_, fun x m => ks ▸ j.free x fun q => m ?_, fun x m => ?_, j.known, fun c l => j.seeds c (len.trans l)⟩
  · obtain ⟨-, -, ⟨-, b⟩ | ⟨e, -, b, -⟩ | ⟨key, -, b, nk⟩⟩ := n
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
            rw [Option.elim_none, Option.elim_some, j.seeds _ (of_decide_eq_true q).le, (j.free key fun m => ?_).2 nk]; · rfl
            obtain ⟨y, m, e⟩ := List.mem_map.1 m; exact lookup_none o y m e
        · rfl
  · obtain ⟨-, -, ⟨-, b⟩ | ⟨e, -, b, -⟩ | ⟨key, -, b, -⟩⟩ := n <;> rw [b]
    exacts [q, q, by rw [List.map_append]; exact List.mem_append_left _ q]
  · by_cases q : x ∈ s.made.map (·.1)
    · exact j.tail x q
    · obtain ⟨-, -, ⟨-, b⟩ | ⟨e, -, b, -⟩ | ⟨key, -, b, nk⟩⟩ := n <;> rw [b] at m
      exacts [absurd m q, absurd m q, by
        rw [List.map_append, List.mem_append] at m
        obtain rfl : x = key := by simpa using m.resolve_left q
        exact .inl ⟨(j.free x q).2 nk, (j.free x q).1.trans ((j.free x q).2 nk)⟩]
theorem Early.kin (j : Early s K T T') (n : s'.names = s.names) (m : s'.made = s.made) (p : keysOf s ⊆ keysOf s') : Early s' K T T' :=
  ⟨j.alike, j.base, fun h => (j.name h).trans (by simp only [nameVal, m]), fun x q => (j.free x (m ▸ q)).imp_right fun u v => u fun w => v (p w),
    m ▸ j.tail, j.known, n ▸ j.seeds⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
