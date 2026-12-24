import Refine.RimeOpen.Witness.Script
import Refine.RimeOpen.Proof.Model
/-! # The steps of a list of messages, on the model behind the front -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Reach
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Finset
open Common hiding fixed
open Rime.Tie.Witness.Reach (decode_eq)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

/-- One step for each member of a list, where a step keeps what holds of the others. -/
theorem phase {ι σ : Type} (go : σ → ι → σ) (Inv : σ → Prop) (P Q : ι → σ → Prop) : ∀ l : List ι, l.Nodup →
    (∀ j ∈ l, ∀ s, Inv s → P j s → Inv (go s j) ∧ Q j (go s j) ∧ ∀ i ≠ j, (P i s → P i (go s j)) ∧ (Q i s → Q i (go s j))) →
    ∀ s, Inv s → (∀ j ∈ l, P j s) → Inv (l.foldl go s) ∧ ∀ j, j ∈ l ∨ Q j s ∧ j ∉ l → Q j (l.foldl go s)
  | [], _, _, _, h, _ => ⟨h, fun _ e => e.elim nofun And.left⟩
  | a :: l, nd, step, s, h, p => by
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨h1, h2, h3⟩ := step a (.head _) s h (p a (.head _))
    obtain ⟨h4, h5⟩ := phase go Inv P Q l nd (fun j e => step j (.tail _ e)) _ h1 fun j e =>
      (h3 j fun c => na (c ▸ e)).1 (p j (.tail _ e))
    refine ⟨h4, fun j e => h5 j ?_⟩
    obtain e | ⟨e, n⟩ := e
    · obtain rfl | e := List.mem_cons.1 e
      exacts [.inr ⟨h2, na⟩, .inl e]
    · exact .inr ⟨(h3 j fun c => n (c ▸ .head _)).2 e, fun c => n (.tail _ c)⟩
variable (O : Oracles φ κ) (τ : Key × Seed) (vk : Outer.Keys ℓ (φ.world κ)) {p : Description (G φ κ)} {seed : Fin ℓ.n → Key} {w : Walk φ κ}
/-- The description is named, and each message after the first was answered. -/
structure Base (p : Description (G φ κ)) (seed : Fin ℓ.n → Key) (w : Walk φ κ) : Prop where
  (front : w.2.1.description = some p) (model : w.2.2.description = some p) (seed : w.2.2.seed = seed) (ne : w.1 ≠ [])
  (all : ∀ x ∈ w.1.tail, x.isSome)
theorem Base.push (h : Base p seed w) (x) {f m} (a : f.description = w.2.1.description) (b : m.description = w.2.2.description)
    (c : m.seed = w.2.2.seed) : Base p seed (w.1 ++ [some x], f, m) :=
  ⟨a.trans h.front, b.trans h.model, c.trans h.seed, by simp, fun y e => by
    rw [List.tail_append_of_ne_nil h.ne] at e
    exact (List.mem_append.1 e).elim (h.all y) fun e => by cases List.mem_singleton.1 e; rfl⟩

/-! ## Key generation and recovery -/
theorem starts (C : κ.C = ∅) {e : Fin ℓ.n → _} {a : Fin ℓ.n → _} (h : ∀ i, run O τ.1 (Rime.start (T := T φ κ) p (seed i) i) = some (e i, a i)) : ∀ (l : List (Fin ℓ.n)) w,
    Base p seed w → let w' := (l.map Call.start).foldl (next O τ vk) w
      Base p seed w' ∧ w'.2.1.runs = w.2.1.runs ++ l.map (·, 1) ∧ w'.2.2.runs = w.2.2.runs ++ l.map (fun i => (i, some (a i))) ∧
        w'.2.1.processes = w.2.1.processes ∧ w'.2.2.processes = w.2.2.processes
  | [], _, b => ⟨b, by simp, by simp, rfl, rfl⟩
  | i :: l, w, b => by
    have q : next O τ vk w (.start i) = (w.1 ++ [some (messageBytes (e i))], { w.2.1 with runs := w.2.1.runs ++ [(i, 1)] },
        { w.2.2 with runs := w.2.2.runs ++ [(i, some (a i))] }) := by
      simp only [next, front, under_map, at_start, b.front, b.model, b.seed, C, notMem_empty, Option.elim_some, if_false, h,
        Option.isSome_some, not_false_iff, and_self, if_true, Option.map_some]
    have := starts C h l _ (b.push (messageBytes (e i)) (f := { w.2.1 with runs := w.2.1.runs ++ [(i, 1)] })
      (m := { w.2.2 with runs := w.2.2.runs ++ [(i, some (a i))] }) rfl rfl rfl)
    simpa only [List.map_cons, List.foldl_cons, q, List.append_assoc, List.singleton_append] using this
/-- Run j is that of party j, before the reply of round k and in the state a j. -/
def Seats (k : ℕ) (a : Fin ℓ.n → Option (Run (G φ κ))) (j : Fin ℓ.n) (w : Walk φ κ) : Prop :=
  w.2.1.runs[j.val]? = some (j, k) ∧ w.2.2.runs[j.val]? = some (j, a j)
theorem rounds {k} {a : Fin ℓ.n → _} {a'} {y : Fin ℓ.n → _} {e : Fin ℓ.n → _} (b : Fin ℓ.n → Slice U8) (hb : ∀ j, ReadsReply j k (bytes (b j).val) (y j))
    (h : ∀ j, run O () (roundZ (T := T φ κ) p (seed j) j false (a j) (y j)) = some (e j, a' j))
    (hw : Base p seed w ∧ w.2.1.processes = [] ∧ w.2.2.processes = []) (hs : ∀ j, Seats k (fun j => some (a j)) j w) :
    let w' := ((List.finRange ℓ.n).map fun j => Call.deliver j.val (b j)).foldl (next O τ vk) w
    (Base p seed w' ∧ w'.2.1.processes = [] ∧ w'.2.2.processes = []) ∧ ∀ j, Seats (k + 1) a' j w' ∧ some (messageBytes (e j)) ∈ w'.1 := by
  rw [List.foldl_map]
  refine (phase _ (fun w => Base p seed w ∧ w.2.1.processes = [] ∧ w.2.2.processes = []) (Seats k fun j => some (a j))
    (fun j w => Seats (k + 1) a' j w ∧ some (messageBytes (e j)) ∈ w.1) _ (List.nodup_finRange _) (fun j _ w hw s => ?_) w hw fun j _ => hs j).imp
    id fun q j => q j (.inl (List.mem_finRange j))
  have e : next O τ vk w (.deliver j.val (b j)) = (w.1 ++ [some (messageBytes (e j))], { w.2.1 with runs := w.2.1.runs.set j.val (j, k + 1) },
      { w.2.2 with runs := w.2.2.runs.set j.val (j, a' j) }) := by
    simp only [next, front, s.1, Option.elim_some, decode_eq (hb j) fun _ c => reply_unique c (hb j), Option.getD_some, under_map,
      at_deliver O τ _ _ _ p j (a j) hw.1.model s.2, hw.1.seed, h, Option.map_some, Option.bind_some]
  have l1 := (List.getElem?_eq_some_iff.1 s.1).1
  have l2 := (List.getElem?_eq_some_iff.1 s.2).1
  have ne {i : Fin ℓ.n} (c : i ≠ j) : j.val ≠ i.val := fun q => c (Fin.ext q.symm)
  rw [e]
  exact ⟨⟨hw.1.push _ rfl rfl rfl, hw.2⟩, ⟨⟨List.getElem?_set_self l1, List.getElem?_set_self l2⟩, by simp⟩, fun i c =>
    ⟨fun q => ⟨(List.getElem?_set_ne (ne c)).trans q.1, (List.getElem?_set_ne (ne c)).trans q.2⟩, fun q =>
      ⟨⟨(List.getElem?_set_ne (ne c)).trans q.1.1, (List.getElem?_set_ne (ne c)).trans q.1.2⟩, List.mem_append_left _ q.2⟩⟩⟩
theorem recovers (C : κ.C = ∅) {y} {z : Fin ℓ.n → _} (b : Slice U8) (hb : IsRecord p (bytes b.val) y)
    (h : ∀ i, run O () (recover (T := T φ κ) p (seed i) i y) = some (z i)) : ∀ (l : List (Fin ℓ.n)) w,
    Base p seed w → let w' := (l.map (Call.recover · b)).foldl (next O τ vk) w
      Base p seed w' ∧ w.1 ⊆ w'.1 ∧ w'.2.1.processes = w.2.1.processes ++ l ∧ w'.2.2.processes = w.2.2.processes ++ l.map z
  | [], _, c => ⟨c, fun _ e => e, by simp, by simp⟩
  | i :: l, w, c => by
    have e : next O τ vk w (.recover i b) = (w.1 ++ [some []], { w.2.1 with processes := w.2.1.processes ++ [i] },
        { w.2.2 with processes := w.2.2.processes ++ [z i] }) := by
      simp only [next, front, c.front, Option.bind_some, decode_eq hb fun _ a => record_unique a hb, Option.elim_some, under_map,
        at_recover O τ _ i y p c.model, C, notMem_empty, if_false, c.seed, h]; rfl
    obtain ⟨h1, h2, h3, h4⟩ := recovers C b hb h l _ (c.push [] (f := { w.2.1 with processes := w.2.1.processes ++ [i] })
      (m := { w.2.2 with processes := w.2.2.processes ++ [z i] }) rfl rfl rfl)
    simp only [List.map_cons, List.foldl_cons, e]
    exact ⟨h1, fun _ q => h2 (List.mem_append_left _ q), by simpa using h3, by simpa using h4⟩

/-! ## Sessions -/
variable {g : Group (G φ κ)} {s : Fin ℓ.n → Held (G φ κ)} {must : List (Option Bytes)}
/-- Process j is that of party j, and the replies hold must. -/
structure Ready (p : Description (G φ κ)) (seed) (g : Group (G φ κ)) (s : Fin ℓ.n → Held (G φ κ)) (must : List (Option Bytes)) (w : Walk φ κ) : Prop where
  (base : Base p seed w) (has : must ⊆ w.1) (front : ∀ j : Fin ℓ.n, w.2.1.processes[j.val]? = some j)
  (model : ∀ j : Fin ℓ.n, w.2.2.processes[j.val]? = some (g, s j))
abbrev View (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) :=
  (Dig → Option (SignerSet (G φ κ))) × (Dig → Option (SignerSet (G φ κ))) × Outer.Store ℓ (φ.world κ)
def view (w : Walk φ κ) (n : ℕ) : View φ κ := (w.2.1.committed n, w.2.1.revealed n, w.2.2.kept n)
/-- The state after an answered request to process n, which leaves the view v and adds the notes l. -/
def put (w : Walk φ κ) (n : ℕ) (x : Bytes) (v : View φ κ) (gid : Dig) (i : Fin ℓ.n) (l : List (Note (G φ κ))) : Walk φ κ :=
  (w.1 ++ [some x], { w.2.1 with committed := update w.2.1.committed n v.1, revealed := update w.2.1.revealed n v.2.1 }, after w.2.2 n gid i v.2.2 l)
theorem sessions (l : List (Fin ℓ.n)) (nd : l.Nodup) (c : Fin ℓ.n → Call φ κ) (P Q : Fin ℓ.n → View φ κ → Outer.Log ℓ (φ.world κ) → Prop)
    (mP : ∀ j v a b, P j v b → P j v (a ++ b)) (mQ : ∀ j v a b, Q j v b → Q j v (a ++ b))
    (step : ∀ j ∈ l, ∀ w, Ready p seed g s must w → P j (view w j) w.2.2.log → ∃ x v n, next O τ vk w (c j) = put w j x v g.gid (s j).i n ∧
      Q j v (n.map (g.gid, (s j).i, ·) ++ w.2.2.log)) (hw : Ready p seed g s must w) (h : ∀ j ∈ l, P j (view w j) w.2.2.log) :
    let w' := (l.map c).foldl (next O τ vk) w; Ready p seed g s must w' ∧ ∀ j ∈ l, Q j (view w' j) w'.2.2.log := by
  rw [List.foldl_map]
  refine (phase _ (Ready p seed g s must) (fun j w => P j (view w j) w.2.2.log) (fun j w => Q j (view w j) w.2.2.log) l nd
    (fun j hj w hw a => ?_) w hw h).imp id fun q j hj => q j (.inl hj)
  obtain ⟨x, v, n, e, q⟩ := step j hj w hw a
  have same : view (put w j x v g.gid (s j).i n) j = v := by simp only [view, put, after, update_self]
  have other (i : Fin ℓ.n) (d : i ≠ j) : view (put w j x v g.gid (s j).i n) i = view w i := by
    simp only [view, put, after, update_of_ne fun q => d (Fin.ext q)]
  rw [e]
  exact ⟨⟨hw.base.push x rfl rfl rfl, fun _ q => List.mem_append_left _ (hw.has q), hw.front, hw.model⟩, same.symm ▸ q,
    fun i d => ⟨fun q => (other i d).symm ▸ mP _ _ _ _ q, fun q => (other i d).symm ▸ mQ _ _ _ _ q⟩⟩
variable (hw : Ready p seed g s must w) (j : Fin ℓ.n) (b : Slice U8)
include hw
theorem do_offer : ∃ x v n, next O τ vk w (.offer j) = put w j x v g.gid (s j).i n ∧ v.2.2.offered (handleAt O g (s j) τ.2) = some τ.2 :=
  ⟨(handleAt O g (s j) τ.2).bytes, (w.2.1.committed j, w.2.1.revealed j, (w.2.2.kept j).put 0 ⟨some (τ.2, handleAt O g (s j) τ.2), none⟩), [.offer], by
    simp only [next, front, under_map, at_request O τ _ _ _ g _ (hw.model j), Outer.Store.take, step_offer, put, update_eq_self]; rfl,
    update_self ..⟩
theorem do_commit (hℓ : ℓ ∈ lines) (hi : (s j).i = j) {k : Token ℓ (φ.world κ)} (mem : j ∈ k.S.1) (hb : bytes b.val = commitRequestBytes k.u k.salt k.S)
    (h : (view w j).2.2.offered k.u = some k.f) (good : (∀ m, ((valuesAt O g (s j) k).nonce m).isSome) ∧ (valuesAt O g (s j) k).dv.isSome) :
    ∃ x v n, next O τ vk w (.commit j b) = put w j x v g.gid (s j).i n ∧ v.1 k.u = some k.S ∧ v.2.2.committed k.u = some k := by
  have hd : handle b = k.u := handle_eq (hb.trans (List.append_assoc ..))
  have rd : ReadsCommit (φ := φ) (κ := κ) k.u j (bytes b.val) (k.salt, k.S) := ⟨hb, mem⟩
  have one := step_commit O g (s j) k.f τ.2 k.u k.salt k.S (hi.symm ▸ mem)
  dsimp only at one
  rw [if_pos good] at one
  obtain st | ⟨x, y, z, f', u', st⟩ := commit_shape O g (s j) τ.2 k.f k.u k.salt k.S (hi.symm ▸ mem)
  · rw [st] at one; cases one.1
  refine ⟨commitBytes (x, y, z, u'), (update (w.2.1.committed j) k.u k.S, w.2.1.revealed j,
    Outer.Store.put { w.2.2.kept j with offered := update (w.2.2.kept j).offered k.u none } k.u ⟨some (f', u'), some (k, none)⟩), [.offer, .commit], ?_,
    update_self .., update_self ..⟩
  have h : (w.2.2.kept j).offered k.u = some k.f := h
  simp only [next, front]; rw [hd]
  simp only [hw.front j, Option.bind_some, decode_eq rd fun _ a => commit_unique hℓ a rd, Option.elim_some, under_map,
    at_request O τ _ _ _ g _ (hw.model j), Outer.Store.take, h, Option.map_some]
  erw [st]; simp only [put, update_eq_self]; rfl
theorem do_reveal (hℓ : ℓ ∈ lines) {k : Token ℓ (φ.world κ)} {y : Asked ℓ} {u : U16} {c e : Slice U8} (hb : ReadsAsk k.u k.S (bytes b.val) y)
    (hu : u.val = setNo k.S.1 ∧ bytes c.val = y.ctx ∧ bytes e.val = y.msg) (h : (view w j).1 k.u = some k.S ∧ (view w j).2.2.committed k.u = some k)
    (own : y.cms (s j).i = (valuesAt O g (s j) k).cm) (sg : ∀ k c m r, (φ.sign k c m r).isSome) :
    ∃ x v n, next O τ vk w (.reveal j b u c e) = put w j x v g.gid (s j).i n ∧ v.2.1 k.u = some k.S ∧
      v.2.2.revealed k.u = some (k, named O g k.S y) ∧ .bind k.S (named O g k.S y).ct (format y.ctx y.msg) ∈ n := by
  have hd : handle b = k.u := handle_eq (hb.1.2.trans (by simp only [revealRequestBytes, List.append_assoc]; rfl))
  have one := (step_reveal O g (s j) τ.2 k y.pick y.cms y.padded y.ctx y.msg hb.1.1 own).1
  obtain st | ⟨-, r, st⟩ := reveal_shape O g (s j) τ.2 k y hb.1.1
  · rw [st] at one
    exact absurd (Option.map_eq_none_iff.1 one.symm) (Option.isSome_iff_ne_none.1 (sg ..))
  refine ⟨revealBytes r, (w.2.1.committed j, update (w.2.1.revealed j) k.u k.S,
    Outer.Store.put { w.2.2.kept j with committed := update (w.2.2.kept j).committed k.u none } k.u (ofToken k (some (named O g k.S y)))),
    [.bind k.S (named O g k.S y).ct (format y.ctx y.msg)], ?_,
    update_self .., update_self .., .head _⟩
  have ap : approved w.2.1 j k.u (bytes b.val) u c e = some (k.S, y) := by
    rw [approved_eq h.1, decode_eq hb fun _ a => ask_unique hℓ a hb, Option.bind_some, if_pos hu]
  have h : (w.2.2.kept j).committed k.u = some k := h.2
  simp only [next, front]; rw [hd]
  simp only [ap, Option.elim_some, under_map, at_request O τ _ _ _ g _ (hw.model j), Outer.Store.take, h, Option.map_some]
  erw [st]; simp only [put, update_eq_self]; rfl
theorem do_sign (hi : (s j).i = j) {k : Token ℓ (φ.world κ)} {c y z} (hb : ReadsSign k.u k.S j (bytes b.val) y)
    (h : (view w j).2.1 k.u = some k.S ∧ (view w j).2.2.revealed k.u = some (k, c))
    (out : (step O g (s j) () (.sign k.u y.1 y.2) (ofToken k (some c))).1 = some z) :
    ∃ x v, next O τ vk w (.sign j b) = put w j x v g.gid (s j).i (given O g j k.S c y) := by
  have hd : handle b = k.u := handle_eq (hb.1.trans (List.append_assoc ..))
  have h1 : w.2.1.revealed j k.u = some k.S := h.1
  rw [show step O g (s j) () _ _ = step O g (s j) τ.2 (.sign k.u y.1 y.2) (ofToken k (some c)) from
    value_noDraw _ _ _ _ (Hop.noDraw_via (still_step _ _ _ _ (by simp)) (still_answer _))] at out
  refine ⟨signBytes z, (w.2.1.committed j, w.2.1.revealed j, { w.2.2.kept j with revealed := update (w.2.2.kept j).revealed k.u none }), ?_⟩
  simp only [next, front]; rw [hd]
  simp only [hw.front j, Option.bind_some, h1, decode_eq hb fun _ a => sign_unique a hb, Option.elim_some, under_map,
    at_sign τ (hw.model j) h.2, out, put, update_eq_self, hi, Option.map_some]
end Rime.Tie.OpenTie.Code.Reach
