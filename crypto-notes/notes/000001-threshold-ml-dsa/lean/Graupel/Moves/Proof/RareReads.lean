import Graupel.Moves.Proof.RarePlan
/-! # The reads of one call to the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (g : Table L kem) (w : Caps L kem) (v : Vault L kem)
  (s : Seat L) (ek : Seat L → kem.EK)

/-- A read names a place of the store, a key and an input. -/
abbrev Read (kem : Kem) := Under kem.CT × Key × PrfIn kem.CT
def readAt (u : Under kem.CT) (x : PrfIn kem.CT) : Read kem := (u, keyAt (v.ring s) u, x)
/-- The reads of a call, newest first. -/
def reads : KeyCall L kem.CT → List (Read kem)
  | .sign j x => [readAt v s (.held j) (.base x)]
  | .draw me fresh d view => [readAt v s (coinAt s me) (.draw me fresh d view)]
  | .send _ me fresh k tid _ => [readAt v s (coinAt s me) (.capsule me fresh k tid)]
  | .link r me k tid got => ((v.ring s).sent r k).elim [] fun y =>
      [(.got got, opened w v s r me k tid got y, half me k tid y.1 got k me), (.sent r k y.1, y.2, half me k tid y.1 got me k)]
  | .point r me k rid pad => [readAt v s (.made r k) (.point rid (min me k) (max me k) pad)]
  | .tag ref x | .test ref x _ => [readAt v s (refAt ref) (.tag x)]
  | .keep r rid handle share N => readAt v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid))) ::
      ((List.finRange 128).reverse.filter (· ≠ s.2)).map fun j => readAt v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))
/-- The record of a new share, or the new capsule. -/
def closing : KeyCall L kem.CT → List (Event L kem.CT)
  | .keep r rid _ share N => [.recorded (.record share fun j => if j.val < N then some (if j = s.2 then 0 else pairs g v s r rid j) else none)]
  | .send _ me fresh k tid d => let y := capsule g w v s ek me fresh k tid d; [.wrapped y.1 y.2 s d (d ∉ v.fallen)]
  | _ => []
theorem news_key (x) : news F g w (.key s ek x) v =
    closing g w v s ek x ++ (reads F g w v s x).flatMap fun r => marks v s r.1 r.2.1 r.2.2 := by
  cases x <;> simp only [news, logged, closing, reads, readAt, trace, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.cons_append]
  · cases (v.ring s).sent _ _ <;> simp
  · congr 2
    rw [stored, List.flatMap_map]
    induction (List.finRange 128).reverse with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons, ih]; by_cases o : j = s.2 <;> simp [o, trace]
theorem reads_length (x) : (reads F g w v s x).length ≤ 128 := by
  cases x <;> simp only [reads, List.length_cons, List.length_nil] <;> try omega
  · cases (v.ring s).sent _ _ <;> simp
  · have := List.length_filter_lt_length_iff_exists (l := (List.finRange 128).reverse) (p := (· ≠ s.2)) |>.2 ⟨s.2, by simp, by simp⟩
    simp only [List.length_map, List.length_reverse, List.length_finRange] at this ⊢
    omega
variable {F g w v s ek} {u : Under kem.CT} {k : Key} {x : PrfIn kem.CT} {e : Event L kem.CT} {h : Label L kem.CT}
theorem mem_marks (m : e ∈ marks v s u k x) : (e = .asked k x ∧ ∀ h ∈ v.label s u, ¬ v.Hidden h) ∨ ∃ h, v.label s u = some h ∧
    (e = .used h k x true ∧ v.Hidden h ∧ ¬ Coined x ∨ e = .used h k x false ∧ ¬ v.Hidden h) := by
  unfold marks at m
  split at m
  · rename_i h z
    split at m
    · refine .inr ⟨h, z, .inl ?_⟩
      cases x <;> simp at m <;> exact ⟨m, ‹_›, id⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      exact m.imp (⟨·, fun _ i => by rw [z] at i; cases i; assumption⟩) (⟨h, z, .inr ⟨·, ‹_›⟩⟩)
  · rename_i z; exact .inl ⟨List.mem_singleton.1 m, by simp [z]⟩
theorem marks_shut (a : v.label s u = some h) (o : v.Hidden h) (c : ¬ Coined x) : marks v s u k x = [.used h k x true] := by
  simp only [marks, a, o, if_true]; cases x <;> first | rfl | exact absurd trivial c
theorem aim_shut (a : v.label s u = some h) (o : v.Hidden h) : aim v s u k x = some h := by simp [aim, a, o, Option.filter]
theorem aim_open (a : ∀ h ∈ v.label s u, ¬ v.Hidden h) : aim v s u k x = v.shown k x := by
  unfold aim; cases z : v.label s u; · rfl
  simp [Option.filter, a _ z]
theorem shown_spec (a : v.shown k x = some h) : ¬ v.Hidden h ∧ ∃ y, tagOf y = tagOf x ∧ .used h k y true ∈ v.log := by
  obtain ⟨e, m, z⟩ := List.exists_of_findSome?_eq_some a
  split at z
  · split at z <;> cases z
    rename_i o; exact ⟨o.2.2, _, o.2.1, o.1 ▸ m⟩
  · cases z
theorem got_spec {c} (a : v.label s (.got c) = some h) : ∃ k b, h = .capsule c b s ∧ .wrapped c k b s true ∈ v.log := by
  obtain ⟨e, m, z⟩ := List.exists_of_findSome?_eq_some a
  split at z
  · split at z <;> cases z
    rename_i o; exact ⟨_, _, rfl, o.1 ▸ o.2 ▸ m⟩
  · cases z
/-- Marks a read of the public table. -/
def isAsked : Event L kem.CT → Bool | .asked .. => true | _ => false
theorem news_asked (x : Door L kem) : (news F g w x v).countP isAsked ≤ if x.asks then 1 else 128 := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · have a (r : Read kem) : (marks v s r.1 r.2.1 r.2.2).countP isAsked ≤ 1 := by
      unfold marks; (repeat' split) <;> simp [isAsked, List.countP_cons]
    have b (l : List (Read kem)) : (l.flatMap fun r => marks v s r.1 r.2.1 r.2.2).countP isAsked ≤ l.length := by
      induction l with
      | nil => rfl
      | cons r l ih => rw [List.flatMap_cons, List.countP_append, List.length_cons]; have := a r; omega
    have c : (closing g w v s ek x).countP isAsked = 0 := by cases x <;> rfl
    rw [news_key, List.countP_append, c, zero_add]
    exact (b _).trans (reads_length ..)
  · exact le_rfl
  · simp only [news]; cases v.origin _ <;> simp [isAsked]
  all_goals exact Nat.zero_le _

/-! ## A value that the call does not read -/
/-- The point of the input x under the name h, in the stores' own tables. -/
abbrev cell (h : Label L kem.CT) (x : PrfIn kem.CT) : Spot L kem.CT := .own (.inl (.inr h, x))
theorem spot_cell {I r y} (a : (spot I k x r).1 = cell h y) : r = some h ∧ x = y := by
  rcases r with _ | h'
  · cases a
  rcases place_cases I h' x with z | ⟨_, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ | ⟨_, _, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ <;>
    replace a := z.symm.trans a
  · cases a; exact ⟨rfl, rfl⟩
  · exact absurd a (signed_ne.1 _)
  all_goals cases a
theorem worth_update {z : Spot L kem.CT} {r} (a : (spot v.Inner k x r).1 ≠ z) (y) : worth (update g z y) v k x r = worth g v k x r :=
  congrArg _ (update_of_ne a ..)
theorem ask_update {y} (o : v.Hidden h) (a) : worth (update g (cell h y) a) v k x (v.shown k x) = worth g v k x (v.shown k x) :=
  worth_update (fun z => (shown_spec (spot_cell z).1).1 o) a
theorem peek_update {y} (o : v.Hidden h) (c : ¬ Coined y) (n : .used h k y true ∉ marks v s u k x) (a) :
    peek (update g (cell h y) a) v s u k x = peek g v s u k x := by
  refine worth_update (fun z' => ?_) a
  obtain ⟨z, e⟩ := spot_cell z'
  clear z'
  subst e
  by_cases i : ∃ h' ∈ v.label s u, v.Hidden h'
  · obtain ⟨h', i, i'⟩ := i
    rw [aim_shut i i'] at z; cases z
    exact n (marks_shut i o c ▸ List.mem_singleton_self _)
  · rw [aim_open fun h' j j' => i ⟨h', j, j'⟩] at z; exact (shown_spec z).1 o
/-- A call that logs no read of the input y under the hidden name h does not depend on this value. -/
theorem turn_update {y} {x : Door L kem} (o : v.Hidden h) (c : ¬ Coined y) (n : ∀ k, .used h k y true ∉ news F g w x v) (a) :
    turn F (update g (cell h y) a) w x v = turn F g w x v ∧ news F (update g (cell h y) a) w x v = news F g w x v := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · have p (r) (m : r ∈ reads F g w v s x) : peek (update g (cell h y) a) v s r.1 r.2.1 r.2.2 = peek g v s r.1 r.2.1 r.2.2 :=
      peek_update o c (fun i => n _ (news_key .. ▸ List.mem_append_right _ (List.mem_flatMap.2 ⟨r, m, i⟩))) a
    have q : said (update g (cell h y) a) w v s ek x = said g w v s ek x ∧ logged F (update g (cell h y) a) w v s ek x = logged F g w v s ek x ∧
        ringed F (update g (cell h y) a) w v s ek x = ringed F g w v s ek x ∧ closing (update g (cell h y) a) w v s ek x = closing g w v s ek x ∧
        reads F (update g (cell h y) a) w v s x = reads F g w v s x := by
      rcases x with _ | _ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | ⟨r, rid, handle, share, N⟩
      case send =>
        have : capsule (update g (cell h y) a) w v s ek me fresh k tid d = capsule g w v s ek me fresh k tid d :=
          congrArg _ (p _ List.mem_cons_self)
        simp only [said, logged, ringed, closing, reads, this, and_self]
      case link =>
        refine ⟨rfl, rfl, ?_, rfl, rfl⟩
        simp only [ringed, reads] at p ⊢
        cases z : (v.ring s).sent r k; · rfl
        simp only [z, Option.elim] at p ⊢
        rw [p _ List.mem_cons_self, p _ (List.mem_cons_of_mem _ List.mem_cons_self)]
      case keep =>
        have : pairs (update g (cell h y) a) v s r rid = pairs g v s r rid := funext fun j => by
          unfold pairs; split; · rfl
          exact p _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, by simpa, rfl⟩))
        have z : look (update g (cell h y) a) v s .hk (.coinKey handle (record F s.2 share N (pairs (update g (cell h y) a) v s r rid))) =
            look g v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid))) := by rw [this]; exact p _ List.mem_cons_self
        simp only [said, logged, ringed, closing, reads, z, this, and_self]
      case test t => exact ⟨congrArg (fun c : Key => decide (c = t)) (p _ List.mem_cons_self), rfl, rfl, rfl, rfl⟩
      all_goals exact ⟨p _ List.mem_cons_self, rfl, rfl, rfl, rfl⟩
    simp only [turn, news_key, q, and_self]
  · exact ⟨congrArg (·, _) (ask_update o a), rfl⟩
  all_goals exact ⟨rfl, rfl⟩
theorem step_update {y l} {x : Door L kem} (o : v.Hidden h) (c : ¬ Coined y) (n : ∀ k, .used h k y true ∉ news F g .own x v) (a) :
    step F (update g (cell h y) a) x (v, l) = step F g x (v, l) := by simp only [step, added, turn_update o c n a]
end Graupel.Reshare.Moves.Rare
