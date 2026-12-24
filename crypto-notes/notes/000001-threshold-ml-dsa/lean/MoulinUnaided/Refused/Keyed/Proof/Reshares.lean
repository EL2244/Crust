import MoulinUnaided.Refused.Keyed.Proof.Moved
/-! # The screen lets the resharing pass -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Keyed.Moving
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools closed keyFor seat)
open OneKey.Played (com)
open Reshared
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_bind leaves_all)
open EngineWire.Apart.Witness (walk_leaves)
variable {β γ K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {T : Tools G₅} {old sid : ℕ} {party : Fin σ.U → Fin 5} {w : Known T σ}

abbrev task (old : ℕ) : Task := .reshare old ⟨key, com⟩ {0, 1, 2} next
/-- The moves of the relay in key generation (phase 0), in the engine's part of the resharing (1) and after it (2). -/
def engineOk (old sid b : ℕ) : Reshared.Asked T → Prop
  | .inl (.start j t) => j ∈ (t.old ∪ t.new) \ G₅.C ∧ t = if b = 0 then made else moved old
  | .inl (.begin k ns) => if b = 0 then k < 2 ∧ ns = nonces made 0 else 2 ≤ k ∧ ns = nonces (moved old) 2
  | .inl (.reply k ..) => b ≠ 0 → 2 ≤ k
  | .inl (.pass k v _) => v.key = key ∧ if b = 0 then v.sid = old else k = 2 ∧ v.sid = sid
  | _ => True
def moveOk (old sid b : ℕ) : Move (Real (closed caps T limits 5) T.suite) → Prop
  | .ideal c (.inl (.engine y)) => c = none ∧ engineOk old sid b y
  | .step _ _ (.inr (_, .passed a ..)) => b = 2 ∧ a.1.sid = sid ∧ a.1.task = task old ∧ a = a.1.at
  | _ => True
def starts (b : ℕ) : Move (Real (closed caps T limits 5) T.suite) → Bool | .ideal _ (.inl (.engine (.inl (.start ..)))) => b = 0 | _ => false
structure Seen (old sid b m : ℕ) (w : Known T σ) : Prop where
  keyed : ∀ c, (w.keyed ((T.name old, 0, 1), c)).isSome ∧ (w.keyed ((T.name sid, 0, 4), c)).isSome ∧ (w.keyed ((T.name sid, 1, 4), c)).isSome
  runs : ∀ k, ∀ y ∈ w.runs[k]?, y.1 ∈ (y.2.old ∪ y.2.new) \ G₅.C ∧ (y.2 = made ∧ k < 2 ∨ b ≠ 0 ∧ y.2 = moved old)
  nonces : ∀ k, ∀ ns ∈ w.nonces k, ns = if k < 2 then nonces made 0 else nonces (moved old) 2
  room : b = 0 → w.runs.length + m ≤ 2
  named : b = 2 → (sid, task old) ∈ w.named
theorem on_zero : G₅.on 0 = {0, 1, 2} := by decide
theorem on_one : G₅.on 1 = {3, 4} := by decide
theorem bad : G₅.C = {2, 3} := by decide
variable (N : Names T old sid)
include N
theorem Seen.ready {b m} (h : Seen old sid b m w) {k} (hk : b ≠ 0 → 2 ≤ k) : w.Ready k := fun y e ns n j m o => by
  obtain ⟨i, t⟩ := y
  obtain ⟨hi, q⟩ := h.runs k _ e
  have n := h.nonces k ns n
  have hj : j ∉ G₅.C := fun x => o (Finset.mem_filter.1 x).2
  rw [bad] at hi hj
  rcases q with ⟨rfl, l⟩ | ⟨b0, rfl⟩
  · rw [if_pos l] at n; subst n
    replace hi : i ∈ (G₅.on 0 ∪ G₅.on 0) \ {2, 3} := hi
    replace m : j ∈ (G₅.on 0 ∪ G₅.on 0).erase i := m
    rw [on_zero] at hi m
    have : min i j = 0 ∧ max i j = 1 := (by decide : ∀ i j : Fin 5, i ∈ ({0, 1, 2} ∪ {0, 1, 2} : Finset (Fin 5)) \ {2, 3} →
      j ∈ ({0, 1, 2} ∪ {0, 1, 2} : Finset (Fin 5)).erase i → j ∉ ({2, 3} : Finset (Fin 5)) → min i j = 0 ∧ max i j = 1) i j hi m hj
    rw [this.1, this.2]
    exact ⟨((T.name old, 0, 1), _), (h.keyed _).1, _, rfl, by rw [N.1]⟩
  · rw [if_neg (not_lt.2 (hk b0))] at n; subst n
    replace hi : i ∈ (({0, 1, 2} : Finset (Fin 5)) ∪ G₅.on 1) \ {2, 3} := hi
    replace m : j ∈ (({0, 1, 2} : Finset (Fin 5)) ∪ G₅.on 1).erase i := m
    rw [on_one] at hi m
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 5,
      i ∈ ({0, 1, 2} ∪ {3, 4} : Finset (Fin 5)) \ {2, 3} → j ∈ ({0, 1, 2} ∪ {3, 4} : Finset (Fin 5)).erase i → j ∉ ({2, 3} : Finset (Fin 5)) →
      i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 4 ∨ i = 4 ∧ j = 0 ∨ i = 1 ∧ j = 4 ∨ i = 4 ∧ j = 1) i j hi m hj
    all_goals simp only [EngineWire.keyOf]
    · exact ⟨_, (h.keyed _).1, _, by rw [if_pos (by decide)]; rfl, rfl⟩
    · exact ⟨_, (h.keyed _).1, _, by rw [if_pos (by decide)]; rfl, rfl⟩
    · exact ⟨_, (h.keyed _).2.1, _, by rw [if_neg (by decide)]; rfl, by rw [N.2.1]; rfl⟩
    · exact ⟨_, (h.keyed _).2.1, _, by rw [if_neg (by decide)]; rfl, by rw [N.2.1]; rfl⟩
    · exact ⟨_, (h.keyed _).2.2, _, by rw [if_neg (by decide)]; rfl, by rw [N.2.1]; rfl⟩
    · exact ⟨_, (h.keyed _).2.2, _, by rw [if_neg (by decide)]; rfl, by rw [N.2.1]; rfl⟩
omit N in
theorem task_eq : taskOf (Z := quad) (C := {2}) (R := 256) key (moved old) = task old := by
  show Task.reshare old ⟨key, quad.com 0⟩ _ (quad.com 1) = _
  rw [OneKey.Reshared.com_zero, OneKey.Reshared.com_one]; congr 1
omit N in
theorem member_eq {ρ a : ℕ} {i : Fin 5} (h : (G₅.on ρ).filter (quad.card · = a) = {i}) : quad.member (G₅.on ρ) a = some i := by
  rw [Members.member]; exact (congrArg Finset.min (by convert h)).trans rfl
omit N in
theorem Seen.serves {b m} (h : Seen old sid b m w) {k} {v : Entry} (o : v.key = key ∧ if b = 0 then v.sid = old else k = 2 ∧ v.sid = sid) :
    ∀ y ∈ w.runs[k]?, w.Serves (v.sid, taskOf v.key y.2) := by
  rintro ⟨y, t⟩ e i hi j hj ci cj ne
  have m₀ : quad.member (G₅.on 0) 0 = some 0 := member_eq (by decide)
  have m₁ : quad.member (G₅.on 0) 1 = some 1 := member_eq (by decide)
  have m₃ : quad.member (G₅.on 1) 3 = some 4 := member_eq (by decide)
  have fin {t : Task} {a b : ℕ} (e : min i j = min a b ∧ max i j = max a b) {s d} (root : (MadeKeys.plan T).root (keyFor T ((v.sid, t), min a b, max a b)) = some (s, d))
      (ks : ∀ c, (w.keyed (s, c)).isSome) : ∃ s, (w.keyed s).isSome ∧ later s i ((v.sid, t), min i j, max i j) := by
    rw [e.1, e.2]; exact ⟨_, ks _, _, root, rfl⟩
  obtain ⟨-, ⟨rfl, l⟩ | ⟨b0, rfl⟩⟩ := h.runs k _ e
  · have b0 : b = 0 := by_contra fun c => by rw [if_neg c] at o; omega
    rw [if_pos b0] at o
    replace hi : i ∈ (quad.com 0).parties ∪ (quad.com 0).parties := hi
    replace hj : j ∈ (quad.com 0).parties ∪ (quad.com 0).parties := hj
    simp only [OneKey.Reshared.com_zero, com, Finset.union_idempotent, Finset.mem_insert, Finset.mem_singleton] at hi hj ci cj
    refine fin (a := 0) (b := 1) (d := false) (by omega) ?_ fun c => (h.keyed c).1
    rw [OneKey.keyFor_of (T := T) (t := taskOf v.key made) (a := 0) (b := 1) m₀ m₁, o.2]; rfl
  · rw [if_neg b0] at o
    dsimp only at hi hj ⊢
    rw [o.1, task_eq] at hi hj ⊢
    replace hi : i ∈ ({0, 1, 2} ∪ {2, 3} : Finset ℕ) := hi
    replace hj : j ∈ ({0, 1, 2} ∪ {2, 3} : Finset ℕ) := hj
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi hj ci cj
    have s₀ : seat (Z := quad) (C := {2}) (R := 256) (task old) 0 = some 0 := by simp only [seat]; rw [if_pos (by decide)]; exact m₀
    have s₁ : seat (Z := quad) (C := {2}) (R := 256) (task old) 1 = some 1 := by simp only [seat]; rw [if_pos (by decide)]; exact m₁
    have s₃ : seat (Z := quad) (C := {2}) (R := 256) (task old) 3 = some 4 := by simp only [seat]; rw [if_neg (by decide)]; exact m₃
    rcases (by omega : min i j = min 0 1 ∧ max i j = max 0 1 ∨ min i j = min 0 3 ∧ max i j = max 0 3 ∨ min i j = min 1 3 ∧ max i j = max 1 3) with q | q | q
    · refine fin q (d := true) ?_ fun c => (h.keyed c).1
      rw [OneKey.keyFor_of (T := T) s₀ s₁]; dsimp only; rw [if_pos (by decide)]; rfl
    · refine fin q (d := false) ?_ fun c => (h.keyed c).2.1
      rw [OneKey.keyFor_of (T := T) s₀ s₃]; dsimp only; rw [if_neg (by decide), o.2.2]; rfl
    · refine fin q (d := false) ?_ fun c => (h.keyed c).2.2
      rw [OneKey.keyFor_of (T := T) s₁ s₃]; dsimp only; rw [if_neg (by decide), o.2.2]; rfl
attribute [local irreducible] Known.Ready Known.Serves in
theorem lifts (b : ℕ) (p : Moves T β) {m} (hp : Fine (moveOk old sid b) any (fun _ => True) p) (few : p.Calls (starts b) m) :
    Lifts X κ party (Seen old sid b m) (fun _ => Seen old sid b 0) p := by
  refine Lifts.of (J := Seen old sid b) (fun m w S => ⟨S.keyed, S.runs, S.nonces, fun h => (Nat.le_add_right _ m).trans (S.room h), S.named⟩) (fun w x st => ?_)
    (fun m w x S o le st => ?_) p hp few
  · rcases x with _ | _ | _ | ⟨_ | _, (_ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | _⟩ <;> first | rfl | exact st.elim
  rcases x with z | ⟨i, n, x | ⟨x, _ | _ | _ | ⟨a, tags, past⟩⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | ⟨j, u⟩ | ⟨n, ns⟩ | ⟨n, r, held, sum, tags⟩ | ⟨n, v, tags⟩ | _ | _) | _) | _⟩
  any_goals exact ⟨fun _ => w, rfl, fun _ => S⟩
  · refine ⟨fun _ => w, ?_, fun _ => S⟩
    simp only [screen]
    rw [if_pos ⟨by rw [o.2.1, o.2.2.1]; exact S.named o.1, o.2.2.2⟩]
  · refine ⟨_, rfl, fun r => ?_⟩
    have room (h : b = 0) : w.runs.length + (m - 1) + 1 ≤ 2 := by have := S.room h; simp only [starts, h, decide_true, Bool.toNat_true] at le; omega
    have room' (h : b = 0) : m - (starts (T := T) b (.ideal c (.inl (.engine (.inl (.start j u)))))).toNat = m - 1 := by simp [starts, h]
    split_ifs
    swap; · exact ⟨S.keyed, S.runs, S.nonces, fun h => by rw [room' h]; exact (Nat.le_succ _).trans (room h), S.named⟩
    refine ⟨S.keyed, fun k y e => ?_, S.nonces, fun h => by have := room h; rw [room' h]; simp only [List.length_append, List.length_singleton]; omega, S.named⟩
    rcases lt_or_ge k w.runs.length with q | q
    · exact S.runs k y ((List.getElem?_append_left q).symm.trans e)
    · replace e := (List.getElem?_append_right q).symm.trans e
      rw [List.getElem?_singleton] at e
      split_ifs at e; cases e
      refine ⟨o.2.1, ?_⟩
      by_cases h : b = 0
      exacts [.inl ⟨o.2.2.trans (if_pos h), by have := room h; omega⟩, .inr ⟨h, o.2.2.trans (if_neg h)⟩]
  · refine ⟨_, rfl, fun r => ?_⟩
    split_ifs
    swap; · exact S
    refine ⟨S.keyed, S.runs, fun k ns' e => ?_, S.room, S.named⟩
    by_cases x : k = n
    · subst x; cases (update_self ..).symm.trans e
      have o : if b = 0 then k < 2 ∧ ns = nonces made 0 else 2 ≤ k ∧ ns = nonces (moved old) 2 := o.2
      split_ifs at o ⊢ <;> first | exact o.2 | omega
    · exact S.nonces k ns' ((update_of_ne x ..).symm.trans e)
  · have rd := S.ready N (k := n) o.2
    simp only [screen, if_pos rd]
    refine ⟨_, rfl, fun r => ?_⟩
    split_ifs; exacts [⟨S.keyed, S.runs, S.nonces, S.room, S.named⟩, S]
  · obtain rfl := o.1
    have o : v.key = key ∧ if b = 0 then v.sid = old else n = 2 ∧ v.sid = sid := o.2
    have sv := S.serves (k := n) (v := v) o
    have rd := S.ready N (k := n) fun h => by rw [if_neg h] at o; exact o.2.1.ge
    have mv : n ∈ w.moved := not_not.1 st
    simp only [screen]
    rw [if_pos ⟨rd, mv, sv⟩]
    exact ⟨_, rfl, fun _ => ⟨S.keyed, S.runs, S.nonces, S.room, fun h => .inl (S.named h)⟩⟩
omit N

/-! ## The moves of the relay -/
abbrev Face := (rest caps quad {2} 256).face
theorem turn_fine {ok} {l : List (Engine.Party G₅)} {d : β} {f : ℕ → Engine.Party G₅ → EngineWire.Played.Player Face T.engine β}
    (h : ∀ c < l.length, ∀ j ∈ l, Fine ok any (fun _ => True) (f c j)) : Fine ok any (fun _ => True) (turn l d f) :=
  Fine.map (Fine.mapM fun x m => h _ (by simpa using List.snd_lt_of_mem_zipIdx m) _ (List.fst_mem_of_mem_zipIdx m))
def tailOk (t : Job quad {2} 256) (o : ℕ) (v : Entry) : Reshared.Asked T → Prop
  | .inl (.start ..) => False | .inl (.begin k ns) => o ≤ k ∧ k < o + (crowd t).length ∧ ns = nonces t o | .inl (.reply k ..) => o ≤ k
  | .inl (.pass k u _) => k = o ∧ u = v | _ => True
theorem session_tail (t o s n v) : ∃ f, EngineWire.Played.session (F := Face) T.wider t o s (rules 5) n (fun _ => v) =
    turn (crowd t) false (fun _ j => EngineWire.Played.move (.start j t)) >>= f ∧ ∀ x, Fine (tailOk t o v) any (fun _ => True) (f x) := by
  have toss (e d r) : Fine (tailOk t o v) any (fun _ => True) (EngineWire.Played.tossed (F := Face) (Γ := T.engine) e d r) :=
    Fine.bind (P := fun _ => True) (Fine.mapM fun _ _ => Fine.map (by exact ⟨trivial, fun _ _ => trivial⟩)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have step (z i) : Fine (tailOk t o v) any (fun _ => True) (EngineWire.Played.round T.wider t o Face ((rules 5).lay t) z i) := by
    refine (turn_fine fun _ _ _ _ => by exact ⟨Nat.le_add_right .., fun _ _ => trivial⟩).bind fun _ _ => (turn_fine fun _ _ j _ => ?_).bind fun _ _ => trivial
    split
    · refine Fine.bind (P := fun _ => True) ?_ fun _ _ _ => trivial
      rename_i m _ _
      cases m.echo; exacts [trivial, toss ..]
    · trivial
  have loop (l : List ℕ) (z) : Fine (tailOk t o v) any (fun _ => True) (l.foldlM (EngineWire.Played.round T.wider t o Face ((rules 5).lay t)) z) := by
    induction l generalizing z with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact (step z x).bind fun _ _ => ih _
  refine ⟨_, rfl, fun _ => (turn_fine fun c l _ _ => by exact ⟨⟨Nat.le_add_right .., Nat.add_lt_add_left l _, rfl⟩, fun _ _ => trivial⟩).bind fun _ _ =>
    (turn_fine fun _ _ j _ => ?_).bind fun _ _ => (loop _ _).bind fun z _ => Fine.bind (P := fun _ => True) ?_ fun _ _ => trivial⟩
  · refine fun _ => ?_
    show Fine _ _ _ (EngineWire.Played.vows _ j >>= _)
    refine Fine.bind (P := fun _ => True) (Fine.map (Fine.mapM fun e _ => ?_)) fun _ _ => trivial
    exact .ite (fun _ => Fine.map ⟨trivial, fun _ _ => trivial⟩) fun _ => trivial
  · cases (Engine.honest t.old).head?; exacts [trivial, ⟨⟨rfl, rfl⟩, fun _ _ => trivial⟩]
theorem crowd_made : (crowd made).length = 2 := by
  rw [EngineWire.Played.crowd_length, bad]; show Finset.card ((G₅.on 0 ∪ G₅.on 0) \ _) = 2; rw [on_zero]; decide
theorem in_engine {b} {p : EngineWire.Played.Player Face T.engine β} (h : Fine (engineOk old sid b) any (fun _ => True) p) :
    Fine (moveOk old sid b) any (fun _ => True) (p.via inEngine) := Fine.via (fun y o => by
  refine ⟨⟨rfl, o⟩, fun r _ => ?_⟩
  show Fine _ _ _ (Option.elim _ _ _)
  cases r.join; exacts [fun _ => trivial, trivial]) h
theorem first_fine (s) : Fine (moveOk old sid 0) any (fun _ => True)
    ((EngineWire.Played.session (F := Face) T.wider made 0 s (rules 5) 21 fun _ => (⟨old, key, 0, 0⟩ : Entry)).via inEngine) := by
  obtain ⟨f, e, h⟩ := session_tail (T := T) made 0 s 21 ⟨old, key, 0, 0⟩
  rw [e]
  refine in_engine (Fine.bind (turn_fine fun _ _ j m => ?_) fun _ _ => (h _).weaken ?_)
  · exact ⟨⟨EngineWire.Played.mem_crowd.1 m, rfl⟩, fun _ _ => trivial⟩
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | trivial | exact q.elim | skip
    · exact ⟨by have := q.2.1; rwa [crowd_made] at this, q.2.2⟩
    · exact fun c => absurd rfl c
    · obtain ⟨-, rfl⟩ := q; exact ⟨rfl, rfl⟩
theorem second_fine (s) : Fine (moveOk old sid 1) any (fun _ => True)
    ((EngineWire.Played.session (F := Face) T.wider (moved old) 2 s (rules 5) 9 fun _ => (⟨sid, key, 0, 0⟩ : Entry)).via inEngine) := by
  obtain ⟨f, e, h⟩ := session_tail (T := T) (moved old) 2 s 9 ⟨sid, key, 0, 0⟩
  rw [e]
  refine in_engine (Fine.bind (turn_fine fun _ _ j m => ?_) fun _ _ => (h _).weaken ?_)
  · exact ⟨⟨EngineWire.Played.mem_crowd.1 m, rfl⟩, fun _ _ => trivial⟩
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | trivial | exact q.elim | skip
    · exact ⟨q.1, q.2.2⟩
    · exact fun _ => q
    · obtain ⟨rfl, rfl⟩ := q; exact ⟨rfl, rfl, rfl⟩
theorem first_few (s) : Prog.Calls (starts 0)
    ((EngineWire.Played.session (F := Face) T.wider made 0 s (rules 5) 21 fun _ => (⟨old, key, 0, 0⟩ : Entry)).via inEngine) 2 := by
  refine Prog.Calls.via (k := 1) (m := 2) (o := fun y => starts 0 (.ideal none (.inl (.engine y)))) (fun y =>
      Prog.Calls.bind (p := resource _) (b := 0) ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) ?_
  obtain ⟨f, e, h⟩ := session_tail (T := T) made 0 s 21 ⟨old, key, 0, 0⟩
  rw [e]
  refine Prog.Calls.bind (a := 2) (b := 0) (EngineWire.Played.calls_turn (k := 1) (n := 2) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) crowd_made.le) fun x => ?_
  have := h x
  generalize f x = p at this
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (this b)
  | ask y _ ih =>
    refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (this.2 r trivial)⟩
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact this.1.elim
theorem no_starts {b} (h : b ≠ 0) (p : Moves T β) : p.Calls (starts b) 0 := (Prog.Calls.none p 0).of_le fun x e => by
  rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | _⟩ <;> first | cases e | exact absurd (of_decide_eq_true e) h
/-- A last echo that is answered has named its session. -/
theorem second_names (s) (w : Known T σ) : Leaves (fun r => r.1.1.isSome → 2 ∈ r.2.moved ∧ ∀ y ∈ r.2.runs[2]?, (sid, taskOf key y.2) ∈ r.2.named)
    ((lifted (κ := κ) (X := X) ((EngineWire.Played.session (F := Face) T.wider (moved old) 2 s (rules 5) 9 fun _ => (⟨sid, key, 0, 0⟩ : Entry)).via inEngine)).serve
      (screen (Z := quad) party) w) := by
  have all {Q : Type} {R : Q → Type} {δ : Type} (p : Prog Q R δ) : Leaves (fun _ => True) p := leaves_all p fun _ => trivial
  simp only [lifted, EngineWire.Played.session, via_bind, serve_seq]
  refine leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => leaves_bind (all _) fun u _ => ?_
  cases (Engine.honest (moved old).old).head? with
  | none => exact nofun
  | some h =>
    show Leaves _ ((Prog.bind (Prog.bind (screen (Z := quad) party (.inl (.ideal none (.inl (.engine (.inl (.pass 2 _ _)))))) u.2) _) _))
    simp only [screen]
    split_ifs with c
    swap; · exact nofun
    rintro (_ | _ | r)
    exacts [fun _ _ => ⟨c.2.1, fun y e => .inr ⟨y, e, rfl⟩⟩, fun _ _ => ⟨c.2.1, fun y e => .inr ⟨y, e, rfl⟩⟩, fun _ => ⟨c.2.1, fun y e => .inr ⟨y, e, rfl⟩⟩]
def Mild (old sid b : ℕ) (P : β → Prop) (p : Net T β) : Prop := Fine (moveOk old sid b) any (fun r => ∀ x ∈ r, P x) p.run
theorem Mild.bind {b} {p : Net T β} {f : β → Net T γ} {P P'} (hp : Mild old sid b P p) (hf : ∀ x, P x → Mild old sid b P' (f x)) : Mild old sid b P' (p >>= f) :=
  Fine.bind hp fun | some x, h => hf x (h x rfl) | none, _ => nofun
theorem Mild.need {b} {x : Option β} {f : β → Net T γ} {P} (hf : ∀ x, Mild old sid b P (f x)) : Mild old sid b P (need x >>= f) := by cases x; exacts [nofun, hf _]
def calm : T.suite.Proof → Prop | .passed .. => False | _ => True
theorem mild_go {b} (i n x) {e : T.suite.Proof} (h : calm e) : Mild old sid b (fun _ => True) (go i n x e) := by
  refine Fine.map ⟨?_, fun _ _ _ _ => trivial⟩
  rcases x with _ | _; · trivial
  cases e <;> first | trivial | exact h
theorem mild_both {b} (n x) {e : ℕ → T.suite.Proof} (h : ∀ i, calm (e i)) : Mild old sid b (fun _ => True) (both n x e) :=
  (mild_go _ _ _ (h 0)).bind fun _ _ => (mild_go _ _ _ (h 1)).bind fun _ _ _ _ => trivial
theorem mild_vow {b} (n x v) : Mild old sid b (fun y => ∀ i, calm (y.1 i)) (vow (T := T) n x v) :=
  Mild.bind (mild_both _ _ fun _ => by trivial) fun _ _ => .need fun _ => .need fun _ =>
    Mild.bind (P := fun _ => True) (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ _ _ => trivial⟩) fun _ _ =>
      Mild.bind (P := fun _ => True) (p := .lift (sample _)) (fun _ _ _ => trivial) fun _ _ => Mild.bind (mild_both _ _ fun _ => by trivial) fun _ _ =>
        .need fun _ => .need fun _ => by rintro _ ⟨⟩ _; trivial
theorem mild_dealing {b} (n s t c) : Mild old sid b (fun _ => True) (dealing (T := T) n s t c) :=
  Mild.bind (mild_both _ _ fun _ => by trivial) fun _ _ => Mild.bind (mild_both _ _ fun _ => by trivial) fun _ _ => (mild_vow ..).bind fun _ h =>
    (mild_both _ _ h).bind fun _ _ => (mild_vow ..).bind fun _ h => (mild_both _ _ h).bind fun _ _ _ _ => trivial
theorem mild_echo (L v m) : Mild old sid 2 (fun _ => True) (echo (T := T) L ⟨sid, task old, none, v⟩ m) := .need fun _ => .need fun _ =>
  Mild.bind (P := fun _ => True) (Fine.map ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => trivial⟩) fun _ _ _ _ => trivial
theorem then_lifts {J J'} {p : Net T β} {f : β → Net T γ} (h : Lifts X κ (Z := quad) party J J' p.run) (h' : ∀ a, Lifts X κ (Z := quad) party (J' (some a)) (fun _ _ => True) (f a).run) :
    Lifts X κ (Z := quad) party J (fun _ _ => True) (p >>= f).run := h.bind fun | some a => h' a | none => .pure _
attribute [local irreducible] EngineWire.Played.session dealing echo go in
theorem relay_lifts (N : Names T old sid) : Lifts X κ (Z := quad) party (Seen old sid 0 2) (fun _ _ => True) (relay T old sid) := by
  have more {b b' m} {w : Known T σ} (S : Seen old sid b m w) (h' : b' ≠ 0) (n : b' = 2 → (sid, task old) ∈ w.named) : Seen old sid b' 0 w :=
    ⟨S.keyed, fun k y e => (S.runs k y e).imp_right (Or.imp_right fun q => ⟨h', q.2⟩), S.nonces, fun e => absurd e h', n⟩
  refine Lifts.bind (J' := fun _ _ => True) (then_lifts (J' := fun _ => Seen old sid 0 2) ?_ fun s => then_lifts (J' := fun _ => Seen old sid 1 0)
    (Lifts.bind ((lifts N 0 _ (first_fine s) (first_few s)).also (J'' := fun _ => Seen old sid 1 0) (P := fun _ => True) (fun _ => leaves_all _ fun _ => trivial)
      fun _ _ _ _ S _ => more S (by decide) (fun e => absurd e (by decide))) fun _ => ?_) ?_) fun _ => .pure _
  · exact fun B w g t a g' t' I A S l r => by
      obtain ⟨w', q, I', A', e, -⟩ := lifts (party := party) N 0 (resource (.inl .crs)) (m := 2) ⟨trivial, fun _ _ => trivial⟩ ⟨Nat.zero_le _, fun _ => trivial⟩ B w g t a g' t' I A S l r
      have : w' = w := walk_leaves q (EngineWire.Apart.leaves_serve (P := fun r : (_ × Known T σ) × _ => r.1.2 = w) (EngineWire.Apart.leaves_via
        (EngineWire.Apart.leaves_serve (P := fun r : _ × Known T σ => r.2 = w) (EngineWire.Apart.leaves_via (by exact fun _ => rfl) _) _ _) _) _ _)
      exact ⟨w', q, I', A', e, this ▸ S⟩
  · exact fun _ w _ _ _ _ _ I A S _ r => by cases r; exact ⟨w, .ret _ _, I, A, rfl, S⟩
  rintro ⟨_ | _, _⟩
  · exact .pure _
  show Lifts X κ (Z := quad) party _ _ (dealing _ _ _ _ >>= _ : Net T _).run
  refine then_lifts (lifts N 1 _ ((mild_dealing ..).mono fun _ _ => trivial) (no_starts (by decide) _)) fun _ =>
    then_lifts (J' := fun r w => ∀ x ∈ r, x.1.isSome → Seen old sid 2 0 w) (Lifts.bind ((lifts N 1 _ (second_fine s) (no_starts (by decide) _)).also
      (J'' := fun x w => x.1.isSome → Seen old sid 2 0 w) (second_names s) fun a w g I S h o => more S (by decide) fun _ => ?_) fun _ => ?_) ?_
  · obtain ⟨m, h⟩ := h o
    have l : 2 < w.runs.length := by rw [I.eng.same.runs, List.length_map]; exact I.eng.same.lt 2 m
    have e := List.getElem?_eq_getElem l
    obtain ⟨-, q | q⟩ := S.runs 2 _ e
    · exact absurd q.2 (lt_irrefl 2)
    · have := h _ e; rwa [q.2, task_eq] at this
  · exact fun _ w _ _ _ _ _ I A S _ r => by cases r; exact ⟨w, .ret _ _, I, A, rfl, fun _ e => by cases e; exact S⟩
  rintro ⟨_ | _, _⟩
  · exact .pure _
  show Lifts X κ (Z := quad) party _ _ (dealing _ _ _ _ >>= _ : Net T _).run
  intro B w g t a g' t' I A S l r
  exact (lifts (party := party) N 2 _ (Fine.mono (Mild.bind (mild_dealing ..) fun _ _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ _ =>
    (mild_echo ..).bind fun _ _ => mild_echo ..) fun _ _ => trivial) (no_starts (by decide) _) B w g t a g' t' I A (S _ rfl rfl) l r).imp fun _ q =>
      ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, trivial⟩
attribute [local irreducible] played game beside relay in
theorem reshares : Reshares := by
  intro T old sid K₀ X κ σ _ _ _ party F₀ Ψ a N laid hf
  obtain ⟨u, hu, U, r⟩ := Reshared.walk engine_forgets named_readers EngineWire.Played.plays T old sid K₀ X κ σ party F₀ Ψ a N laid hf
  obtain ⟨t', l, r⟩ := Crossed.gate_walk r
  obtain ⟨inj, home⟩ := laid
  refine unvoided_pos (t := t') (o := MoulinUnaided.Witness.table) (fun z => by cases z <;> exact MoulinUnaided.Witness.mem_unif _) hu ?_
  replace r := Eq.mp (congrArg (Walk _ · _ _ _) (game_split (Z := quad) party _ _ _)) r
  refine Eq.mpr (congrArg (Walk _ · _ _ _) (game_split (Z := quad) party _ _ _)) ?_
  obtain ⟨⟨s, _⟩, _, r₀, r⟩ := r.split
  obtain ⟨I, rfl⟩ := walk_leaves r₀ (start_inv (Q := caps) (Z := quad) (T := T) (L := limits) (n := 5) (X := X) (κ := κ) party)
  obtain ⟨⟨⟨x, g'⟩, t₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ t₁.2 := fun q => l (by unfold beside at r₂; exact walk_leaves r₂ (lost_stays _ _ q))
  refine r₀.bind (Walk.bind (a := ((x, g'), t₁)) ?_ r₂)
  dsimp only [screened]
  rw [played_fst]
  refine (?_ : ∃ w', Walk _ _ () (((x, w'), g'), t₁) ()).elim fun _ m => m.map _
  let Only (w : Known T σ) (S : Finset (Fin 6)) (P : (plan T).S → Prop) := w.runs = [] ∧ w.nonces = (fun _ => none) ∧ (∀ s c, P s ↔ (w.keyed (s, c)).isSome) ∧
    ∀ s b, w.keyed s = some b → ∃ k ∈ S, b = a k
  have one {w g t S P} {s : (plan T).S} {i j : Fin 6} {k : Prog (Asked caps T limits 5 κ σ X) Asked.Ans Prop} (I : Inv w g) (A : Agree w t) (O : Only w S P)
      (ha : party (σ.host (a i)) = s.2.2) (hb : party (σ.host (a j)) = s.2.1) (ne : s.2.2 ≠ s.2.1) (no : ¬ P s) (hi : i ∉ S) (hj : j ∉ S) {B : Host _ Unit}
      (r : Walk B (played (Z := quad) party (.ask (.inr (.inl (.send (a i)))) fun c => .ask (.inr (.inl (.send (a j)))) fun c' =>
        .ask (.inr (.inr ((s, false), a i, σ.host (a j), c'))) fun _ => .ask (.inr (.inr ((s, true), a j, σ.host (a i), c))) fun _ => k) g (t, False)) () ((x, g'), t₁) ())
      (next : ∀ w g t, Inv w g → Agree w t → Only w (insert i (insert j S)) (fun y => y = s ∨ P y) → Walk B (played (Z := quad) party k g (t, False)) () ((x, g'), t₁) () →
        ∃ w', Walk B (played (Z := quad) party (k.serve (screen party) w) g (t, False)) () (((x, w'), g'), t₁) ()) :
      ∃ w', Walk B (played (Z := quad) party (Prog.serve (screen party) (.ask (.inr (.inl (.send (a i)))) fun c => .ask (.inr (.inl (.send (a j)))) fun c' =>
        .ask (.inr (.inr ((s, false), a i, σ.host (a j), c'))) fun _ => .ask (.inr (.inr ((s, true), a j, σ.host (a i), c))) fun _ => k) w) g (t, False)) ()
        (((x, w'), g'), t₁) () := by
    refine ask_lift rfl I A r fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
      ask_lift rfl I A r fun _ g₁ t₁ I A r => next _ _ _ I A ?_ r
    have hn : σ.host (a i) ≠ σ.host (a j) := fun e => ne (by rw [← ha, ← hb, e])
    have none' (c) : w.keyed (s, c) = none := Option.not_isSome_iff_eq_none.1 (mt (O.2.2.1 s c).2 no)
    have f₀ : w.Free party (s, false) (a i) (σ.host (a j)) := ⟨none' _, hb, ha, hn, fun s' e => let ⟨_, m, q⟩ := O.2.2.2 s' _ e; hi (inj q ▸ m)⟩
    rw [if_pos f₀, if_pos]
    · refine ⟨O.1, O.2.1, fun y c => ?_, fun y b e => ?_⟩
      · by_cases e : y = s
        · subst e; cases c <;> simp
        · simp only [e, false_or, ne_eq, Prod.mk.injEq, false_and, not_false_eq_true, update_of_ne]; exact O.2.2.1 y c
      · by_cases e₁ : y = (s, true)
        · subst e₁; cases (update_self ..).symm.trans e; exact ⟨j, by simp, rfl⟩
        by_cases e₂ : y = (s, false)
        · subst e₂; cases (update_self ..).symm.trans ((update_of_ne e₁ ..).symm.trans e); exact ⟨i, by simp, rfl⟩
        · exact (O.2.2.2 y b ((update_of_ne e₂ ..).symm.trans ((update_of_ne e₁ ..).symm.trans e))).imp fun _ q => ⟨by simp [q.1], q.2⟩
    · refine ⟨(update_of_ne (by simp) ..).trans (none' _), ha, hb, hn.symm, fun s' e => ?_⟩
      by_cases e₂ : s' = (s, false)
      · subst e₂; simp only [update_self, Option.some.injEq] at e; exact hn (congrArg σ.host e)
      · exact let ⟨_, m, q⟩ := O.2.2.2 s' _ ((update_of_ne e₂ ..).symm.trans e); hj (inj q ▸ m)
  have apart {x y : EngineWire.Name G₅} {p q : Fin 5 × Fin 5} (h : p ≠ q) : ((x, p) : (plan T).S) ≠ (y, q) := fun e => h (congrArg Prod.snd e)
  refine one (S := ∅) (P := fun _ => False) (s := (T.name old, 0, 1)) (i := 0) (j := 1) I (fun _ => rfl) ⟨rfl, rfl, fun _ _ => by simp, nofun⟩ (home 0) (home 1)
    (show (1 : Fin 5) ≠ 0 by decide) id (by decide) (by decide) r₁ fun w g t I A O r => one (s := (T.name sid, 0, 4)) (i := 2) (j := 3) I A O (home 2) (home 3)
    (show (4 : Fin 5) ≠ 0 by decide) (fun q => q.elim (apart (by decide)) id) (by decide) (by decide) r fun w g t I A O r =>
      one (s := (T.name sid, 1, 4)) (i := 4) (j := 5) I A O (home 4) (home 5) (show (4 : Fin 5) ≠ 1 by decide)
        (fun q => q.elim (apart (by decide)) fun q => q.elim (apart (by decide)) id) (by decide) (by decide) r fun w g t I A O r => ?_
  exact (relay_lifts N _ w g t _ _ _ I A ⟨fun c => ⟨(O.2.2.1 _ c).1 (.inr (.inr (.inl rfl))), (O.2.2.1 _ c).1 (.inr (.inl rfl)), (O.2.2.1 _ c).1 (.inl rfl)⟩,
    by rw [O.1]; nofun, by rw [O.2.1]; nofun, fun _ => by rw [O.1]; rfl, nofun⟩ nl r).imp fun _ q => q.1
end MoulinUnaided.Active.Keyed.Moving
