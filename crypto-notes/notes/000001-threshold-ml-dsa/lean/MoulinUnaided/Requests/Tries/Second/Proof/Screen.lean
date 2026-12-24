import MoulinUnaided.Requests.Tries.Second.Statement
import MoulinUnaided.Requests.Tries.Proof.Played
/-! # A path of the relay stays a path behind the screen -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries.Second
open MoulinUnaided.Lists (τ' rounds' State)
open Active (Ora)
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Common.Channels hiding Fine
open Active.Keyed (Fine any members seated turn_fine unvoided_pos)
open Active.Tries.Second (twice)
open OneKey (seat)
open OneKey.Played (G₃ trio limits made loaded stored)
open MoulinUnaided.Requests.Played (caps Moves Net inEngine resource oracle go need)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
open Screen (Table Heard sided played played_bind screen_leaves played_lost idle_leaves session_tail keyFor_of calm lost_stays gate_keeps read_fine ideal_keeps
  Start start beside game_split start_inv played_fst ask_lift)
set_option linter.unusedSectionVars false
variable {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {T : Tools G₃} {party : Fin σ.U → Fin 3} {w : Known T σ} {g : Screen.Cfg 2 caps T twice 6}
abbrev side (T : Tools G₃) (o : ℕ) : (plan T).S := ((made, nonces made o), 0, 1)
def Mine (s : EngineWire.Name G₃) : Prop := ∃ o, (o = 0 ∨ o = 2) ∧ s = (made, nonces made o)
def Batch (T : Tools G₃) (t : Job trio {2} 256) : Prop := ∃ old, t = loaded old ∧ T.name old = (side T 2).1
def engineOk (T : Tools G₃) (b : Bool) : Played.Asked T → Prop
  | .inl (.start j t) => j ≠ (2 : Fin 3) ∧ if b then t = made else Batch T t
  | .inl (.begin k ns) => k < 4 → Mine (made, ns)
  | .inl (.pass k v _) => k < 4 → Mine (T.name v.sid)
  | _ => True
def moveOk (T : Tools G₃) (b : Bool) {L : EngineWire.Limits} {n : ℕ} : Move (Real (closed caps T L n) T.suite) → Prop
  | .ideal c (.inl (.engine y)) => c = none ∧ engineOk T b y
  | .step _ _ (.inr (_, .passed ..)) => False
  | _ => True
def starts {L : EngineWire.Limits} {n : ℕ} : Move (Real (closed caps T L n) T.suite) → Bool | .ideal _ (.inl (.engine (.inl (.start ..)))) => true | _ => false
structure Seen (b : Bool) (m : ℕ) (w : Known T σ) : Prop where
  keyed : ∀ o, o = 0 ∨ o = 2 → ∀ c, (w.keyed (side T o, c)).isSome
  runs : ∀ k, ∀ y ∈ w.runs[k]?, y.1 ≠ (2 : Fin 3) ∧ (y.2 = made ∧ k < 4 ∨ Batch T y.2)
  nonces : ∀ k < 4, ∀ ns ∈ w.nonces k, Mine (made, ns)
  room : b → w.runs.length + m ≤ 4
theorem Seen.ready {b m} (h : Seen b m w) (k) : w.Ready k := fun y e ns n j m o => by
  obtain ⟨i, t⟩ := y
  obtain ⟨i₂, q⟩ := h.runs k _ e
  have j₂ : j ≠ 2 := fun x => o (by rw [x]; exact Finset.mem_singleton_self _)
  have mm : min i j = 0 ∧ max i j = 1 := by
    have := (Finset.mem_erase.1 m).1
    exact (by decide : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → j ≠ i → min i j = 0 ∧ max i j = 1) i j i₂ j₂ this
  rw [mm.1, mm.2]
  rcases q with ⟨rfl, l⟩ | ⟨old, rfl, name⟩
  · obtain ⟨u, hu, q⟩ := h.nonces k l ns n
    cases q
    exact ⟨(side T u, decide (i = 1)), h.keyed u hu _, _, rfl, rfl⟩
  · exact ⟨(side T 2, decide (i = 1)), h.keyed 2 (.inr rfl) _, ((T.name old, 0, 1), true), rfl, by rw [name]⟩
theorem Seen.serves {b m} (h : Seen b m w) {k} {v : Entry} (o : k < 4 → Mine (T.name v.sid)) : ∀ y ∈ w.runs[k]?, w.Serves (v.sid, taskOf v.key y.2) := by
  intro y e i hi j hj ci cj ne
  have key {t : Task} (sub : members t ⊆ {0, 1, 2}) (hi : i ∈ members t) (hj : j ∈ members t) {u} (hu : u = 0 ∨ u = 2)
      {d} (root : (keys T).root (keyFor T ((v.sid, t), min 0 1, max 0 1)) = some (side T u, d)) :
      ∃ s, (w.keyed s).isSome ∧ later s i ((v.sid, t), min i j, max i j) := by
    have : min i j = 0 ∧ max i j = 1 := by
      have a := sub hi; have b := sub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at a b ci cj; omega
    rw [this.1, this.2]; exact ⟨_, h.keyed u hu _, _, root, rfl⟩
  have all (S : Finset (Fin 3)) : S.image trio.card ⊆ {0, 1, 2} := fun x m => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 m
    exact (by decide : ∀ z : Fin 3, z.val ∈ ({0, 1, 2} : Finset ℕ)) z
  obtain ⟨y, t⟩ := y
  obtain ⟨-, ⟨rfl, l⟩ | ⟨old, rfl, name⟩⟩ := h.runs k _ e
  · obtain ⟨u, hu, q⟩ := o l
    refine key (d := false) (Finset.union_subset (all _) (all _)) hi hj hu ?_
    rw [keyFor_of (T := T) (t := taskOf v.key made) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name v.sid, _), false) = _
    rw [q]; rfl
  · refine key (d := true) (Finset.union_subset (all _) (Finset.empty_subset _)) hi hj (.inr rfl) ?_
    rw [keyFor_of (T := T) (t := taskOf v.key (loaded old)) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name old, _), true) = _
    rw [name]; rfl
def askOk (T : Tools G₃) (b : Bool) : Asked caps T twice 6 κ σ X → Prop | .inl x => moveOk T b x | .inr _ => False
def starting : Asked caps T twice 6 κ σ X → Bool | .inl x => starts x | .inr _ => false
theorem played_ret (a : β) (t) : played (X := X) (κ := κ) party (.ret a) g t = .ret ((a, g), t) := rfl
theorem played_draw {γ : Type} (d : PMF γ) (k : γ → Prog (Asked caps T twice 6 κ σ X) Asked.Ans β) (t) :
    played party (.draw d k) g t = .draw d fun b => played party (k b) g t := rfl
attribute [local irreducible] Known.Ready Known.Serves played in
theorem lift {B : Host _ Unit} {b : Bool} (p : Prog (Asked caps T twice 6 κ σ X) Asked.Ans β) {m} (ok : Fine (askOk T b) any (fun _ => True) p) (few : b → p.Calls starting m)
    {t : Table T κ σ} (I : Screen.Inv w g) (A : Screen.Agree w t) (S : Seen b m w) {a g' t'} (l : ¬ t'.2) (r : Walk B (played party p g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played party (p.serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () ∧ Screen.Inv w' g' ∧ Screen.Agree w' t'.1 ∧ t'.2 = False ∧ Seen b 0 w' := by
  induction p generalizing w g t m with
  | ret x =>
    erw [played_ret] at r
    cases r; exact ⟨w, by erw [played_ret]; exact .ret _ _, I, A, rfl, S.keyed, S.runs, S.nonces, fun h => (Nat.le_add_right _ m).trans (S.room h)⟩
  | draw d k ih =>
    erw [played_draw] at r
    cases r with | draw c hc r => exact (ih c (ok c) (fun h => few h c) I A S r).imp fun _ q => ⟨by erw [played_draw]; exact .draw c hc q.1, q.2⟩
  | ask x k ih =>
    rw [Prog.ask_eq, played_bind] at r
    rw [Prog.ask_eq, serve_seq, played_bind, serve_call]
    obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
    have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
    suffices ∃ w₁, Walk B (played (X := X) party (screen party x w) g (t, False)) () (((y, w₁), g₁), t₁, l₁) () ∧
        Seen b (m - (starting x).toNat) w₁ by
      obtain ⟨w₁, q, S₁⟩ := this
      obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A _)
      exact (ih y (ok.2 y trivial) (fun h => (few h).2 y) I₁ A₁ S₁ r₂).imp fun _ u => ⟨q.bind u.1, u.2⟩
    have pass (f : x.Ans → Known T σ) : Walk B (played (X := X) party (.ask x fun r => .ret (r, f r)) g (t, False)) () (((y, f y), g₁), t₁, l₁) () := by
      rw [Prog.ask_eq, played_bind]; exact r₁.bind (by erw [played_ret]; exact .ret _ _)
    have o := ok.1
    rcases x with (z | ⟨i, n, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | ⟨j, u⟩ | ⟨n, ns⟩ | ⟨n, r, held, sum, tags⟩ | ⟨n, v, tags⟩ | _ | _) | _) | _⟩) | _
    any_goals first | exact ⟨w, pass fun _ => w, S⟩ | exact o.elim
    · refine ⟨_, pass _, ?_⟩
      have room (h : b) : w.runs.length + (m - 1) + 1 ≤ 4 := by have := S.room h; have := (few h).1; simp only [starting, starts, Bool.toNat_true] at this; omega
      split_ifs
      swap; · exact ⟨S.keyed, S.runs, S.nonces, fun h => (Nat.le_succ _).trans (room h)⟩
      refine ⟨S.keyed, fun k y e => ?_, S.nonces, fun h => by have := room h; simp only [List.length_append, List.length_singleton, starting, starts, Bool.toNat_true]; omega⟩
      rcases lt_or_ge k w.runs.length with q | q
      · exact S.runs k y ((List.getElem?_append_left q).symm.trans e)
      · replace e := (List.getElem?_append_right q).symm.trans e
        rw [List.getElem?_singleton] at e
        split_ifs at e; cases e
        refine ⟨o.2.1, ?_⟩
        cases b
        exacts [.inr o.2.2, .inl ⟨o.2.2, by have := room rfl; omega⟩]
    · refine ⟨_, pass _, ?_⟩
      split_ifs
      swap; · exact S
      refine ⟨S.keyed, S.runs, fun k q ns' e => ?_, S.room⟩
      by_cases x : k = n
      · subst x; cases (update_self ..).symm.trans e; exact o.2 q
      · exact S.nonces k q ns' ((update_of_ne x ..).symm.trans e)
    · simp only [screen, if_pos (S.ready n)]
      refine ⟨_, pass _, ?_⟩
      split_ifs; exacts [⟨S.keyed, S.runs, S.nonces, S.room⟩, S]
    · have sv := S.serves (k := n) (v := v) o.2
      have rd := S.ready n
      by_cases nm : n ∈ w.moved
      · simp only [screen]
        rw [if_pos ⟨rd, nm, sv⟩]
        exact ⟨_, pass _, S.keyed, S.runs, S.nonces, S.room⟩
      simp only [screen, nm, false_and, and_false, if_false]
      obtain rfl := o.1
      obtain ⟨⟨e, e₁⟩, e₂⟩ := walk_leaves r₁ (idle_leaves I nm v tags (t, False))
      cases e; cases e₁; cases e₂; cases eq_false nl
      exact ⟨w, by erw [played_ret]; exact .ret _ _, S⟩
theorem same_rules (t o s n v) : EngineWire.Played.session (F := (rest caps trio {2} 256).face) T.wider t o s (rules 6) n v =
    EngineWire.Played.session (F := (rest caps trio {2} 256).face) T.wider t o s (rules 4) n v := rfl
theorem session_fine {b t o} (ht : if b then t = made else Batch T t) (hn : o < 4 → Mine (made, nonces t o)) (s n) {v : Engine.Piece → Entry}
    (hv : ∀ d, o < 4 → Mine (T.name (v d).sid)) :
    Fine (engineOk T b) any (fun _ => True) (EngineWire.Played.session (F := (rest caps trio {2} 256).face) T.wider t o s (rules 6) n v) := by
  obtain ⟨f, e, h⟩ := session_tail (T := T) t o s n v
  rw [same_rules, e]
  refine Fine.bind (turn_fine fun _ j m => ?_) fun _ _ => (h _).weaken ?_
  · refine ⟨⟨?_, ht⟩, fun _ _ => trivial⟩
    rintro rfl; exact (Finset.mem_sdiff.1 (EngineWire.Played.mem_crowd.1 m)).2 (by decide)
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | trivial | exact q.elim | skip
    · exact fun l => q.2 ▸ hn (q.1.trans_lt l)
    · obtain ⟨rfl, d, rfl⟩ := q; exact hv d
/-- A relay that may stop makes moves of this kind alone. -/
def Mild (b : Bool) (p : Net T β) : Prop := Fine (moveOk T b) any (fun _ => True) p.run
theorem Mild.bind {b} {γ : Type} {p : Net T β} {f : β → Net T γ} (hp : Mild b p) (hf : ∀ x, Mild b (f x)) : Mild b (p >>= f) :=
  Fine.bind hp fun | some x, _ => hf x | none, _ => trivial
theorem Mild.need {b} {γ : Type} {x : Option β} {f : β → Net T γ} (hf : ∀ x, Mild b (f x)) : Mild b (need x >>= f) := by cases x; exacts [trivial, hf _]
theorem mild_go {b} (i n x) {e : T.suite.Proof} (h : calm e) : Mild b (go i n x e) := by
  refine Fine.map ⟨?_, fun _ _ => trivial⟩
  rcases x with _ | _; · trivial
  cases e <;> first | trivial | exact h
theorem mild_round {b} (n x) {e} (h : Screen.Plain (T := T) e) (u) : Mild b (Played.round n x e u) :=
  (mild_go _ _ _ (h 0)).bind fun _ => (mild_go _ _ _ (h 1)).bind fun _ => .need fun _ => .need fun _ => trivial
theorem mild_both {b} (n x) {e} (h : Screen.Plain (T := T) e) : Mild b (Played.both n x e) :=
  (mild_go _ _ _ (h 0)).bind fun _ => (mild_go _ _ _ (h 1)).bind fun _ => trivial
def Gives (b : Bool) (P : β → Prop) (p : Net T β) : Prop := Fine (moveOk T b) any (fun r => ∀ x ∈ r, P x) p.run
theorem Mild.gives {b} {γ : Type} {p : Net T β} {f : β → Net T γ} {P} (hp : Mild b p) (hf : ∀ x, Gives b P (f x)) : Gives b P (p >>= f) :=
  Fine.bind hp fun | some x, _ => hf x | none, _ => nofun
theorem Gives.need {b} {γ : Type} {x : Option β} {f : β → Net T γ} {P} (hf : ∀ x, Gives b P (f x)) : Gives b P (need x >>= f) := by cases x; exacts [nofun, hf _]
theorem mild_vow {b} {γ : Type} (n x v u) {f : _ → Net T γ} (hf : ∀ y, Screen.Plain y.1 → Mild b (f y)) : Mild b (Played.vow n x v u >>= f) := by
  have : Gives b (Screen.Plain ·.1) (Played.vow (T := T) n x v u) :=
    Mild.gives (mild_go _ _ _ (by trivial)) fun _ => Mild.gives (mild_go _ _ _ (by trivial)) fun _ => .need fun _ => .need fun _ =>
      Mild.gives (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ => Mild.gives (mild_go _ _ _ (by trivial)) fun _ =>
        Mild.gives (mild_go _ _ _ (by trivial)) fun _ => .need fun _ => .need fun _ => by rintro _ ⟨⟩ _; trivial
  exact Fine.bind this fun | some x, h => hf x (h x rfl) | none, _ => trivial
theorem mild_engine {b} {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine β} (h : Fine (engineOk T b) any (fun _ => True) p) :
    Mild b (OptionT.lift (p.via inEngine)) := Fine.bind (P := fun _ => True) (Fine.via (fun y o => by
  refine ⟨⟨rfl, o⟩, fun r _ => ?_⟩
  show Fine _ _ _ (Option.elim _ _ _)
  cases r.join; exacts [fun _ => trivial, trivial]) h) fun _ _ => trivial
theorem mild_keygen {b} (sid me) : Mild b (Played.keygen (T := T) sid me) :=
  have o (z) : Mild b (OptionT.lift (oracle (T := T) z)) := ⟨trivial, fun _ _ => trivial⟩
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => mild_vow _ _ _ _ fun _ h => (o _).bind fun _ => (o _).bind fun _ =>
    (mild_round _ _ h _).bind fun _ => mild_vow _ _ _ _ fun _ h => .need fun _ => .need fun _ => (mild_both _ _ h).bind fun _ => trivial
theorem mild_load (key old sid) : Mild false (Played.load (T := T) key old sid) :=
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => mild_vow _ _ _ _ fun _ h => mild_both _ _ h
theorem mild_sign (key sid pub msg l a) : Mild false (Played.sign (T := T) key sid pub msg l a) :=
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ =>
    Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ => trivial
section
variable {num} (c : Codes T num)
include c
theorem mild_opening : Mild true (opening T num) :=
  have one (s o) (ho : o = 0 ∨ o = 2) : Mild true (attempt T num s o) :=
    (mild_engine (session_fine (b := true) (t := made) rfl (fun _ => ⟨o, ho, rfl⟩) _ _ fun _ _ => ⟨o, ho, (c ..).1⟩)).bind fun _ => .need fun _ => trivial
  Mild.bind (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun s => (one s 0 (.inl rfl)).bind fun _ => (one s 2 (.inr rfl)).bind fun _ =>
    (mild_keygen ..).bind fun _ => trivial
attribute [local irreducible] Played.keygen EngineWire.Played.session in
theorem opening_name : Leaves (fun r => ∀ x ∈ r, T.name x.2.1 = (side T 2).1) (opening T num).run := by
  have all {γ : Type} (p : Moves T γ) : Leaves (fun _ => True) p := EngineWire.Apart.leaves_all p fun _ => trivial
  refine EngineWire.Apart.leaves_bind (all _) ?_
  rintro (_ | s) -; · exact nofun
  show Leaves _ ((attempt T num s 0).run >>= _)
  refine EngineWire.Apart.leaves_bind (all _) ?_
  rintro (_ | _) -; · exact nofun
  show Leaves _ ((attempt T num s 2).run >>= _)
  refine EngineWire.Apart.leaves_bind (P := fun r => ∀ x ∈ r, T.name x.1 = (side T 2).1) (EngineWire.Apart.leaves_bind (all _) ?_) ?_
  · rintro (_ | ⟨_ | _, k, d, _⟩) -
    exacts [nofun, nofun, by rintro _ ⟨⟩; exact (c ..).1]
  rintro (_ | ⟨sid, me⟩) h; · exact nofun
  show Leaves _ ((Played.keygen _ _).run >>= _)
  refine EngineWire.Apart.leaves_bind (all _) ?_
  rintro (_ | _) -; · exact nofun
  rintro _ ⟨⟩; exact h _ rfl
end
attribute [local irreducible] Played.keygen EngineWire.Played.session in
theorem opening_few {num} : Prog.Calls starts (opening T num).run 4 := by
  have quiet {γ : Type} {p : Moves T γ} (h : Fine (moveOk T false) any (fun _ => True) p) (h' : Fine (moveOk T true) any (fun _ => True) p) : p.Calls starts 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b => ih b (h b) (h' b)
    | ask x _ ih =>
      refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r trivial) (h'.2 r trivial)⟩
      rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | (_ | ⟨_, u⟩ | _ | _ | _ | _ | _) | _) | _⟩ <;> first | exact le_rfl | skip
      obtain ⟨old, e, -⟩ : Batch T u := h.1.2.2
      cases (show u = made from h'.1.2.2).symm.trans e
  have one (s o) : Played.Few starts (attempt T num s o) (2 + 0) := by
    refine Played.Few.bind (p := .lift _) (a := 2) (b := 0)
      (Prog.Calls.bind (b := 0) ((Prog.Calls.via (k := 1) (m := 2) (o := fun y => starts (L := limits) (n := 4) (.ideal none (.inl (.engine y)))) (fun y =>
        Prog.Calls.bind (p := resource _) (b := 0) ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) ?_)) fun _ => trivial)
      fun _ => .need fun _ => by trivial
    obtain ⟨f, e, h⟩ := session_tail (T := T) made o s 21 fun d => ⟨num (made, nonces made o) (o / 2 + 1) d, keyOf 0 0, 0, 0⟩
    rw [same_rules, e]
    refine Prog.Calls.bind (a := 2) (b := 0) (EngineWire.Played.calls_turn (k := 1) (n := 2) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) ?_) fun x => ?_
    · rw [EngineWire.Played.crowd_length]
      exact (Finset.card_le_card (t := {0, 1}) fun j m => (by decide : ∀ j : Fin 3, j ≠ 2 → j ∈ ({0, 1} : Finset (Fin 3))) j fun e =>
        (Finset.mem_sdiff.1 m).2 (by subst e; decide)).trans (by decide)
    · have := h x
      generalize f x = p at this
      induction p with
      | ret => trivial
      | draw _ _ ih => exact fun b => ih b (this b)
      | ask y _ ih =>
        refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (this.2 r trivial)⟩
        rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact this.1.elim
  refine Prog.Calls.mono (Played.Few.bind (p := .mk (resource _)) (a := 0) ⟨le_rfl, fun _ => trivial⟩ fun s => (one s 0).bind fun _ => (one s 2).bind (b := 0 + 0) fun _ =>
    Played.Few.bind (a := 0) (b := 0) (quiet (mild_keygen ..) (mild_keygen ..)) fun _ => by trivial) le_rfl
theorem recast_fine {b P} {p : Moves T β} (h : Fine (moveOk T b) any P p) : Fine (askOk (κ := κ) (σ := σ) (X := X) T b) any P (p.via recast) :=
  Fine.via (fun x o => by rcases x with _ | ⟨_, _, _ | ⟨_, _ | _ | _ | _⟩⟩ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact ⟨trivial, fun _ _ => trivial⟩ | exact o.elim | exact ⟨⟨o.1, o.2⟩, fun _ _ => trivial⟩ | trivial) h
theorem lift_two {B : Host _ Unit} {γ : Type} (p : Moves T β) (f : β → Moves T γ) {P : β → Prop} (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 4)
    (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x)) {t : Table T κ σ} (I : Screen.Inv w g) (A : Screen.Agree w t) (S : Seen true 4 w) {a g' t'} (l : ¬ t'.2)
    (r : Walk B (played (X := X) party ((p >>= f).via recast) g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played (X := X) party (((p >>= f).via recast).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () := by
  rw [via_bind, played_bind] at r
  rw [via_bind, serve_seq, played_bind]
  obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
  obtain ⟨w₁, q, I₁, A₁, rfl, S₁⟩ := lift (m := 4) _ (recast_fine (ok.mono fun _ _ => trivial)) (fun _ => (Prog.Calls.via (k := 1) (fun x => by
    rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | _⟩ <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨show 1 ≤ 1 * 1 from le_rfl, fun _ => trivial⟩ | trivial) few).mono (one_mul _).le) I A S nl r₁
  have py : P y := walk_leaves r₁ (EngineWire.Apart.leaves_serve (P := fun r : β × _ => P r.1) (EngineWire.Apart.leaves_via
    (EngineWire.Apart.leaves_serve (EngineWire.Apart.leaves_via (EngineWire.Apart.leaves_via (ok.weaken (ok₂ := fun _ => True) fun _ _ => trivial).ends _) _) _ _) _) _ _)
  obtain ⟨w₂, q', -⟩ := lift (m := 0) _ (recast_fine (ok' y py)) nofun I₁ A₁ ⟨S₁.keyed, S₁.runs, S₁.nonces, nofun⟩ l r₂
  exact ⟨w₂, q.bind q'⟩
attribute [local irreducible] digest in
theorem bet_fine (key msg) : Fine (moveOk T false) any (fun _ => True) (Played.bet T key msg) := by
  refine ⟨trivial, fun _ _ => ?_⟩
  show Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
  exact Fine.bind (P := fun _ => True) (Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩)
    (Fine.all (fun _ => trivial) _)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩

end MoulinUnaided.Requests.Tries.Second
