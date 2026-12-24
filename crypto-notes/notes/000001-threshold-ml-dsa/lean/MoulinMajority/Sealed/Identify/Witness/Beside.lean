import MoulinMajority.Sealed.Identify.Witness.BesideStatement
import MoulinMajority.Sealed.Identify.Witness.RunBatch
/-! # A batch beside corrupt parties, up to round 3 -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via)
open MoulinMajority.Sealed.Seen
open MoulinMajority.Sessions (types pairOf Mac Batch share send)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {D : Form G V} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {t : Task G}
  {c : Config (layered D)} {a : Answer G} {p : Party G → Proc G} {h : Held G}

/-- The machines e j with P j step one after another. -/
theorem goes_some {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (P : Fin n → Prop) {_ : DecidablePred P} (x : Fin n → Order G V) (c : Config (layered D))
    (u : ∀ j, P j → ¬ c.log.Corrupt (e j)) : ∃ c' : Config (layered D), (∀ (B : Cheaters D) h σ, Goes o B (each n fun j => if P j then tell (e j) (x j) else pure .nothing) h (σ, c)
      (fun j => if P j then (stepAt o c (e j) (.inr (x j))).1.1 else .nothing) h (σ, c')) ∧ c'.log.pub = c.log.pub ∧ (∀ i, c'.log.Corrupt i ↔ c.log.Corrupt i) ∧
      (∀ z ∈ c'.log.events, z ∈ c.log.events ∨ ∃ j, P j ∧ z = .step (e j) 0 (.inr (x j)) (stepAt o c (e j) (.inr (x j))).1 []) ∧
      (∀ j, P j → c'.state (e j) = ((c.state (e j)).1, (stepAt o c (e j) (.inr (x j))).2) ∧ ∀ rid, ages c'.log (e j) rid =
        (((stepAt o c (e j) (.inr (x j))).1.2.filter (·.2.1 = rid)).toList.map (·.2.2)) ++ ages c.log (e j) rid) ∧
      (∀ i, (∀ j, P j → e j ≠ i) → c'.state i = c.state i ∧ ∀ rid, ages c'.log i rid = ages c.log i rid) ∧ c.log.events ⊆ c'.log.events ∧
      ∀ j, P j → .step (e j) 0 (.inr (x j)) (stepAt o c (e j) (.inr (x j))).1 [] ∈ c'.log.events := by
  induction n generalizing c with
  | zero => exact ⟨c, fun _ _ _ => by rw [Subsingleton.elim (α := Fin 0 → Word G) (fun _ => _) Fin.elim0]; exact .pure _, rfl, fun _ => .rfl, fun _ m => .inl m, nofun,
      fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ => id, nofun⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun v => Fin.succ_ne_zero j (inj v)
    obtain ⟨c₁, g₁, p₁, k₁, v₁, s₁, off, old, new⟩ : ∃ c₁ : Config (layered D), (∀ (B : Cheaters D) h σ, Goes o B (if P 0 then tell (e 0) (x 0) else pure .nothing) h (σ, c)
        (if P 0 then (stepAt o c (e 0) (.inr (x 0))).1.1 else .nothing) h (σ, c₁)) ∧ c₁.log.pub = c.log.pub ∧ (∀ i, c₁.log.Corrupt i ↔ c.log.Corrupt i) ∧
        (∀ z ∈ c₁.log.events, z ∈ c.log.events ∨ P 0 ∧ z = .step (e 0) 0 (.inr (x 0)) (stepAt o c (e 0) (.inr (x 0))).1 []) ∧
        (P 0 → c₁.state (e 0) = ((c.state (e 0)).1, (stepAt o c (e 0) (.inr (x 0))).2) ∧ ∀ rid, ages c₁.log (e 0) rid =
          (((stepAt o c (e 0) (.inr (x 0))).1.2.filter (·.2.1 = rid)).toList.map (·.2.2)) ++ ages c.log (e 0) rid) ∧
        (∀ i, (P 0 → e 0 ≠ i) → c₁.state i = c.state i ∧ ∀ rid, ages c₁.log i rid = ages c.log i rid) ∧ c.log.events ⊆ c₁.log.events ∧
        (P 0 → .step (e 0) 0 (.inr (x 0)) (stepAt o c (e 0) (.inr (x 0))).1 [] ∈ c₁.log.events) := by
      by_cases q : P 0
      swap; · exact ⟨c, fun _ _ _ => by simp only [if_neg q]; exact .pure _, rfl, fun _ => .rfl, fun _ m => .inl m, fun v => (q v).elim, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ => id,
          fun v => (q v).elim⟩
      have r := ran_tell (run := 0) (x := .inr (x 0)) o (u 0 q) nofun
      refine ⟨⟨c.log.add (.step (e 0) 0 (.inr (x 0)) (stepAt o c (e 0) (.inr (x 0))).1 []), update c.state (e 0) ((c.state (e 0)).1, (stepAt o c (e 0) (.inr (x 0))).2), ()⟩,
        fun B h σ => by simp only [if_pos q]; have := goes_tell (o := o) (B := B) (h := h) (s := (σ, c)) (e 0) (x 0); rwa [r] at this, rfl,
        fun i => by simp [Log.Corrupt, Log.add], fun z m => (List.mem_cons.1 m).symm.imp_right (⟨q, ·⟩), fun _ => ⟨update_self .., fun rid => ?_⟩,
        fun i v => ⟨update_of_ne (v q).symm .., fun rid => ?_⟩, fun _ => .tail _, fun _ => .head _⟩
      · rcases hy : (stepAt o c (e 0) (.inr (x 0))).1 with ⟨_, _ | ⟨_, r', m⟩⟩
        · simp [ages, Log.add]
        · by_cases v : r' = rid <;> simp [ages, Log.add, v, Option.filter]
      · rcases hy : (stepAt o c (e 0) (.inr (x 0))).1 with ⟨_, _ | ⟨_, r', m⟩⟩ <;> simp [ages, Log.add, v q]
    have same (j : Fin n) : stepAt o c₁ (e j.succ) (.inr (x j.succ)) = stepAt o c (e j.succ) (.inr (x j.succ)) := by
      simp only [stepAt, (off _ fun _ => (ne j).symm).1]
    obtain ⟨c', g, p', k', v', s', off', old', new'⟩ := ih (fun j => e j.succ) (fun _ _ v => Fin.succ_injective _ (inj v)) (fun j => P j.succ) (fun j => x j.succ) c₁
      fun j v => mt (k₁ _).1 (u _ v)
    simp only [same] at g v' s' new'
    refine ⟨c', fun B h σ => ?_, p'.trans p₁, fun i => (k' i).trans (k₁ i), fun z m => ?_, fun j q => ?_, fun i v => ?_, fun _ m => old' (old m),
      Fin.cases (fun q => old' (new q)) new'⟩
    · rw [each_succ]
      refine (g₁ B h σ).bind ((g B h σ).bind ?_)
      have : (fun j : Fin (n + 1) => if P j then (stepAt o c (e j) (.inr (x j))).1.1 else Word.nothing) = Fin.cons _ fun j : Fin n =>
          if P j.succ then (stepAt o c (e j.succ) (.inr (x j.succ))).1.1 else .nothing := (Fin.cons_self_tail _).symm
      rw [this]; exact .pure _
    · exact (v' z m).elim (fun m => (v₁ z m).imp_right fun w => ⟨0, w⟩) fun ⟨j, w⟩ => .inr ⟨j.succ, w⟩
    · revert q
      refine Fin.cases (fun q => ?_) (fun j q => ?_) j
      · have := off' (e 0) fun j _ => ne j
        exact ⟨this.1.trans (s₁ q).1, fun rid => (this.2 rid).trans ((s₁ q).2 rid)⟩
      · have := off (e j.succ) fun _ => (ne j).symm
        exact ⟨by rw [(s' j q).1, this.1], fun rid => by rw [(s' j q).2, this.2]⟩
    · have a₁ := off' i fun j q => v j.succ q
      have a₂ := off i (v 0)
      exact ⟨a₁.1.trans a₂.1, fun rid => (a₁.2 rid).trans (a₂.2 rid)⟩
/-- Each honest party of t holds its store and the process p j, all marks name t, and the numbers of the steps rise. -/
structure Seat (c : Config (layered D)) (st : Party G → Store G) (t : Task G) (p : Party G → Proc G) : Prop where
  bad : ∀ i, c.log.Corrupt i ↔ i ∈ G.corrupt
  state : ∀ i ∈ t.parties \ G.corrupt, (c.state i).1 = st i ∧ (c.state i).2.armed = [] ∧ (c.state i).2.procs 0 = some (p i)
  marks : ∀ i run x y t' rid n l, .step i run x (y, some (t', rid, n)) l ∈ c.log.events → t' = t
  line : ∀ j ∈ t.parties \ G.corrupt, ∀ rid, (ages c.log j rid).Nodup ∧ ∀ n ∈ ages c.log j rid, n < (p j).age
theorem Seat.budget (u : Seat c st t p) {g} (m : g ∈ t.signers) (m' : g ∈ t.parties \ G.corrupt) : Budget c.log := fun _ _ _ _ _ rid _ _ v =>
  ⟨g, u.marks _ _ _ _ _ _ _ _ v ▸ m, mt (u.bad g).1 (mem_sdiff.1 m').2, (u.line g m' rid).1⟩
theorem ask_beside {W : Words G} {v : Seen G V} (s : v.salt = none) : Goes o (beside D a W) (askCorrupt v) h ((), c) { a with said := W.say v } h ((), c) := by
  show _ ∈ (fixed o ((Prog.serve _ ((beside D a W).act (h, v) ()) c >>= _) >>= _)).support
  simp only [beside, s]
  exact (PMF.mem_support_pure_iff ..).2 rfl
theorem salt_beside {W : Words G} (x : Shot G) (u : Dig) : Goes o (beside D a W) (askCorrupt { salt := some x }) h ((), c)
    { a with said := W.say ({ salt := some x } : Seen G V), salt := u } h ((), c) :=
  (PMF.mem_support_bind_iff ..).2 ⟨u, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem gather_beside (hm : a.mute = ∅) {W : Words G} {s v opens x y c'} (hs : v.salt = none)
    (g : ∀ h, Goes o (beside D a W) (each G.n fun j => if j ∈ s \ G.corrupt then tell j (x j) else pure .nothing) h ((), c) y h ((), c')) :
    Goes o (beside D a W) (gather s v opens x) h ((), c) (fun j => if j ∈ G.corrupt then W.say v j else y j)
      { h with missed := h.missed ∪ {j ∈ s | opens ∧ y j matches .nothing} } ((), c') := by
  unfold gather
  refine (ask_beside hs).bind ?_
  simp only [hm, sdiff_empty]
  refine (g h).bind ((ask_beside (v := { v with said := y }) hs).bind ((Goes.modify _).bind ?_))
  simp only [hm, union_empty, notMem_empty, if_false]
  exact .pure _
/-- The honest parties of s take the inputs x, say w and become b. -/
theorem Seat.gives (u : Seat c st t p) (hm : a.mute = ∅) {s} (sub : s ⊆ t.parties) (x : Party G → Input G V) (w : Party G → Word G) (b : Party G → Proc G)
    (e : ∀ i ∈ s \ G.corrupt, eval (wants o i (st i)) ((p i).take i D (st i).1 [] (x i)) = some (w i, b i) ∧ (b i).t = t ∧ (b i).depth ≠ 0) :
    ∃ c', (∀ W h, Goes o (beside D a W) (give s false (fun _ => 0) x) h ((), c)
        (fun j => if j ∈ G.corrupt then W.say ({ given := fun j => if j ∈ s then some (x j) else none } : Seen G V) j else if j ∈ s then w j else .nothing) h ((), c')) ∧
      c'.log.pub = c.log.pub ∧ (Seat c' st t fun i => if i ∈ s then { b i with age := (p i).age + 1 } else p i) ∧
      ∀ i ∈ s \ G.corrupt, .step i 0 (.inr (.give 0 (x i))) (w i, some (t, (b i).rid, (p i).age)) [] ∈ c'.log.events := by
  have up {i} (m : i ∈ s \ G.corrupt) : i ∈ t.parties \ G.corrupt := sdiff_subset_sdiff sub subset_rfl m
  have q (i) (m : i ∈ s \ G.corrupt) : stepAt o c i (.inr (.give 0 (x i))) = ((w i, some (t, (b i).rid, (p i).age)),
      { (c.state i).2 with procs := update (c.state i).2.procs 0 (some { b i with age := (p i).age + 1 }) }) := by
    have z := u.state i (up m)
    simp only [stepAt, Desk.step, z.1, z.2.1, z.2.2, eval_bind, (e i m).1, eval_pure, if_neg (e i m).2.2, (e i m).2.1]
  obtain ⟨c', g, pb, bad, ev, did, off, -, new⟩ := goes_some (o := o) id injective_id (· ∈ s \ G.corrupt) (fun j => .give 0 (x j)) c fun j m => mt (u.bad j).1 (mem_sdiff.1 m).2
  refine ⟨c', fun W h => ?_, pb, ⟨fun i => (bad i).trans (u.bad i), fun i m => ?_, fun _ _ _ _ _ _ _ _ m => ?_, fun j m rid => ?_⟩,
    fun i m => by have := new i m; rwa [id, q i m] at this⟩
  · have := gather_beside (h := h) (opens := false) (v := { given := fun j => if j ∈ s then some (x j) else none }) hm rfl fun h => g (beside D a W) h ()
    simp only [Bool.false_eq_true, false_and, filter_false, union_empty] at this
    refine Eq.mp (congrArg (fun w => Goes o (beside D a W) (Identify.give s false (fun _ => 0) x) h ((), c) w h ((), c')) (funext fun j => ?_)) this
    by_cases m : j ∈ G.corrupt
    · simp only [if_pos m]
    by_cases m' : j ∈ s
    · simp only [if_neg m, if_pos m', if_pos (mem_sdiff.2 ⟨m', m⟩), id, q j (mem_sdiff.2 ⟨m', m⟩)]
    · simp only [if_neg m, if_neg m', if_neg (show j ∉ s \ G.corrupt from fun v => m' (mem_sdiff.1 v).1)]
  · by_cases v : i ∈ s
    · have v' := mem_sdiff.2 ⟨v, (mem_sdiff.1 m).2⟩
      rw [show c'.state i = _ from (did i v').1, id, q i v', if_pos v]
      exact ⟨(u.state i m).1, (u.state i m).2.1, by dsimp only; exact update_self ..⟩
    · rw [(off i fun j m' w => v (w ▸ (mem_sdiff.1 m').1)).1, if_neg v]; exact u.state i m
  · rcases ev _ m with m | ⟨j, v, m⟩
    · exact u.marks _ _ _ _ _ _ _ _ m
    · rw [id, q j v] at m; cases m; rfl
  · by_cases v : j ∈ s
    · have v' := mem_sdiff.2 ⟨v, (mem_sdiff.1 m).2⟩
      rw [show ages c'.log j rid = _ from (did j v').2 rid, id, q j v', if_pos v]
      have := u.line j m rid
      by_cases r : (b j).rid = rid
      · simp only [Option.filter_some, r, decide_true, if_true, Option.toList_some, List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons, List.mem_cons]
        exact ⟨⟨fun n => (this.2 _ n).false, this.1⟩, fun n z => z.elim (fun z => by omega) fun z => (this.2 n z).trans (Nat.lt_succ_self _)⟩
      · simp only [Option.filter_some, r, decide_false, Bool.false_eq_true, if_false, Option.toList_none, List.map_nil, List.nil_append]
        exact ⟨this.1, fun n z => (this.2 n z).trans (Nat.lt_succ_self _)⟩
    · rw [(off j fun i m' w => v (w ▸ (mem_sdiff.1 m').1)).2, if_neg v]; exact u.line j m rid
theorem Seat.give (u : Seat c st t p) (hm : a.mute = ∅) {s} (sub : s ⊆ t.parties) (x : Party G → Input G V) (w : Party G → Word G) (b : Party G → Proc G)
    (e : ∀ i ∈ s \ G.corrupt, eval (wants o i (st i)) ((p i).take i D (st i).1 [] (x i)) = some (w i, b i) ∧ (b i).t = t ∧ (b i).depth ≠ 0) :
    ∃ c', (∀ W h, Goes o (beside D a W) (give s false (fun _ => 0) x) h ((), c)
        (fun j => if j ∈ G.corrupt then W.say ({ given := fun j => if j ∈ s then some (x j) else none } : Seen G V) j else if j ∈ s then w j else .nothing) h ((), c')) ∧
      c'.log.pub = c.log.pub ∧ Seat c' st t fun i => if i ∈ s then { b i with age := (p i).age + 1 } else p i :=
  let ⟨c', g, pb, z, _⟩ := u.gives hm sub x w b e; ⟨c', g, pb, z⟩
theorem sorted_none {s S : Finset (Party G)} {w : Party G → Word G} {due} (u : ∀ j ∈ s, due j (w j) ∧ w j ≠ .nothing ∧ ∀ i, w j ≠ .complaint i) :
    ¬ (sorted s S w due).Nonempty := by
  rintro (m | m | m | m)
  · exact m (List.filter_eq_nil_iff.2 fun j v => by simp [(u j ((mem_sort _).1 v)).1])
  · refine m (List.filterMap_eq_nil_iff.2 fun j v => ?_)
    split
    exacts [((u j ((mem_sort _).1 v)).2.2 _ ‹_›).elim, rfl]
  · refine m (List.filter_eq_nil_iff.2 fun j v => ?_)
    have := (u j ((mem_sort _).1 v)).2.1
    cases e : w j <;> simp_all
  · cases m

/-! ## Rounds 1 and 2 -/
section
variable (o st t)
def nonceAt (j : Party G) : Dig := if j ∈ G.corrupt then 0 else (Seen.fresh o st t j).nonce
def bare : Dig := o (.inr (.hash (.part 0 0 none)))
def ridAt : Dig := o (.inr (.hash (.rid t (only t.parties (nonceAt o st t)))))
def firstAt : Dig := o (.inr (.hash (.view (ridAt o st t) {} (only t.parties fun _ => bare o))))
def keyAt (i j : Party G) : Dig := wants o i (st i) (.runKey j (ridAt o st t))
def streamsAt (i j : Party G) : PairStreams × PairStreams := (o (.inr (.streams (keyAt o st t i j) i j)), o (.inr (.streams (keyAt o st t i j) j i)))
def seedsAt (i : Party G) : Fin 64 → Dig := wants o i (st i) (.seeds (0, 0) (firstAt o st t))
/-- The step of round 2 of a plain batch, and the step of round 3. -/
def dealStep (i : Party G) : Outgoing G (PartyState G) := { body := fun z => { deal := fun b => t.plan.entry t i z b } }
def thirdStep (i : Party G) : Outgoing G (PartyState G) := { echo := t.parties, body := fun z =>
  { sum := z.padded t i 3 t.plan.signs fun n => t.plan.eval t i z (MoulinMajority.cell false n) ^ 2, toCoordinator := t.plan.roundingMessage t i z } }
def dealAt (i : Party G) : Message G := (dealStep t i).body ⟨streamsAt o st t i, 0, 0⟩
def bindsAt (i : Party G) : List Bind × List Bind := ((places t i).map fun k => o (.inr (.bindSeed (seedsAt o st t i k) (nonceAt o st t i) i k)),
  (partners t i).map fun j => o (.inr (.bindKey (keyAt o st t i j) (ridAt o st t) (pairOf i j))))
def dealer (i : Party G) : Proc G := { Seen.fresh o st t i with
  rid := ridAt o st t, first := firstAt o st t, th := firstAt o st t, age := 1
  memory := { batch := some ⟨i, ⟨t, [{}]⟩, ⟨streamsAt o st t i, 0, 0⟩, [(dealStep t i, dealAt o st t i)], some fun _ _ => t.plan.engine t i, none⟩ } }
variable (y : Party G → Message G × List Bind × List Bind)
/-- The deals and hashes of all parties, where y gives those of corrupt parties. -/
def dealsAt (j : Party G) : Message G × List Bind × List Bind := if j ∈ G.corrupt then y j else (dealAt o st t j, bindsAt o st t j)
def msgsAt (j : Party G) : Message G := if j ∈ t.parties then (dealsAt o st t y j).1 else {}
def viewAt : View G := replyTo t false (msgsAt o st t y) {}
def listAt (j : Party G) : Dig := if j ∈ t.parties then o (.inr (.hash (.part ((viewAt o st t y).priv j).received 0 none))) else 0
def secondAt : Dig := o (.inr (.hash (.view (firstAt o st t) (viewAt o st t y).broadcast (listAt o st t y))))
def recordAt (no : ℕ) : Record G where
  log := { rounds := [(fun _ => {}, {}), (msgsAt o st t y, viewAt o st t y)] }
  nonces := only t.parties (nonceAt o st t)
  rid := ridAt o st t
  th := secondAt o st t y
  no := no
  seeds j := if j ∈ t.parties then (dealsAt o st t y j).2.1 else []
  keys j := if j ∈ t.parties then (dealsAt o st t y j).2.2 else []
def replyAt (j : Party G) : Input G V := .reply (viewAt o st t y).broadcast ((viewAt o st t y).priv j).received 0 none (listAt o st t y)
def ownAt (i : Party G) : PartyState G := ⟨streamsAt o st t i, ((viewAt o st t y).priv i).received,
  if i ∈ t.rounders then nth fun k : Fin 64 => ditherAt i (o (.inr (.dither (seedsAt o st t i k) (ridAt o st t) 0 i k))) else 0⟩
end
variable {S : Finset (Party G)} {key : KeyInfo} {n : ℕ} {i : Party G}
theorem only_only {γ : Type} [Zero γ] (s : Finset (Party G)) (x : Party G → γ) : only s (only s x) = only s x := funext fun j => by unfold only; split_ifs <;> rfl
theorem party_plain (i) : (Task.batch S key n : Task G).plan.party (.batch S key n) i = .send {} fun _ _ => .send (dealStep (.batch S key n) i) fun _ _ =>
    (Task.batch S key n : Task G).plan.engine (.batch S key n) i := rfl
/-- The steps after the message of round 3. -/
def afterThird (t : Task G) (i : Party G) : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G) :=
  match t.plan.engine t i with | .send _ k => k | _ => fun _ _ => .fail
theorem engine_third (t : Task G) (i) : t.plan.engine t i = .send (thirdStep t i) (afterThird t i) := rfl
theorem afterThird_fails {t : Task G} {r l k} (u : k < t.plan.signs) (v : (r.sum k).1 = 0) : afterThird t i r l = .fail := by
  show (require _ >>= _) = _
  rw [require, if_neg fun w => (w.1 k u).1 v]; rfl
attribute [local irreducible] Plan.party Plan.engine Task.plan afterThird
theorem begin_at (adm : Admits i (st i).1 (.batch S key n)) (hi : i ∉ G.corrupt) : let t : Task G := .batch S key n
    eval (wants o i (st i)) ((Seen.fresh o st t i).take i D (st i).1 [] (.first (only t.parties (nonceAt o st t)) (only t.parties fun _ => bare o))) =
      some (.deal (dealAt o st t i) (bindsAt o st t i).1 (bindsAt o st t i).2, { dealer o st t i with age := 0 }) := by
  intro t
  have m : i ∈ t.parties := adm.2.2.1
  obtain ⟨e₁, e₂⟩ := eval_start (needsAt o i (st i) (ridAt o st t) (firstAt o st t) (firstAt o st t)) adm
    (T := fun a b => if a = i then (streamsAt o st t i b).1 else (streamsAt o st t i a).2) (fun j => by
      refine ⟨by rw [if_pos rfl]; rfl, ?_⟩
      split_ifs with u
      · subst u; rfl
      · rfl) (party_plain i) rfl
  have T : (fun j => ((if i = i then (streamsAt o st t i j).1 else (streamsAt o st t i i).2), if j = i then (streamsAt o st t i i).1 else (streamsAt o st t i j).2)) =
      streamsAt o st t i := funext fun j => by
    rw [if_pos rfl]; split_ifs with u
    · subst u; rfl
    · rfl
  unfold dealt at e₁ e₂
  rw [T] at e₁ e₂
  have r₁ : o (.inr (.hash (.rid (Seen.fresh o st t i).t (only (Seen.fresh o st t i).t.parties (only t.parties (nonceAt o st t)))))) = ridAt o st t := by
    rw [show (Seen.fresh o st t i).t = t from rfl, only_only]; rfl
  have r₂ : o (.inr (.hash (.view (ridAt o st t) {} (only (Seen.fresh o st t i).t.parties (only t.parties fun _ => bare o))))) = firstAt o st t := by
    rw [show (Seen.fresh o st t i).t = t from rfl, only_only]; rfl
  rw [take_first rfl rfl]
  unfold Proc.begin
  rw [eval_bind, if_neg fun v => v.elim (· (if_pos m)) (· ((if_pos m).trans (if_neg hi)))]
  simp only [eval_bind, ev_hash, wants_hash, eval_pure, eval_mapM]
  rw [r₁, r₂, eval_inner]
  generalize hz : eval (needsAt _ _ _ _ _ _) (Sessions.step _ _ _ _ _ _ _) = z
  have hz' : eval (needsAt o i (st i) (ridAt o st t) (firstAt o st t) (firstAt o st t)) (Sessions.begin t i (st i).1 {}) = z := hz
  rw [hz'] at e₁ e₂
  rw [e₁, e₂]
  unfold bindsAt
  rw [show nonceAt o st t i = (Seen.fresh o st t i).nonce from if_neg hi]
  rfl
/-- The batch up to the reply to round 2. The rest is the code on that reply. -/
theorem opening_rounds (hm : a.mute = ∅) (hp : a.proc = fun _ => 0) (hs : a.source = fun _ => (0, 0)) {l : List (Party G)} (hl : l.toFinset = S)
    (adm : ∀ j ∈ S \ G.corrupt, Admits j (st j).1 (.batch S key n)) (y : Party G → Message G × List Bind × List Bind)
    (len : ∀ j ∈ S ∩ G.corrupt, (y j).2.1.length = (places (.batch S key n) j).length ∧ (y j).2.2.length = (partners (.batch S key n) j).length) (pub) :
    let t : Task G := .batch S key n
    ∃ c₂, c₂.log.pub = pub ∧ Seat c₂ st t (dealer o st t) ∧ ∀ (W : Words G) (_ : W.deal = fun j => .deal (y j).1 (y j).2.1 (y j).2.2) dec keys i m (h : Held G),
      ∃ h₂, h₂.missed ⊆ h.missed ∪ G.corrupt ∧ ∀ f h' c', Goes o (beside D a W) (early dec t key (fun _ => 0) (t.plan.engine t i) (recordAt o st t y h.salts) (replyAt o st t y)) h₂ ((), c₂) (.inl f) h' ((), c') →
        Goes o (beside D a W) (batch dec keys l i key n m) h ((), ⟨⟨pub, G.corrupt.toList.map .corrupt⟩, fun j => (st j, {}), ()⟩) (some f, false) h' ((), c') := by
  intro t
  let c₀ : Config (layered D) := ⟨⟨pub, G.corrupt.toList.map .corrupt⟩, fun j => (st j, {}), ()⟩
  have bad (j) : c₀.log.Corrupt j ↔ j ∈ G.corrupt := by simp [c₀, Log.Corrupt]
  obtain ⟨c₁, g₁, p₁, k₁, ev, did, off, -⟩ := goes_some (o := o) id injective_id (· ∈ S \ G.corrupt) (fun _ => .start 0 t (0, 0)) c₀ fun j m => mt (bad j).1 (mem_sdiff.1 m).2
  have q (j) (m : j ∈ S \ G.corrupt) : stepAt o c₀ j (.inr (.start 0 t (0, 0))) =
      ((.nonce (Seen.fresh o st t j).nonce, none), { procs := update (fun _ => none) 0 (some (Seen.fresh o st t j)) }) := by
    simp only [stepAt, Desk.step, c₀, adm j m, and_self, if_true, eval_map, ev_nonce, t]; rfl
  have s₁ : Seat c₁ st t (Seen.fresh o st t) := ⟨fun j => (k₁ j).trans (bad j), fun j m => by rw [show c₁.state j = _ from (did j m).1, id, q j m]; exact ⟨rfl, rfl, by simp⟩,
    fun _ _ _ _ _ _ _ _ m => (ev _ m).elim (fun m => by simp [c₀] at m) fun ⟨j, v, m⟩ => (by rw [id, q j v] at m; cases m),
    fun j m rid => by rw [show ages c₁.log j rid = _ from (did j m).2 rid, id, q j m]; simp [ages, c₀]⟩
  obtain ⟨c₂, g₂, p₂, s₂⟩ := s₁.give hm (s := t.parties) subset_rfl (fun _ => .first (only t.parties (nonceAt o st t)) (only t.parties fun _ => bare o)) _ _
    fun j m => ⟨begin_at (adm j m) (mem_sdiff.1 m).2, rfl, one_ne_zero⟩
  refine ⟨c₂, p₂.trans p₁, ⟨s₂.bad, fun j m => by have := s₂.state j m; rwa [if_pos (mem_sdiff.1 m).1] at this, s₂.marks,
    fun j m rid => by have := s₂.line j m rid; rwa [if_pos (mem_sdiff.1 m).1] at this⟩, fun W hW dec keys i m h => ?_⟩
  obtain ⟨M, sub, ga⟩ : ∃ M ⊆ h.missed ∪ G.corrupt, Goes o (beside D a W) (gather S { task := some t } true fun _ => .start 0 t (0, 0))
      { h with procs := h.procs ++ l.map (·, 0) } ((), c₀) (fun j => if j ∈ S ∪ G.corrupt then .nonce (nonceAt o st t j) else .nothing)
      { h with procs := h.procs ++ l.map (·, 0), missed := M } ((), c₁) := by
    have ga := gather_beside (a := a) (W := W) (h := { h with procs := h.procs ++ l.map (·, 0) }) (s := S) (v := { task := some t }) (opens := true)
      (x := fun _ => .start 0 t (0, 0)) hm rfl fun h => g₁ (beside D a W) h ()
    refine ⟨_, union_subset_union_right fun j m => by_contra fun v => ?_, Eq.mp (congrArg (fun w => Goes o (beside D a W) _ _ _ w _ _) (funext fun j => ?_)) ga⟩
    · have u := mem_sdiff.2 ⟨(mem_filter.1 m).1, v⟩
      have := (mem_filter.1 m).2.2
      rw [if_pos u, id, q j u] at this
      cases this
    by_cases v : j ∈ G.corrupt
    · rw [if_pos v, if_pos (mem_union_right _ v), nonceAt, if_pos v]; rfl
    by_cases u : j ∈ S
    · rw [if_neg v, if_pos (mem_union_left _ u), if_pos (mem_sdiff.2 ⟨u, v⟩), id, q j (mem_sdiff.2 ⟨u, v⟩), nonceAt, if_neg v]
    · rw [if_neg v, if_neg fun w => u (mem_sdiff.1 w).1, if_neg fun w => (mem_union.1 w).elim u v]
  refine ⟨{ h with procs := h.procs ++ l.map (·, 0), missed := M, salts := h.salts + 1 }, sub, fun f h' c' go => ?_⟩
  · unfold batch
    rw [hl]
    refine (ask_beside rfl).bind ((Goes.modify _).bind ?_)
    simp only [hp, hs]
    refine ga.bind ?_
    have nn : (only t.parties fun j => match (if j ∈ S ∪ G.corrupt then Word.nonce (G := G) (nonceAt o st t j) else .nothing) with | .nonce u => u | _ => 0) =
        only t.parties (nonceAt o st t) := funext fun j => by
      unfold only
      by_cases u : j ∈ t.parties
      · simp only [if_pos u, if_pos (show j ∈ S ∪ G.corrupt from mem_union_left _ u)]
      · rw [if_neg u, if_neg u]
    rw [if_neg (sorted_none fun j u => by rw [if_pos (show j ∈ S ∪ G.corrupt from mem_union_left _ u)]; exact ⟨rfl, nofun, nofun⟩)]
    erw [nn]
    refine (Finds.point _ _ _).bind ((Finds.point _ _ _).bind ((Finds.point _ _ _).bind (Goes.bind (a := .inl f) ?_ (.pure _))))
    rw [party_plain]
    dsimp only
    rw [early]
    refine (g₂ W _).bind ?_
    have dl : Record.dealt t ({ log := { rounds := [(fun _ => {}, {})] }, nonces := only t.parties (nonceAt o st t), rid := ridAt o st t, th := firstAt o st t } : Record G)
        (fun j => if j ∈ G.corrupt then W.say ({ given := fun j => if j ∈ t.parties then some (.first (only t.parties (nonceAt o st t)) (only t.parties fun _ => bare o)) else none } : Seen G V) j
          else if j ∈ t.parties then .deal (dealAt o st t j) (bindsAt o st t j).1 (bindsAt o st t j).2 else .nothing) =
        .inr ({ log := { rounds := [(fun _ => {}, {})] }, nonces := only t.parties (nonceAt o st t), rid := ridAt o st t, th := firstAt o st t,
                seeds := fun j => if j ∈ t.parties then (dealsAt o st t y j).2.1 else [], keys := fun j => if j ∈ t.parties then (dealsAt o st t y j).2.2 else [] },
          fun j => ((msgsAt o st t y j, fun _ => none, 0), none)) := by
      unfold Record.dealt
      dsimp only
      rw [if_neg (sorted_none fun j u => by
        split_ifs with v
        · simp only [Words.say, u, if_true, hW]; exact ⟨⟨_, _, _, rfl, len j (mem_inter.2 ⟨u, v⟩)⟩, nofun, nofun⟩
        · exact ⟨⟨_, _, _, rfl, by simp [bindsAt], by simp [bindsAt]⟩, nofun, nofun⟩)]
      congr 3 <;> funext j <;> by_cases u : j ∈ t.parties <;> by_cases v : j ∈ G.corrupt <;> simp [Words.say, u, v, hW, dealsAt, msgsAt]
    simp only [List.length_singleton, if_true]
    erw [dl]
    refine Goes.bind (Goes.map _ (Goes.get.bind ((salt_beside _ 0).bind ((Goes.modify _).bind (.pure _))))) ?_
    have s0 : (Task.batch S key n : Task G).slots = 0 := rfl
    have tg : taggers (Task.batch S key n : Task G) 1 = t.parties := if_neg (by omega)
    dsimp only
    rw [if_neg fun v => v.1 s0, if_neg fun v => v.1 s0]
    refine (Goes.pure _).bind ?_
    rw [if_neg (by omega)]
    refine (Goes.pure _).bind ?_
    rw [if_neg (by simp), if_pos s0, tg]
    refine Goes.bind (a := (recordAt o st t y h.salts, replyAt o st t y)) ?_ (by rw [if_neg (by omega)]; exact go)
    unfold Record.wrap
    refine (Finds.each (v := listAt o st t y) (fun j => ?_) _ _).bind ((Finds.point _ _ _).bind (.pure _))
    unfold listAt
    split_ifs
    exacts [.point _, .pure _]

/-! ## Round 3 -/
section
variable (D o K st t) (y : Party G → Message G × List Bind × List Bind)
def thirdAt (i : Party G) : Message G := (thirdStep t i).body (ownAt o st t y i)
def echoesAt (i j : Party G) : Mac := echoAt o K i j (secondAt o st t y) 0
def bytesAt (i : Party G) : Bytes := List.ofFn (D.wire.code t i [(viewAt o st t y).broadcast] (thirdAt o st t y i, fun _ => none, echoesAt o K st t y i))
/-- The process after its message of round 3. -/
def sealer (i : Party G) : Proc G := { dealer o st t i with
  th := secondAt o st t y, past := [(viewAt o st t y).broadcast], age := 2
  memory := { batch := some ⟨i, ⟨t, [(viewAt o st t y).broadcast, {}]⟩, ownAt o st t y i,
    [(thirdStep t i, thirdAt o st t y i), (dealStep t i, dealAt o st t i)], some (afterThird t i), none⟩ } }
end
theorem third (hK : Seen.Keyed K st) (hn : n ≠ 0) (hi : i ∈ S \ G.corrupt) (y) : let t : Task G := .batch S key n
    eval (wants o i (st i)) ((dealer o st t i).take i D (st i).1 [] (replyAt o st t y i)) =
      some (.sealed ((others S i).map fun j => markAt o K .view i j (secondAt o st t y), [],
        under (o (.inr (.cover .view (dueAt o K .view (secondAt o st t y) S i) (secondAt o st t y) i))) (List.replicate 48 0 ++ bytesAt D o K st t y i)),
        { sealer o st t y i with age := 1 }) := by
  intro t
  have m : i ∈ t.parties := (mem_sdiff.1 hi).1
  have tg (d) : taggers t d = S := by unfold taggers; split_ifs <;> rfl
  have eth : o (.inr (.hash (.view (firstAt o st t) (viewAt o st t y).broadcast (only S (listAt o st t y))))) = secondAt o st t y := by
    rw [show only S (listAt o st t y) = listAt o st t y from only_only ..]; rfl
  have co : eval (wants o i (st i)) ((dealer o st t i).coins i 0) i = if i ∈ t.rounders then
      fun k : Fin 64 => ditherAt i (o (.inr (.dither (seedsAt o st t i k) (ridAt o st t) 0 i k))) else 0 := by
    unfold Proc.coins
    by_cases u : i ∈ t.rounders
    · rw [if_pos ⟨rfl, u⟩, if_pos u, eval_bind, eval_map, eval_each]; funext k; rw [eval_map]; rfl
    · rw [if_neg fun v => u v.2, if_neg u]; rfl
  have inner := (Seen.early_step (V := V) (o := o) (level := D.level) (sh := (st i).1) (c := eval (wants o i (st i)) ((dealer o st t i).coins i 0)) (rid := ridAt o st t)
    (th := firstAt o st t) (th' := secondAt o st t y) (r := (viewAt o st t y).broadcast) (handed := ((viewAt o st t y).priv i).received) (E := fun _ => ∅)
    (b := fun _ => dealAt o st t i) (m := (dealer o st t i).memory) hK rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl
    (by simp only [viewAt, replyTo, msgsAt, dealsAt, m, (mem_sdiff.1 hi).2, if_true, if_false, Bool.false_eq_true, not_false_eq_true, and_self]) nofun
    (w := ownAt o st t y i) (by
      rw [co]
      simp only [ownAt, Task.receives, show t.slots = 0 from rfl, List.length_singleton, if_true, true_and, show t.attempts ≠ 0 from hn, ne_eq, not_false_eq_true, and_true]
      split_ifs <;> rfl)).1 _ _ (engine_third t i)
  dsimp only at inner
  rw [sent (i := i) (E := fun _ => S) (b := fun _ => thirdAt o st t y i) hK false (by rfl) (by rfl) (by rfl)] at inner
  have tags : (fun j => tagsAt o K (firstAt o st t) (fun _ => ∅) (fun _ => dealAt o st t i) j i) = 0 := funext fun j => by simp [tagsAt]
  rw [tags] at inner
  have ec := wants_close' (o := o) (i := i) hK .view (secondAt o st t y) S (bytesAt D o K st t y i)
  unfold Proc.take
  rw [if_neg (by simp [dealer, Seen.fresh])]
  dsimp only [replyAt]
  rw [if_pos (by rfl)]
  have eth' : eval (α := Dig) (wants o i (st i)) (want (.hash (.view (dealer o st t i).th (viewAt o st t y).broadcast
      (only (taggers (dealer o st t i).t (dealer o st t i).depth) (listAt o st t y))))) = secondAt o st t y := by
    rw [show (dealer o st t i).t = t from rfl, tg]; exact eth
  unfold Proc.reply
  rw [eval_bind, if_neg fun v => v (if_pos m), if_pos (show (dealer o st t i).depth = 1 from rfl), eval_bind, eval_pure]
  beta_reduce
  rw [if_neg (by simp [viewAt, replyTo]), eval_bind, eth', eval_bind, eval_bind, eval_inner]
  generalize hz : eval (needsAt _ _ _ _ _ _) (Sessions.step _ _ _ _ _ _ _) = z
  obtain rfl : z = _ := hz.symm.trans inner
  have nl (q : Prop) : ¬ (i ∉ (dealer o st t i).t.signers ∧ q) := fun v => v.1 m
  have tags' : tagsAt o K (secondAt o st t y) (fun _ => S) (fun _ => thirdAt o st t y i) i = echoesAt o K st t y i := if_pos m
  simp only [eval_bind, ev_seeds, ev_close, eval_pure]
  rw [← ec, show taggers (dealer o st t i).t _ = S from tg _, decide_eq_false (nl _), decide_eq_true (nl _), tags']
  rfl
end MoulinMajority.Sealed.Identify
