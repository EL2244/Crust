import MoulinMajority.Sealed.OnBytes.Keys.Proof.GuardSteps
import MoulinMajority.Sealed.OnBytes.Proof.GuardInner
/-! # With no collision, no copy and no repeated draw, the steps of each party lie on one line, and identifiers of key generation are no more than its starts -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Wire G}

/-- The hashes and nonces that honest calls read, with their values. -/
abbrev Marks (G : Setup) := List ((Raw ⊕ Party G × Source) × Dig)
def Apart' (L : Marks G) : Prop := ∀ a ∈ L, ∀ b ∈ L, a.2 = b.2 → a.1 = b.1
def noteWant (i : Party G) : (x : Want G) → x.Ans → Marks G | .hash x, y => [(.inl x.raw, y)] | .nonce s, y => [(.inr (i, s), y)] | _, _ => []
def note (i : Party G) : (x : Wish G) → x.Ans → Marks G | .old _ x, y => noteWant i x y | _, _ => []
section Trace
variable {Q : Type} {R : Q → Type} (nt : (x : Q) → R x → Marks G)
/-- On each path, the result and the marks meet P. -/
def Trace : Prog Q R α → Marks G → (α → Marks G → Prop) → Prop
  | .ret a, L, P => P a L
  | .draw _ k, L, P => ∀ b, Trace (k b) L P
  | .ask x k, L, P => ∀ y, Trace (k y) (nt x y ++ L) P
variable {nt} {L : Marks G}
theorem Trace.mono {p : Prog Q R α} {P P'} (h : Trace nt p L P) (u : ∀ a L', L ⊆ L' → P a L' → P' a L') : Trace nt p L P' := by
  induction p generalizing L with
  | ret a => exact u _ _ (List.Subset.refl _) h
  | draw q k ih => exact fun b => ih b (h b) u
  | ask x k ih => exact fun y => ih y (h y) fun a L' s => u a L' (List.Subset.trans (List.subset_append_right ..) s)
theorem Trace.bind {p : Prog Q R α} {f : α → Prog Q R β} {P P'} (h : Trace nt p L P) (h' : ∀ a L', L ⊆ L' → P a L' → Trace nt (f a) L' P') : Trace nt (p >>= f) L P' := by
  show Trace nt (p.bind f) L P'
  replace h := h.mono h'
  clear h'
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
theorem Trace.of {p : Prog Q R α} {P : α → Prop} (h : Leaves P p) : Trace nt p L fun a _ => P a := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
theorem Trace.any {p : Prog Q R α} : Trace nt p L fun _ _ => True := .of (Rule.leaves_true p)
end Trace
variable {i : Party G} {L : Marks G}
theorem Trace.old {p : Steps G α} {P} (κ : Ring G) (h : Trace (noteWant i) p L P) : Trace (note i) (old κ p) L P := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
theorem trace_hash (x : Hashed G) : Trace (noteWant i) (want (.hash x)) L fun y L' => (.inl x.raw, y) ∈ L' := fun _ => List.mem_cons_self ..
theorem leaves_via' {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (r : (z : Z) → Prog Z' V' (V z)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact Rule.leaves_bind (Rule.leaves_true (r z)) fun v _ => ih v (h v)
variable {a : Proc G} {D : Form G Unit} {l : Shares G}
theorem leaves_inner {c old new k x} {P : Memory G → Prop} (h : Leaves (fun y => P y.2) (Sessions.step D.level i l c a.memory k x)) :
    Leaves (fun y => P y.2) (a.inner i D l c old new k x) := by
  refine Rule.leaves_bind (leaves_via' h _) fun y u => ?_
  dsimp only; split
  · split_ifs
    exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u, u]
  · exact u
theorem depth_ne : a.depth ≠ 0 ↔ a.memory.batch.isSome := by unfold Proc.depth; split_ifs with h <;> simp [h]
/-- The identifier is the hash of the parts and of a row of nonces of the parties S that holds the nonce of the process. -/
def Rooted (S : Finset (Party G)) (L : Marks G) (i : Party G) (a : Proc G) : Prop := ∃ nonces : Party G → Dig, nonces i = a.nonce ∧
  (.inl (.rid a.parts ((S.sort (· ≤ ·)).map nonces)), a.rid) ∈ L
/-- What a step keeps of a process, and what holds after it. -/
structure Goes (S : Finset (Party G)) (P : Memory G → Prop) (i : Party G) (a b : Proc G) (L : Marks G) : Prop where
  (t : b.t = a.t) (source : b.source = a.source) (nonce : b.nonce = a.nonce) (parts : b.parts = a.parts) (memory : P b.memory)
  (up : a.depth ≠ 0 → b.depth ≠ 0 ∧ b.rid = a.rid) (first : a.depth = 0 → b.depth ≠ 0 → Rooted S L i b)
theorem trace_take (h : Sane a.memory) (armed x) : Trace (noteWant i) (a.take i D l armed x) L fun y L' => ∀ b ∈ y, Goes a.t.parties Sane i a b.2 L' := by
  let Z (z : Word G × Proc G) : Prop := z.2.t = a.t ∧ z.2.source = a.source ∧ z.2.nonce = a.nonce ∧ z.2.parts = a.parts ∧ z.2.rid = a.rid ∧ Sane z.2.memory ∧ z.2.memory.batch.isSome
  have late {p : Steps G (Option (Word G × Proc G))} (b : a.memory.batch.isSome) (u : Leaves (fun y => ∀ z ∈ y, Z z) p) :
      Trace (noteWant i) p L fun y L' => ∀ b ∈ y, Goes a.t.parties Sane i a b.2 L' :=
    (Trace.of u).mono fun y _ _ v z m => let ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := v z m; ⟨a₁, a₂, a₃, a₄, a₆, fun _ => ⟨depth_ne.2 a₇, a₅⟩, fun c => (depth_ne.2 b c).elim⟩
  have no : Trace (noteWant i) (pure none : Steps G (Option (Word G × Proc G))) L fun y L' => ∀ b ∈ y, Goes a.t.parties Sane i a b.2 L' := nofun
  have drop {L} (w) : Trace (noteWant i) (a.drop w) L fun y L' => ∀ b ∈ y, Goes a.t.parties Sane i a b.2 L' := fun _ e => by
    cases e; exact ⟨rfl, rfl, rfl, rfl, h, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
  unfold Proc.take
  split
  · exact no
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    rename_i d
    refine Trace.any.bind fun _ _ _ _ => ?_
    split
    · exact drop _
    rename_i c
    refine (trace_hash _).bind fun rid _ _ u₁ => Trace.any.bind fun th _ e₂ _ =>
      (Trace.of (leaves_inner (P := Sane) (a := { a with rid := rid, first := th, th := th }) (leaves_begin _ _ _ _ h _))).bind fun y _ e₃ u₃ =>
      Trace.any.bind fun _ _ e₄ _ => Trace.any.bind fun _ _ e₅ _ => Trace.any.bind fun _ _ e₆ _ b e => ?_
    cases e
    exact ⟨rfl, rfl, rfl, rfl, u₃, fun v => (v d).elim, fun _ _ => ⟨nonces, not_not.1 fun v => c (.inr v), e₆ (e₅ (e₄ (e₃ (e₂ u₁))))⟩⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.waits w
    refine late b (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_)
    split
    · exact fun _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, h, b⟩
    have rest (ok : Bool) : Leaves (fun y : Option (Word G × Proc G) => ∀ z ∈ y, Z z)
        (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing : Steps G _) := by
      split
      · exact fun _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, h, b⟩
      rename_i q
      have q : r.request.1 = [] := by by_contra c; exact q (.inr c)
      refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
        (leaves_inner (P := fun m => Sane m ∧ m.batch.isSome) (leaves_imp (leaves_reply _ _ _ _ h w q handed tags) fun _ u => ⟨u.1, u.2.1⟩)) fun y u => ?_
      dsimp only
      split
      · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, u⟩
      · exact fun _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, u⟩
      · split <;> exact fun _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, u⟩
    dsimp only
    split
    · exact rest _
    · cases sum
      · exact rest false
      · exact Rule.leaves_bind (Rule.leaves_true _) fun ok _ => rest ok
  | handed marks =>
    dsimp only; split
    exacts [Trace.any.bind fun _ _ _ _ => drop _, no]
  | stop =>
    dsimp only; split
    swap; · exact no
    unfold Proc.stop; split
    exacts [no, Trace.any.bind fun _ _ _ _ => Trace.any.bind fun _ _ _ _ => Trace.any.bind fun _ _ _ _ => drop _]
  | sign k r =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b : a.memory.batch.isSome := h.after 0 (by have := w.1; unfold ready at this; cases e : a.memory.phases 0 <;> simp_all)
    unfold Proc.sign; split
    swap; · exact no
    refine late b (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
      (leaves_inner (P := fun m => Sane m ∧ m.batch = a.memory.batch) (leaves_imp (leaves_phase _ _ _ _ h k _) fun _ u => ⟨u.1, u.2.1⟩)) fun y u z e => ?_)
    split at e <;> cases e
    exact ⟨rfl, rfl, rfl, rfl, rfl, u.1, u.2 ▸ b⟩
  | online k x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact no
    rename_i q
    split
    swap; · exact no
    have b := h.after _ (by rw [q]; rfl)
    refine late b (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
      (leaves_inner (P := fun m => Sane m ∧ m.batch = a.memory.batch) (leaves_imp (leaves_phase _ _ _ _ h k _) fun _ u => ⟨u.1, u.2.1⟩)) fun y u z e => ?_)
    cases e
    exact ⟨rfl, rfl, rfl, rfl, rfl, u.1, u.2 ▸ b⟩
  | drop =>
    dsimp only; split
    exacts [drop _, no]
  | spoil k =>
    intro b e
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨rfl, rfl, rfl, rfl, h.setPhase (h.after _ (by rw [q]; rfl)) _ nofun, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
  | pass => exact no
/-- What the memory of a process on the task t keeps. -/
def Held (t : Task G) (m : Memory G) : Prop := (isBatch t → Sane m) ∧ ((m.phases 0).isSome → m.batch.isSome)
theorem trace_seat {a : Seat G} (h : Held a.proc.t a.proc.memory) (armed x) :
    Trace (note i) (a.take i W armed x) L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L' := by
  have no : Trace (note i) (pure none : Acts G (Result G)) L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L' := nofun
  have drop {L} : Trace (note i) a.drop L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L' := fun _ e => by
    cases e; exact ⟨rfl, rfl, rfl, rfl, h, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
  cases x with
  | layer x =>
    rw [Guard.take_layer]; split
    · rename_i bt
      refine ((trace_take (h.1 bt) armed x).old _).bind fun y _ _ u b e => ?_
      obtain ⟨z, q, rfl⟩ := Option.map_eq_some_iff.1 e
      have v := u z q
      exact ⟨v.t, v.source, v.nonce, v.parts, ⟨fun _ => v.memory, v.memory.after 0⟩, v.up, Guard.everyone_batch bt ▸ v.first⟩
    rename_i bt
    split
    · split
      swap; · exact no
      rename_i w
      have b : a.proc.memory.batch.isSome := by
        have := w.2; unfold Proc.waits at this
        split at this
        · rename_i e; exact h.2 (by rw [e]; rfl)
        · rename_i e; rw [e]; rfl
        · cases this
      refine Trace.any.bind fun _ _ _ _ => ?_
      split
      · exact drop
      have rest (ok : Bool) {L} {p : Acts G (Result G)} (u : Trace (note i) p L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L') :
          Trace (note i) (if ¬ ok then a.drop else p) L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L' := by
        split
        exacts [drop, u]
      extract_lets jp
      have key (ok L) : Trace (note i) (jp ok) L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L' := by
        refine rest ok (Trace.any.bind fun th _ _ _ => ?_)
        extract_lets jp'
        have key' (v L) : Trace (note i) (jp' v) L fun y L' => ∀ b ∈ y, Goes (everyone a.proc.t) (Held a.proc.t) i a.proc b.2.1.proc L' := by
          refine (Trace.of (leaves_via' (Guard.leaves_replied _ b ..) _)).bind fun y _ _ u => ?_
          dsimp only; split
          swap; · exact drop
          refine Trace.any.bind fun _ _ _ _ => Trace.any.bind fun _ _ _ _ z e => ?_
          cases e
          exact ⟨rfl, rfl, rfl, rfl, ⟨fun v => (bt v).elim, fun _ => u⟩, fun _ => ⟨depth_ne.2 u, rfl⟩, fun c => (depth_ne.2 b c).elim⟩
        exact (apply_ite (Trace (note i) · _ _) ..).mpr (by split_ifs <;> exact Trace.any.bind fun v _ _ _ => key' v _)
      split <;> exact Trace.any.bind fun ok _ _ _ => key ok _
    · split
      exacts [drop, no]
    · exact no
  | greet nonces cts list own =>
    rw [Guard.take_greet]; split
    swap; · exact no
    rename_i w
    refine Trace.any.bind fun _ _ _ _ => ?_
    split
    · exact drop
    rename_i c
    refine ((trace_hash _).old _).bind fun rid _ _ u₁ => Trace.any.bind fun th _ e₂ _ => (Trace.of (leaves_via' (Guard.leaves_dealt _) _)).bind fun y _ e₃ u₃ b e => ?_
    cases e
    exact ⟨rfl, rfl, rfl, rfl, ⟨fun v => (w.2.2.1 v).elim, fun _ => u₃⟩, fun v => (v w.2.1).elim, fun _ _ => ⟨nonces, not_not.1 fun v => c (.inr v), e₃ (e₂ u₁)⟩⟩

/-- A process of machine i. -/
structure Born (W : Wire G) (L : Marks G) (i : Party G) (U : List Source) (a : Proc G) : Prop where
  (party : i ∈ everyone a.t) (nonce : (.inr (i, a.source), a.nonce) ∈ L) (drawn : a.source ∈ U) (rooted : a.depth ≠ 0 → Rooted (everyone a.t) L i a)
  (shaped : ∃ y ∈ W.shape a.parts, everyone y.1 = everyone a.t) (kind : isBatch a.t ∨ ∃ ρ, a.t = .keygen ρ) (held : Held a.t a.memory)
theorem Born.mono {U U' L'} (h : Born W L i U a) (u : L ⊆ L') (v : U ⊆ U') : Born W L' i U' a :=
  ⟨h.1, u h.2, v h.3, fun c => let ⟨n, e, m⟩ := h.4 c; ⟨n, e, u m⟩, h.5, h.6, h.7⟩
theorem same_source {U} {b : Proc G} (A : Apart' L) (ha : Born W L i U a) (hb : Born W L i U b) (da : a.depth ≠ 0) (db : b.depth ≠ 0) (e : a.rid = b.rid) :
    a.source = b.source := by
  obtain ⟨n, en, m⟩ := ha.rooted da; obtain ⟨n', en', m'⟩ := hb.rooted db
  obtain ⟨e₁, e₂⟩ := Raw.rid.inj (Sum.inl.inj (A _ m _ m' e))
  obtain ⟨y, my, ey⟩ := ha.shaped; obtain ⟨y', my', ey'⟩ := hb.shaped
  cases (e₁ ▸ my : W.shape b.parts = some y).symm.trans my'
  rw [← ey', ey] at e₂
  have := List.map_inj_left.1 e₂ i ((mem_sort _).2 ha.party)
  exact (Prod.mk.inj (Sum.inr.inj (A _ ha.nonce _ hb.nonce (en.symm.trans (this.trans en'))))).2
/-- The processes and the record of machine i, where U lists its draws, E its steps under identifiers and M the starts of key generation. -/
structure Lined (L : Marks G) (i : Party G) (d : Desk G) (U : List Source) (E : List (Task G × Dig × ℕ)) (M : List (Party G × ℕ)) (clean : Prop) : Prop where
  born : ∀ p, ∀ a ∈ d.procs p, Born W L i U a.proc
  older : ∀ y ∈ E, ∃ p, ∃ a ∈ d.procs p, a.proc.depth ≠ 0 ∧ a.proc.t = y.1 ∧ a.proc.rid = y.2.1 ∧ y.2.2 < a.proc.age
  apart : clean → ∀ p p', ∀ a ∈ d.procs p, ∀ b ∈ d.procs p', a.proc.source = b.proc.source → p = p'
  made : clean → ∀ p, ∀ a ∈ d.procs p, ¬ isBatch a.proc.t → (i, p) ∈ M
  line : clean → Apart' L → (E.map (·.2)).Nodup
theorem Lined.mono {d : Desk G} {U U' E M M' c c' L'} (h : Lined (W := W) L i d U E M c) (u : L ⊆ L') (v : U ⊆ U') (v' : M ⊆ M') (w : c' → c) :
    Lined (W := W) L' i d U' E M' c' :=
  ⟨fun p a m => (h.1 p a m).mono u v, h.2, fun x => h.3 (w x), fun x p a m n => v' (h.4 (w x) p a m n), fun x A => h.5 (w x) fun a ma b mb => A a (u ma) b (u mb)⟩
theorem trace_give {d : Desk G} {U E M c} (h : Lined (W := W) L i d U E M c) (p x) :
    Trace (note i) (d.give i W p x) L fun y L' => Lined (W := W) L' i y.2 U (y.1.mark.toList ++ E) M c := by
  unfold Desk.give; split
  swap; · exact h
  rename_i a e
  refine (trace_seat (h.born p a e).held _ _).bind fun y L' u v => ?_
  have h := h.mono u (List.Subset.refl _) (List.Subset.refl _) id
  split
  swap; · exact h
  rename_i w b z
  obtain ⟨t, so, no, pa, me, up, first⟩ := v _ rfl
  dsimp only at t so no pa me up first
  let b' : Seat G := { b with proc.age := if b.proc.depth = 0 then 0 else a.proc.age + 1 }
  have ba := h.born p a e
  have bb : Born W L' i U b'.proc := ⟨t ▸ ba.1, by show (Sum.inr (i, b.proc.source), b.proc.nonce) ∈ L'; rw [so, no]; exact ba.2, so ▸ ba.3, fun c => by
    show Rooted (everyone b.proc.t) L' i b.proc
    rw [t]
    by_cases z : a.proc.depth = 0
    · exact first z c
    · obtain ⟨n, en, m⟩ := ba.4 z
      exact ⟨n, en.trans no.symm, by rw [pa, (up z).2]; exact m⟩,
    by show ∃ y ∈ W.shape b.proc.parts, everyone y.1 = everyone b.proc.t; rw [t, pa]; exact ba.5, by show isBatch b.proc.t ∨ ∃ ρ, b.proc.t = _; rw [t]; exact ba.6,
    by show Held b.proc.t b.proc.memory; rw [t]; exact me⟩
  have at' {q z} (m : z ∈ update d.procs p (some b') q) : q = p ∧ z = b' ∨ q ≠ p ∧ z ∈ d.procs q := by
    by_cases c : q = p
    · subst c; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
    · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
  show Lined L' i { d with named := _, procs := update d.procs p (some b') } U ((if b.proc.depth = 0 then none else some (b.proc.t, b.proc.rid, a.proc.age)).toList ++ E) M c
  refine ⟨fun q z m => (at' m).elim (fun c => c.2 ▸ bb) fun c => h.born q z c.2, fun y m => ?_, fun x q q' z m z' m' es => ?_, fun x q z m n => ?_, fun x A => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · by_cases z : b.proc.depth = 0 <;> simp only [z, if_true, if_false, Option.toList, List.mem_singleton, List.not_mem_nil] at m
      subst m
      exact ⟨p, b', by simp, z, rfl, rfl, by simp [b', z]⟩
    · obtain ⟨q, z, mz, d₁, d₀, d₂, d₃⟩ := h.older y m
      by_cases c : q = p
      · subst c; cases e.symm.trans mz
        exact ⟨q, b', by simp, (up d₁).1, t.trans d₀, (up d₁).2.trans d₂, by simp only [b', if_neg (up d₁).1]; omega⟩
      · exact ⟨q, z, by simpa only [update_of_ne c] using mz, d₁, d₀, d₂, d₃⟩
  · rcases at' m with ⟨e₁, e₂⟩ | ⟨c, m₁⟩ <;> rcases at' m' with ⟨e₃, e₄⟩ | ⟨c', m₂⟩
    exacts [e₁.trans e₃.symm, e₁.trans (h.apart x _ _ a e z' m₂ (so.symm.trans ((e₂ ▸ rfl : b.proc.source = z.proc.source).trans es))),
      (h.apart x _ _ z m₁ a e (es.trans ((e₄ ▸ rfl : z'.proc.source = b.proc.source).trans so))).trans e₃.symm, h.apart x _ _ z m₁ z' m₂ es]
  · rcases at' m with ⟨e₁, e₂⟩ | ⟨c, m₁⟩
    exacts [e₁ ▸ h.made x p a e (by rw [← t]; rwa [e₂] at n), h.made x q z m₁ n]
  · by_cases z : b.proc.depth = 0 <;> simp only [z, if_true, if_false, Option.toList, List.map_cons, List.nil_append, List.singleton_append]
    · exact h.line x A
    refine List.nodup_cons.2 ⟨fun m => ?_, h.line x A⟩
    obtain ⟨y, m, ey⟩ := List.mem_map.1 m
    obtain ⟨q, o, mo, d₁, -, d₂, d₃⟩ := h.older _ m
    rw [ey] at d₂ d₃
    have := same_source A (h.born q o mo) bb d₁ z d₂
    cases h.apart x q p o mo a e (this.trans so)
    cases e.symm.trans mo
    exact lt_irrefl _ d₃
def drawn : Command (types G Unit) ⊕ Order G → List Source | .inr (.start _ _ s _) => [s] | _ => []
def makes (i : Party G) : Command (types G Unit) ⊕ Order G → List (Party G × ℕ) | .inr (.start p t ..) => if isBatch t then [] else [(i, p)] | _ => []
theorem trace_desk {d : Desk G} {U E M c c'} (h : Lined (W := W) L i d U E M c) (x)
    (back : c' → c) (new : c' → (drawn x ++ U).Nodup) (copy : c' → ∀ p p', x = .inr (.copy p p') → p = p') :
    Trace (note i) (d.step i W x) L fun y L' => Lined (W := W) L' i y.2 (drawn x ++ U) (y.1.mark.toList ++ E) (makes i x ++ M) c' := by
  have h' := h.mono (List.Subset.refl _) (List.subset_append_right (drawn x) U) (List.subset_append_right (makes i x) M) back
  unfold Desk.step
  split
  · exact ⟨h'.1, h'.2, h'.3, h'.4, h'.5⟩
  · exact h'
  · rename_i p t so parts
    split
    swap; · exact h'
    rename_i y hy
    split
    swap; · exact h'
    rename_i k
    refine Trace.bind (p := wish (.old y.2 (.nonce so))) (P := fun y L' => (.inr (i, so), y) ∈ L') (fun _ => List.mem_cons_self ..) fun u _ e₀ m => Trace.any.bind fun cts L' e _ => ?_
    have h₁ := h'.mono (List.Subset.trans e₀ e) (List.Subset.refl _) (List.Subset.refl _) id
    let b : Seat G := ⟨{ t := t, source := so, nonce := u, parts := parts }, y.2, y.1, fun j => ((((mates i t).sort (· ≤ ·)).zip cts).lookup j).getD 0⟩
    have at' {q z} (m : z ∈ update d.procs p (some b) q) : q = p ∧ z = b ∨ q ≠ p ∧ z ∈ d.procs q := by
      by_cases c : q = p
      · subst c; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
      · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
    have fresh (x : c') {q z} (m : z ∈ d.procs q) : z.proc.source ≠ so := fun e => (List.nodup_cons.1 (new x)).1 (e ▸ (h.born q z m).drawn)
    have sh : (∃ y ∈ W.shape parts, everyone y.1 = everyone t) ∧ (isBatch t ∨ ∃ ρ, t = .keygen ρ) := by
      unfold Desk.holds at hy
      split at hy
      · rename_i e; split_ifs at hy with c; subst c; exact ⟨⟨_, e, rfl⟩, .inr ⟨_, rfl⟩⟩
      · rename_i e
        obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 hy
        split_ifs at hz with c
        obtain ⟨rfl, -⟩ := c
        exact ⟨⟨_, e, rfl⟩, .inl rfl⟩
      · cases hy
    show Lined L' i { d with procs := update d.procs p (some b) } _ E _ c'
    refine ⟨fun q z mz => (at' mz).elim (fun c => c.2 ▸ ⟨k.2.2, e m, List.mem_cons_self .., fun v => (v rfl).elim, sh.1, sh.2, fun _ => sane_fresh, nofun⟩) fun c => h₁.born q z c.2,
      fun y my => ?_, fun x q q' z mz z' mz' es => ?_, fun x q z mz n => ?_, h₁.line⟩
    · obtain ⟨q, z, mz, r⟩ := h₁.older y my
      exact ⟨q, z, (update_of_ne (a := q) (a' := p) (fun c => by rw [c, k.1] at mz; cases mz) (some b) d.procs).trans mz, r⟩
    · rcases at' mz with ⟨e₁, e₂⟩ | ⟨c, m₁⟩ <;> rcases at' mz' with ⟨e₃, e₄⟩ | ⟨c', m₂⟩
      exacts [e₁.trans e₃.symm, (fresh x m₂ (es.symm.trans (e₂ ▸ rfl))).elim, (fresh x m₁ (es.trans (e₄ ▸ rfl))).elim, h₁.apart x _ _ z m₁ z' m₂ es]
    · rcases at' mz with ⟨e₁, e₂⟩ | ⟨c, m₁⟩
      · subst e₁ e₂; exact List.mem_append_left _ (by simp only [makes]; rw [if_neg n]; exact List.mem_cons_self ..)
      · exact h₁.made x q z m₁ n
  · rename_i p p'
    show Lined L i (if _ then _ else _) _ _ _ _
    split
    swap; · exact h'
    rename_i k
    have at' {q z} (m : z ∈ update d.procs p' (d.procs p) q) : q = p' ∧ z ∈ d.procs p ∨ q ≠ p' ∧ z ∈ d.procs q := by
      by_cases c : q = p'
      · subst c; rw [update_self] at m; exact .inl ⟨rfl, m⟩
      · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
    refine ⟨fun q z mz => (at' mz).elim (fun c => h'.born _ z c.2) fun c => h'.born q z c.2, fun y my => ?_, fun x => ?_, fun x => ?_, h'.line⟩
    · obtain ⟨q, z, mz, r⟩ := h'.older y my
      exact ⟨q, z, (update_of_ne (a := q) (a' := p') (fun c => by rw [c, k] at mz; cases mz) (d.procs p) d.procs).trans mz, r⟩
    · cases copy x p p' rfl
      simpa only [update_eq_self] using h'.apart x
    · cases copy x p p' rfl
      simpa only [update_eq_self] using h'.made x
  · exact trace_give h' _ _
  · rename_i p y
    exact Trace.any.bind fun x L₀ e _ => (trace_give (h'.mono e (List.Subset.refl _) (List.Subset.refl _) id) p x).bind fun z _ _ u => u

/-! ## The record -/
variable (w : Log (layered W))
def sources (i : Party G) : List Source := w.events.flatMap fun | .step j _ x _ _ => if j = i then drawn x else [] | _ => []
def steps (i : Party G) : List (Task G × Dig × ℕ) := w.events.flatMap fun | .step j _ _ y _ => if j = i then y.mark.toList else [] | _ => []
def made : List (Party G × ℕ) := w.events.flatMap fun | .step j _ x _ _ => makes j x | _ => []
/-- No copy, but onto itself, no draw twice at a machine, and no more starts of key generation than the cap. -/
def Unhit : Prop := (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∈ w.events → p = p') ∧ (∀ i, (sources w i).Nodup) ∧ (made w).length ≤ G.maxKeys
/-- A fork, or more identifiers than the caps allow. -/
def Broken : Prop := (∃ j rid, ¬ (ages w j rid).Nodup) ∨ ¬ Caps w
def Lines (d : Party G → Desk G) (L : Marks G) : Prop := ∀ i, Lined (W := W) L i (d i) (sources w i) (steps w i) (made w) (Unhit w)
variable {w}
theorem Lines.whole {d} (h : Lines w d L) (u : Unhit w) (A : Apart' L) : ¬ Broken w := by
  have mem {t rid} (r : Ran w t rid) : ∃ i p, ∃ a ∈ (d i).procs p, a.proc.t = t ∧ a.proc.rid = rid := by
    obtain ⟨i, run, x, y, n, notes, m, e⟩ := r
    obtain ⟨p, a, ma, -, e₁, e₂, -⟩ := (h i).older (t, rid, n) (List.mem_flatMap.2 ⟨_, m, by simp [e]⟩)
    exact ⟨i, p, a, ma, e₁, e₂⟩
  rintro (⟨i, rid, n⟩ | n)
  · have : ages w i rid = (((steps w i).map (·.2)).filter (·.1 = rid)).map (·.2) := by
      unfold ages steps
      induction w.events with
      | nil => rfl
      | cons e l ih =>
        rw [List.flatMap_cons, List.map_append, List.filter_append, List.map_append, ← ih]
        rcases e with ⟨j, _, _, ⟨_, _, _ | ⟨t, x, n⟩, _, _⟩, _⟩ | _
        · simp
        · by_cases c : j = i <;> by_cases c' : x = rid <;> simp [c, c']
        · simp
    refine n (this ▸ (((h i).line u A).filter _).map_on fun x mx y my e => ?_)
    exact Prod.ext ((of_decide_eq_true (List.mem_filter.1 mx).2).trans (of_decide_eq_true (List.mem_filter.1 my).2).symm) e
  refine n ⟨?_, ?_⟩
  · let f (y : Party G × ℕ) : Dig := ((d y.1).procs y.2).elim 0 (·.proc.rid)
    refine (Set.ncard_le_ncard (t := (((made w).map f).toFinset : Set Dig)) (fun rid r => ?_) (Finset.finite_toSet _)).trans ?_
    · obtain ⟨ρ, r⟩ := r
      obtain ⟨i, p, a, ma, e₁, e₂⟩ := mem r
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨(i, p), (h i).made u p a ma (by rw [e₁]; exact Bool.false_ne_true), by simp only [f, show (d i).procs p = some a from ma]; exact e₂⟩)
    · rw [Set.ncard_coe_finset]; exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact u.2.2)
  · refine le_of_eq_of_le (Set.ncard_eq_zero (Set.toFinite _) |>.2 (Set.eq_empty_of_forall_notMem fun rid ⟨S, key, ρ, r⟩ => ?_)) (Nat.zero_le _)
    obtain ⟨i, p, a, ma, e₁, -⟩ := mem r
    rcases ((h i).born p a ma).kind with v | ⟨_, v⟩ <;> rw [e₁] at v <;> cases v
theorem Lines.step {d} (h : Lines w d L) (j run x) : Trace (note j) ((d j).step j W x) L fun y L' => Lines (w.add (.step j run x y.1 [])) (update d j y.2) L' := by
  have back {y} (u : Unhit (w.add (.step j run x y []))) : Unhit w :=
    ⟨fun _ _ _ _ _ _ m => u.1 _ _ _ _ _ _ (.tail _ m), fun k => (u.2.1 k).of_append_right, le_trans (by simp [made, Log.add]) u.2.2⟩
  refine (trace_desk (c' := ∃ y, Unhit (w.add (.step j run x y []))) (h j) x (fun ⟨_, u⟩ => back u) (fun ⟨_, u⟩ => by simpa [sources, Log.add] using u.2.1 j)
    fun ⟨y, u⟩ q q' e => u.1 j run q q' y [] (by rw [← e]; exact List.mem_cons_self ..)).mono fun y L' s v k => ?_
  show Lined L' k (update d j y.2 k) ((if j = k then drawn x else []) ++ sources w k) ((if j = k then y.1.mark.toList else []) ++ steps w k) (makes j x ++ made w) _
  by_cases c : j = k
  · subst c
    rw [update_self, if_pos rfl, if_pos rfl]
    exact v.mono (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _) fun u => ⟨_, u⟩
  · rw [update_of_ne (Ne.symm c), if_neg c, if_neg c]
    exact (h k).mono s (List.Subset.refl _) (List.subset_append_right ..) back
theorem lines_first (pub) : Lines (W := W) ⟨pub, G.corrupt.toList.map .corrupt⟩ (fun _ => {}) [] := fun i => by
  rw [show steps (W := W) ⟨pub, G.corrupt.toList.map .corrupt⟩ i = [] from List.flatMap_eq_nil_iff.2 fun e m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; rfl]
  exact ⟨nofun, nofun, fun _ _ _ => nofun, fun _ _ => nofun, fun _ _ => List.nodup_nil⟩
end MoulinMajority.Sealed.OnBytes.Keys.Fresh
