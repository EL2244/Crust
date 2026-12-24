import MoulinMajority.Sealed.OnBytes.Keys.Fresh.Lines
import MoulinMajority.Sealed.OnBytes.Moves.Proof.GuardSteps
import MoulinMajority.Sealed.OnBytes.Moves.Proof.CountsStep
/-! # With no collision, no copy and no repeated draw, the steps of each party lie on one line, and identifiers of key runs are no more than their starts -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Wire G}

open Keys.Fresh (Marks Apart' noteWant Trace trace_take trace_hash depth_ne)
def note (i : Party G) : (x : Wish G) → x.Ans → Marks G | .old _ x, y => noteWant i x y | _, _ => []
variable {i : Party G} {L : Marks G} {a : Proc G}
theorem trace_old {p : Steps G α} {P} (κ : Ring G) (h : Trace (noteWant i) p L P) : Trace (note i) (old κ p) L P := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
/-- The identifier is the hash of the parts and of a row of nonces that holds the nonce of the process. -/
def Rooted (L : Marks G) (i : Party G) (a : Proc G) : Prop := ∃ nonces : Party G → Dig, nonces i = a.nonce ∧
  (.inl (.rid a.parts ((placed a.t (everyone a.t)).map nonces)), a.rid) ∈ L
/-- What a step keeps of a process, and what holds after it. -/
structure Goes (P : Memory G → Prop) (i : Party G) (a b : Proc G) (L : Marks G) : Prop where
  (t : b.t = a.t) (source : b.source = a.source) (nonce : b.nonce = a.nonce) (parts : b.parts = a.parts) (memory : P b.memory)
  (up : a.depth ≠ 0 → b.depth ≠ 0 ∧ b.rid = a.rid) (first : a.depth = 0 → b.depth ≠ 0 → Rooted L i b)
/-- The parts hold the hashes of the committees of the task. -/
def Admitted (L : Marks G) (t : Task G) (parts : List Bytes) : Prop := ∃ u v, (.inl (cohort (G := G) t.committee).raw, u) ∈ L ∧ (.inl (cohort (G := G) (target t)).raw, v) ∈ L ∧
  parts.getD 3 [] = List.ofFn u ∧ (parts.getD 1 [] = [3] ∧ parts.getD 6 [] = List.ofFn v ∨ parts.getD 1 [] ≠ [3] ∧ target t = t.committee)
theorem Admitted.mono {L' t parts} (h : Admitted L t parts) (s : L ⊆ L') : Admitted L' t parts := let ⟨u, v, a, b, c⟩ := h; ⟨u, v, s a, s b, c⟩
theorem Admitted.same {t t' : Task G} {parts} (A : Apart' L) (h : Admitted L t parts) (h' : Admitted L t' parts) : t.committee = t'.committee ∧ target t = target t' := by
  have one {ρ ρ' u u'} (m : (.inl (cohort (G := G) ρ).raw, u) ∈ L) (m' : (.inl (cohort (G := G) ρ').raw, u') ∈ L) (e : List.ofFn u = List.ofFn u') : ρ = ρ' := by
    simpa using congrArg List.length (List.cons.inj (Raw.rid.inj (Sum.inl.inj (A _ m _ m' (List.ofFn_injective e)))).1).1
  obtain ⟨u, v, a, b, c, d⟩ := h; obtain ⟨u', v', a', b', c', d'⟩ := h'
  have := one a a' (c.symm.trans c')
  rcases d with d | d <;> rcases d' with d' | d'
  exacts [⟨this, one b b' (d.2.symm.trans d'.2)⟩, (d'.1 d.1).elim, (d.1 d'.1).elim, ⟨this, d.2.trans (this.trans d'.2.symm)⟩]
theorem trace_admits (κ : Ring G) (t parts) : Trace (note i) (admits t κ parts) L fun ok L' => ok → Admitted L' t parts := fun u v ok => by
  have ok := of_decide_eq_true ok
  refine ⟨u, v, .tail _ (.head _), .head _, ok.1, ?_⟩
  cases t
  exacts [.inr ⟨ok.2, rfl⟩, .inr ⟨ok.2, rfl⟩, .inl ok.2]
/-- What the memory of a process on the task t keeps. -/
def Held (t : Task G) (m : Memory G) : Prop := (isBatch t → Sane m) ∧ ((m.phases 0).isSome → m.batch.isSome)
theorem trace_seat {a : Seat G} (h : Held a.proc.t a.proc.memory) (armed x) :
    Trace (note i) (a.take i W armed x) L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L' := by
  have no : Trace (note i) (pure none : Acts G (Result G)) L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L' := nofun
  have drop {L} : Trace (note i) a.drop L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L' := fun _ e => by
    cases e; exact ⟨rfl, rfl, rfl, rfl, h, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
  cases x with
  | layer x =>
    rw [Guard.take_layer]; split
    · rename_i bt
      refine (trace_old _ (trace_take (h.1 bt) armed x)).bind fun y _ _ u b e => ?_
      obtain ⟨z, q, rfl⟩ := Option.map_eq_some_iff.1 e
      have v := u z q
      exact ⟨v.t, v.source, v.nonce, v.parts, ⟨fun _ => v.memory, v.memory.after 0⟩, v.up, fun c c' => let ⟨n, e, m⟩ := v.first c c'
        ⟨n, e, by rw [v.t, show placed a.proc.t (everyone a.proc.t) = (everyone a.proc.t).sort (· ≤ ·) by revert bt; cases a.proc.t <;> simp [isBatch, placed, Task.receivers], Guard.everyone_batch bt]; exact m⟩⟩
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
      have rest (ok : Bool) {L} {p : Acts G (Result G)} (u : Trace (note i) p L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L') :
          Trace (note i) (if ¬ ok then a.drop else p) L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L' := by
        split
        exacts [drop, u]
      extract_lets jp
      have key (ok L) : Trace (note i) (jp ok) L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L' := by
        refine rest ok (Trace.any.bind fun th _ _ _ => ?_)
        extract_lets jp'
        have key' (v L) : Trace (note i) (jp' v) L fun y L' => ∀ b ∈ y, Goes (Held a.proc.t) i a.proc b.2.1.proc L' := by
          refine (Trace.of (Keys.Fresh.leaves_via' (Guard.leaves_replied _ b ..) _)).bind fun y _ _ u => ?_
          dsimp only; split
          swap; · exact fun _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, h, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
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
    refine (trace_old _ (trace_hash _)).bind fun rid _ _ u₁ => Trace.any.bind fun th _ e₂ _ => Trace.any.bind fun _ _ e₄ _ => (Trace.of (Keys.Fresh.leaves_via' (Guard.leaves_dealt _) _)).bind fun y _ e₃ u₃ b e => ?_
    cases e
    exact ⟨rfl, rfl, rfl, rfl, ⟨fun v => (w.2.2.1 v).elim, fun _ => u₃⟩, fun v => (v w.2.1).elim, fun _ _ => ⟨nonces, not_not.1 fun v => c (.inr v), e₃ (e₄ (e₂ u₁))⟩⟩

/-- A process of machine i. -/
structure Born (W : Wire G) (L : Marks G) (i : Party G) (U : List Source) (a : Proc G) : Prop where
  (party : i ∈ everyone a.t) (nonce : (.inr (i, a.source), a.nonce) ∈ L) (drawn : a.source ∈ U) (rooted : a.depth ≠ 0 → Rooted L i a)
  (shaped : ∃ y ∈ W.shape a.parts a.t.committee (target a.t), y.1 = bare a.t) (kind : Admitted L a.t a.parts) (held : Held a.t a.memory)
theorem Born.mono {U U' L'} (h : Born W L i U a) (u : L ⊆ L') (v : U ⊆ U') : Born W L' i U' a :=
  ⟨h.1, u h.2, v h.3, fun c => let ⟨n, e, m⟩ := h.4 c; ⟨n, e, u m⟩, h.5, h.6.mono u, h.7⟩
theorem same_source {U} {b : Proc G} (A : Apart' L) (ha : Born W L i U a) (hb : Born W L i U b) (da : a.depth ≠ 0) (db : b.depth ≠ 0) (e : a.rid = b.rid) :
    a.source = b.source := by
  obtain ⟨n, en, m⟩ := ha.rooted da; obtain ⟨n', en', m'⟩ := hb.rooted db
  obtain ⟨e₁, e₂⟩ := Raw.rid.inj (Sum.inl.inj (A _ m _ m' e))
  obtain ⟨y, my, ey⟩ := ha.shaped; obtain ⟨y', my', ey'⟩ := hb.shaped
  obtain ⟨c₁, c₂⟩ := ha.kind.same A (e₁ ▸ hb.kind)
  rw [e₁, c₁, c₂] at my
  cases my.symm.trans my'
  have same (t : Task G) : placed t (everyone t) = placed (bare t) (everyone (bare t)) := by cases t <;> rfl
  rw [same b.t, ← ey', ey, ← same] at e₂
  have := List.map_inj_left.1 e₂ i (mem_placed.2 ha.party)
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
    show Rooted L' i b.proc
    by_cases z : a.proc.depth = 0
    · exact first z c
    · obtain ⟨n, en, m⟩ := ba.4 z
      exact ⟨n, en.trans no.symm, by rw [pa, (up z).2, t]; exact m⟩,
    by show ∃ y ∈ W.shape b.proc.parts b.proc.t.committee (target b.proc.t), y.1 = bare b.proc.t; rw [t, pa]; exact ba.5, by show Admitted L' b.proc.t b.proc.parts; rw [t, pa]; exact ba.6,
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
    refine Trace.bind (trace_admits y.2 t parts) fun ok L₀ e₁ ad => ?_
    split
    · exact h'.mono e₁ (List.Subset.refl _) (List.Subset.refl _) id
    rename_i yes
    replace ad := ad (not_not.1 yes)
    refine Trace.bind (p := wish (.old y.2 (.nonce so))) (P := fun y L' => (.inr (i, so), y) ∈ L') (fun _ => List.mem_cons_self ..) fun u _ e₀ m => Trace.any.bind fun cts L' e _ => ?_
    have h₁ := h'.mono (List.Subset.trans e₁ (List.Subset.trans e₀ e)) (List.Subset.refl _) (List.Subset.refl _) id
    let b : Seat G := ⟨{ t := t, source := so, nonce := u, parts := parts }, y.2, y.1, fun j => (((placed t (mates i t)).zip cts).lookup j).getD 0⟩
    have at' {q z} (m : z ∈ update d.procs p (some b) q) : q = p ∧ z = b ∨ q ≠ p ∧ z ∈ d.procs q := by
      by_cases c : q = p
      · subst c; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
      · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
    have fresh (x : c') {q z} (m : z ∈ d.procs q) : z.proc.source ≠ so := fun e => (List.nodup_cons.1 (new x)).1 (e ▸ (h.born q z m).drawn)
    have sh : ∃ y ∈ W.shape parts t.committee (target t), y.1 = bare t := by
      obtain ⟨z, mz, hz⟩ := Option.bind_eq_some_iff.1 hy
      exact ⟨z, mz, by_contra fun c => by rw [if_neg c] at hz; cases hz⟩
    show Lined L' i { d with procs := update d.procs p (some b) } _ E _ c'
    refine ⟨fun q z mz => (at' mz).elim (fun c => c.2 ▸ ⟨k.2.2, e m, List.mem_cons_self .., fun v => (v rfl).elim, sh, ad.mono (List.Subset.trans e₀ e), fun _ => sane_fresh, nofun⟩) fun c => h₁.born q z c.2,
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
/-- No copy, but onto itself, no draw twice at a machine, and no more starts of key runs than the caps. -/
def Unhit : Prop := (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∈ w.events → p = p') ∧ (∀ i, (sources w i).Nodup) ∧ (made w).length ≤ min G.maxKeys G.maxReshares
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
        rcases e with ⟨j, _, _, ⟨_, _, _ | ⟨t, x, n⟩, _, _, _⟩, _⟩ | _
        · simp
        · by_cases c : j = i <;> by_cases c' : x = rid <;> simp [c, c']
        · simp
    refine n (this ▸ (((h i).line u A).filter _).map_on fun x mx y my e => ?_)
    exact Prod.ext ((of_decide_eq_true (List.mem_filter.1 mx).2).trans (of_decide_eq_true (List.mem_filter.1 my).2).symm) e
  let f (y : Party G × ℕ) : Dig := ((d y.1).procs y.2).elim 0 (·.proc.rid)
  have few {S : Set Dig} (s : ∀ rid ∈ S, ∃ t, Ran w t rid ∧ ¬ isBatch t) : S.ncard ≤ (made w).length := by
    refine (Set.ncard_le_ncard (t := (((made w).map f).toFinset : Set Dig)) (fun rid r => ?_) (Finset.finite_toSet _)).trans ?_
    · obtain ⟨t, r, nb⟩ := s rid r
      obtain ⟨i, p, a, ma, e₁, e₂⟩ := mem r
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨(i, p), (h i).made u p a ma (e₁ ▸ nb), by simp only [f, show (d i).procs p = some a from ma]; exact e₂⟩)
    · rw [Set.ncard_coe_finset]; exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  exact n ⟨(few (by rintro _ ⟨_, r⟩; exact ⟨_, r, Bool.false_ne_true⟩)).trans (u.2.2.trans (min_le_left ..)),
    (few (by rintro _ ⟨_, _, _, r⟩; exact ⟨_, r, Bool.false_ne_true⟩)).trans (u.2.2.trans (min_le_right ..))⟩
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
end MoulinMajority.Sealed.OnBytes.Moves.Fresh
