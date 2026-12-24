import GyreHelped.Engine.Statement.Lazy
import GyreHelped.Engine.Proof.Leaves
import GyreHelped.Engine.Proof.Carry.Step.Frame
import Common.Tools.Prog
/-! # The cells that the simulator reads follow the processes that start -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-- Processes keep their batches and runs, and at most `b` batch processes and `r` of key generation are new. -/
structure Grows (b r : ℕ) (s s' : State p L) : Prop where
  (joined : ∀ n rid, joined s n = some rid → joined s' n = some rid)
  (runs : ∀ x ∈ s.keys, ∃ y ∈ s'.keys, y.run = x.run)
  (batches : s'.batches.length ≤ s.batches.length + b) (keys : s'.keys.length ≤ s.keys.length + r)
theorem Grows.of_eq {b r : ℕ} {s s' : State p L} (h : s'.batches = s.batches) (h' : s'.keys = s.keys) : Grows b r s s' :=
  ⟨fun n rid e => by unfold Lazy.joined at e ⊢; rwa [h], fun x hx => ⟨x, h' ▸ hx, rfl⟩, by rw [h]; omega, by rw [h']; omega⟩
theorem Grows.refl {b r : ℕ} (s : State p L) : Grows b r s s := .of_eq rfl rfl
theorem Grows.set_batch {b r n : ℕ} {s s' : State p L} {x y : Proc p p.κ} (hx : s.batches[n]? = some x)
    (h : s'.batches = s.batches.set n y) (h' : s'.keys = s.keys) (e : y.run = x.run ∧ y.task = x.task)
    (e' : ∀ ns, x.nonces = some ns → y.nonces = some ns) : Grows b r s s' := by
  refine ⟨fun m rid hm => ?_, fun x hx => ⟨x, h' ▸ hx, rfl⟩, by rw [h, List.length_set]; omega, by rw [h']; omega⟩
  unfold Lazy.joined at hm ⊢
  rw [h]
  by_cases hn : n = m
  · subst hn
    rw [hx, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨ns, h1, rfl⟩ := hm
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, Option.bind_some, e' ns h1, e.1, e.2, Option.map_some]
  · rwa [List.getElem?_set_ne hn]
theorem Grows.set_key {b r n : ℕ} {s s' : State p L} {x y : Proc p 1} (hx : s.keys[n]? = some x)
    (h : s'.batches = s.batches) (h' : s'.keys = s.keys.set n y) (e : y.run = x.run) : Grows b r s s' := by
  refine ⟨fun n rid e => by unfold Lazy.joined at e ⊢; rwa [h], fun z hz => ?_, by rw [h]; omega,
    by rw [h', List.length_set]; omega⟩
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hz
  by_cases hn : n = m
  · subst hn
    obtain rfl := Option.some.inj (hx.symm.trans hm)
    exact ⟨y, h' ▸ List.mem_set (List.getElem?_eq_some_iff.1 hx).1 y, e⟩
  · exact ⟨z, h' ▸ List.mem_of_getElem? ((List.getElem?_set_ne hn).trans hm), rfl⟩

theorem stepPlan_names {κ : ℕ} {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ) (said : Log p) :
    Leaves (fun y => (y.2.1.run = x.run ∧ y.2.1.task = x.task) ∧ y.2.1.nonces = x.nonces)
      (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said) := by
  unfold stepPlan
  dsimp only
  split
  · exact ⟨⟨rfl, rfl⟩, rfl⟩
  split
  case h_9 => exact leaves_map _ (leaves_all _ fun r => ⟨⟨rfl, rfl⟩, rfl⟩)
  all_goals
    refine leaves_pure _ ?_
    repeat' (first | exact ⟨⟨rfl, rfl⟩, rfl⟩ | split)

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
theorem procStep_grows (plant : Plant p L) (ω : Table p L) (mv : Move p L) (n : PId) (s : State p L) :
    Leaves (fun y => Grows 0 0 s y.2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  cases n with
  | inl n =>
    unfold procStep
    dsimp only
    split
    · rename_i x hx
      split
      · exact leaves_map _ (leaves_mono (stepPlan_names _ _ _ _ _ mv x s.said) fun y hy =>
          .set_batch hx rfl rfl hy.1 fun ns e => hy.2.trans e)
      · exact Grows.refl s
    · exact Grows.refl s
  | inr n =>
    cases hx : s.keys[n]? with
    | none => unfold procStep; simp only [hx]; exact Grows.refl s
    | some x =>
      cases hp : x.party with
      | inl j =>
        rw [procStep_key expandA sl plant ω mv hx hp]
        obtain ⟨b, l, e, -⟩ := keyPre_spec (sl := sl) mv (x.keyAt expandA sl ω x.view) x j s
        rw [e]
        exact leaves_map _ (leaves_mono (stepPlan_names _ _ _ _ _ mv x _) fun y hy => .set_key hx rfl rfl hy.1.1)
      | inr i =>
        unfold procStep
        simp only [hx]
        split
        · rename_i j hj; cases hp.symm.trans hj
        · split
          · refine leaves_pure _ ?_
            split_ifs
            · exact .set_key hx rfl rfl rfl
            · exact Grows.refl s
          · exact Grows.refl s

/-- The move starts a batch, or a key generation. -/
abbrev starts (mv : Move p L) : Bool := mv matches .start ..
abbrev keygens (mv : Move p L) : Bool := mv matches .keygen ..
theorem answerWith_grows (plant : Plant p L) (ω : Table p L) (mv : Move p L) (s : State p L) :
    Leaves (fun y => Grows (starts mv).toNat (keygens mv).toNat s y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv with
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n =>
    exact procStep_grows expandA sl plant ω _ n s
  | start j r t =>
    refine leaves_pure _ ?_
    split
    · split_ifs
      · refine ⟨fun n rid e => ?_, fun x hx => ⟨x, hx, rfl⟩, by simp, by simp⟩
        unfold joined at e ⊢
        obtain ⟨x, hx, e'⟩ := Option.bind_eq_some_iff.1 e
        dsimp only
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx]
        exact e'
      · exact Grows.refl s
    · exact Grows.refl s
  | keygen x r =>
    refine leaves_pure _ ?_
    split_ifs
    · exact ⟨fun _ _ e => e, fun x hx => ⟨x, List.mem_append_left _ hx, rfl⟩, by simp, by simp⟩
    · exact Grows.refl s
  | join n ns =>
    refine leaves_pure _ ?_
    dsimp only
    split
    · rename_i x hx
      split_ifs with h
      · exact .set_batch hx rfl rfl ⟨rfl, rfl⟩ fun _ e => by cases h.1.symm.trans e
      · exact Grows.refl s
    · exact Grows.refl s
  | _ =>
    simp only [answerWith]
    repeat' (first
      | exact Grows.of_eq rfl rfl
      | refine leaves_pure _ ?_
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split)

theorem leaves_serve_left {Q' α σ : Type} {R' : Q' → Type} {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw d f ih => exact fun b => ih b (hc b) s
  | ask x f ih => exact leaves_bind_all (h x s) fun r => ih r.1 (hc r.1) r.2
theorem simHost_grows (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    Leaves (fun y => Grows (starts mv).toNat (keygens mv).toNat z.s y.2.s) (simHost H expandA sl g pk ω mv z) :=
  leaves_map _ (leaves_serve_left (P := fun y : mv.Reply × State p L => Grows (starts mv).toNat (keygens mv).toNat z.s y.2)
    (answerWith_grows H expandA sl _ ω mv z.s) _ _)
attribute [local irreducible] simHost in
theorem simAnswer_grows (g n : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    Leaves (fun y => Grows (starts mv).toNat (keygens mv).toNat z.s y.2.s) (simAnswer H expandA sl g n pk ω mv z) := by
  have hs := simHost_grows H expandA sl g pk ω mv z
  cases mv with
  | accept i lab named =>
    simp only [simAnswer]
    refine leaves_bind (leaves_mono hs fun y hy => ?_)
    obtain ⟨ok, z'⟩ := y
    dsimp only at hy ⊢
    repeat' (first
      | exact hy
      | refine leaves_pure _ ?_
      | refine leaves_bind_all _ fun _ => ?_
      | split)
  | _ =>
    simp only [simAnswer]
    repeat' (first
      | exact hs
      | exact Grows.of_eq rfl rfl
      | refine leaves_pure _ ?_
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split)

/-- Each noted cell is that of a process. -/
def Owned (s : State p L) (S : Finset (Cell p)) : Prop :=
  (∀ rid, .inl rid ∈ S → ∃ n, joined s n = some rid) ∧ ∀ r, .inr r ∈ S → ∃ x ∈ s.keys, x.run = r
theorem Owned.grows {b r : ℕ} {s s' : State p L} {S} (h : Owned s S) (g : Grows b r s s') : Owned s' S :=
  ⟨fun rid e => (h.1 rid e).imp fun n => g.joined n rid, fun r e => by
    obtain ⟨x, hx, rfl⟩ := h.2 r e
    exact g.runs x hx⟩
theorem Owned.card {s : State p L} {S} (h : Owned s S) : #S.toLeft ≤ s.batches.length ∧ #S.toRight ≤ s.keys.length := by
  refine ⟨(card_le_card (t := (s.batches.filterMap fun x => x.nonces.map fun ns => (⟨x.run, x.task, ns⟩ : Rid p)).toFinset)
    fun rid e => ?_).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)),
    (card_le_card (t := (s.keys.map (·.run)).toFinset) fun r e => ?_).trans ((List.toFinset_card_le _).trans (List.length_map _).le)⟩
  · obtain ⟨n, hn⟩ := h.1 rid (mem_toLeft.1 e)
    obtain ⟨x, hx, e'⟩ := Option.bind_eq_some_iff.1 hn
    exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨x, List.mem_of_getElem? hx, e'⟩)
  · obtain ⟨x, hx, e'⟩ := h.2 r (mem_toRight.1 e)
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, e'⟩)

theorem noting_via {α : Type} {P : α → Prop} {c : Act p L (BareQ H expandA p L) (BareR H expandA p L) α} (h : Leaves P c)
    (S : Finset (Cell p)) : Leaves (fun y => P y.1 ∧ y.2 = S) ((c.via fun x =>
      call (R := Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L)) (.inl x)).serve (noting H expandA) S) := by
  induction c with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem answer_owned (g n : ℕ) (pk) (mv : Move p L) (z : SimState p L) {S : Finset (Cell p)} (h : Owned z.s S) :
    Leaves (fun y => Grows (starts mv).toNat (keygens mv).toNat z.s y.1.2.s ∧ Owned y.1.2.s y.2)
      ((answer H expandA sl g n pk mv z).serve (noting H expandA) S) := by
  have last (ω) {S'} (h' : Owned z.s S') := leaves_mono (noting_via H expandA (simAnswer_grows H expandA sl g n pk ω mv z) S')
    (P' := fun y => Grows (starts mv).toNat (keygens mv).toNat z.s y.1.2.s ∧ Owned y.1.2.s y.2)
    fun y hy => ⟨hy.1, hy.2 ▸ h'.grows hy.1⟩
  have ib {S' rid} (h' : Owned z.s S') (e : batchOf z.s mv = some rid) : Owned z.s (insert (.inl rid) S') := by
    refine ⟨fun x hx => ?_, fun r hr => h'.2 r ((mem_insert.1 hr).resolve_left nofun)⟩
    rcases mem_insert.1 hx with hx | hx
    · cases hx
      simpa using (Option.filter_eq_some_iff.1 e).2
    · exact h'.1 x hx
  have ir {S' r} (h' : Owned z.s S') (e : runOf z.s mv = some r) : Owned z.s (insert (.inr r) S') := by
    refine ⟨fun x hx => h'.1 x ((mem_insert.1 hx).resolve_left nofun), fun x hx => ?_⟩
    rcases mem_insert.1 hx with hx | hx
    · cases hx
      simpa using (Option.filter_eq_some_iff.1 e).2
    · exact h'.2 x hx
  unfold answer
  cases hb : batchOf z.s mv <;> cases hr : runOf z.s mv
  exacts [last _ h, fun _ => last _ (ir h hr), fun _ => last _ (ib h hb), fun _ _ => last _ (ir (ib h hb) hr)]

theorem started : Started := by
  intro p L sl H expandA 𝒜 g n b r hb hr pk
  have key {α : Type} (A : Prog (Move p L) Move.Reply α) : ∀ (z : SimState p L) S b r, A.Calls starts b → A.Calls keygens r → Owned z.s S →
      Leaves (fun y => #y.2.toLeft ≤ z.s.batches.length + b ∧ #y.2.toRight ≤ z.s.keys.length + r)
        ((A.serve (answer H expandA sl g n pk) z).serve (noting H expandA) S) := by
    induction A with
    | ret a => exact fun z S b r _ _ h => ⟨h.card.1.trans (Nat.le_add_right ..), h.card.2.trans (Nat.le_add_right ..)⟩
    | draw l k ih => exact fun z S b r hb hr h x => ih x z S b r (hb x) (hr x) h
    | ask mv k ih =>
      intro z S b r hb hr h
      show Leaves _ (((answer H expandA sl g n pk mv z) >>= fun y => (k y.1).serve (answer H expandA sl g n pk) y.2).serve _ S)
      rw [serve_seq]
      refine leaves_bind (leaves_mono (answer_owned H expandA sl g n pk mv z h) fun y hy => ?_)
      refine leaves_mono (ih y.1.1 y.1.2 y.2 _ _ (hb.2 _) (hr.2 _) hy.2) fun w hw => ?_
      have := hy.1.batches; have := hy.1.keys; have := hb.1; have := hr.1
      omega
  unfold code
  rw [serve_map]
  refine leaves_map _ (leaves_mono (key 𝒜 _ ∅ b r hb hr ⟨fun _ e => absurd e (notMem_empty _), fun _ e => absurd e (notMem_empty _)⟩)
    fun y hy => ?_)
  simpa [State.empty] using hy
end GyreHelped.Engine.Lazy
