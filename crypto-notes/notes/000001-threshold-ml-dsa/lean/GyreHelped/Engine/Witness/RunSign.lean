import GyreHelped.Engine.Witness.RunKey
import GyreHelped.Engine.Witness.RunCircuit
import GyreHelped.Engine.Proof.Circuit.Natural
/-! # One path of a signing batch

After the key generation of `keys_made`, some moves start a signing batch at every helper, give each the nonces of all, and take
all of them through the batch to its pass, where each holds its points of the circuit's outputs in the clear (`batch_made`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial
open Gyre.Circuit (KeyDraw)

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

/-- The dealing of a signing batch. -/
abbrev ridDealing (rid : Rid p) : Dealing p := .inl (rid.task, rid.nonces)
/-- The counts of a signing batch's first dealing. -/
abbrev ridCount (rid : Rid p) : Deal.Count := ⟨rid.task.val * Circuit.size p.κ, rid.task.val * Circuit.shows p.κ⟩

/-- The table for the signing batch `rid`: zero streams, but for the take of its tape, from which each helper extracts its points
of the lane values `τ`. -/
structure SignTable (ω : Table p L) (rid : Rid p) (τ : ℕ → Fin p.κ → Fq) : Prop where
  zero : ∀ k ≠ 0, ∀ a b, ω.streams rid.run (ridDealing rid) k a b = 0
  one : ∀ j, ∀ x < rid.task.val * Circuit.size p.κ, Deal.tape p.toGeometry (among ω rid.run (ridDealing rid) 0)
    (fun i => Deal.sent p.toGeometry (ridCount rid) (among ω rid.run (ridDealing rid) 0) i j) j x = pubAt j (τ x)

/-- What was delivered: the batch's tape as sent, and zeros at every other take. -/
def SignGot (ω : Table p L) (rid : Rid p) (j : Fin p.M) (gs : List (Role p → List Fq)) : Prop :=
  1 ≤ gs.length ∧ (∀ i, (gs.getD 0 fun _ => []) (.inl i) =
    Deal.sent p.toGeometry (ridCount rid) (among ω rid.run (ridDealing rid) 0) i j) ∧
  ∀ k ≠ 0, ∀ a, ∀ y ∈ (gs.getD k fun _ => []) a, y = 0

/-- The signing batch in the clear on the tape `τ`. -/
def signLanes (p : Setup) (B : ℕ) (A : Mat) (τ : ℕ → Fin p.κ → Fq) : Plan p.κ (Fin p.κ → Fq) (Fin B → Circuit.Out p.κ (Fin p.κ → Fq)) :=
  batch p.toGeometry LinearMap.id (B * Circuit.size p.κ) (B * Circuit.shows p.κ) τ 0 (Circuit.groups LinearMap.id B A τ)

variable {rid : Rid p} {τ : ℕ → Fin p.κ → Fq} {pk : Rho × Vec 6 Fq}
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows

theorem signAt_good (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hω : SignTable ω rid τ) {j : Fin p.M} {R : Rec p p.κ} (hR : SignGot ω rid j R.gs)
    (hW : 1 ≤ takesIn R.V) : (signPlaces E ω rid pk).node j R =
      ((signLanes p rid.task.val (E pk.1) τ).run R.V).map (pubAt j) fun o b => (o b).map (pubAt j) := by
  set x := withRec (signBase rid pk j) R
  have hz : (x.held ω (ridDealing rid) R.V 1).1 = 0 := held_zero hC ω x _ R.V 1 (hω.zero 1 (by simp)) (hR.2.2 1 (by simp))
  have h1 : ∀ u < rid.task.val * Circuit.size p.κ, (x.held ω (ridDealing rid) R.V 0).1 u = (pubAt j ∘ τ) u := by
    intro u hu
    unfold Proc.held
    simp only [show x.party = .inl j from rfl, if_pos (show 0 < takesIn R.V by omega)]
    rw [show x.streams ω (ridDealing rid) 0 = among ω rid.run (ridDealing rid) 0 from
      _root_.funext fun a => _root_.funext fun b => stream_honest hC ω x _ 0 _ _]
    rw [show (fun i => (x.got.getD 0 fun _ => []) (.inl i)) = _ from _root_.funext hR.2.1]
    exact hω.one j u hu
  show (batch p.toGeometry (pubAt j) (rid.task.val * Circuit.size p.κ) (rid.task.val * Circuit.shows p.κ)
    (x.held ω (ridDealing rid) R.V 0).1 (x.held ω (ridDealing rid) R.V 1).1
    (Circuit.groups (pubAt j) rid.task.val (E pk.1) (x.held ω (ridDealing rid) R.V 0).1)).run R.V = _
  rw [hz, Circuit.reads _ _ _ _ _ _ h1, batch_congr p.toGeometry _ _ _ _ _ h1, ← Plan.run_map]
  unfold signLanes
  rw [Check.natural p.toGeometry, Circuit.natural, LinearMap.comp_id,
    show (pubAt j : (Fin p.κ → Fq) → Fq) ∘ (0 : ℕ → Fin p.κ → Fq) = 0 from _root_.funext fun _ => map_zero _]

theorem SignGot.relay (hω : SignTable ω rid τ) {j : Fin p.M} {R : Rec p p.κ} (h : SignGot ω rid j R.gs) :
    SignGot ω rid j (R.gs ++ [relay ω rid.run (ridDealing rid) j R]) := by
  have h2 := h.1
  refine ⟨by simp, fun i => by rw [List.getD_append _ _ _ _ (by omega)]; exact h.2.1 i, fun k hk a => ?_⟩
  by_cases hlt : k < R.gs.length
  · rw [List.getD_append _ _ _ _ hlt]; exact h.2.2 k hk a
  rw [List.getD_append_right _ _ _ _ (by omega)]
  by_cases e : k - R.gs.length = 0
  · rw [e]
    cases a with
    | inr i => simp [Witness.relay]
    | inl i =>
      show ∀ y ∈ Deal.sent ⟨p.M, p.h, p.κ⟩ (R.cs.getD R.gs.length ⟨0, 0⟩) (among ω rid.run (ridDealing rid) R.gs.length) i j, y = 0
      rw [show among ω rid.run (ridDealing rid) R.gs.length = 0 from
        _root_.funext fun a => _root_.funext fun b => hω.zero _ (by omega) _ _]
      exact sent_zero ⟨p.M, p.h, p.κ⟩ _ i j
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

/-- **All helpers pass the batch.** -/
theorem sign_run (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hO : ∀ z, O (.coin z) = offNode) (hω : SignTable ω rid τ)
    (hi : Injective rid.nonces) {outs : Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq)}
    (hτ : Ends offNode (signLanes p rid.task.val (E pk.1) τ) outs) {s : State p L}
    (hs : ∀ j, s.batches[(rid.nonces j).val]? = some (signBase rid pk j)) :
    ∃ s', Leads O H E sl ω s s' ∧ s' = { s with batches := s'.batches, said := s'.said } ∧ ∀ j, ∃ R,
      s'.batches[(rid.nonces j).val]? = some (withRec (signBase rid pk j) R) ∧
      (withRec (signBase rid pk j) R).signAt E ω R.V = .pass fun b => (outs b).map (pubAt j) := by
  have hF := signFam (H := H) (E := E) (sl := sl) (ω := ω) hO hi pk
  have hκ : 1 ≤ p.κ ∧ p.κ ≤ p.M := by obtain ⟨h1, h2, h3, -⟩ := hp.1; unfold Geometry.D₀ at h3; omega
  have cap : ¬ 2 ^ 24 < rid.task.val * Circuit.size p.κ + rid.task.val * Circuit.shows p.κ := fun h => by
    unfold signLanes batch at hτ
    rw [if_pos h] at hτ
    cases hτ
  let R₀ : Rec p p.κ := ⟨[], [], [], [], []⟩
  let R₁ : Rec p p.κ := R₀.dealt (ridCount rid).random (ridCount rid).cover
  let R₂ (j : Fin p.M) : Rec p p.κ := R₁.taken (relay ω rid.run (ridDealing rid) j R₁)
  have start (j : Fin p.M) (R : Rec p p.κ) : ∃ k k', (withRec (signBase rid pk j) R).signAt E ω [] =
      .deal (ridCount rid).random (ridCount rid).cover k ∧ (withRec (signBase rid pk j) R).signAt E ω [.dealt] = .take k' := by
    unfold Proc.signAt Proc.signPlan
    simp only [show (withRec (signBase rid pk j) R).party = .inl j from rfl,
      show (withRec (signBase rid pk j) R).nonces = some rid.nonces from rfl]
    unfold batch
    simp only [show (withRec (signBase rid pk j) R).task = rid.task from rfl, if_neg cap]
    exact ⟨_, _, rfl, rfl⟩
  obtain ⟨s₁, a₁, b₁⟩ := hF.all' (R := fun _ => R₀) (R' := fun _ => R₁) hs fun j s₁ _ h =>
    let ⟨_, _, e, _⟩ := start j R₀
    hF.deal s₁ j _ _ _ _ h e
  obtain ⟨s₂, a₂, b₂⟩ := hF.all' (R' := R₂) b₁ fun j s₁ _ h =>
    let ⟨_, _, _, e⟩ := start j R₁
    hF.take s₁ j _ _ _ h e
  have g₂ (j : Fin p.M) : SignGot ω rid j (R₂ j).gs := by
    refine ⟨le_rfl, fun i => rfl, fun k hk a => ?_⟩
    match k, hk with
    | k + 1, _ => simp [R₂, R₁, R₀, Rec.taken, Rec.dealt]
  have hE : Ends offNode ((signLanes p rid.task.val (E pk.1) τ).run [.dealt, .taken]) outs := by
    unfold signLanes batch at hτ ⊢
    rw [if_neg cap] at hτ ⊢
    cases hτ with | deal h =>
    cases h with | take h =>
    exact h
  obtain ⟨U, s', R', a₃, hpass, b₃, -⟩ := hF.drive hp hκ (signLanes p rid.task.val (E pk.1) τ) (fun j o b => (o b).map (pubAt j))
    (fun j R => SignGot ω rid j R.gs ∧ 1 ≤ takesIn R.V) (fun j R => relay ω rid.run (ridDealing rid) j R)
    (fun j R h => signAt_good hC hω h.1 h.2) (fun j R e h _ => ⟨h.1, h.2.trans (takesIn_next _ _)⟩)
    (fun j R _ _ h => ⟨h.1, h.2.trans (takesIn_next _ _)⟩) (fun j R h => ⟨h.1.relay hω, h.2.trans (takesIn_next _ _)⟩)
    hE _ s₂ R₂ rfl fun j => ⟨b₂ j, ⟨g₂ j, le_rfl⟩, rfl⟩
  have h := hF.on_trans a₁ (hF.on_trans a₂ a₃)
  refine ⟨s', h.1, h.2.1.1, fun j => ⟨R' j, (b₃ j).1, ?_⟩⟩
  refine (signAt_good (E := E) (pk := pk) hC hω (b₃ j).2.1.1 (b₃ j).2.1.2).trans ?_
  rw [(b₃ j).2.2, hpass]; rfl

/-- The batch of run `r` and task `t` in which helper `j`'s nonce is `j`. -/
def firstRid (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) : Rid p := ⟨r, t, fun j => ⟨j.val, j.2.trans_le hM⟩⟩

/-- Every helper starts a batch and joins it. -/
theorem batch_joined (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) {s : State p L} (hs : s.batches = [])
    (hk : ∀ j, ∃ o, helperKey E sl ω s j r = some o ∧ (o.rho, o.t) = pk) :
    ∃ s', Leads O H E sl ω s s' ∧ s' = { s with batches := s'.batches } ∧
      ∀ j : Fin p.M, s'.batches[j.val]? = some (signBase (firstRid hM r t) pk j) := by
  have h0 : ∀ l : List (Fin p.M), l.length ≤ p.M →
      Leads O H E sl ω s { s with batches := l.map fun j => Proc.start (.inl j) r t pk } := by
    intro l hn
    induction l using List.reverseRecOn with
    | nil => rw [List.map_nil, ← hs]; exact .refl s
    | append_singleton l j ih =>
      refine (ih (by simp at hn; omega)).trans (.one (.start j r t) (r := some l.length) ?_)
      obtain ⟨o, ho, e⟩ := hk j
      have ho' : helperKey E sl ω { s with batches := l.map fun j => Proc.start (.inl j) r t pk } j r = some o := ho
      have h3 : l.length < p.procs := by simp at hn; omega
      simp only [answer, answerWith, ho', hC.1, Finset.notMem_empty, List.length_map, h3, not_false_eq_true, and_self, if_true, e,
        List.map_append]
      rfl
  obtain ⟨s', h1, ⟨h2, -⟩, h3⟩ := leads_all (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (fun s' => s' = { s with batches := s'.batches } ∧ ∀ j : Fin p.M, s'.batches[j.val]? = some (Proc.start (.inl j) r t pk) ∨
      s'.batches[j.val]? = some (signBase (firstRid hM r t) pk j))
    (fun (j : Fin p.M) s' => s'.batches[j.val]? = some (signBase (firstRid hM r t) pk j))
    (fun j s' ⟨a1, a2⟩ hq => by
      have hx := (a2 j).resolve_right hq
      have hlt := (List.getElem?_eq_some_iff.1 hx).1
      have other (i : Fin p.M) (h : i ≠ j) : (s'.batches.set j.val (signBase (firstRid hM r t) pk j))[i.val]? = s'.batches[i.val]? :=
        List.getElem?_set_ne fun e => h (Fin.ext e.symm)
      refine ⟨{ s' with batches := s'.batches.set j.val (signBase (firstRid hM r t) pk j) },
        .one (.join j.val (firstRid hM r t).nonces) (r := []) ?_, ⟨by rw [a1], fun i => ?_⟩, List.getElem?_set_self hlt,
        fun i h => ?_⟩
      · simp only [answer, answerWith, hx]
        rw [if_pos ⟨rfl, j, rfl, rfl⟩]
        rfl
      · by_cases e : i = j
        · subst e; exact .inr (List.getElem?_set_self hlt)
        · rw [other i e]; exact a2 i
      · by_cases e : i = j
        · subst e; exact (hq h).elim
        · rw [other i e]; exact h)
    (s := { s with batches := (List.finRange p.M).map fun j => Proc.start (.inl j) r t pk }) ⟨rfl, fun j => .inl (by simp)⟩
  exact ⟨s', (h0 _ (by simp)).trans h1, h2, h3⟩

variable (E sl ω) in
/-- Key generation of run `r` has ended with the draw `k`, every helper has passed the batch `rid` with its points of the outputs
`outs`, and nothing else has happened. -/
structure BatchMade (rid : Rid p) (k : KeyDraw) (outs : Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq)) (s : State p L) :
    Prop where
  rest : s = { (State.empty : State p L) with
    batches := s.batches, keys := s.keys, said := s.said, born := [rid.run], accepted := s.accepted }
  helper : ∀ j, helperKey E sl ω s j rid.run = some ((keptLane sl p.N E k).map (pubAt j))
  holder : ∀ i, holderKey E sl ω s i rid.run = some ((modq k.key.1, 0), k.2.2, image (E k.2.2) k.key)
  passed : ∀ j, ∃ R, s.batches[(rid.nonces j).val]? = some (withRec (signBase rid (k.2.2, image (E k.2.2) k.key) j) R) ∧
    (withRec (signBase rid (k.2.2, image (E k.2.2) k.key) j) R).signAt E ω R.V = .pass fun b => (outs b).map (pubAt j)

/-- **A key generation and a signing batch end.** With no corrupt party and room for the processes, for each draw `k` of a key
and a seed and each draw `δ` of an attempt's hidden values, there is a table on which some moves lead from the start through run
`r`'s key generation to the pass of a batch of one group, whose every lane is live and holds the values of `δ`. -/
theorem batch_made (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) (t : TaskNo p)
    (ht : t.val = 1) (k : KeyDraw) (δ : Circuit.Draw) :
    ∃ (ω : Table p L) (outs : Fin t.val → Circuit.Out p.κ (Fin p.κ → Fq)), (∀ i, ω.key r i = 0) ∧
      (∀ b l, (outs b).void l = false ∧ (outs b).lane l = δ.lane (E k.2.2) fun c => (outs b).d c l) ∧
      ∀ O : Fix p L, (∀ z, O (.coin z) = offNode) →
        ∃ s, Leads O H E sl ω State.empty s ∧ BatchMade E sl ω (firstRid (le_of_add_le_left hM) r t) k outs s := by
  obtain ⟨t, ht'⟩ := t
  obtain rfl : t = 1 := ht
  let rid := firstRid (le_of_add_le_left hM) r ⟨1, ht'⟩
  obtain ⟨τ₁, h₁⟩ := ends_keyPlan offNode_ne k
  obtain ⟨st₁, hst₁⟩ := exists_keyTable (L := L) hp τ₁
  obtain ⟨τ, hτ⟩ := exists_signTape p.κ (E k.2.2) δ
  have hs : Circuit.size p.κ ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  have hs' : Circuit.shows p.κ ≤ 136408 := by rw [Circuit.shows_eq]; split_ifs <;> norm_num
  obtain ⟨st, h1, h2⟩ := exists_streams hp.1 (ridCount rid) (by show 1 * _ + 1 * _ ≤ _; omega) τ
  let St : Run p → Dealing p → ℕ → Deal.Streams p.M := fun _ d k => match d with
    | .inl _ => if k = 0 then st else 0
    | .inr _ => if k = 1 then st₁ else 0
  have hK : KeyTable (tableOf (L := L) St) r τ₁ := hst₁ St r fun _ => rfl
  have hS : SignTable (tableOf (L := L) St) rid τ := by
    refine ⟨fun k hk => tableOf_zero St r _ (if_neg hk), ?_⟩
    rw [show among (tableOf (L := L) St) rid.run (ridDealing rid) 0 = st from tableOf_streams hp St r _ (by norm_num) h1]
    exact h2
  refine ⟨tableOf St, (Circuit.groups LinearMap.id 1 (E k.2.2) τ).run.2, fun _ => rfl,
    fun b l => by rw [Subsingleton.elim b 0]; exact hτ l, fun O hO => ?_⟩
  obtain ⟨s₁, l₁, m₁⟩ := keys_from (O := O) (H := H) hp hC hM hO (h₁ sl hp.2.2.2.1 hd p.M p.h p.levels E) hK
  obtain ⟨s₂, l₂, e₂, b₂⟩ := batch_joined (O := O) (H := H) (pk := (k.2.2, image (E k.2.2) k.key)) hC (le_of_add_le_left hM) r
    ⟨1, ht'⟩ (s := s₁) (by rw [m₁.rest]; rfl) fun j => ⟨_, m₁.helper j, rfl⟩
  obtain ⟨s₃, l₃, e₃, b₃⟩ := sign_run (O := O) (H := H) (E := E) (sl := sl) (pk := (k.2.2, image (E k.2.2) k.key)) hp hC hO hS (fun a b h => Fin.ext (congrArg (fun n : Nonce p => n.val) h))
    (ends_sign offNode_ne hp.1 (E k.2.2) τ) b₂
  have e : s₃ = { s₁ with batches := s₃.batches, said := s₃.said } := by rw [e₃, e₂]
  refine ⟨s₃, l₁.trans (l₂.trans l₃), ?_, fun j => ?_, fun i => ?_, b₃⟩
  · rw [e, m₁.rest]; rfl
  · rw [e]; exact m₁.helper j
  · rw [e]; exact m₁.holder i
end GyreHelped.Engine.Witness
