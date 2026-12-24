import GyreHelped.Engine.Witness.RunSign
/-! # The honest signing batch of the ideal game, with the count of its processes

The path of `GyreHelped.Engine.Witness.RunSign` once more, which here also says that the helpers start one batch process each and
no other. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Polynomial GyreHelped.Engine GyreHelped.Engine.Witness
open Gyre.Circuit (KeyDraw)

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}
variable {rid : Rid p} {τ : ℕ → Fin p.κ → Fq} {pk : Rho × Vec 6 Fq}
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows

theorem sign_run_len (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hO : ∀ z, O (.coin z) = offNode) (hω : SignTable ω rid τ)
    (hi : Injective rid.nonces) {outs : Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq)}
    (hτ : Ends offNode (signLanes p rid.task.val (E pk.1) τ) outs) {s : State p L}
    (hs : ∀ j, s.batches[(rid.nonces j).val]? = some (signBase rid pk j)) :
    ∃ s', Leads O H E sl ω s s' ∧ s' = { s with batches := s'.batches, said := s'.said } ∧ s'.batches.length = s.batches.length ∧ ∀ j, ∃ R,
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
  refine ⟨s', h.1, h.2.1.1, h.2.1.2.1, fun j => ⟨R' j, (b₃ j).1, ?_⟩⟩
  refine (signAt_good (E := E) (pk := pk) hC hω (b₃ j).2.1.1 (b₃ j).2.1.2).trans ?_
  rw [(b₃ j).2.2, hpass]; rfl

theorem batch_joined_len (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) {s : State p L} (hs : s.batches = [])
    (hk : ∀ j, ∃ o, helperKey E sl ω s j r = some o ∧ (o.rho, o.t) = pk) :
    ∃ s', Leads O H E sl ω s s' ∧ s' = { s with batches := s'.batches } ∧ s'.batches.length = p.M ∧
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
  obtain ⟨s', h1, ⟨h2, hl, -⟩, h3⟩ := leads_all (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (fun s' => s' = { s with batches := s'.batches } ∧ s'.batches.length = p.M ∧ ∀ j : Fin p.M, s'.batches[j.val]? = some (Proc.start (.inl j) r t pk) ∨
      s'.batches[j.val]? = some (signBase (firstRid hM r t) pk j))
    (fun (j : Fin p.M) s' => s'.batches[j.val]? = some (signBase (firstRid hM r t) pk j))
    (fun j s' ⟨a1, a0, a2⟩ hq => by
      have hx := (a2 j).resolve_right hq
      have hlt := (List.getElem?_eq_some_iff.1 hx).1
      have other (i : Fin p.M) (h : i ≠ j) : (s'.batches.set j.val (signBase (firstRid hM r t) pk j))[i.val]? = s'.batches[i.val]? :=
        List.getElem?_set_ne fun e => h (Fin.ext e.symm)
      refine ⟨{ s' with batches := s'.batches.set j.val (signBase (firstRid hM r t) pk j) },
        .one (.join j.val (firstRid hM r t).nonces) (r := []) ?_, ⟨by rw [a1], by simpa using a0, fun i => ?_⟩, List.getElem?_set_self hlt,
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
    (s := { s with batches := (List.finRange p.M).map fun j => Proc.start (.inl j) r t pk }) ⟨rfl, by simp, fun j => .inl (by simp)⟩
  exact ⟨s', (h0 _ (by simp)).trans h1, h2, hl, h3⟩

theorem batch_made_len (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) (t : TaskNo p)
    (ht : t.val = 1) (k : KeyDraw) (δ : Circuit.Draw) :
    ∃ (ω : Table p L) (outs : Fin t.val → Circuit.Out p.κ (Fin p.κ → Fq)), (∀ i, ω.key r i = 0) ∧
      (∀ b l, (outs b).void l = false ∧ (outs b).lane l = δ.lane (E k.2.2) fun c => (outs b).d c l) ∧
      ∀ O : Fix p L, (∀ z, O (.coin z) = offNode) →
        ∃ s, Leads O H E sl ω State.empty s ∧ BatchMade E sl ω (firstRid (le_of_add_le_left hM) r t) k outs s ∧ s.batches.length = p.M := by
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
  obtain ⟨s₂, l₂, e₂, n₂, b₂⟩ := batch_joined_len (O := O) (H := H) (pk := (k.2.2, image (E k.2.2) k.key)) hC (le_of_add_le_left hM) r
    ⟨1, ht'⟩ (s := s₁) (by rw [m₁.rest]; rfl) fun j => ⟨_, m₁.helper j, rfl⟩
  obtain ⟨s₃, l₃, e₃, n₃, b₃⟩ := sign_run_len (O := O) (H := H) (E := E) (sl := sl) (pk := (k.2.2, image (E k.2.2) k.key)) hp hC hO hS (fun a b h => Fin.ext (congrArg (fun n : Nonce p => n.val) h))
    (ends_sign offNode_ne hp.1 (E k.2.2) τ) b₂
  have e : s₃ = { s₁ with batches := s₃.batches, said := s₃.said } := by rw [e₃, e₂]
  refine ⟨s₃, l₁.trans (l₂.trans l₃), ⟨?_, fun j => ?_, fun i => ?_, b₃⟩, n₃.trans n₂⟩
  · rw [e, m₁.rest]; rfl
  · rw [e]; exact m₁.helper j
  · rw [e]; exact m₁.holder i
end GyreHelped.Links.Witness
