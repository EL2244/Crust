import GyreHelped.Engine.Witness.Relay.Local
import GyreHelped.Engine.Witness.Relay.Twin
import GyreHelped.Engine.Witness.Relay.Flow
/-! # The relay of a signing batch

After a key generation, the relay starts a batch of one group at each honest helper, gives each the list of nonces, and takes all
helpers to the pass, where each holds its points of polynomials whose lanes are the outputs of the circuit in the clear
(`batch_must`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L}

/-! ## Numbers of processes -/

theorem rank_zero {m : ℕ} (X : Finset (Fin m)) : rank X 0 = 0 := by simp [rank]
theorem rank_succ {m : ℕ} (X : Finset (Fin m)) (j : Fin m) : rank X (j.val + 1) = rank X j.val + if j ∈ X then 0 else 1 := by
  unfold rank
  split_ifs with h
  · refine congrArg card (filter_congr fun i _ => and_congr_right fun hi => ?_)
    have : i.val ≠ j.val := fun e => hi (Fin.ext e ▸ h)
    omega
  · rw [← card_insert_of_notMem (a := j) (by simp)]
    refine congrArg card (Finset.ext fun i => ?_)
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases e : i = j
      · exact .inl e
      · exact .inr ⟨h1, by have : i.val ≠ j.val := fun e' => e (Fin.ext e'); omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h1, by omega⟩
theorem rank_mono {m : ℕ} (X : Finset (Fin m)) {a b : ℕ} (h : a ≤ b) : rank X a ≤ rank X b :=
  card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨hi.1, by omega⟩
theorem rank_lt {m : ℕ} {X : Finset (Fin m)} {i : Fin m} (hi : i ∉ X) {n : ℕ} (h : i.val < n) : rank X i.val < rank X n := by
  have := rank_mono X (show i.val + 1 ≤ n from h)
  rw [rank_succ, if_neg hi] at this
  omega
theorem rank_lt_card {m : ℕ} {X : Finset (Fin m)} {i : Fin m} (hi : i ∉ X) : rank X i.val < m :=
  (rank_lt hi i.2).trans_le ((card_le_univ _).trans (Fintype.card_fin m).le)
theorem rank_inj {m : ℕ} {X : Finset (Fin m)} {i j : Fin m} (hi : i ∉ X) (hj : j ∉ X) (h : rank X i.val = rank X j.val) : i = j := by
  rcases lt_trichotomy i.val j.val with e | e | e
  · exact absurd h (rank_lt hi e).ne
  · exact Fin.ext e
  · exact absurd h (rank_lt hj e).ne'
theorem Own.nonce_val {n : ℕ} (h : n < p.procs) : (w.nonce (some n)).val = n := by simp [Own.nonce, h]

theorem relayRid_val (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) {j : Fin p.M} (hj : j ∉ p.Ch) :
    ((relayRid w r t).nonces j).val = rank p.Ch j.val := by
  simp only [relayRid, if_neg hj]; exact Own.nonce_val ((rank_lt_card hj).trans_le hM)
theorem relayRid_inj (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) (i j : Fin p.M) (hi : i ∉ p.Ch) (hj : j ∉ p.Ch)
    (h : (relayRid w r t).nonces i = (relayRid w r t).nonces j) : i = j :=
  rank_inj hi hj (by rw [← relayRid_val (w := w) hM r t hi, h, relayRid_val hM r t hj])

/-! ## The batch -/

variable (E w ω) in
/-- The relay of the batch `rid` has ended from the state `s₀`: only batch processes and the log have changed, and each helper's
process has passed with its points of polynomials whose lanes are the outputs `out`; the coordinator holds the public part of group 0. -/
structure BatchDone (rid : Rid p) (h0 : 0 < rid.task.val) (pk : Rho × Vec 6 Fq) (out : Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq))
    (s₀ : State p L) (B : Rid p × Pub p × (Fin p.M → Proc p p.κ)) (s : State p L) : Prop where
  rid_eq : B.1 = rid
  pub : B.2.1 = fun l => ((out ⟨0, h0⟩).void l, Bare.lowD fun c => (out ⟨0, h0⟩).d c l)
  rest : s = { s₀ with batches := s.batches, said := s.said }
  passed : ∃ (o : Fin rid.task.val → Circuit.Out p.κ Fq[X]) (D : Desk p p.κ), OutsFor p.D₀ out o ∧
    B.2.2 = (signCrew (L := L) rid pk).proc w D ∧ ∀ j, (j ∉ p.Ch → s.batches[(rid.nonces j).val]? = some ((signCrew (L := L) rid pk).proc w D j)) ∧
      ((signCrew rid pk).proc w D j).signAt E (w.tab ω (.inl j)) D.V = .pass fun b => (o b).map (evalAt (helperPt j))

attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch

theorem signAt_proc (rid : Rid p) (pk : Rho × Vec 6 Fq) (D : Desk p p.κ) (j : Fin p.M) (ω : Table p L) :
    ((signCrew rid pk).proc w D j).signAt E ω D.V = (signOn (pubAt j) rid.task (E pk.1)
      (((signCrew rid pk).proc w D j).held ω (ridDealing rid) D.V 0).1
      (((signCrew rid pk).proc w D j).held ω (ridDealing rid) D.V 1).1).run D.V := rfl
theorem twin_start (t : TaskNo p) (A : Mat) (τP : ℕ → ℕ → Fq[X]) (j : Fin p.M) (τ : ℕ → ℕ → Fq) :
    Twin (fun k m => ∀ u < m, (evalAt (helperPt j) ∘ τP k) u = τ k u) 0
      ((signOn (lanePoly p.κ) t A (τP 0) (τP 1)).map (evalAt (helperPt j)) fun o b => (o b).map (evalAt (helperPt j)))
      ((signOn (pubAt j) t A (τ 0) (τ 1)).run (Desk.empty : Desk p p.κ).V) (Desk.empty : Desk p p.κ).gs.length none 0 := by
  rw [signOn_map Check.natural Circuit.natural, show (Desk.empty : Desk p p.κ).V = [] from rfl, Plan.run_nil,
    evalAt_comp_lanePoly_helper, show (Desk.empty : Desk p p.κ).gs.length = 0 from rfl]
  exact twin_sign (pubAt j) t A (fun k => evalAt (helperPt j) ∘ τP k) τ _ fun _ _ h => h

theorem drive_sign (hp : p.Ok) (hO : ∀ z, Off (O (.coin z))) {rid : Rid p} (ht : rid.task.val = 1)
    (hi : ∀ i j, i ∉ p.Ch → j ∉ p.Ch → rid.nonces i = rid.nonces j → i = j) (pk : Rho × Vec 6 Fq) {s : State p L}
    (hs : ∀ j, j ∉ p.Ch → s.batches[(rid.nonces j).val]? = some (signBase rid pk j)) :
    Must O H E sl ω ((signCrew rid pk).drive E sl w (signOn (0 : _ →ₗ[Fq] Unit) rid.task (E pk.1) 0 0) Desk.empty) s fun y s' =>
      ∃ o, OutsFor p.D₀ (Circuit.groups LinearMap.id rid.task.val (E pk.1) (w.lanes ω p.κ rid.run (ridDealing rid) 0)).run.2 o ∧
        y.1 = some (fun b => (o b).map fun _ => ()) ∧ s' = { s with batches := s'.batches, said := s'.said } ∧
        ∀ j, (j ∉ p.Ch → s'.batches[(rid.nonces j).val]? = some ((signCrew (L := L) rid pk).proc w y.2 j)) ∧
          ((signCrew rid pk).proc w y.2 j).signAt E (w.tab ω (.inl j)) y.2.V = .pass fun b => (o b).map (evalAt (helperPt j)) := by
  have hb (j : Fin p.M) : ((signCrew (L := L) rid pk).base j).party = .inl j ∧ ((signCrew (L := L) rid pk).base j).run =
    (signCrew (L := L) rid pk).run := ⟨rfl, rfl⟩
  let τP (k : ℕ) : ℕ → Fq[X] := w.tape ω p.κ rid.run (ridDealing rid) k
  rw [← skeleton_sign rid.task (E pk.1) (τP 0) (τP 1)]
  refine (Seats.drive (H := H) (signSteps (E := E) (sl := sl) (w := w) hi pk) hp hO
    (fun j (τ : ℕ → ℕ → Fq) => signOn (pubAt j) rid.task (E pk.1) (τ 0) (τ 1))
    (fun j τ k m => ∀ u < m, (evalAt (helperPt j) ∘ τP k) u = τ k u)
    (fun j D k => (((signCrew rid pk).proc w D j).held (w.tab ω (.inl j)) (ridDealing rid) D.V k).1) 0
    (fun k c => Sum.elim (fun i b => Deal.sent ⟨p.M, p.h, p.κ⟩ c (w.among ω rid.run (ridDealing rid) k) i b) fun _ _ => [])
    (fun j (o : Fin rid.task.val → Circuit.Out p.κ Fq[X]) b => (o b).map (evalAt (helperPt j))) _
    (fun D j => (signSeats_node rid pk D j).trans (signAt_proc rid pk D j _)) (fun D j hD k hk u hu => ?_)
    (fun D c hD => ?_) (fun D hD k hk _ x hx => ?_) _
    (flow_sign hp rid.task ht (E pk.1) (τP 0) (τP 1) (tapePoly_natDegree (g := ⟨p.M, p.h, p.κ⟩) hp.1 _)
      (tapePoly_natDegree (g := ⟨p.M, p.h, p.κ⟩) hp.1 _)) Desk.empty s none 0 hs
    ⟨⟨rfl, le_rfl, by simp [Desk.empty]⟩, fun _ => rfl, by simp, by simp⟩ ⟨fun _ => trivial, by simp [Desk.empty]⟩
    fun j τ _ => twin_start rid.task (E pk.1) τP j τ).mono fun y s' ⟨o, h1, h2, h3, h4, _, _, h5⟩ =>
      ⟨o, h1, h2, h3.1, fun j => ⟨h4 j, (signSeats_node rid pk _ j).symm.trans (h5 j)⟩⟩
  · exact (proc_tape hb hk (hk.trans_le hD.2.1) (fun i j => congrFun (congrFun (hD.2.2 k hk) (.inl i)) j) (hD.1 ▸ hk) hp.1 j hu).symm
  · funext a b
    rcases a with i | i
    · have e : ((signCrew (L := L) rid pk).proc w D i).dealNamed.length = D.cs.length := by simp [Crew.proc]
      have := proc_sent (w := w) (ω := ω) hb D c i b
      simp only [signSeats, Sum.elim_inl, e]
      exact this
    · rfl
  · exact proc_covers hb hk (hk.trans_le hD.2.1) (fun i j => congrFun (congrFun (hD.2.2 k hk) (.inl i)) j) (hD.1 ▸ hk) hp.1 hx

/-- The honest helpers start. -/
theorem starts_must (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) {pk : Rho × Vec 6 Fq} {s : State p L} (hs : s.batches = [])
    (hk : ∀ j, j ∉ p.Ch → ∃ o, helperKey E sl ω s j r = some o ∧ (o.rho, o.t) = pk) :
    Must O H E sl ω (each p.M fun j => if j ∈ p.Ch then pure none else move (.start j r t)) s fun ns s₁ =>
      s₁ = { s with batches := s₁.batches } ∧ ∀ j, ns j = (if j ∈ p.Ch then none else some (rank p.Ch j.val)) ∧
        (j ∉ p.Ch → s₁.batches[rank p.Ch j.val]? = some (Proc.start (.inl j) r t pk)) := by
  refine (must_each (fun m s₁ => s₁ = { s with batches := s₁.batches } ∧ s₁.batches.length = rank p.Ch m)
    (fun j a s₁ => a = (if j ∈ p.Ch then none else some (rank p.Ch j.val)) ∧
      (j ∉ p.Ch → s₁.batches[rank p.Ch j.val]? = some (Proc.start (.inl j) r t pk)))
    (fun i s₁ ⟨a1, a2⟩ => ?_) ⟨rfl, by rw [hs, rank_zero]; rfl⟩).mono fun ns s₁ ⟨⟨e₁, _⟩, b₁⟩ => ⟨e₁, b₁⟩
  by_cases hi : i ∈ p.Ch
  · simp only [if_pos hi]
    exact ⟨⟨a1, by rw [rank_succ, if_pos hi]; exact a2⟩, ⟨rfl, fun h => (h hi).elim⟩, fun _ _ _ h => h⟩
  · simp only [if_neg hi]
    obtain ⟨o, ho, e⟩ := hk i hi
    have ho' : helperKey E sl ω s₁ i r = some o := by rw [a1]; exact ho
    have hlt : rank p.Ch i.val < p.procs := (rank_lt_card hi).trans_le hM
    rw [must_move]
    simp only [answer, answerWith, ho', hi, a2, hlt, not_false_eq_true, and_self, if_true, e]
    refine ⟨⟨by rw [a1], by simp [a2, rank_succ, hi]⟩, ⟨rfl, fun _ => by rw [← a2]; exact List.getElem?_concat_length⟩,
      fun j hj b h => ⟨h.1, fun hc => ?_⟩⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 (h.2 hc)).1).trans (h.2 hc)

/-- **The relay of a batch ends.** -/
theorem batch_must (hp : p.Ok) (hM : p.M ≤ p.procs) (hO : ∀ z, Off (O (.coin z))) (r : Run p) {t : TaskNo p} (ht : t.val = 1)
    {pk : Rho × Vec 6 Fq} {s : State p L} (hs : s.batches = [])
    (hk : ∀ j, j ∉ p.Ch → ∃ o, helperKey E sl ω s j r = some o ∧ (o.rho, o.t) = pk) :
    Must O H E sl ω (relayBatch E sl w r t pk) s (BatchDone E w ω (relayRid w r t) (show 0 < t.val by omega) pk
      (Circuit.groups LinearMap.id t.val (E pk.1) (w.lanes ω p.κ r (ridDealing (relayRid w r t)) 0)).run.2 s) := by
  have hv := fun j hj => relayRid_val (w := w) hM r t (j := j) hj
  refine (starts_must hM r t hs hk).bind fun ns s₁ ⟨e₁, b₁⟩ => ?_
  obtain rfl : ns = fun j => if j ∈ p.Ch then none else some (rank p.Ch j.val) := funext fun j => (b₁ j).1
  let rid := relayRid w r t
  refine (must_each (fun m s₂ => s₂ = { s₁ with batches := s₂.batches } ∧
      ∀ j : Fin p.M, j ∉ p.Ch → m ≤ j.val → s₂.batches[rank p.Ch j.val]? = some (Proc.start (.inl j) r t pk))
    (fun j _ s₂ => j ∉ p.Ch → s₂.batches[rank p.Ch j.val]? = some (signBase rid pk j))
    (fun i s₂ ⟨a1, a2⟩ => ?_) ⟨rfl, fun j hj _ => (b₁ j).2 hj⟩).bind fun _ s₂ ⟨⟨e₂, _⟩, b₂⟩ => ?_
  · by_cases hi : i ∈ p.Ch
    · simp only [if_pos hi]
      exact ⟨⟨a1, fun j hj hm => a2 j hj (by omega)⟩, fun h => (h hi).elim, fun _ _ _ h => h⟩
    · simp only [if_neg hi]
      have hx := a2 i hi le_rfl
      have other (j : Fin p.M) (hj : j ∉ p.Ch) (h : j ≠ i) : (s₂.batches.set (rank p.Ch i.val) (signBase rid pk i))[rank p.Ch j.val]? =
          s₂.batches[rank p.Ch j.val]? := List.getElem?_set_ne fun e => h (rank_inj hi hj e).symm
      show Goes O (answer H E sl ω (.join (rid.nonces i).val rid.nonces) s₂) _
      rw [hv i hi]
      simp only [answer, answerWith, hx]
      rw [if_pos ⟨rfl, i, rfl, hv i hi⟩]
      exact ⟨⟨by rw [a1], fun j hj hm => (other j hj (by rintro rfl; omega)).trans (a2 j hj (by omega))⟩,
        fun _ => List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1,
        fun j hj _ h hc => (other j hc hj.ne).trans (h hc)⟩
  refine (drive_sign (rid := rid) hp hO ht (relayRid_inj hM r t) pk fun j hj => by rw [hv j hj]; exact b₂ j hj).bind
    fun y s₃ ⟨o, h1, h2, h3, h4⟩ => ⟨rfl, ?_, by rw [h3, e₂, e₁], o, y.2, h1, rfl, h4⟩
  have h0 : 0 < t.val := by omega
  erw [h2, ← h1.1]
  simp only [Option.bind_some, dif_pos h0]
  rfl
end GyreHelped.Engine.Witness
