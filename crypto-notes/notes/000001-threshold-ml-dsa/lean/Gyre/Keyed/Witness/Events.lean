import Gyre.Keyed.Witness.Group
/-! # The events of a batch, for all honest members -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {z : Seeds p.N π} {g : (x : In p π) → x.Out}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The frame of the run: the members `L` at places `n`, their processes, and their places on each transcript. -/
structure Frame (L : List (Party p)) (n : Party p → ℕ) (base : Party p → Proc p π) (D : Finset (Party p)) (h : Party p → Option (Head p π))
    (M : Members p × (Party p → π.kem.EK)) (job : Job p π) (plc : Party p → List (Event p) → Plan Fq × Bool) : Prop where
  nd : L.Nodup
  hon : ∀ i, (M.1 i).isSome → i ∉ p.C
  ni : ∀ i ∈ L, ∀ j ∈ L, n i = n j → i = j
  mem : ∀ j ∈ L, (base j).members = some M
  job : ∀ j ∈ L, (base j).job = job
  party : ∀ j ∈ L, (base j).party = j
  live : ∀ j ∈ L, (base j).halted = false
  place : ∀ j ∈ L, ∀ U s sd, place Γ H E s { base j with script := some ⟨D, h, U⟩, said := sd } = plc j U
variable {L : List (Party p)} {n : Party p → ℕ} {base : Party p → Proc p π} {D : Finset (Party p)} {h : Party p → Option (Head p π)}
  {M : Members p × (Party p → π.kem.EK)} {job : Job p π} {plc : Party p → List (Event p) → Plan Fq × Bool}
variable (F : Frame (Γ := Γ) (H := H) (E := E) L n base D h M job plc)
include F
omit F in
theorem flat_nil {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by induction l <;> simp_all
theorem Frame.ready {s : State p π} {j} (hj : j ∈ L) {U sd} (e : s.procs[n j]? = some { base j with script := some ⟨D, h, U⟩, said := sd }) :
    Ready s (n j) { base j with script := some ⟨D, h, U⟩, said := sd } M ⟨D, h, U⟩ := ⟨e, F.mem j hj, rfl, F.live j hj⟩
theorem ev_sums {U S s} (hs : Sh L n base D h U S s) (o : List Fq) (hp : ∀ j ∈ L, ∃ v k b, plc j U = (.sum v k, b) ∧ o.length = v.length) :
    Ends z g (fun s' => Sh L n base D h (U ++ [.sums o]) (fun j x => ∃ sd, S j sd ∧ x = sd) s' ∧ s'.disk = s.disk)
      (run enc Γ H E (L.map fun j => .sums (n j) o) s) := by
  refine Path.imp (group F.nd F.ni (fun j => .sums (n j) o) (fun _ sd => sd) (fun _ => []) (fun j hj s sd e _ => ?_) hs)
    fun s' ⟨a, b, _⟩ => ⟨a, by rw [b, flat_nil, List.append_nil]⟩
  obtain ⟨v, k, b, e1, e2⟩ := hp j hj
  exact Path.imp (step_sums (F.ready hj e) (by rw [F.place j hj]; exact e1) o e2) fun r e => by rw [e]; exact ⟨rfl, by simp⟩
theorem ev_coin {U S s} (hs : Sh L n base D h U S s) (hp : ∀ j ∈ L, ∃ k b, plc j U = (.coin k, b)) :
    Ends z g (fun s' => Sh L n base D h (U ++ [.coin (g (.coin (job, M.1) ⟨D, h, U⟩))]) (fun j x => ∃ sd, S j sd ∧ x = sd) s' ∧
      s'.disk = s.disk) (run enc Γ H E (L.map fun j => .coin (n j)) s) := by
  refine Path.imp (group F.nd F.ni (fun j => .coin (n j)) (fun _ sd => sd) (fun _ => []) (fun j hj s sd e _ => ?_) hs)
    fun s' ⟨a, b, _⟩ => ⟨a, by rw [b, flat_nil, List.append_nil]⟩
  obtain ⟨k, b, e1⟩ := hp j hj
  exact Path.imp (step_coin (F.ready hj e) (by rw [F.place j hj]; exact e1)) fun r e => by
    rw [e]; exact ⟨by rw [← F.job j hj]; rfl, by simp⟩
theorem ev_message {U S s} (hs : Sh L n base D h U S s) (m : Bytes) (hp : ∀ j ∈ L, ∃ k b, plc j U = (.ask k, b)) :
    Ends z g (fun s' => Sh L n base D h (U ++ [.message m]) (fun j x => ∃ sd, S j sd ∧ x = sd) s' ∧ s'.disk = s.disk)
      (run enc Γ H E (L.map fun j => .message (n j) m) s) := by
  refine Path.imp (group F.nd F.ni (fun j => .message (n j) m) (fun _ sd => sd) (fun _ => []) (fun j hj s sd e _ => ?_) hs)
    fun s' ⟨a, b, _⟩ => ⟨a, by rw [b, flat_nil, List.append_nil]⟩
  obtain ⟨k, b, e1⟩ := hp j hj
  exact Path.imp (step_message (F.ready hj e) (by rw [F.place j hj]; exact e1) m) fun r e => by rw [e]; exact ⟨rfl, by simp⟩
theorem ev_echo {U S s} (hs : Sh L n base D h U S s) (σ : π.sig.Sig) (hT : p.T ≤ #(univ.filter fun i => (M.1 i).isSome))
    (hp : ∀ j ∈ L, ∃ k b, plc j U = (.echo k, b)) :
    Ends z g (fun s' => Sh L n base D h (U ++ [.echoed]) (fun j x => ∃ sd, S j sd ∧ x = .vouch ⟨D, h, U⟩ :: sd) s' ∧ s'.disk = s.disk)
      (run enc Γ H E ((L.map fun j => .vouch (n j)) ++ L.map fun j => .pass (n j) (sigs M.1 σ)) s) := by
  refine ends_run_append (group (U' := U) F.nd F.ni (fun j => .vouch (n j)) (fun _ sd => .vouch ⟨D, h, U⟩ :: sd) (fun _ => [])
    (fun j hj s sd e _ => ?_) hs) fun s₁ ⟨a, b, _⟩ => Path.imp (group (U' := U ++ [.echoed]) F.nd F.ni (fun j => .pass (n j) (sigs M.1 σ)) (fun _ sd => sd) (fun _ => [])
      (fun j hj s sd e hS => ?_) a) fun s' ⟨a', b', _⟩ => ⟨fun j hj => ?_, by rw [b', b, flat_nil]; simp⟩
  · obtain ⟨k, b, e1⟩ := hp j hj
    exact Path.imp (step_vouch (F.ready hj e) (by rw [F.place j hj]; exact e1)) fun r e => by rw [e]; exact ⟨rfl, by simp⟩
  · obtain ⟨k, b, e1⟩ := hp j hj
    obtain ⟨sd₀, -, rfl⟩ := hS
    exact Path.imp (step_pass (F.ready hj e) (by rw [F.place j hj]; exact e1) F.hon σ (.head _) hT) fun r e => by rw [e]; exact ⟨rfl, by simp⟩
  · obtain ⟨sd, e, x, ⟨sd₀, h0, rfl⟩, rfl⟩ := a' j hj
    exact ⟨_, e, sd₀, h0, rfl⟩
theorem ev_show {U S s} (hs : Sh L n base D h U S s) (σ : π.sig.Sig) (hT : 2 * p.f + 1 ≤ #(univ.filter fun i => (M.1 i).isSome))
    (P : List (Engine.Poly p)) (k : Party p → List Fq → Plan Fq)
    (hp : ∀ j ∈ L, ∃ note b, plc j U = (.show (P.map (·.at j)) note (k j), b)) :
    Ends z g (fun s' => Sh L n base D h (U ++ [.shown (P.map (· 0))])
        (fun j x => ∃ sd, S j sd ∧ x = .shares ⟨D, h, U⟩ (P.map (·.at j)) :: sd) s' ∧
      s'.disk = s.disk ++ L.flatMap fun j => match k j (P.map (· 0)) with
        | .store rho t s1 => [(j, ⟨M.1, (⟨D, h, U⟩ : Script p π).push (.shown (P.map (· 0))), rho, t⟩, s1)] | _ => [])
      (run enc Γ H E ((L.map fun j => .release (n j)) ++ L.map fun j => .take (n j) P (sigs M.1 σ)) s) := by
  refine ends_run_append (group (U' := U) F.nd F.ni (fun j => .release (n j)) (fun j sd => .shares ⟨D, h, U⟩ (P.map (·.at j)) :: sd)
    (fun _ => []) (fun j hj s sd e _ => ?_) hs) fun s₁ ⟨a, b, _⟩ => Path.imp (group (U' := U ++ [.shown (P.map (· 0))]) F.nd F.ni
      (fun j => .take (n j) P (sigs M.1 σ)) (fun _ sd => sd) (fun j => match k j (P.map (· 0)) with
        | .store rho t s1 => [(j, ⟨M.1, (⟨D, h, U⟩ : Script p π).push (.shown (P.map (· 0))), rho, t⟩, s1)] | _ => [])
        (fun j hj s sd e hS => ?_) a)
      fun s' ⟨a', b', _⟩ => ⟨fun j hj => ?_, by rw [b', b, flat_nil]; simp⟩
  · obtain ⟨note, b, e1⟩ := hp j hj
    exact Path.imp (step_release (F.ready hj e) (by rw [F.place j hj]; exact e1)) fun r ⟨e2, e3⟩ => ⟨e2, by rw [e3]; simp⟩
  · obtain ⟨note, b, e1⟩ := hp j hj
    obtain ⟨sd₀, -, rfl⟩ := hS
    refine Path.imp (step_take (k := k j) (v := P.map (·.at j)) (note := note) (b := b) (F.ready hj e) (by rw [F.place j hj]; exact e1) F.hon σ P (by simp)
      (by rw [show ({ base j with script := some ⟨D, h, U⟩, said := _ } : Proc p π).party = j from F.party j hj]; exact .head _) hT)
      fun r ⟨e2, e3⟩ => ⟨e2, ?_⟩
    rw [e3, show ({ base j with script := some ⟨D, h, U⟩, said := _ } : Proc p π).party = j from F.party j hj]
    rfl
  · obtain ⟨sd, e, x, ⟨sd₀, h0, rfl⟩, rfl⟩ := a' j hj
    exact ⟨_, e, sd₀, h0, rfl⟩
end Gyre.Keyed.Witness

