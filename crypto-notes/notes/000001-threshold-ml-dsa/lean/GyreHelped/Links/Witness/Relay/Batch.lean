import GyreHelped.Links.Witness.Relay.Key
/-! # The relay of a signing batch on real links

After key generation the helpers start a batch, join the list of their nonces and pass the batch, each with its points of polynomials
whose lanes are the outputs of the circuit in the clear. So the parties stand ready for the hand-off (`relay_runs`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels Polynomial GyreHelped.Engine
open Finset hiding image
open GyreHelped.Engine.Witness (Desk formsP KeptFor OutsFor DrawsKey relayRid ridDealing clearOut rank)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p} {t : TaskNo p}
  {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {keys : Party p → κ.EK} {w : Engine.Witness.Own p L}

/-- The helpers start a batch and join the list of their nonces. -/
theorem start_runs (hM : p.M ≤ cap) {s : State p L} {B : Wires p L κ} {kid pk} (ht : ∀ j, C.Tied σ r B (.inl j)) (hs : s.batches = [])
    (hk : ∀ j, ∃ o, s.helperKey E sl j r = some (kid, o) ∧ (o.rho, o.t) = pk) :
    let ν (j : Fin p.M) := C.nonce r (.inl j) (.inl t)
    let rid := C.digest (.batch kid t ν)
    ∃ bs, Runs C B cap H E sl (startBatch r t kid) s (Fin.val, rid) { s with batches := bs } ∧
      ∀ j : Fin p.M, bs[j.val]? = some ⟨.start (.inl j) r t pk, 0, 0, ν j, some rid, some kid, rid, []⟩ := by
  intro ν rid
  let x (j : Fin p.M) : Proc p L p.κ := ⟨.start (.inl j) r t pk, 0, 0, ν j, none, some kid, 0, []⟩
  obtain ⟨s₁, d₁, e₁, n₁, a₁⟩ := runs_each (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (f := fun j => play (.start j r t))
    (v := fun j => some (j.val, ν j)) (fun m s' => s' = { s with batches := s'.batches } ∧ s'.batches.length = m ∧
      ∀ j : Fin p.M, j.val < m → s'.batches[j.val]? = some (x j)) (fun j s' ⟨b1, b2, b3⟩ => by
      obtain ⟨o, h1, h2⟩ := hk j
      have h1' : s'.helperKey E sl j r = some (kid, o) := by rw [b1]; exact h1
      refine ⟨{ s' with batches := s'.batches ++ [x j] }, ?_, by rw [b1], by simp [b2], fun i hi => ?_⟩
      · unfold Runs; rw [run_play]
        simp only [step, answerWith, h1', if_pos (show s'.batches.length < cap by omega)]
        erw [exec_bind, run_nonce (ht j), exec_bind, run_signal]
        rw [h2, b2]; rfl
      · by_cases q : i.val < j.val
        · exact (List.getElem?_append_left (by omega)).trans (b3 i q)
        · obtain rfl : i = j := Fin.ext (by omega)
          rw [← b2]; exact List.getElem?_concat_length) (s := s) ⟨rfl, by rw [hs]; rfl, by simp⟩
  obtain ⟨s₂, d₂, e₂, a₂⟩ := runs_each (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl) (f := fun j : Fin p.M => play (.join j.val ν))
    (v := fun _ => ()) (fun m s' => s' = { s with batches := s'.batches } ∧
      ∀ j : Fin p.M, s'.batches[j.val]? = some (if j.val < m then { x j with rid := some rid, dg := rid } else x j)) (fun j s' ⟨b1, b2⟩ => by
      have hx := (b2 j).trans (congrArg some (if_neg (lt_irrefl _)))
      refine ⟨{ s' with batches := s'.batches.set j.val { x j with rid := some rid, dg := rid } }, ?_, by rw [b1], fun i => ?_⟩
      · unfold Runs; rw [run_play]
        simp only [step, answerWith, hx]
        erw [if_pos ⟨rfl, j, rfl, rfl⟩]
        rfl
      · by_cases q : i = j
        · subst q; rw [if_pos (Nat.lt_succ_self _)]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1
        · have : i.val ≠ j.val := fun e => q (Fin.ext e)
          exact (List.getElem?_set_ne this.symm).trans ((b2 i).trans (congrArg some (if_congr (by omega) rfl rfl))))
    (s := s₁) ⟨e₁, fun j => a₁ j j.2⟩
  exact ⟨s₂.batches, d₁.bind (d₂.bind (e₂ ▸ rfl)), fun j => (a₂ j).trans (congrArg some (if_pos j.2))⟩

theorem rank_empty {m : ℕ} (j : Fin m) : rank (∅ : Finset (Fin m)) j.val = j.val := by
  have h (n : ℕ) (hn : n ≤ m) : rank (∅ : Finset (Fin m)) n = n := by
    induction n with
    | zero => exact Engine.Witness.rank_zero _
    | succ n ih => rw [Engine.Witness.rank_succ ∅ ⟨n, hn⟩, ih (by omega)]; simp
  exact h _ j.2.le

attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch drive relayKey startBatch in
/-- **The relay takes the parties to the hand-off.** -/
theorem relay_runs (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hS : 0 < S) (hm : C.Meets ⟨0, hS⟩ r) (hM : p.M + p.N ≤ cap) (hP : p.M ≤ p.procs)
    (hd : sl.d ≤ 32) (ht : t.val = 1) (h0 : 0 < t.val) (hN : Never C cap H E sl onNode (relay E sl r t keys) (.empty, .start)) :
    let y := exec (step C cap H E sl) (relay E sl r t keys) (.empty, .start)
    let ω := C.table ⟨0, hS⟩ r y.1.rid
    ∀ k, DrawsKey (w.lanes ω 1 r (.inr ()) 1) k → let out := clearOut w ω r t h0 (E k.2.2)
    y.1.pk = (k.2.2, image (E k.2.2) k.key) ∧ y.1.pub = (fun l => (out.void l, Bare.lowD fun c => out.d c l)) ∧ y.2.1.born = [r] ∧
      y.2.1.keyOf E r = ((k.2.2, E k.2.2), image (E k.2.2) k.key) ∧
      ∃ (o : Circuit.Out p.κ Fq[X]) (kept : Key.Held Fq[X] p.N L.ℓ sl.d) (f : Fq → Layer.KeyShare L p.N), OutsFor p.D₀ (fun _ : Fin 1 => out) (fun _ => o) ∧
        KeptFor sl E p.h k (w.key ω r) (formsP sl w ω r) kept ∧ Parts.Low (p.T - 1) f ∧
        f 0 = (modq k.key.1, fun i => Layer.sigma L (E k.2.2) k.key (w.key ω r i)) ∧
        Primed C ⟨0, hS⟩ r E sl y.1.kid y.1.rid (fun b => o.map (evalAt (helperPt b))) (fun b => kept.map (evalAt (helperPt b)))
          (fun i => f (helperPt i)) (k.2.2, image (E k.2.2) k.key) (ω.key r) y.2 := by
  intro y ω k hk out
  obtain ⟨kid, kept, f, ⟨s, B⟩, e, ho, hf, hf0, K⟩ := key_runs hp hC hS hm hM hP hd hk hN.split.1
  have pk : (kept.rho, kept.t) = (k.2.2, image (E k.2.2) k.key) := Prod.ext ho.rho ho.t
  rw [pk] at e
  obtain ⟨bs, d₁, a₁⟩ := start_runs (C := C) (t := t) (H := H) (le_of_add_le_left hM) (fun _ => K.tied _) (s := s) (by rw [show s = _ from K.rest]; rfl)
    fun j => ⟨_, K.helper j, pk⟩
  unfold relay at hN
  replace hN := hN.split.2
  rw [e] at hN
  replace hN := (d₁.after hN).split.1
  have run : y = _ := exec_bind (step C cap H E sl) (relayKey E sl r keys) _ _
  rw [e, exec_bind] at run
  erw [show exec _ _ _ = _ from d₁, exec_bind] at run
  have hr : y.1.rid = C.digest (.batch kid t fun j => C.nonce r (.inl j) (.inl t)) := congrArg (·.1.rid) run
  rw [← hr] at a₁ hN run
  let R := relayRid w r t
  have hv (j : Fin p.M) : (R.nonces j).val = j.val := (Engine.Witness.relayRid_val hP r t (by simp [hC.1])).trans (by rw [hC.1]; exact rank_empty j)
  let X := signRow C ⟨0, hS⟩ y.1.rid B cap H E sl w R (k.2.2, image (E k.2.2) k.key)
  have hX : X.Ok := signRow_ok hp hC hm (fun _ => K.tied _) (fun i j e => Fin.ext (by rw [← hv, ← hv, e])) _
  have pid : X.pid = fun j => .inl j.val := funext fun j => congrArg Sum.inl (hv j)
  obtain ⟨c, o, D, hc, hO, T⟩ := sign_trace (E := E) (w := w) (ω := ω) hp (fix_off C r y.1.rid) (rid := R) ht (k.2.2, image (E k.2.2) k.key)
  obtain ⟨G, kid', s', d, ⟨e', -⟩, sy, pass⟩ := hX.follows (R := .start y.1.rid) (kid := some kid) (s := { s with batches := bs })
    (fun o b => (o b).map fun _ => ()) (fun _ _ _ => rfl) T ⟨⟨rfl, le_rfl, rfl⟩, rfl, rfl, fun j => ⟨_, (congrArg (bs[·]?) (hv j)).trans (a₁ j),
      ⟨⟨[], [], rfl, rfl, rfl⟩, by simp [Engine.Proc.start], by simp [Engine.Proc.start]⟩, rfl, rfl, rfl, fun h => by cases h⟩,
      fun _ => trivial, by simp [Desk.empty]⟩ (by rw [hc, pid]; exact hN)
  rw [hc, pid] at d
  erw [show exec _ _ _ = _ from d] at run
  have e₁ : y.2 = ({ s with batches := s'.batches }, B) := by rw [run, show s' = _ from e']; rfl
  have e₀ : s = _ := K.rest
  refine ⟨by rw [run]; rfl, ?_, by rw [e₁, e₀], by rw [e₁, ← ho.t, ← ho.rho]; exact K.key, o ⟨0, h0⟩, kept, f,
    ⟨funext fun _ => congrFun hO.1 ⟨0, h0⟩, fun _ => hO.2 _⟩, ho, hf, hf0, ?_⟩
  · rw [run]
    simp only [exec_pure, Option.bind_some, dif_pos h0, Option.getD_some]
    erw [show out = _ from (congrFun hO.1 ⟨0, h0⟩).symm]
    rfl
  rw [show y.1.kid = kid by rw [run]; rfl, e₁]
  refine ⟨K.tied, by rw [e₀]; exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun b => ?_, K.helper, fun i => pk ▸ K.holder i, K.own⟩
  obtain ⟨x, hx, like⟩ := sy.procs b
  obtain ⟨dn, tn, key, blind, ν, made, rfl, pl⟩ := sign_like hC like sy.tidy
  exact ⟨_, (congrArg (s'.batches[·]?) (hv b)).symm.trans hx, rfl, rfl, rfl, h0, _, pl.trans (pass b), rfl⟩
end GyreHelped.Links.Witness
