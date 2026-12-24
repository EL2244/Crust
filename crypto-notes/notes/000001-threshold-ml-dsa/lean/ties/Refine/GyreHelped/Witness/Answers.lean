import Refine.GyreHelped.Witness.Paths
/-! # An honest holder answers all three rounds in the game on the code -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable {P : Setting} {O : Oracles} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {p : gyre_helped.key.Public}

variable [Wide] (hp : IsPublic p P) {j : Fin P.N} (hj : j ∉ C) {id : Name} {st : State P.N}
include hp hj
theorem two {msg : Bytes} (e : Fin 308 → Fq) (h : At O j id (.first msg) st) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ At O j id (.second msg e) r.2) (Host O P p C K key (.inr (.round2 j (request2 (id, e)))) st) := by
  obtain ⟨h0, ⟨y, a, rfl, hx⟩, r, hl, hr, m1, m2⟩ := h
  have pl : placeOf [r] a.id = 0 := hr ▸ placeOf0
  have e1 : read request2 (request2 (a.id, e)) = some (a.id, e) := read_enc fun _ e => Witness.request2_injective e
  have hm : Small (request2 (a.id, e)) := by
    simp only [Small, request2, List.length_append, Name.bytes_length, wire_length, List.length_ofFn]; norm_num
  simp only [Host, holders]
  refine (turn_all (k := (a.id, e, r, msg)) (s' := ⟨y, [], [(a, .second msg e)], 0⟩)
    (Q := fun s => s.failed = false ∧ ∃ r, s.logs = [r] ∧ r.id = a.id ∧ r.msg j = some msg ∧ r.e j = some e) hj (runs_two hp hx hm)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hl, pl, List.getElem?_cons_zero, m1]; rfl)
    (fun O' => by rw [round2_ok e1 (by rw [place0]; rfl), place0]; exact ⟨⟨_, rfl⟩, rfl⟩) ?_).mono ?_
  · refine All.then fun ⟨u, tab⟩ => .pure ⟨rfl, h0, { r with e := update r.e j (some e) }, ?_, hr, m1, update_self _ _ _⟩
    simp only [hl, pl]; rfl
  · rintro ⟨v, _⟩ ⟨w, st', x, ⟨q0, q1⟩, rfl, hx'⟩
    exact ⟨w, q0, ⟨y, a, rfl, by simpa only [update_self] using hx'⟩, q1⟩
theorem three' {msg : Bytes} {e : Fin 308 → Fq} (h : At O j id (.second msg e) st) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ r.2.failed = false) (Host O P p C K key (.inr (.round3 j (request3 (id, psi0, psi1)))) st) := by
  obtain ⟨h0, ⟨y, a, rfl, hx⟩, r, hl, hr, m1, m2⟩ := h
  have pl : placeOf [r] a.id = 0 := hr ▸ placeOf0
  have e1 : read request3 (request3 (a.id, psi0, psi1)) = some (a.id, psi0, psi1) := read_enc fun _ e => Witness.request3_injective e
  have hm : Small (request3 (a.id, psi0, psi1)) := by
    simp only [Small, request3, List.length_append, Name.bytes_length, wire_length, List.length_ofFn]; norm_num
  simp only [Host, holders]
  refine (turn_all (k := (a.id, (psi0, psi1), r, msg, e)) (s' := ⟨y, [], [], 0⟩)
    (Q := fun s => s.failed = false) hj (runs_three hp hx hm)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hl, pl, List.getElem?_cons_zero, m1, m2]; rfl)
    (fun O' => by rw [round3_ok e1 (by rw [place0]; rfl), place0]; exact ⟨⟨_, if_pos (passes _ _ _ _)⟩, rfl⟩) ?_).mono ?_
  · exact All.then fun g => All.then fun ⟨G, t⟩ => All.then fun ⟨u, tab⟩ => .pure ⟨rfl, h0⟩
  · rintro ⟨v, _⟩ ⟨w, st', x, q0, rfl, hx'⟩
    exact ⟨w, q0⟩
/-- A hand-off and three rounds of holder j: all are answered, and no call fails. -/
theorem answers {f : Fin P.N → sign.Signer} (hf : ∀ i, ∃ y : HolderKey P, y.me = i ∧ IsSigner O (f i) ⟨y, [], [], 0⟩) {S : List (Fin P.N)}
    (hS : S.Nodup ∧ S.length = P.T) (mem : j ∈ S) (d named coord) (msg : Bytes) (hm : Small (request1 (id, msg))) (e : Fin 308 → Fq) :
    All (fun r => r.1 ∧ r.2.failed = false) (Prog.serve (Host O P p C K key) (do
      let a ← call (R := Two W.R Ask.Reply) (.inr (.handoff id d S named coord))
      let b ← call (R := Two W.R Ask.Reply) (.inr (.round1 j msg (request1 (id, msg))))
      let c ← call (R := Two W.R Ask.Reply) (.inr (.round2 j (request2 (id, e))))
      let z ← call (R := Two W.R Ask.Reply) (.inr (.round3 j (request3 (id, psi0, psi1))))
      pure (a = true ∧ (∃ w, b = .ok w) ∧ (∃ w, c = .ok w) ∧ ∃ w, z = .ok w))
      ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩) := by
  simp only [serve_seq, serve_call, serve_pure]
  refine (zero hj hf hS mem d named coord).bind fun a ha => (one hp hj hm ha.2.2).bind fun b hb => (two hp hj e hb.2).bind fun c hc =>
    (three' hp hj hc.2).bind fun z hz => .pure ⟨⟨ha.1, hb.1, hc.1, hz.1⟩, hz.2⟩
end Refine.GyreHelped.Witness
