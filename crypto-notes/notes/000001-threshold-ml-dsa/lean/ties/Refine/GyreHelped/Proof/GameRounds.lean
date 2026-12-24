import Refine.GyreHelped.Proof.GameTurn
/-! # The three rounds, on both sides -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable {P : Setting} {O : Oracles} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {share : Fin P.N → Layer.KeyShare lock P.N} {p : gyre_helped.key.Public} {sk : Pair}

section Model
variable {m : Layer.State lock P.N} {n : ℕ} {r : Layer.NonceRec lock P.N} {j : Fin P.N} (hr : m.nonces[n]? = some r)
include hr
theorem model_one {msg} (c : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) : model sk C K share (.inr (.round1 n j msg)) m =
    Layer.padAt (r.S \ C) m.pads1 (n, msg) >>= fun x => pure (some (send1 (r.share j) (x.1 j)),
      { m with nonces := m.nonces.set n { r with msg1 := update r.msg1 j (some msg) }, pads1 := x.2 }) := by
  simp only [model, Layer.parties, hr, if_pos c]; rfl
theorem model_two {msg e} (c : r.msg1 j = some msg) (c' : r.e2 j = none) : model sk C K share (.inr (.round2 n j e)) m =
    Layer.padAt (r.S \ C) m.pads2 (n, msg, e) >>= fun x => pure (some (send2 r.S j (r.share j) (share j) P.a.2
        (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e)) (x.1 j)),
      { m with nonces := m.nonces.set n { r with e2 := update r.e2 j (some e) }, pads2 := x.2 }) := by
  simp only [model, Layer.parties, hr, c, if_pos c']; rfl
theorem model_three {msg e psi psi'} (ht : P.t = image P.a.2 sk) (c : r.msg1 j = some msg) (c' : r.e2 j = some e) (c'' : r.v3 j = none)
    (pass : Passes r.d P.t (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e)) (Layer.highOfPacked r.d e, psi, psi')) :
    model sk C K share (.inr (.round3 n j psi psi')) m = sample (unif F11) >>= fun g =>
      Layer.oracleAt m.table ((n, msg, e, psi, psi'), j, g) >>= fun G => Layer.padAt (r.S \ C) m.pads3 (n, msg, e, psi, psi') >>= fun x =>
        pure (some (send3 r.S j (r.share j) (share j) (K j) g G.1 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e)) P.t
          (pack (e, psi, psi')) (x.1 j)),
        { m with nonces := m.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) }, pads3 := x.2, table := G.2 }) := by
  rw [ht] at pass ⊢
  simp only [model, Layer.parties, hr, c, c', if_pos c'']
  exact if_pos pass
end Model

variable {st : State P.N} {u : Joint P}
theorem Good.others (h : Good O C K key share st u) {j n ρ ρ' r r' x z s} (hρ : st.logs[n]? = some ρ) (hr : u.2.nonces[n]? = some r)
    (e1 : ρ'.id = ρ.id) (e2 : ρ'.S = ρ.S) (e3 : r'.d = r.d) (e4 : r'.share = r.share)
    (e5 : ∀ i ≠ j, r'.msg1 i = r.msg1 i ∧ r'.e2 i = r.e2 i ∧ r'.v3 i = r.v3 i)
    (k : Keeps O K key share (st.logs.set n ρ') (u.2.nonces.set n r') j x z s) : ∀ i ∉ C, ∃ s,
      Keeps O K key share (st.logs.set n ρ') (u.2.nonces.set n r') i (Function.update st.signer j x i) (Function.update u.1.1 j z i) s := fun i hi => by
  by_cases c : i = j
  · subst c; simpa only [update_self] using ⟨s, k⟩
  · obtain ⟨s', k'⟩ := h.signer i hi
    simpa only [update_of_ne c] using ⟨s', k'.other hρ hr e1 e2 e3 e4 (e5 i c)⟩
theorem pad_congr {y y' : HolderKey P} (e : y'.me = y.me) (e' : y'.holder = y.holder) : y'.pad O = y.pad O := by
  funext S d c; simp only [HolderKey.pad, e, e']
theorem Keeps.mine {logs ns j x z s} (k : Keeps O K key share logs ns j x z s) {i : ℕ} {b} (hb : s.held[i]? = some b) : s.key.me ∈ b.1.S := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact ((List.forall₂_iff_get.1 k.is.held).2 i (k.is.held.length_eq ▸ lt) lt).mine

section Answers
variable {s : Signer P} {b id a msg}
theorem round1_ok (e1 : read request1 b = some (id, msg)) (e2 : s.held[s.place id]? = some (a, .held)) (O : Oracles) :
    s.round1 O msg b = (.ok (wire (ofFn (send1 a.share fun c => s.key.pad O a.S (firstLink O id msg) c))),
      { s with held := s.held.set (s.place id) (a, .first msg) }) := by
  simp only [Signer.round1, e1, e2, ne_eq, not_true, if_false]
theorem round2_ok {e} (e1 : read request2 b = some (id, e)) (e2 : s.held[s.place id]? = some (a, .first msg)) (O : Oracles) :
    s.round2 O b =
      let pad := s.key.pad O a.S (nextLink O (firstLink O id msg) (ofFn e))
      let out := send2 a.S.toFinset s.key.me a.share s.key.share P.a.2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e))
        (fun i => pad i, fun i => pad (1280 + i))
      (.ok (wire (ofFn out.1 ++ ofFn out.2)), { s with held := s.held.set (s.place id) (a, .second msg e) }) := by
  simp only [Signer.round2, e1, e2]
theorem round3_ok {e psi psi'} (e1 : read request3 b = some (id, psi, psi')) (e2 : s.held[s.place id]? = some (a, .second msg e))
    (O : Oracles) : s.round3 O b =
      let c := Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)
      let d := nextLink O (nextLink O (firstLink O id msg) (ofFn e)) (ofFn psi ++ ofFn psi')
      (if Passes a.d P.t c (Layer.highOfPacked a.d e, psi, psi') then .ok (wire (Third.flat a.S (send3 a.S.toFinset s.key.me a.share
          s.key.share s.key.K (s.key.seed O d) (unlocking O d s.key.me (s.key.seed O d)) c P.t (pack (e, psi, psi')) (.of a.S (s.key.pad O a.S d)))))
        else .error .Failed, { s with held := s.held.eraseIdx (s.place id) }) := by
  simp only [Signer.round3, e1, e2]
end Answers

variable [Wide] (hp : IsPublic p P) (h : Good O C K key share st u)
include hp h
theorem step_one (j msg b) : Sim (Next O C K key share) (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key
    (.inr (.round1 j msg b)) st) (joined sk C K share (shim O P C (.inr (.round1 j msg b)) u.1) u.2) := by
  simp only [holders, shim]
  by_cases hj : j ∈ C
  · exact turn_corrupt h hj
  by_cases hs : Small msg ∧ Small b
  swap
  · refine turn_big h hj hs ?_
    rcases not_and_or.1 hs with c | c
    · simp [slice?_big c]
    · simp [slice?_big c]
  obtain ⟨s, k⟩ := h.signer j hj
  have hf := runs_one hp k.is hs.2 hs.1
  rcases cases_one (O := O) k.held msg b with ⟨e, e1, e2⟩ | ⟨id, a, e1, e2⟩
  · exact turn_error h hj hs hf (by rw [e1]) e2 fun x hx => by
      simp only [e1] at hx ⊢; exact ⟨hx, k.keys, k.held, k.nodup, k.few, k.live⟩
  obtain rfl : a.id = id := place_id e2
  have ez := (bare_at k.held a.id).trans (congrArg _ e2)
  obtain ⟨ρ, r, l1, l2, l3, l4, l5, l6, l7, l8⟩ := k.live _ (List.mem_of_getElem? e2)
  obtain ⟨m1, m2, m3⟩ := forall₂_at h.logs l1 l2
  obtain ⟨rfl, k2, k3, k4, k5, k6⟩ := k.keys
  have mine := k.mine e2
  have hS : r.S = a.S.toFinset := by rw [m1, l3]
  refine turn_ok (k := (a.id, ρ)) (k' := (a.id, bare (a, .held))) (z := { u.1.1 _ with held := (u.1.1 _).held.set (s.place a.id) (bare (a, .first msg)) })
    hj hs hf (by rw [round1_ok e1 e2]) (by rw [round1_ok e1 ez, place_bare k.held]; rfl)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some]; rw [l1]; rfl) (by simp only [e1, Option.bind_eq_bind, Option.bind_some]; rw [ez]; rfl) ?_
  simp only [serve_seq, serve_call, serve_pure]
  rw [h.ids, ← placeOf_eq, model_one l2 ⟨by rw [hS]; exact List.mem_toFinset.2 mine, hj, l6⟩, LawfulMonad.bind_assoc]
  refine (h.one.draw (k := (placeOf st.logs a.id, msg)) (T := r.S) (by simp only [signersAt]; rw [l1, m1]; rfl)
    ⟨_, mem_sdiff.2 ⟨by rw [hS]; exact List.mem_toFinset.2 mine, hj⟩⟩).bind ?_
  rintro ⟨v, tab⟩ ⟨pd, pads⟩ ⟨rfl, tabs⟩
  simp only [pure_bind]
  refine .pure ⟨rfl, ?_, fun x hx => ?_⟩
  · rw [round1_ok e1 e2, ← k4]
    have := pad_one (O := O) (d := firstLink O a.id msg) (g := 0) (G := 0) mine hj v
    rw [pad_congr k5 (k6.trans k4.symm)]
    refine congrArg (fun x => Except.ok (wire (ofFn x))) ?_
    refine (congrArg (send1 a.share) this).trans ?_
    simp only [send1, Option.getD_some, hS, add_assoc]
    rw [← l4]; rfl
  · rw [round1_ok e1 e2] at hx
    have sa := signersAt_set (ρ' := { ρ with msg := update ρ.msg s.key.me (some msg) }) l1 rfl
    exact ⟨h.failed, (ids_set (ρ' := { ρ with msg := update ρ.msg s.key.me (some msg) }) l1 rfl).symm,
      forall₂_set' h.logs _ ⟨m1, by rw [m2], m3⟩, sa ▸ tabs, sa ▸ h.two, sa ▸ h.three,
      h.table, h.others (r' := { r with msg1 := update r.msg1 s.key.me (some msg) }) l1 l2 rfl rfl rfl rfl (fun i c => ⟨update_of_ne c _ _, rfl, rfl⟩)
        (k.move e2 hx l1 l2 rfl rfl rfl rfl ⟨update_self _ _ _, l7, l8⟩)⟩

theorem step_two (j b) : Sim (Next O C K key share) (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key
    (.inr (.round2 j b)) st) (joined sk C K share (shim O P C (.inr (.round2 j b)) u.1) u.2) := by
  simp only [holders, shim]
  by_cases hj : j ∈ C
  · exact turn_corrupt h hj
  by_cases hs : Small b
  swap
  · exact turn_big h hj hs (by simp [slice?_big hs])
  obtain ⟨s, k⟩ := h.signer j hj
  have hf := runs_two hp k.is hs
  rcases cases_two (O := O) k.held b with ⟨e, e1, e2⟩ | ⟨id, e, a, msg, e1, e2⟩
  · exact turn_error h hj hs hf (by rw [e1]) e2 fun x hx => by
      simp only [e1] at hx ⊢; exact ⟨hx, k.keys, k.held, k.nodup, k.few, k.live⟩
  obtain rfl : a.id = id := place_id e2
  have ez := (bare_at k.held a.id).trans (congrArg _ e2)
  obtain ⟨ρ, r, l1, l2, l3, l4, l5, l6, l7, l8⟩ := k.live _ (List.mem_of_getElem? e2)
  obtain ⟨m1, m2, m3⟩ := forall₂_at h.logs l1 l2
  obtain ⟨rfl, k2, k3, k4, k5, k6⟩ := k.keys
  have mine := k.mine e2
  have hS : r.S = a.S.toFinset := by rw [m1, l3]
  have hm : ρ.msg s.key.me = some msg := m2 ▸ l6
  refine turn_ok (k := (a.id, e, ρ, msg)) (k' := (a.id, e, (bare (a, .held)).1, msg))
    (z := { u.1.1 _ with held := (u.1.1 _).held.set (s.place a.id) (bare (a, .second msg e)) })
    hj hs hf (by rw [round2_ok e1 e2]) (by rw [round2_ok e1 ez, place_bare k.held]; rfl)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some]; rw [l1]; simp only [Option.bind_some, hm]; rfl)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some]; rw [ez]; rfl) ?_
  simp only [serve_seq, serve_call, serve_pure]
  rw [h.ids, ← placeOf_eq, model_two l2 l6 l7, LawfulMonad.bind_assoc]
  refine (h.two.draw (k := (placeOf st.logs a.id, msg, e)) (T := r.S) (by simp only [signersAt]; rw [l1, m1]; rfl)
    ⟨_, mem_sdiff.2 ⟨by rw [hS]; exact List.mem_toFinset.2 mine, hj⟩⟩).bind ?_
  rintro ⟨v, tab⟩ ⟨pd, pads⟩ ⟨rfl, tabs⟩
  simp only [pure_bind]
  refine .pure ⟨rfl, ?_, fun x hx => ?_⟩
  · rw [round2_ok e1 e2, ← k4]
    have := pad_two (O := O) (d := nextLink O (firstLink O a.id msg) (ofFn e)) (g := 0) (G := 0) mine hj v
    rw [pad_congr k5 (k6.trans k4.symm)]
    refine congrArg (fun x : Vec 5 Fq × Vec 6 Fq => Except.ok (wire (ofFn x.1 ++ ofFn x.2))) ?_
    refine (congrArg (send2 _ _ a.share _ _ _) this).trans ?_
    simp only [send2, Option.getD_some, hS, add_assoc, k2, highOfPacked_mod l5]
    rw [← l4]; rfl
  · rw [round2_ok e1 e2] at hx
    have sa := signersAt_set (ρ' := { ρ with e := update ρ.e s.key.me (some e) }) l1 rfl
    exact ⟨h.failed, (ids_set (ρ' := { ρ with e := update ρ.e s.key.me (some e) }) l1 rfl).symm,
      forall₂_set' h.logs _ ⟨m1, m2, by rw [m3]⟩, sa ▸ h.one, sa ▸ tabs, sa ▸ h.three,
      h.table, h.others (r' := { r with e2 := update r.e2 s.key.me (some e) }) l1 l2 rfl rfl rfl rfl (fun i c => ⟨rfl, update_of_ne c _ _, rfl⟩)
        (k.move e2 hx l1 l2 rfl rfl rfl rfl ⟨l6, update_self _ _ _, l8⟩)⟩

theorem step_three (ht : P.t = image P.a.2 sk) (j b) : Sim (Next O C K key share)
    (holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key
    (.inr (.round3 j b)) st) (joined sk C K share (shim O P C (.inr (.round3 j b)) u.1) u.2) := by
  simp only [holders, shim]
  by_cases hj : j ∈ C
  · exact turn_corrupt h hj
  by_cases hs : Small b
  swap
  · exact turn_big h hj hs (by simp [slice?_big hs])
  obtain ⟨s, k⟩ := h.signer j hj
  have hf := runs_three hp k.is hs
  rcases cases_three (O := O) k.held b with ⟨e, e1, e2⟩ | ⟨id, psi, psi', a, msg, e, e1, e2⟩
  · exact turn_error h hj hs hf (by rw [e1]) e2 fun x hx => by
      simp only [e1] at hx ⊢; exact ⟨hx, k.keys, k.held, k.nodup, k.few, k.live⟩
  obtain rfl : a.id = id := place_id e2
  have ez := (bare_at k.held a.id).trans (congrArg _ e2)
  by_cases pass : Passes a.d P.t (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) (Layer.highOfPacked a.d e, psi, psi')
  swap
  · refine turn_error (z := { u.1.1 j with held := (u.1.1 j).held.eraseIdx (s.place a.id) }) h hj hs hf
      (by rw [round3_ok e1 e2]; exact if_neg pass)
      (by rw [round3_ok e1 ez, place_bare k.held]; exact Prod.ext (if_neg pass) rfl) fun x hx => ?_
    rw [round3_ok e1 e2] at hx ⊢
    exact k.drop hx fun _ b _ hb => k.live b (List.mem_of_getElem? hb)
  obtain ⟨ρ, r, l1, l2, l3, l4, l5, l6, l7, l8⟩ := k.live _ (List.mem_of_getElem? e2)
  obtain ⟨m1, m2, m3⟩ := forall₂_at h.logs l1 l2
  obtain ⟨rfl, k2, k3, k4, k5, k6⟩ := k.keys
  have mine := k.mine e2
  have hS : r.S = a.S.toFinset := by rw [m1, l3]
  have hm : ρ.msg s.key.me = some msg := m2 ▸ l6
  have he : ρ.e s.key.me = some e := m3 ▸ l7
  refine turn_ok (k := (a.id, (psi, psi'), ρ, msg, e)) (k' := (a.id, (psi, psi'), (bare (a, .held)).1, msg, e))
    (z := { u.1.1 _ with held := (u.1.1 _).held.eraseIdx (s.place a.id) })
    hj hs hf (by rw [round3_ok e1 e2]; exact if_pos pass) (by rw [round3_ok e1 ez, place_bare k.held]; exact Prod.ext (if_pos pass) rfl)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some]; rw [l1]; simp only [Option.bind_some, hm, he]; rfl)
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some]; rw [ez]; rfl) ?_
  simp only [serve_seq, serve_call, serve_pure]
  rw [h.ids, ← placeOf_eq, model_three l2 ht l6 l7 l8 (by rw [← highOfPacked_mod l5]; exact (passes_mod l5 _ _ _).1 pass), LawfulMonad.bind_assoc]
  refine Sim.same _ fun g => ?_
  rw [LawfulMonad.bind_assoc, drawAt_eq, h.table]
  refine Sim.same _ ?_
  rintro ⟨G, table⟩
  rw [LawfulMonad.bind_assoc]
  refine (h.three.draw (k := (placeOf st.logs a.id, msg, e, psi, psi')) (T := r.S) (by simp only [signersAt]; rw [l1, m1]; rfl)
    ⟨_, mem_sdiff.2 ⟨by rw [hS]; exact List.mem_toFinset.2 mine, hj⟩⟩).bind ?_
  rintro ⟨v, tab⟩ ⟨pd, pads⟩ ⟨rfl, tabs⟩
  simp only [pure_bind]
  refine .pure ⟨rfl, ?_, fun x hx => ?_⟩
  · rw [round3_ok e1 e2, ← k4, l3]
    refine (if_pos pass).trans ?_
    rw [pad_congr k5 (k6.trans k4.symm)]
    refine congrArg (fun x => Except.ok (wire x)) ?_
    refine Eq.trans ?_ ((pad_three (O := O) (d := nextLink O (nextLink O (firstLink O a.id msg) (ofFn e)) (ofFn psi ++ ofFn psi'))
      (g := g) (G := G) mine hj v (send3 a.S.toFinset s.key.me a.share s.key.share s.key.K g G
        (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) P.t (pack (e, psi, psi')) 0)).trans ?_)
    · refine congrArg (Third.flat a.S) ?_
      simp only [send3, add_zero]
      erw [during_seed, during_lock]
      rfl
    · simp only [send3, Option.getD_some, hS, add_zero, k2, k3, highOfPacked_mod l5]
      rw [← l4]; rfl
  · rw [round3_ok e1 e2] at hx
    have same : st.logs.set (placeOf st.logs a.id) ρ = st.logs := by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 l1
      exact List.set_getElem_self lt
    refine ⟨h.failed, rfl, ?_, h.one, h.two, tabs, rfl, ?_⟩
    · simpa only [same] using forall₂_set' h.logs (placeOf st.logs a.id) (a := ρ)
        (b := { r with v3 := update r.v3 s.key.me (some (psi, psi')) }) ⟨m1, m2, m3⟩
    · have := h.others (r' := { r with v3 := update r.v3 s.key.me (some (psi, psi')) }) (ρ' := ρ) (x := x)
        (z := { u.1.1 _ with held := (u.1.1 _).held.eraseIdx (s.place a.id) }) l1 l2 rfl rfl rfl rfl
        (fun i c => ⟨rfl, rfl, update_of_ne c _ _⟩) (by
          rw [same]
          refine k.drop hx fun i b ne hb => ?_
          simpa only [same] using (k.live b (List.mem_of_getElem? hb)).set (ρ' := ρ)
            (r' := { r with v3 := update r.v3 s.key.me (some (psi, psi')) }) l1 l2 rfl rfl rfl rfl
            (fun t => absurd t (k.apart e2 hb ne)) fun _ => rfl)
      simpa only [same] using this
end Refine.GyreHelped
