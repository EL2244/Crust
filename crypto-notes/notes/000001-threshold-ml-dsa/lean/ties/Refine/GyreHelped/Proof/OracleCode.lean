import Refine.GyreHelped.Proof.OracleFixed
/-! # From the code under one function to the host between -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

attribute [-simp] List.ofFn_succ
variable {P : Setting} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {share : Fin P.N → Layer.KeyShare lock P.N}
  {pair hidden : Pairs P.N (Fin 32 → Fin 256)} {g : (z : Point) → z.V P.N} {p : gyre_helped.key.Public}

/-! ## When a round refuses, under two families of oracles -/
section Cases
variable {s z : Signer P} (hz : z.held = s.held.map bare) (O O' : Oracles)
include hz
theorem refuses_one (msg b : Bytes) : (∃ e, s.round1 O msg b = (.error e, s) ∧ z.round1 O' msg b = (.error e, z)) ∨
    ∃ id a, read request1 b = some (id, msg) ∧ s.held[s.place id]? = some (a, .held) := by
  unfold Signer.round1
  rcases read request1 b with _ | ⟨id, m⟩
  · exact .inl ⟨_, rfl, rfl⟩
  by_cases c : m = msg
  · subst c
    simp only [ne_eq, not_true, if_false, bare_at hz]
    rcases e : s.held[s.place id]? with _ | ⟨a, _ | _ | _⟩
    exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨id, a, rfl, e⟩, .inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩]
  · simp only [ne_eq, c, not_false_eq_true, if_true]
    exact .inl ⟨_, rfl, rfl⟩
theorem refuses_two (b : Bytes) : (∃ e, s.round2 O b = (.error e, s) ∧ z.round2 O' b = (.error e, z)) ∨
    ∃ id e a msg, read request2 b = some (id, e) ∧ s.held[s.place id]? = some (a, .first msg) := by
  unfold Signer.round2
  rcases read request2 b with _ | ⟨id, m⟩
  · exact .inl ⟨_, rfl, rfl⟩
  simp only [bare_at hz]
  rcases e : s.held[s.place id]? with _ | ⟨a, _ | _ | _⟩
  exacts [.inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, .inr ⟨id, m, a, _, rfl, e⟩, .inl ⟨_, rfl, rfl⟩]
theorem refuses_three (b : Bytes) : (∃ e, s.round3 O b = (.error e, s) ∧ z.round3 O' b = (.error e, z)) ∨
    ∃ id psi psi' a msg e, read request3 b = some (id, psi, psi') ∧ s.held[s.place id]? = some (a, .second msg e) := by
  unfold Signer.round3
  rcases read request3 b with _ | ⟨id, v, v'⟩
  · exact .inl ⟨_, rfl, rfl⟩
  simp only [bare_at hz]
  rcases e : s.held[s.place id]? with _ | ⟨a, _ | _ | _⟩
  exacts [.inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, .inr ⟨id, v, v', a, _, _, rfl, e⟩]
end Cases

/-! ## The relation -/

/-- The public part `z` of holder `j` with its number and pair keys put in. -/
def rekey (key : Fin P.N → Fin P.N → Bytes) (j : Fin P.N) (z : Signer P) : Signer P :=
  { z with key := { z.key with me := j, holder := key j } }
/-- A record against a nonce of the model, without the reply. -/
def Marks {N : ℕ} (ρ : Log N) (r : Layer.NonceRec lock N) : Prop := r.S = ρ.S.toFinset ∧ r.msg1 = ρ.msg
variable (g C K share pair hidden) in
structure Tied (st : State P.N) (u : Mid P) : Prop where
  failed : st.failed = false
  ids : u.2.1 = st.logs.map (·.id)
  logs : List.Forall₂ Marks st.logs u.2.2
  signer : ∀ j ∉ C, ∃ s, Keeps (.of g) K (pairKey C pair hidden) share st.logs u.2.2 j (st.signer j)
    (rekey (pairKey C pair hidden) j (u.1 j)) s
variable (g C K share pair hidden) in
/-- Equal replies and related states. -/
def Then {α : Type} (r : α × State P.N) (r' : α × Mid P) : Prop := r.1 = r'.1 ∧ Tied C K share pair hidden g r.2 r'.2
variable (g C K share pair hidden) in
/-- The host between, under `g` and the pair keys. -/
def midAt (x : Query P.N) (u : Mid P) : Pg (x.Reply × Mid P) :=
  under (pairKey C pair hidden) g (mid P C K share (fun j i => ofFn (pair j i)) x u)

variable {st : State P.N} {u : Mid P}
/-- Holder `j` takes a step, and the record at `n` changes for it alone. -/
theorem Tied.step (h : Tied C K share pair hidden g st u) {j n ρ ρ' r r' x z s} (hρ : st.logs[n]? = some ρ) (hr : u.2.2[n]? = some r)
    (e1 : ρ'.id = ρ.id) (e2 : ρ'.S = ρ.S) (e3 : r'.d = r.d) (e4 : r'.share = r.share)
    (e5 : ∀ i ≠ j, r'.msg1 i = r.msg1 i ∧ r'.e2 i = r.e2 i ∧ r'.v3 i = r.v3 i) (m : Marks ρ' r')
    (k : Keeps (.of g) K (pairKey C pair hidden) share (st.logs.set n ρ') (u.2.2.set n r') j x (rekey (pairKey C pair hidden) j z) s) :
    Tied C K share pair hidden g { st with signer := update st.signer j x, logs := st.logs.set n ρ' }
      (update u.1 j z, u.2.1, u.2.2.set n r') :=
  ⟨h.failed, h.ids.trans (ids_set hρ e1).symm, forall₂_set' h.logs n m, fun i hi => by
    by_cases c : i = j
    · subst c; simpa only [update_self] using ⟨s, k⟩
    · obtain ⟨s', k'⟩ := h.signer i hi
      simpa only [update_of_ne c] using ⟨s', k'.other hρ hr e1 e2 e3 e4 (e5 i c)⟩⟩
theorem Tied.stay (h : Tied C K share pair hidden g st u) {j x z s}
    (k : Keeps (.of g) K (pairKey C pair hidden) share st.logs u.2.2 j x (rekey (pairKey C pair hidden) j z) s) :
    Tied C K share pair hidden g { st with signer := update st.signer j x } (update u.1 j z, u.2) :=
  ⟨h.failed, h.ids, h.logs, fun i hi => by
    by_cases c : i = j
    · subst c; simpa only [update_self] using ⟨s, k⟩
    · simpa only [update_of_ne c] using h.signer i hi⟩

section Act
variable {τ : Type} {j : Fin P.N} {small : Prop} {f : Ext → Option (Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer))}
  {note : List (Log P.N)} {zstep : Except Abort Bytes × Signer P} {known : Option τ} {ans : τ → Pg (Bytes × List Name × Recs P)}
theorem act_corrupt (h : Tied C K share pair hidden g st u) (hj : j ∈ C) {r} :
    Sim (Then C K share pair hidden g) (pure (act P C st j r note)) (relayWith C u j small zstep known ans) := by
  simp only [act, relayWith, if_pos hj]
  exact .pure ⟨rfl, h⟩
theorem act_big (h : Tied C K share pair hidden g st u) (hj : j ∉ C) (hs : ¬ small) {r} (er : r = none) :
    Sim (Then C K share pair hidden g) (pure (act P C st j r note)) (relayWith C u j small zstep known ans) := by
  simp only [act, relayWith, if_neg hj, if_pos hs, er, Option.map_none]
  exact .pure ⟨rfl, h⟩
theorem act_error {step : Oracles → Except Abort Bytes × Signer P} {e z} (hj : j ∉ C) (hs : small) (hf : Runs (.of g) f step)
    {r} (er : r = f (Oracles.of g).ext)
    (he : (step (.of g)).1 = .error e) (hz : zstep = (.error e, z)) (k : ∀ x, IsSigner (.of g) x (step (.of g)).2 →
      Tied C K share pair hidden g { st with signer := update st.signer j x } (update u.1 j z, u.2)) :
    Sim (Then C K share pair hidden g) (pure (act P C st j r note)) (relayWith C u j small zstep known ans) := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf _ rfl
  subst er
  simp only [act, relayWith, if_neg hj, if_neg (not_not.2 hs), h1, Option.map_some, h2, he, hz]
  exact .pure ⟨rfl, k x h3⟩
theorem act_ok {step : Oracles → Except Abort Bytes × Signer P} {w w' z k ω} (hj : j ∉ C) (hs : small) (hf : Runs (.of g) f step)
    {r} (er : r = f (Oracles.of g).ext)
    (hz : zstep = (.ok w', z)) (hk : known = some k) (ha : ans k = pure (w, ω)) (he : (step (.of g)).1 = .ok w)
    (t : ∀ x, IsSigner (.of g) x (step (.of g)).2 →
      Tied C K share pair hidden g { st with signer := update st.signer j x, logs := note } (update u.1 j z, ω)) :
    Sim (Then C K share pair hidden g) (pure (act P C st j r note)) (relayWith C u j small zstep known ans) := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf _ rfl
  subst er
  simp only [act, relayWith, if_neg hj, if_neg (not_not.2 hs), h1, Option.map_some, h2, he, hz, hk, ha, pure_bind]
  exact .pure ⟨rfl, t x h3⟩
end Act

theorem under_answer {ρ : Type} (key key₀ : Fin P.N → Fin P.N → Bytes) (ids : List Name) (j : Fin P.N) (a : Attempt P) (msg : Bytes)
    (replies : List (List Fq)) (back : Bytes → Split C (ρ × Recs P)) (out : ρ → (ℕ → Fq) → Bytes) {v}
    (e : under key g (back (linkOf (.of g) a.id msg replies)) = pure v) :
    under key g (answer P C key₀ ids j a msg replies back out) =
      pure (out v.1 (padSum (.of g) (key₀ j) j (linkOf (.of g) a.id msg replies) (a.S.filter (· ∈ C))), ids, v.2) := by
  have e1 := under_pub (C := C) key g (chain a.id msg replies)
  rw [chain_via] at e1
  have e2 := under_pub (C := C) key g (padFrom (key₀ j) j (linkOf (.of g) a.id msg replies) (a.S.filter (· ∈ C)))
  rw [padFrom_via] at e2
  unfold under at e e1 e2 ⊢
  simp only [answer, via_bind, e1, pure_bind, e, e2, via_pure]
theorem Keeps.once {O key logs ns j x z s} (k : Keeps (P := P) O K key share logs ns j x z s) {i : ℕ} {b} (hb : s.held[i]? = some b) :
    b.1.S.Nodup := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact ((List.forall₂_iff_get.1 k.is.held).2 i (k.is.held.length_eq ▸ lt) lt).share.formed.1
theorem set_same {α : Type} {l : List α} {n a} (h : l[n]? = some a) : l.set n a = l := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self lt

/-! ## The steps -/
variable [Wide] (hp : IsPublic p P) (h : Tied C K share pair hidden g st u)
include hp h
theorem tied_one (j msg b) : Sim (Then C K share pair hidden g) (signers P g p C K (pairKey C pair hidden) (.round1 j msg b) st)
    (midAt C K share pair hidden g (.round1 j msg b) u) := by
  simp only [signers, midAt, mid, under, relayWith_via]
  by_cases hj : j ∈ C
  · exact act_corrupt h hj
  by_cases hs : Small msg ∧ Small b
  swap
  · refine act_big h hj hs ?_
    rcases not_and_or.1 hs with c | c <;> simp [slice?_big c]
  obtain ⟨s, k⟩ := h.signer j hj
  have held : (u.1 j).held = s.held.map bare := k.held
  have hf := runs_one hp k.is hs.2 hs.1
  rcases refuses_one held (.of g) blank msg b with ⟨e, e1, e2⟩ | ⟨id, a, e1, e2⟩
  · exact act_error hj hs hf rfl (by rw [e1]) e2 fun x hx => h.stay (s := s) (by
      simp only [e1] at hx; exact ⟨hx, k.keys, k.held, k.nodup, k.few, k.live⟩)
  obtain rfl : a.id = id := place_id e2
  have ez := (bare_at held a.id).trans (congrArg _ e2)
  obtain ⟨ρ, r, l1, l2, l3, l4, l5, l6, l7, l8⟩ := k.live _ (List.mem_of_getElem? e2)
  obtain ⟨m1, m2⟩ := forall₂_at h.logs l1 l2
  obtain ⟨rfl, k2, k3, k4, -, -⟩ := k.keys
  have mine := k.mine e2
  have hS : r.S = a.S.toFinset := by rw [m1, l3]
  have note : noteMsg st.logs s.key.me msg b = st.logs.set (placeOf st.logs a.id) { ρ with msg := update ρ.msg s.key.me (some msg) } := by
    simp only [noteMsg, e1, Option.map_some, Option.getD_some]
    rw [List.modify_eq_set_getElem?, l1]; rfl
  have back (d) : under (pairKey C pair hidden) g (back1 P C u.2.2 (u.2.1.idxOf a.id) s.key.me msg d) =
      pure (some (send1 (r.share s.key.me) (padsOf (r.S \ C) (conv1 (spotVal (C := C) (pairKey C pair hidden) g (.grp d))) s.key.me)),
        u.2.2.set (placeOf st.logs a.id) { r with msg1 := update r.msg1 s.key.me (some msg) }) := by
    rw [h.ids, ← placeOf_eq]
    simp only [back1, under, l2, if_pos (show s.key.me ∈ r.S ∧ s.key.me ∉ C ∧ r.msg1 s.key.me = none from
      ⟨by rw [hS]; exact List.mem_toFinset.2 mine, hj, l6⟩), via_bind, via_call, pure_bind, via_pure]
  refine act_ok (k := { a with share := 0 }) (z := { u.1 _ with held := (u.1 _).held.set (s.place a.id) (bare (a, .first msg)) })
    hj hs hf rfl (by rw [round1_ok e1 ez, place_bare held]; rfl)
    (by simp only [Signer.at1, e1, Option.bind_eq_bind, Option.bind_some]; rw [ez]; rfl)
    (under_answer _ _ _ _ _ _ _ _ _ (back _)) ?_ fun x hx => ?_
  · rw [round1_ok e1 e2]
    have := real_one (O := .of g) (d := firstLink (.of g) a.id msg) (k := fun i => ofFn (pair s.key.me i)) hj (k.once e2) mine
      (fun i hi => by rw [k4, pairKey, if_pos (.inr hi)]) fun i h1 h2 => stream_pair k4 hj h1 h2
    refine congrArg (fun x => Except.ok (wire (ofFn x))) ?_
    refine (congrArg (send1 a.share) this).trans ?_
    simp only [send1, Option.getD_some, hS, add_assoc]
    rw [← l4]; rfl
  · rw [round1_ok e1 e2] at hx
    rw [note]
    exact h.step (r' := { r with msg1 := update r.msg1 s.key.me (some msg) }) l1 l2 rfl rfl rfl rfl
      (fun i c => ⟨update_of_ne c _ _, rfl, rfl⟩) ⟨m1, by rw [m2]⟩ (k.move e2 hx l1 l2 rfl rfl rfl rfl ⟨update_self _ _ _, l7, l8⟩)

theorem tied_two (j b) : Sim (Then C K share pair hidden g) (signers P g p C K (pairKey C pair hidden) (.round2 j b) st)
    (midAt C K share pair hidden g (.round2 j b) u) := by
  simp only [signers, midAt, mid, under, relayWith_via]
  by_cases hj : j ∈ C
  · exact act_corrupt h hj
  by_cases hs : Small b
  swap
  · exact act_big h hj hs (by simp [slice?_big hs])
  obtain ⟨s, k⟩ := h.signer j hj
  have held : (u.1 j).held = s.held.map bare := k.held
  have hf := runs_two hp k.is hs
  rcases refuses_two held (.of g) blank b with ⟨e, e1, e2⟩ | ⟨id, e, a, msg, e1, e2⟩
  · exact act_error hj hs hf rfl (by rw [e1]) e2 fun x hx => h.stay (s := s) (by
      simp only [e1] at hx; exact ⟨hx, k.keys, k.held, k.nodup, k.few, k.live⟩)
  obtain rfl : a.id = id := place_id e2
  have ez := (bare_at held a.id).trans (congrArg _ e2)
  obtain ⟨ρ, r, l1, l2, l3, l4, l5, l6, l7, l8⟩ := k.live _ (List.mem_of_getElem? e2)
  obtain ⟨m1, m2⟩ := forall₂_at h.logs l1 l2
  obtain ⟨rfl, k2, k3, k4, -, -⟩ := k.keys
  have mine := k.mine e2
  have hS : r.S = a.S.toFinset := by rw [m1, l3]
  have l6 : r.msg1 s.key.me = some msg := l6
  have l7 : r.e2 s.key.me = none := l7
  have back (d) : under (pairKey C pair hidden) g (back2 P C share u.2.2 (u.2.1.idxOf a.id) s.key.me e d) =
      pure (some (send2 r.S s.key.me (r.share s.key.me) (share s.key.me) P.a.2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e))
        (padsOf (r.S \ C) (conv2 (spotVal (C := C) (pairKey C pair hidden) g (.grp d))) s.key.me)),
        u.2.2.set (placeOf st.logs a.id) { r with e2 := update r.e2 s.key.me (some e) }) := by
    rw [h.ids, ← placeOf_eq]
    simp only [back2, under, l2, l6, if_pos l7, via_bind, via_call, pure_bind, via_pure]
  refine act_ok (k := ({ a with share := 0 }, msg, e)) (z := { u.1 _ with held := (u.1 _).held.set (s.place a.id) (bare (a, .second msg e)) })
    hj hs hf rfl (by rw [round2_ok e1 ez, place_bare held]; rfl)
    (by simp only [Signer.at2, e1, Option.bind_eq_bind, Option.bind_some]; rw [ez]; rfl)
    (under_answer _ _ _ _ _ _ _ _ _ (back _)) ?_ fun x hx => ?_
  · rw [round2_ok e1 e2]
    have := real_two (O := .of g) (d := nextLink (.of g) (firstLink (.of g) a.id msg) (ofFn e)) (k := fun i => ofFn (pair s.key.me i))
      hj (k.once e2) mine (fun i hi => by rw [k4, pairKey, if_pos (.inr hi)]) fun i h1 h2 => stream_pair k4 hj h1 h2
    refine congrArg (fun x : Vec 5 Fq × Vec 6 Fq => Except.ok (wire (ofFn x.1 ++ ofFn x.2))) ?_
    refine (congrArg (send2 _ _ a.share _ _ _) this).trans ?_
    simp only [send2, Option.getD_some, hS, add_assoc, k2, highOfPacked_mod l5]
    rw [← l4]; rfl
  · rw [round2_ok e1 e2] at hx
    have := h.step (ρ' := ρ) (r' := { r with e2 := update r.e2 s.key.me (some e) })
      (z := { u.1 _ with held := (u.1 _).held.set (s.place a.id) (bare (a, .second msg e)) }) l1 l2 rfl rfl rfl rfl
      (fun i c => ⟨rfl, update_of_ne c _ _, rfl⟩) ⟨m1, m2⟩
      (k.move (r' := { r with e2 := update r.e2 s.key.me (some e) }) e2 hx l1 l2 rfl rfl rfl rfl ⟨l6, update_self _ _ _, l8⟩)
    rwa [set_same l1] at this

theorem tied_three (j b) : Sim (Then C K share pair hidden g) (signers P g p C K (pairKey C pair hidden) (.round3 j b) st)
    (midAt C K share pair hidden g (.round3 j b) u) := by
  simp only [signers, midAt, mid, under]
  by_cases hj : j ∈ C
  · simp only [dif_pos hj, act, if_pos hj, via_pure]
    exact .pure ⟨rfl, h⟩
  rw [dif_neg hj, relayWith_via]
  by_cases hs : Small b
  swap
  · exact act_big h hj hs (by simp [slice?_big hs])
  obtain ⟨s, k⟩ := h.signer j hj
  have held : (u.1 j).held = s.held.map bare := k.held
  have hf := runs_three hp k.is hs
  rcases refuses_three held (.of g) blank b with ⟨e, e1, e2⟩ | ⟨id, psi, psi', a, msg, e, e1, e2⟩
  · exact act_error hj hs hf rfl (by rw [e1]) e2 fun x hx => h.stay (s := s) (by
      simp only [e1] at hx; exact ⟨hx, k.keys, k.held, k.nodup, k.few, k.live⟩)
  obtain rfl : a.id = id := place_id e2
  have ez := (bare_at held a.id).trans (congrArg _ e2)
  by_cases pass : Passes a.d P.t (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) (Layer.highOfPacked a.d e, psi, psi')
  swap
  · refine act_error (z := { u.1 j with held := (u.1 j).held.eraseIdx (s.place a.id) }) hj hs hf rfl
      (by rw [round3_ok e1 e2]; exact if_neg pass)
      (by rw [round3_ok e1 ez, place_bare held]; exact Prod.ext (if_neg pass) rfl) fun x hx => ?_
    rw [round3_ok e1 e2] at hx
    exact h.stay (k.drop hx fun _ b _ hb => k.live b (List.mem_of_getElem? hb))
  obtain ⟨ρ, r, l1, l2, l3, l4, l5, l6, l7, l8⟩ := k.live _ (List.mem_of_getElem? e2)
  obtain ⟨m1, m2⟩ := forall₂_at h.logs l1 l2
  obtain ⟨rfl, k2, k3, k4, -, -⟩ := k.keys
  have mine := k.mine e2
  have hS : r.S = a.S.toFinset := by rw [m1, l3]
  have l6 : r.msg1 s.key.me = some msg := l6
  have l7 : r.e2 s.key.me = some e := l7
  have pass' : Passes r.d P.t (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e)) (Layer.highOfPacked r.d e, psi, psi') := by
    rw [← highOfPacked_mod l5]; exact (passes_mod l5 _ _ _).1 pass
  have back (d) : under (pairKey C pair hidden) g (back3 P C K share a.S u.2.2 (u.2.1.idxOf a.id) ⟨s.key.me, hj⟩ psi psi' d) =
      let seed := seedOf (spotVal (C := C) (pairKey C pair hidden) g (.seed d ⟨s.key.me, hj⟩))
      pure (some (send3 r.S s.key.me (r.share s.key.me) (share s.key.me) (K s.key.me) seed (g (.head (lockInp d s.key.me seed)))
        (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e)) P.t (pack (e, psi, psi'))
        (padsOf (r.S \ C) (conv3 a.S (spotVal (C := C) (pairKey C pair hidden) g (.grp d))) s.key.me)),
        u.2.2.set (placeOf st.logs a.id) { r with v3 := update r.v3 s.key.me (some (psi, psi')) }) := by
    rw [h.ids, ← placeOf_eq]
    simp only [back3, under, l2, l6, l7, if_pos l8, if_pos pass', via_bind, via_call, pure_bind, via_pure]
    rfl
  refine act_ok (k := ({ a with share := 0 }, msg, e, psi, psi')) (z := { u.1 _ with held := (u.1 _).held.eraseIdx (s.place a.id) })
    hj hs hf rfl (by rw [round3_ok e1 ez, place_bare held]; exact Prod.ext (if_pos pass) rfl)
    (by simp only [Signer.at3, e1, Option.bind_eq_bind, Option.bind_some]; rw [ez]; rfl)
    (under_answer _ _ _ _ _ _ _ _ _ (back _)) ?_ fun x hx => ?_
  · rw [round3_ok e1 e2]
    refine (if_pos pass).trans (congrArg (fun x => Except.ok (wire x)) ?_)
    set d := nextLink (.of g) (nextLink (.of g) (firstLink (.of g) a.id msg) (ofFn e)) (ofFn psi ++ ofFn psi') with hd
    have := real_three (O := .of g) (d := d) (k := fun i => ofFn (pair s.key.me i))
      hj (k.once e2) mine (fun i hi => by rw [k4, pairKey, if_pos (.inr hi)]) (fun i h1 h2 => stream_pair k4 hj h1 h2)
      (send3 a.S.toFinset s.key.me a.share s.key.share s.key.K (s.key.seed (.of g) d) (unlocking (.of g) d s.key.me (s.key.seed (.of g) d))
        (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) P.t (pack (e, psi, psi')) 0)
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [send3, add_zero]
    · rw [real_lock, real_seed k4 hj]
      simp only [send3, Option.getD_some, hS, add_zero, k2, k3, highOfPacked_mod l5]
      rw [← l4]; rfl
  · rw [round3_ok e1 e2] at hx
    have := h.step (ρ' := ρ) (r' := { r with v3 := update r.v3 s.key.me (some (psi, psi')) }) (x := x)
      (z := { u.1 _ with held := (u.1 _).held.eraseIdx (s.place a.id) }) l1 l2 rfl rfl rfl rfl
      (fun i c => ⟨rfl, rfl, update_of_ne c _ _⟩) ⟨m1, m2⟩ (by
        rw [set_same l1]
        refine k.drop hx fun i b ne hb => ?_
        simpa only [set_same l1] using (k.live b (List.mem_of_getElem? hb)).set (ρ' := ρ)
          (r' := { r with v3 := update r.v3 s.key.me (some (psi, psi')) }) l1 l2 rfl rfl rfl rfl
          (fun t => absurd t (k.apart e2 hb ne)) fun _ => rfl)
    rwa [set_same l1] at this

omit hp in
theorem tied_handoff (id d S named coord) : Sim (Then C K share pair hidden g)
    (signers P g p C K (pairKey C pair hidden) (.handoff id d S named coord) st)
    (midAt C K share pair hidden g (.handoff id d S named coord) u) := by
  have iff : Takes P.T st.logs id S ↔ S.Nodup ∧ S.length = P.T ∧ id ∉ u.2.1 ∧ Small u.2.1 := by
    simp only [Takes, h.ids, Small, List.length_map, List.mem_map, not_exists, not_and, ne_eq]
  simp only [signers, holders, midAt, mid, under]
  by_cases c : Takes P.T st.logs id S
  swap
  · rw [if_pos c, if_pos (mt iff.2 c)]
    exact .pure ⟨rfl, h⟩
  rw [if_neg (not_not.2 c), if_neg (not_not.2 (iff.1 c))]
  obtain ⟨nd, hT, new, few⟩ := c
  simp only [via_bind, via_sample, via_pure]
  refine Sim.same _ fun xi => Sim.same _ fun w => Sim.same _ fun e => Sim.same _ fun sh => ?_
  have len := h.logs.length_eq
  have fresh : placeOf (st.logs ++ [⟨id, S, fun _ => none, fun _ => none⟩]) id = st.logs.length := by
    have : st.logs.findIdx (·.id = id) = st.logs.length := List.findIdx_eq_length.2 fun r hr => by simpa using new r hr
    simp [placeOf, List.findIdx_append, this, List.findIdx_cons]
  have step : ∀ j ∈ S.toFinset \ C, ∃ x', store P (st.signer j) ⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh j⟩ = some x' ∧ ∃ s,
      Keeps (.of g) K (pairKey C pair hidden) share (st.logs ++ [⟨id, S, fun _ => none, fun _ => none⟩])
        (u.2.2 ++ [⟨d, S.toFinset, sh, fun _ => none, fun _ => none, fun _ => none⟩]) j x' (rekey (pairKey C pair hidden) j
          { u.1 j with held := (u.1 j).held ++ [(⟨id, S, fun k => ((d k).val % 1024 : ℕ), 0⟩, .held)] }) s := fun j hj => by
    obtain ⟨s, k⟩ := h.signer j (mem_sdiff.1 hj).2
    have held : (u.1 j).held = s.held.map bare := k.held
    obtain ⟨x', e1, e2⟩ := store_spec (a := ⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh j⟩) k.is (lt_of_le_of_lt k.few few)
      ⟨nd, hT, fun c => by rw [val_low]; exact Nat.mod_lt _ (by decide)⟩ (by rw [k.keys.1]; exact List.mem_toFinset.1 (mem_sdiff.1 hj).1)
    refine ⟨x', e1, _, e2, k.keys, by simp only [rekey, held, List.map_append]; rfl, ?_, by simpa using k.few, fun b hb => ?_⟩
    · simp only [List.map_append, List.map_singleton]
      refine List.Nodup.append k.nodup (List.nodup_singleton _) fun n hn hn' => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
      obtain ⟨ρ, -, l1, -⟩ := k.live b hb
      exact new ρ (List.mem_of_getElem? l1) ((placeOf_id l1).trans (List.mem_singleton.1 hn'))
    · rcases List.mem_append.1 hb with hb | hb
      · exact (k.live b hb).append _ _
      · obtain rfl := List.mem_singleton.1 hb
        exact ⟨_, _, by rw [fresh]; exact List.getElem?_concat_length, by rw [fresh, len]; exact List.getElem?_concat_length, rfl, rfl,
          fun k => val_low _, rfl, rfl, rfl⟩
  refine .pure ⟨rfl, ?_, by simp only [h.ids, List.map_append]; rfl, forall₂_snoc h.logs ⟨rfl, rfl⟩, fun j hj => ?_⟩
  · simp only [h.failed, Bool.false_or, decide_eq_false_iff_not, not_exists]
    intro j
    split_ifs with c
    · obtain ⟨x', e, -⟩ := step j c
      simp [e]
    · simp
  · by_cases c : j ∈ S.toFinset \ C
    · obtain ⟨x', e, k⟩ := step j c
      simpa only [if_pos c, e, Option.getD_some] using k
    · obtain ⟨s, k⟩ := h.signer j hj
      simp only [if_neg c, Option.getD_some]
      exact ⟨s, k.is, k.keys, k.held, k.nodup, by simpa using k.few.trans (Nat.le_succ _), fun b hb => (k.live b hb).append _ _⟩
omit hp [Wide] in
theorem tied_hash (z) : Sim (Then C K share pair hidden g) (signers P g p C K (pairKey C pair hidden) (.hash z) st)
    (midAt C K share pair hidden g (.hash z) u) := by
  simp only [signers, midAt, mid, under, via_map, via_call, map_pure]
  exact .pure ⟨rfl, h⟩
omit hp h

theorem code_eq {P : Setting} {p} (hp : IsPublic p P) (g : (z : Point) → z.V P.N) (C K share)
    (pair hidden : Pairs P.N (Fin 32 → Fin 256)) {f : Fin P.N → sign.Signer} (hf : ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
      y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = pairKey C pair hidden j ∧ sign.Signer.new k = ok (f j))
    (B : Prog (Query P.N) Query.Reply (Bytes × Bytes)) (φ : Verdict) :
    Sim Eq (B.serve (signers P g p C K (pairKey C pair hidden))
        ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩ >>= fun r => pure (r.2.failed ∨
          φ r.1 fun m => ∃ ρ ∈ r.2.logs, ∀ j ∈ ρ.S, j ∉ C → ρ.msg j = some m))
      (Wins P C φ <$> ((B.serve (mid P C K share fun j i => ofFn (pair j i)) (Mid.start P)).via (ren (pairKey C pair hidden))).via
        fun z => pure (g z)) := by
  have start : Tied C K share pair hidden g ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩ (Mid.start P) := by
    refine ⟨rfl, rfl, .nil, fun j _ => ?_⟩
    obtain ⟨k, y, h1, h2, h3, h4, h5, h6⟩ := hf j
    have : f j = ⟨k, alloc.vec.Vec.new _, 0#u64, alloc.vec.Vec.new _⟩ := by simpa [sign.Signer.new, eq_comm] using h6
    exact ⟨⟨y, [], [], 0⟩, by show IsSigner _ (f j) _; rw [this]; exact ⟨h1, rfl, .nil, rfl⟩, ⟨h2, h3, h4, h5, rfl, rfl⟩, rfl, .nil, le_rfl,
      fun _ t => by cases t⟩
  have run := Sim.serve (h := signers P g p C K (pairKey C pair hidden)) (h' := midAt C K share pair hidden g) (fun x st u h => by
    rcases x with _ | _ | _ | _ | _
    exacts [tied_handoff h _ _ _ _ _, tied_one hp h _ _ _, tied_two hp h _ _, tied_three hp h _ _, tied_hash h _]) B start
  rw [via_via, funext (ren_via (pairKey C pair hidden) g), via_serve, ← bind_pure_comp]
  refine Sim.bind run ?_
  rintro ⟨out, st⟩ ⟨_, u⟩ ⟨rfl, t⟩
  refine .pure ?_
  show (st.failed = true ∨ φ out _) = φ out _
  rw [t.failed, Bool.false_eq_true, false_or]
  refine congrArg (φ out) (funext fun m => propext ⟨fun ⟨ρ, hρ, e⟩ => ?_, fun ⟨r, hr, e⟩ => ?_⟩)
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hρ
    have lt : i < u.2.2.length := t.logs.length_eq ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨m1, m2⟩ := forall₂_at t.logs hi (List.getElem?_eq_getElem lt)
    exact ⟨_, List.getElem_mem lt, fun j hj => m2 ▸ e j (List.mem_toFinset.1 (m1 ▸ (mem_sdiff.1 hj).1)) (mem_sdiff.1 hj).2⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    have lt : i < st.logs.length := t.logs.length_eq ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨m1, m2⟩ := forall₂_at t.logs (List.getElem?_eq_getElem lt) hi
    exact ⟨_, List.getElem_mem lt, fun j hj hc => m2 ▸ e j (mem_sdiff.2 ⟨m1 ▸ List.mem_toFinset.2 hj, hc⟩)⟩
end Refine.GyreHelped
