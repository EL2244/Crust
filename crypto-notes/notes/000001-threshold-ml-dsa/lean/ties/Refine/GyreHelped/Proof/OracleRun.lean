import Refine.GyreHelped.Proof.OracleModel
/-! # A whole run of the host between against the reduction and the model -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {P : Setting} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {share : Fin P.N → Layer.KeyShare lock P.N}
  {key : Fin P.N → Fin P.N → Bytes} {sk : Pair} {L : Name → List (Fin P.N)} {ids : List Name} {T : Table P.N}
  {U : Tab (Spot.V (C := C))} {m : Layer.State lock P.N} {D c a : ℕ}

/-- The attempts that holder `j` lists stand in the records at their stage. -/
structure Sees (L : Name → List (Fin P.N)) (ids : List Name) (ns : Recs P) (j : Fin P.N) (l : List (Attempt P × Stage)) : Prop where
  nodup : (l.map (·.1.id)).Nodup
  each : ∀ b ∈ l, b.1.id ∈ ids ∧ b.1.S = L b.1.id ∧ b.1.S.Nodup ∧
    ∃ r ∈ ns[ids.idxOf b.1.id]?, j ∈ r.S ∧ r.msg1 j = b.2.msg ∧ r.e2 j = b.2.reply ∧ r.v3 j = none
theorem idxOf_ne {a b : Name} (ha : a ∈ ids) (h : a ≠ b) : ids.idxOf a ≠ ids.idxOf b := fun t => h ((List.idxOf_inj ha).1 t)
/-- A step of another holder, or on another attempt. -/
theorem Sees.keep {ns : Recs P} {j l n r r'} (h : Sees L ids ns j l) (hr : ns[n]? = some r) (eS : r'.S = r.S)
    (e : (r'.msg1 j = r.msg1 j ∧ r'.e2 j = r.e2 j ∧ r'.v3 j = r.v3 j) ∨ ∀ b ∈ l, ids.idxOf b.1.id ≠ n) : Sees L ids (ns.set n r') j l :=
  ⟨h.nodup, fun b hb => by
    obtain ⟨h1, h2, h3, w, hw, h4⟩ := h.each b hb
    refine ⟨h1, h2, h3, ?_⟩
    by_cases c : n = ids.idxOf b.1.id
    · obtain ⟨e1, e2, e3⟩ := e.resolve_right fun t => t b hb c.symm
      subst c
      obtain rfl := Option.some.inj (hr.symm.trans hw)
      exact ⟨r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hr).1, by rwa [eS, e1, e2, e3]⟩
    · exact ⟨w, by rwa [Option.mem_def, List.getElem?_set_ne c], h4⟩⟩
theorem Sees.apart {ns : Recs P} {j l} (h : Sees L ids ns j l) {i : ℕ} {x} (hx : l[i]? = some x) :
    ∀ b ∈ l.eraseIdx i, ids.idxOf b.1.id ≠ ids.idxOf x.1.id := fun b hb => by
  obtain ⟨k, ne, hk⟩ := List.mem_eraseIdx_iff_getElem?.1 hb
  refine idxOf_ne (h.each b (List.mem_of_getElem? hk)).1 fun t => ne ?_
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  exact (h.nodup.getElem_inj_iff (i := k) (j := i) (hi := by simpa using l2) (hj := by simpa using l1)).1 (by simpa using t)
theorem Sees.drop {ns : Recs P} {j l} (h : Sees L ids ns j l) (i : ℕ) : Sees L ids ns j (l.eraseIdx i) :=
  ⟨h.nodup.sublist ((List.eraseIdx_sublist _ _).map _), fun b hb => h.each b (List.mem_of_mem_eraseIdx hb)⟩
theorem Sees.move {ns : Recs P} {j l} (h : Sees L ids ns j l) {i : ℕ} {x t t' r r'} (hx : l[i]? = some (x, t))
    (hr : ns[ids.idxOf x.id]? = some r) (eS : r'.S = r.S) (e : r'.msg1 j = t'.msg ∧ r'.e2 j = t'.reply ∧ r'.v3 j = none) :
    Sees L ids (ns.set (ids.idxOf x.id) r') j (l.set i (x, t')) := by
  obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 hx
  refine ⟨?_, fun b hb => ?_⟩
  · have := List.set_getElem_self (show i < (l.map (·.1.id)).length by simpa using lt)
    simp only [List.getElem_map, ex] at this
    simpa only [List.map_set, this] using h.nodup
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hb
    by_cases c : i = k
    · subst c
      rw [List.getElem?_set_self lt] at hk
      obtain rfl := Option.some.inj hk
      obtain ⟨h1, h2, h3, w, hw, h4, -⟩ := h.each _ (List.mem_of_getElem? hx)
      obtain rfl := Option.some.inj (hr.symm.trans hw)
      exact ⟨h1, h2, h3, r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hr).1, eS ▸ h4, e⟩
    · rw [List.getElem?_set_ne c] at hk
      exact (((h.drop i).keep hr eS (.inr (h.apart hx))).each b (List.mem_eraseIdx_iff_getElem?.2 ⟨k, Ne.symm c, hk⟩))

/-- The state on the left: the host between and its tables. -/
abbrev Left (P : Setting) (C : Finset (Fin P.N)) := Mid P × Tab (Spot.V (C := C))
/-- The state on the right: the reduction and the model. -/
abbrev Right (P : Setting) := ((Fin P.N → Signer P) × List Name × Table P.N) × Layer.State lock P.N
structure Both (D c : ℕ) (s : Left P C) (u : Right P) : Prop where
  z : u.1.1 = s.1.1
  ids : u.1.2.1 = s.1.2.1
  ns : u.2.nonces = s.1.2.2
  len : s.1.2.2.length = s.1.2.1.length
  room : digs u.1.2.2 + c ≤ D
  tie : ∃ L, Tie L s.1.2.1 u.1.2.2 s.2 u.2 ∧ ∀ j ∉ C, Sees L s.1.2.1 s.1.2.2 j (s.1.1 j).held
def onLeft {α : Type} (x : Split C (α × Mid P)) (U : Tab (Spot.V (C := C))) : Pg (α × Left P C) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> x.serve (peek Spot.law) U
def onRight (sk : Pair) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (share : Fin P.N → Layer.KeyShare lock P.N) {α : Type}
    (x : Up P.N (α × (Fin P.N → Signer P) × List Name × Table P.N)) (m : Layer.State lock P.N) : Pg (α × Right P) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> x.serve (model sk C K share) m
def Step (D c : ℕ) {α : Type} (r : α × Left P C) (r' : α × Right P) : Prop := r.1 = r'.1 ∧ Both D c r.2 r'.2

variable [Wide]
theorem answer_step {j x msg replies} {ask : Layer.Ask lock P.N} {back out E ns} (h : Tie L ids T U m) (hD : digs T + (c + 3 : ℕ) ≤ D)
    (few : replies.length ≤ 2) (hx : x.id ∈ ids) (hE : ∀ v v' w, E v v' → out v w = out v' w)
    (hb : ∀ d T U, Tie L ids T U m → link T ids (ids.idxOf x.id, msg, replies) = some d → Pays (Backs E L ids T ns) (pot D c a U)
      ((back d).serve (peek Spot.law) U) (model sk C K share (.inr ask) m) fun r => pot D c a r.2) :
    Pays (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = (ids, ns) ∧ r'.1.2.1 = ids ∧ r'.2.nonces = ns ∧ digs r'.1.2.2 + c ≤ D ∧
        Tie L ids r'.1.2.2 r.2 r'.2) (pot D (c + 3) a U) ((answer P C key ids j x msg replies back out).serve (peek Spot.law) U)
      ((forward P C key ids T j x msg replies ask out).serve (model sk C K share) m) fun r => pot D c a r.2 := by
  have hN := P.signers.2.2
  simp only [answer, forward, serve_seq, serve_look, bind_map_left, serve_call, serve_pure]
  refine ((read_step hN h _ ((chain_reads _).1.mono (by omega)) (chain_reads _).2 hD).and_right chain_found).bind ?_
  rintro ⟨d, U₁⟩ ⟨_, T₁⟩ ⟨⟨rfl, t, s, -⟩, found⟩
  refine (hb d T₁ U₁ t (link_idxOf hx found)).bind ?_
  rintro ⟨⟨v, ns'⟩, U₂⟩ ⟨v', m₂⟩ ⟨e, ⟨rfl, k⟩, t₂⟩
  refine (read_step (c := c) (k := 0) hN t₂ _ (padFrom_dig _) (padFrom_lock _) s).bind ?_
  rintro ⟨w, U₃⟩ ⟨_, T₃⟩ ⟨rfl, t₃, s₃, -⟩
  exact .pure ⟨hE _ _ _ e, rfl, rfl, k, s₃, t₃⟩ le_rfl

omit [Wide] in
theorem relay_step {τ : Type} {s : Left P C} {u : Right P} (h : Both D (c + 3) s u) {j small step} {known : Option τ} {f f'}
    (err : j ∉ C → ∀ L, (∀ j ∉ C, Sees L s.1.2.1 s.1.2.2 j (s.1.1 j).held) → (∃ e, step.1 = .error e) → Sees L s.1.2.1 s.1.2.2 j step.2.held)
    (ok : j ∉ C → ∀ L, Tie L s.1.2.1 u.1.2.2 s.2 u.2 → (∀ j ∉ C, Sees L s.1.2.1 s.1.2.2 j (s.1.1 j).held) → ∀ w, step.1 = .ok w →
      ∃ x ns, known = some x ∧ ns.length = s.1.2.2.length ∧ Sees L s.1.2.1 ns j step.2.held ∧
        (∀ i ∉ C, i ≠ j → Sees L s.1.2.1 ns i (s.1.1 i).held) ∧
        Pays (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = (s.1.2.1, ns) ∧ r'.1.2.1 = s.1.2.1 ∧ r'.2.nonces = ns ∧ digs r'.1.2.2 + c ≤ D ∧
          Tie L s.1.2.1 r'.1.2.2 r.2 r'.2) (pot D (c + 3) a s.2) ((f x).serve (peek Spot.law) s.2) ((f' x).serve (model sk C K share) u.2)
          fun r => pot D c a r.2) :
    Pays (Step D c) (pot D (c + 3) a s.2) (onLeft (relayWith C s.1 j small step known f) s.2)
      (onRight sk C K share (relayWith C u.1 j small step known f') u.2) fun r => pot D c a r.2.2 := by
  have room : digs u.1.2.2 + c ≤ D := le_trans (by gcongr; exact_mod_cast Nat.le_add_right _ _) h.room
  have less : pot D c a s.2 ≤ pot D (c + 3) a s.2 := pot_mono le_rfl (Nat.le_add_right _ _) le_rfl
  unfold onLeft onRight relayWith
  by_cases hj : j ∈ C
  · simp only [if_pos hj, serve_pure, map_pure]; exact .pure ⟨rfl, { h with room := room }⟩ less
  by_cases hs : small
  swap
  · simp only [if_neg hj, if_pos hs, serve_pure, map_pure]; exact .pure ⟨rfl, { h with room := room }⟩ less
  simp only [if_neg hj, if_neg (not_not.2 hs)]
  obtain ⟨L, t, see⟩ := h.tie
  rcases e : step.1 with x | w
  · simp only [serve_pure, map_pure]
    refine .pure ⟨rfl, by rw [h.z], h.ids, h.ns, h.len, room, L, t, fun i hi => ?_⟩ less
    by_cases k : i = j
    · subst k; simpa only [update_self] using err hj L see ⟨x, e⟩
    · simpa only [update_of_ne k] using see i hi
  · obtain ⟨x, ns, rfl, len, s1, s2, pay⟩ := ok hj L t see w e
    simp only [serve_seq, serve_pure, _root_.map_bind, map_pure]
    refine pay.bind ?_
    rintro ⟨⟨b, _⟩, U'⟩ ⟨⟨_, _, T'⟩, m'⟩ ⟨rfl, rfl, rfl, k, room', t'⟩
    refine .pure ⟨rfl, by rw [h.z], rfl, k, len.trans h.len, room', L, t', fun i hi => ?_⟩ le_rfl
    by_cases k : i = j
    · subst k; simpa only [update_self] using s1
    · simpa only [update_of_ne k] using s2 i hi k

omit [Wide] in
theorem others {ns : Recs P} {z : Fin P.N → Signer P} (see : ∀ j ∉ C, Sees L ids ns j (z j).held) {j n r r'} (hr : ns[n]? = some r)
    (eS : r'.S = r.S) (e : ∀ i ≠ j, r'.msg1 i = r.msg1 i ∧ r'.e2 i = r.e2 i ∧ r'.v3 i = r.v3 i) :
    ∀ i ∉ C, i ≠ j → Sees L ids (ns.set n r') i (z i).held := fun i hi ne => (see i hi).keep hr eS (.inl (e i ne))

variable {s : Left P C} {u : Right P}
theorem both_one (h : Both D (c + 3) s u) (j msg b) : Pays (Step D c) (pot D (c + 3) a s.2)
    (onLeft (mid P C K share key (.round1 j msg b) s.1) s.2) (onRight sk C K share (lazyShim P C key (.round1 j msg b) u.1) u.2)
    fun r => pot D c a r.2.2 := by
  obtain ⟨⟨z, ids, T⟩, m⟩ := u
  obtain rfl : z = s.1.1 := h.z
  obtain rfl : ids = s.1.2.1 := h.ids
  simp only [mid, lazyShim]
  have two := cases_one (O := blank) (s := s.1.1 j) (z := { s.1.1 j with held := (s.1.1 j).held.map bare }) rfl msg b
  refine relay_step h (fun hj L see ⟨e, he⟩ => ?_) fun hj L t see w he => ?_
  · rcases two with ⟨_, e1, -⟩ | ⟨id, x, e1, e2⟩
    · rw [e1]; exact see j hj
    · rw [round1_ok e1 e2] at he; cases he
  rcases two with ⟨_, e1, -⟩ | ⟨id, x, e1, e2⟩
  · rw [e1] at he; cases he
  obtain rfl : x.id = id := place_id e2
  obtain ⟨k1, -, -, r, hr, k4, k5, k6, k7⟩ := (see j hj).each _ (List.mem_of_getElem? e2)
  refine ⟨x, s.1.2.2.set (s.1.2.1.idxOf x.id) { r with msg1 := update r.msg1 j (some msg) }, by simp only [Signer.at1, e1, Option.bind_eq_bind, Option.bind_some]; rw [e2]; rfl, List.length_set,
    by rw [round1_ok e1 e2]; exact (see j hj).move (t' := .first msg) e2 hr rfl ⟨update_self .., k6, k7⟩,
    others see hr rfl fun i ne => ⟨update_of_ne ne .., rfl, rfl⟩, ?_⟩
  rw [← h.ns] at hr ⊢
  refine answer_step (ask := .round1 (s.1.2.1.idxOf x.id) j msg) (E := Eq) t h.room (Nat.zero_le 2) k1 (fun _ _ _ e => by rw [e]) fun d T U t e => ?_
  exact back1_step t e hr ⟨k4, hj, k5⟩
theorem both_two (h : Both D (c + 3) s u) (j b) : Pays (Step D c) (pot D (c + 3) a s.2)
    (onLeft (mid P C K share key (.round2 j b) s.1) s.2) (onRight sk C K share (lazyShim P C key (.round2 j b) u.1) u.2)
    fun r => pot D c a r.2.2 := by
  obtain ⟨⟨z, ids, T⟩, m⟩ := u
  obtain rfl : z = s.1.1 := h.z
  obtain rfl : ids = s.1.2.1 := h.ids
  simp only [mid, lazyShim]
  have two := cases_two (O := blank) (s := s.1.1 j) (z := { s.1.1 j with held := (s.1.1 j).held.map bare }) rfl b
  refine relay_step h (fun hj L see ⟨e, he⟩ => ?_) fun hj L t see w he => ?_
  · rcases two with ⟨_, e1, -⟩ | ⟨id, y, x, msg, e1, e2⟩
    · rw [e1]; exact see j hj
    · rw [round2_ok e1 e2] at he; cases he
  rcases two with ⟨_, e1, -⟩ | ⟨id, y, x, msg, e1, e2⟩
  · rw [e1] at he; cases he
  obtain rfl : x.id = id := place_id e2
  obtain ⟨k1, -, -, r, hr, k4, k5, k6, k7⟩ := (see j hj).each _ (List.mem_of_getElem? e2)
  refine ⟨(x, msg, y), s.1.2.2.set (s.1.2.1.idxOf x.id) { r with e2 := update r.e2 j (some y) }, by simp only [Signer.at2, e1, Option.bind_eq_bind, Option.bind_some]; rw [e2]; rfl, List.length_set,
    by rw [round2_ok e1 e2]; exact (see j hj).move (t' := .second msg y) e2 hr rfl ⟨k5, update_self .., k7⟩,
    others see hr rfl fun i ne => ⟨rfl, update_of_ne ne .., rfl⟩, ?_⟩
  rw [← h.ns] at hr ⊢
  refine answer_step (ask := .round2 (s.1.2.1.idxOf x.id) j y) (E := Eq) t h.room (Nat.le_succ 1) k1 (fun _ _ _ e => by rw [e]) fun d T U t e => ?_
  exact back2_step t e hr (mem_sdiff.2 ⟨k4, hj⟩) k5 k6
theorem both_three (ht : P.t = image P.a.2 sk) (h : Both D (c + 3) s u) (j b) : Pays (Step D c) (pot D (c + 3) a s.2)
    (onLeft (mid P C K share key (.round3 j b) s.1) s.2) (onRight sk C K share (lazyShim P C key (.round3 j b) u.1) u.2)
    fun r => pot D c a r.2.2 := by
  obtain ⟨⟨z, ids, T⟩, m⟩ := u
  obtain rfl : z = s.1.1 := h.z
  obtain rfl : ids = s.1.2.1 := h.ids
  simp only [mid, lazyShim]
  by_cases hj : j ∈ C
  · simp only [dif_pos hj, relayWith, if_pos hj, onLeft, onRight, serve_pure, map_pure]
    exact .pure ⟨rfl, { h with room := le_trans (by gcongr; exact_mod_cast Nat.le_add_right _ _) h.room }⟩
      (pot_mono le_rfl (Nat.le_add_right _ _) le_rfl)
  rw [dif_neg hj]
  have two := cases_three (O := blank) (s := s.1.1 j) (z := { s.1.1 j with held := (s.1.1 j).held.map bare }) rfl b
  refine relay_step h (fun hj L see ⟨e, he⟩ => ?_) fun _ L t see w he => ?_
  · rcases two with ⟨_, e1, -⟩ | ⟨id, psi, psi', x, msg, y, e1, e2⟩
    · rw [e1]; exact see j hj
    · rw [round3_ok e1 e2]; exact (see j hj).drop _
  rcases two with ⟨_, e1, -⟩ | ⟨id, psi, psi', x, msg, y, e1, e2⟩
  · rw [e1] at he; cases he
  obtain rfl : x.id = id := place_id e2
  obtain ⟨k1, k2, k3, r, hr, k4, k5, k6, k7⟩ := (see j hj).each _ (List.mem_of_getElem? e2)
  refine ⟨(x, msg, y, psi, psi'), s.1.2.2.set (s.1.2.1.idxOf x.id) { r with v3 := update r.v3 j (some (psi, psi')) },
    by simp only [Signer.at3, e1, Option.bind_eq_bind, Option.bind_some]; rw [e2]; rfl, List.length_set,
    by rw [round3_ok e1 e2]; exact ((see j hj).drop _).keep (r' := { r with v3 := update r.v3 j (some (psi, psi')) }) hr rfl
        (.inr ((see j hj).apart e2)),
    others see hr rfl fun i ne => ⟨rfl, rfl, update_of_ne ne ..⟩, ?_⟩
  rw [← h.ns] at hr ⊢
  dsimp only at k2 k3 ⊢
  refine answer_step (ask := .round3 (s.1.2.1.idxOf x.id) j psi psi') (E := fun v v' => ∀ w,
    Third.flat (L x.id) (v.getD 0 + w) = Third.flat (L x.id) (v'.getD 0 + w)) t h.room le_rfl k1
    (fun _ _ _ e => by rw [k2, e]) fun d T U t e => ?_
  rw [k2]
  exact back3_step (j := ⟨j, hj⟩) ht t (List.getElem?_idxOf k1) (k2 ▸ k3) e hr k4 k5 k6 k7

omit [Wide] in
theorem both_handoff (h : Both D c s u) (id d S named coord) : Pays (Step D c) (pot D c a s.2)
    (onLeft (mid P C K share key (.handoff id d S named coord) s.1) s.2)
    (onRight sk C K share (lazyShim P C key (.handoff id d S named coord) u.1) u.2) fun r => pot D c a r.2.2 := by
  simp only [mid, lazyShim, shim, h.z, h.ids, onLeft, onRight]
  split_ifs with k
  swap
  · simp only [serve_pure, map_pure, pure_bind]
    exact .pure ⟨rfl, rfl, rfl, h.ns, h.len, h.room, h.tie⟩ le_rfl
  obtain ⟨nd, hT, new, -⟩ := k
  have card : ¬ S.toFinset.card ≠ P.T := by rw [List.toFinset_card_of_nodup nd, hT]; simp
  simp only [serve_seq, serve_call, serve_pure, serve_sample, model_handoff card, _root_.map_bind, LawfulMonad.bind_assoc, bind_map_left,
    pure_bind, map_pure]
  refine (Pays.of_sim (Sim.refl _)).bind fun xi _ e => e ▸ (Pays.of_sim (Sim.refl _)).bind fun w _ e => e ▸
    (Pays.of_sim (Sim.refl _)).bind fun x _ e => e ▸ (Pays.of_sim (Sim.refl _)).bind fun sh _ e => e ▸ ?_
  obtain ⟨L, t, see⟩ := h.tie
  refine .pure ⟨rfl, rfl, rfl, by rw [h.ns], by simp [h.len], h.room, update L id S, t.name new S _, fun j hj => ?_⟩ le_rfl
  have old : ∀ r, ∀ b ∈ (s.1.1 j).held, b.1.id ∈ s.1.2.1 ++ [id] ∧ b.1.S = update L id S b.1.id ∧ b.1.S.Nodup ∧
      ∃ w ∈ (s.1.2.2 ++ [r])[(s.1.2.1 ++ [id]).idxOf b.1.id]?, j ∈ w.S ∧ w.msg1 j = b.2.msg ∧ w.e2 j = b.2.reply ∧ w.v3 j = none :=
    fun r b hb => by
      obtain ⟨h1, h2, h3, w, hw, h4⟩ := (see j hj).each b hb
      refine ⟨List.mem_append_left _ h1, by rwa [update_of_ne (by exact fun t => new (t ▸ h1))], h3, w, ?_, h4⟩
      rw [Option.mem_def, List.idxOf_append_of_mem h1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1, hw]
  dsimp only
  split_ifs with k
  · refine ⟨?_, fun b hb => ?_⟩
    · simp only [List.map_append, List.map_singleton]
      refine List.Nodup.append (see j hj).nodup (List.nodup_singleton _) fun n hn hn' => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
      exact new (List.mem_singleton.1 hn' ▸ ((see j hj).each b hb).1)
    · rcases List.mem_append.1 hb with hb | hb
      · exact old _ b hb
      · obtain rfl := List.mem_singleton.1 hb
        refine ⟨by simp, by simp, nd, ⟨d, S.toFinset, sh, fun _ => none, fun _ => none, fun _ => none⟩, ?_, (mem_sdiff.1 k).1, rfl, rfl, rfl⟩
        rw [Option.mem_def, List.idxOf_append_of_notMem new, List.idxOf_cons_self, add_zero, ← h.len]
        exact List.getElem?_concat_length
  · exact ⟨(see j hj).nodup, old _⟩

theorem both_hash (h : Both D (c + 1) s u) (z) : Pays (Step D c) (pot D (c + 1) (a + 1) s.2)
    (onLeft (mid P C K share key (.hash z) s.1) s.2) (onRight sk C K share (lazyShim P C key (.hash z) u.1) u.2)
    fun r => pot D c a r.2.2 := by
  have hN := P.signers.2.2
  obtain ⟨L, t, see⟩ := h.tie
  have room : digs u.1.2.2 + c ≤ D := le_trans (by gcongr; exact_mod_cast Nat.le_add_right _ _) h.room
  have plain (z : Point) (free : ∀ y, z = .head y → ∀ x, ¬ Names u.1.2.2 s.1.2.1 x y) : Pays (Step D c) (pot D (c + 1) (a + 1) s.2)
      (onLeft ((·, s.1) <$> call (R := Spot.V) (.pub z)) s.2)
      (onRight sk C K share (look z u.1.2.2 >>= fun r => pure (r.1, u.1.1, u.1.2.1, r.2)) u.2) fun r => pot D c a r.2.2 := by
    have := serve_look (call (R := Point.V P.N) z) u.1.2.2 (model sk C K share) u.2
    simp only [serve_call] at this
    simp only [onLeft, onRight, serve_map, serve_call, this, Functor.map_map, bind_pure_comp]
    refine .map_left (.map_right (((look_step hN t free (le_trans (by gcongr; exact_mod_cast Bool.toNat_le _) h.room)).mono
      (pot_mono le_rfl (by gcongr; exact Bool.toNat_le _) (by gcongr; exact Bool.toNat_le _))).imp fun r r' ⟨e, t', k, _⟩ =>
        ⟨⟨e, h.z, h.ids, h.ns, h.len, k, L, t', see⟩, le_rfl⟩))
  rcases z with z | z | z
  · exact plain _ nofun
  swap
  · exact plain _ nofun
  have less : pot D c a s.2 ≤ pot D (c + 1) (a + 1) s.2 := pot_mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  simp only [mid, lazyShim, h.ids]
  rcases e : u.1.2.2 (.head z) with _ | v
  swap
  · simp only [onLeft, onRight, serve_map, serve_call, look, e, peek_some _ ((t.head z v).2 (.inl e)), pure_bind, serve_pure, map_pure]
    exact .pure ⟨rfl, h.z, rfl, h.ns, h.len, room, L, t, see⟩ less
  by_cases k : ∃ x, Names u.1.2.2 s.1.2.1 x z
  swap
  · have : (some? fun x => Names u.1.2.2 s.1.2.1 x z ∧ ∀ y, Names u.1.2.2 s.1.2.1 y z → y = x) = none := dif_neg fun ⟨x, n, _⟩ => k ⟨x, n⟩
    simp only [this]
    rw [← h.ids]
    exact plain (.head z) fun y w x n => k ⟨x, by cases w; exact n⟩
  obtain ⟨x, e', n, -⟩ := some?_exists (R := fun x => Names u.1.2.2 s.1.2.1 x z ∧ ∀ y, Names u.1.2.2 s.1.2.1 y z → y = x)
    (k.imp fun x n => ⟨n, fun y n' => n'.left hN t.clash t.nodup n⟩)
  simp only [e', onLeft, onRight, serve_map, serve_call, serve_seq, serve_pure, model_oracle, Layer.oracleAt, Functor.map_map,
    LawfulMonad.bind_assoc, pure_bind]
  have at' := t.at_lock hN n e
  have room' (v) : digs (update u.1.2.2 (.head z) (some v)) + c ≤ D := le_trans (by grw [digs_put]; simp [isDig]) room
  have free {m : Layer.State lock P.N} {v} (hv : m.table x = some v) : ∀ y, Point.head z = .head y → ∀ x', Names u.1.2.2 s.1.2.1 x' y →
      m.table x' = none ∨ HEq (m.table x') (some v) := fun y w x' n' => by
    obtain rfl := Point.head.inj w
    exact .inr (heq_of_eq (n'.left hN t.clash t.nodup n ▸ hv))
  rcases k : u.2.table x with _ | v
  · simp only [peek_none _ (at'.trans k), _root_.map_bind, map_pure, LawfulMonad.bind_assoc, pure_bind]
    refine (Pays.of_sim (Sim.refl (sample (unif Head)))).bind ?_
    rintro v _ rfl
    have := (t.mirrored (inst := fun a b => Classical.propDecidable (a = b)) hN n e v).put e v (noClash_other t.clash rfl _)
      (free (by simp only [update_self]))
    rw [update_idem] at this
    refine .pure ⟨rfl, h.z, rfl, h.ns, h.len, room' v, L, this, see⟩ ?_
    unfold pot
    grw [pend_head hN]
    simp only [ENat.toENNReal_add, ENat.toENNReal_one, add_mul, one_mul, Nat.cast_add, Nat.cast_one]
    exact le_add_right (le_of_eq (by ring)) |>.trans (le_of_eq (add_assoc ..))
  · simp only [peek_some _ (at'.trans k), map_pure, pure_bind]
    have := t.put e v (noClash_other t.clash rfl _) (free k)
    rw [(update_eq_self_iff (f := s.2)).2 (at'.trans k).symm] at this
    exact .pure ⟨rfl, h.z, rfl, h.ns, h.len, room' v, L, this, see⟩ less

theorem run_pays (ht : P.t = image P.a.2 sk) {α : Type} (B : Prog (Query P.N) Query.Reply α) {Q R : ℕ} (hQ : B.Calls Query.isHash Q)
    (hR : B.Calls Query.isRound R) (nc : NoClash T) (hD : digs T + (Q + 3 * R : ℕ) ≤ D) :
    Pays (fun r r' => r.1.1 = r'.1.1 ∧ r'.2.nonces = r.1.2.2.2) (pot D (Q + 3 * R) Q (emb C T))
      ((B.serve (mid P C K share key) (Mid.start P)).serve (peek Spot.law) (emb C T))
      ((B.serve (lazyShim P C key) ((Mid.start P).1, [], T)).serve (model sk C K share) .empty) fun _ => 0 := by
  have main := Pays.serve (h := fun x (s : Left P C) => onLeft (mid P C K share key x s.1) s.2)
    (h' := fun x (u : Right P) => onRight sk C K share (lazyShim P C key x u.1) u.2) (o := Query.isHash) (o' := Query.isRound)
    (Inv := fun a b => Both D (a + 3 * b)) (Ψ := fun a b s => pot D (a + 3 * b) a s.2) (E := fun _ => 0) ?_ (fun _ _ _ => bot_le) B
    (s := (Mid.start P, emb C T)) (t := (((Mid.start P).1, [], T), .empty)) hQ hR ?_
  · rw [serve_serve_pair, serve_serve_pair]
    exact .map_left (.map_right (main.imp fun r r' ⟨e, _, _, k⟩ => ⟨⟨e, k.ns⟩, le_rfl⟩))
  · intro x s u a b ha hb h
    have round : 1 ≤ b → a + 3 * b = a - 0 + 3 * (b - 1) + 3 := by omega
    rcases x with _ | _ | _ | _ | z
    · exact both_handoff h _ _ _ _ _
    · have := round hb; rw [this] at h ⊢; exact both_one h _ _ _
    · have := round hb; rw [this] at h ⊢; exact both_two h _ _
    · have := round hb; rw [this] at h ⊢; exact both_three ht h _ _
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, (Nat.sub_add_cancel ha).symm⟩
      have : a + 1 + 3 * b = a + 3 * b + 1 := by omega
      rw [this] at h ⊢
      exact both_hash h z
  · exact ⟨rfl, rfl, rfl, rfl, hD, fun _ => [], ⟨.nil, nc, fun _ => rfl, fun _ => rfl, fun z v => ⟨.inl, fun k => k.elim id
      fun ⟨_, _, k⟩ => nomatch k⟩, fun _ k => absurd rfl k, fun _ k => absurd rfl k, nofun, nofun, nofun, fun _ _ k => absurd rfl k⟩,
      fun j _ => ⟨.nil, nofun⟩⟩
end Refine.GyreHelped
