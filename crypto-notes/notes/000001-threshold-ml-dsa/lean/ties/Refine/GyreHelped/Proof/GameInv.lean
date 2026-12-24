import Refine.GyreHelped.Proof.GamePads
/-! # The relation between the two games -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable {N : ℕ}

theorem some?_spec {α : Type} {R : α → Prop} {x} (h : some? R = some x) : R x := by
  unfold some? at h
  split at h
  · rename_i e; obtain rfl := Option.some.inj h; exact e.choose_spec
  · cases h
theorem some?_exists {α : Type} {R : α → Prop} (h : ∃ x, R x) : ∃ x, some? R = some x ∧ R x :=
  ⟨_, dif_pos h, h.choose_spec⟩
theorem some?_ok {α : Type} {r : Result α} {y : α} (h : r = ok y) : (some? fun y => r = ok y) = some y := by
  obtain ⟨x, h1, h2⟩ := some?_exists (R := fun y => r = ok y) ⟨y, h⟩
  rw [h1, (by simpa using h2.symm.trans h : x = y)]
theorem settle_spec {r} {out : Except Abort Bytes} {Q : sign.Signer → Prop} (h : r ⦃ a x => Gives Sent a out ∧ Q x ⦄) :
    ∃ x, settle r = some (out, x) ∧ Q x := by
  obtain ⟨⟨a, x⟩, e, h1, h2⟩ := WP.spec_imp_exists h
  refine ⟨x, ?_, h2⟩
  rw [settle, some?_ok e]
  rcases a with v | e <;> rcases out with e' | w <;> simp only [Gives, Sent] at h1 <;> simp [h1]
theorem slice?_small {b : Bytes} (h : Small b) : ∃ v, slice? b = some v ∧ bytes v.val = b ∧ Small v.val :=
  ⟨_, dif_pos h, by simp, by simpa [Small] using h⟩
theorem slice?_big {b : Bytes} (h : ¬ Small b) : slice? b = none := dif_neg h

/-! ## Records -/
theorem placeOf_eq (logs : List (Log N)) (id : Name) : placeOf logs id = (logs.map (·.id)).idxOf id := by
  induction logs with
  | nil => rfl
  | cons r l ih =>
    simp only [placeOf, List.findIdx_cons, List.map_cons, List.idxOf_cons] at ih ⊢
    rw [ih]; congr 1
    rw [Bool.eq_iff_iff]; simp
theorem placeOf_id {logs : List (Log N)} {id ρ} (h : logs[placeOf logs id]? = some ρ) : ρ.id = id := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact of_decide_eq_true (List.findIdx_getElem (p := fun r : Log N => decide (r.id = id)) (xs := logs) (w := lt))
theorem ids_set {logs : List (Log N)} {n ρ ρ'} (h : logs[n]? = some ρ) (e : ρ'.id = ρ.id) :
    (logs.set n ρ').map (·.id) = logs.map (·.id) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e]
  simpa using List.set_getElem_self (show n < (logs.map (·.id)).length by simpa using lt)
/-- The signers of the attempt at a place. -/
def signersAt (logs : List (Log N)) (n : ℕ) : Option (Finset (Fin N)) := logs[n]?.map (·.S.toFinset)
theorem signersAt_set {logs : List (Log N)} {n ρ ρ'} (h : logs[n]? = some ρ) (e : ρ'.S = ρ.S) :
    signersAt (logs.set n ρ') = signersAt logs := by
  funext k
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  by_cases c : n = k
  · subst c; simp [signersAt, lt, e]
  · simp [signersAt, c]
/-- A record against a nonce of the model. -/
def Match (ρ : Log N) (r : Layer.NonceRec lock N) : Prop := r.S = ρ.S.toFinset ∧ r.msg1 = ρ.msg ∧ r.e2 = ρ.e
theorem forall₂_set' {α β : Type} {R : α → β → Prop} {u v} (h : List.Forall₂ R u v) (i : ℕ) {a b} (r : R a b) :
    List.Forall₂ R (u.set i a) (v.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i with
    | zero => exact .cons r t
    | succ i => exact .cons h (ih i)
theorem forall₂_at {α β : Type} {R : α → β → Prop} {u v} (h : List.Forall₂ R u v) {i : ℕ} {a b} (ha : u[i]? = some a)
    (hb : v[i]? = some b) : R a b := by
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact (List.forall₂_iff_get.1 h).2 i l1 l2

def Stage.msg : Stage → Option Bytes | .held => none | .first m => some m | .second m _ => some m
def Stage.reply : Stage → Option (Fin 308 → Fq) | .second _ e => some e | _ => none
variable {P : Setting}
/-- An attempt without its share. -/
def bare (b : Attempt P × Stage) : Attempt P × Stage := ({ b.1 with share := 0 }, b.2)
theorem place_bare {s z : Signer P} (h : z.held = s.held.map bare) (id : Name) : z.place id = s.place id := by
  simp only [Signer.place, h, List.findIdx_map]; rfl

/-- The attempt `b` of holder `j` is the model's nonce at the place of its name, in the same stage. -/
def Live (logs : List (Log P.N)) (ns : List (Layer.NonceRec lock P.N)) (j : Fin P.N) (b : Attempt P × Stage) : Prop :=
  ∃ ρ r, logs[placeOf logs b.1.id]? = some ρ ∧ ns[placeOf logs b.1.id]? = some r ∧ ρ.S = b.1.S ∧ b.1.share = r.share j ∧
    (∀ k, (b.1.d k).val = (r.d k).val % 1024) ∧ r.msg1 j = b.2.msg ∧ r.e2 j = b.2.reply ∧ r.v3 j = none
theorem Live.set {logs ns j} {b : Attempt P × Stage} (h : Live logs ns j b) {n ρ ρ' r r'} (hρ : logs[n]? = some ρ) (hr : ns[n]? = some r)
    (e1 : ρ'.id = ρ.id) (e2 : ρ'.S = ρ.S) (e3 : r'.d = r.d) (e4 : r'.share = r.share) {t : Stage}
    (at' : placeOf logs b.1.id = n → r'.msg1 j = t.msg ∧ r'.e2 j = t.reply ∧ r'.v3 j = none) (off : placeOf logs b.1.id ≠ n → t = b.2) :
    Live (logs.set n ρ') (ns.set n r') j (b.1, t) := by
  obtain ⟨σ, w, h1, h2, h3, h4, h5, h6⟩ := h
  unfold Live
  rw [placeOf_eq, ids_set hρ e1, ← placeOf_eq]
  by_cases c : placeOf logs b.1.id = n
  · rw [c] at h1 h2 ⊢
    obtain rfl := Option.some.inj (hρ.symm.trans h1)
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    exact ⟨ρ', r', by simp [(List.getElem?_eq_some_iff.1 h1).1], by simp [(List.getElem?_eq_some_iff.1 h2).1], e2 ▸ h3, e4 ▸ h4, e3 ▸ h5,
      at' c⟩
  · exact ⟨σ, w, by rwa [List.getElem?_set_ne (Ne.symm c)], by rwa [List.getElem?_set_ne (Ne.symm c)], h3, h4, h5, off c ▸ h6⟩
theorem Live.append {logs ns j} {b : Attempt P × Stage} (h : Live logs ns j b) (l l') : Live (logs ++ l) (ns ++ l') j b := by
  obtain ⟨σ, w, h1, h2, h3⟩ := h
  have lt := (List.getElem?_eq_some_iff.1 h1).1
  have : placeOf (logs ++ l) b.1.id = placeOf logs b.1.id := by
    unfold placeOf at lt ⊢
    rw [List.findIdx_append, if_pos lt]
  exact ⟨σ, w, by rw [this, List.getElem?_append_left lt, h1],
    by rw [this, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1, h2], h3⟩

variable (O : Oracles) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (key : Fin P.N → Fin P.N → Bytes)
  (share : Fin P.N → Layer.KeyShare lock P.N)
/-- The value `x` of holder `j` holds `s`, whose public part `z` the reduction keeps. -/
structure Keeps (logs : List (Log P.N)) (ns : List (Layer.NonceRec lock P.N)) (j : Fin P.N) (x : sign.Signer) (z s : Signer P) :
    Prop where
  is : IsSigner O x s
  keys : s.key.me = j ∧ s.key.share = share j ∧ s.key.K = K j ∧ s.key.holder = key j ∧ z.key.me = j ∧ z.key.holder = key j
  held : z.held = s.held.map bare
  nodup : (s.held.map (·.1.id)).Nodup
  few : s.held.length ≤ logs.length
  live : ∀ b ∈ s.held, Live logs ns j b
/-- The state of the reduction beside that of the model's game. -/
abbrev Joint (P : Setting) := ((Fin P.N → Signer P) × List Name) × Layer.State lock P.N
structure Good (st : State P.N) (u : Joint P) : Prop where
  failed : st.failed = false
  ids : u.1.2 = st.logs.map (·.id)
  logs : List.Forall₂ Match st.logs u.2.nonces
  one : Tabs C (signersAt st.logs) (·.1) st.pairs1 u.2.pads1
  two : Tabs C (signersAt st.logs) (·.1) st.pairs2 u.2.pads2
  three : Tabs C (signersAt st.logs) (·.1) st.pairs3 u.2.pads3
  table : u.2.table = st.table
  signer : ∀ j ∉ C, ∃ s, Keeps O K key share st.logs u.2.nonces j (st.signer j) (u.1.1 j) s

variable {O C K key share}
/-- A step of holder `j` leaves the others as they are. -/
theorem Keeps.other {logs ns i x z s} (h : Keeps O K key share logs ns i x z s) {n ρ ρ' r r'} (hρ : logs[n]? = some ρ)
    (hr : ns[n]? = some r) (e1 : ρ'.id = ρ.id) (e2 : ρ'.S = ρ.S) (e3 : r'.d = r.d) (e4 : r'.share = r.share)
    (e5 : r'.msg1 i = r.msg1 i ∧ r'.e2 i = r.e2 i ∧ r'.v3 i = r.v3 i) : Keeps O K key share (logs.set n ρ') (ns.set n r') i x z s :=
  { h with
    few := by simpa using h.few
    live := fun b hb => (h.live b hb).set hρ hr e1 e2 e3 e4 (fun c => by
      obtain ⟨σ, w, -, h2, -, -, -, h6⟩ := h.live b hb
      rw [c] at h2
      obtain rfl := Option.some.inj (hr.symm.trans h2)
      rw [e5.1, e5.2.1, e5.2.2]; exact h6) fun _ => rfl }
/-- The other attempts of a holder bear other names, so they lie at other places. -/
theorem Keeps.apart {logs ns j x z s} (h : Keeps O K key share logs ns j x z s) {i k : ℕ} {a b} (ha : s.held[i]? = some a)
    (hb : s.held[k]? = some b) (ne : k ≠ i) : placeOf logs b.1.id ≠ placeOf logs a.1.id := fun c => by
  obtain ⟨σ, -, h1, -⟩ := h.live a (List.mem_of_getElem? ha)
  obtain ⟨σ', -, h2, -⟩ := h.live b (List.mem_of_getElem? hb)
  have e : b.1.id = a.1.id := by rw [← placeOf_id h1, ← placeOf_id h2]; rw [c, h1] at h2; rw [Option.some.inj h2]
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact ne ((h.nodup.getElem_inj_iff (i := k) (j := i) (hi := by simpa using l2) (hj := by simpa using l1)).1 (by simpa using e))
/-- Holder `j` moves one attempt to a new stage. -/
theorem Keeps.move {logs ns j x z s} (h : Keeps O K key share logs ns j x z s) {i a t t' x'} (ha : s.held[i]? = some (a, t))
    (hx : IsSigner O x' { s with held := s.held.set i (a, t') }) {ρ ρ' r r'} (hρ : logs[placeOf logs a.id]? = some ρ)
    (hr : ns[placeOf logs a.id]? = some r) (e1 : ρ'.id = ρ.id) (e2 : ρ'.S = ρ.S) (e3 : r'.d = r.d) (e4 : r'.share = r.share)
    (e5 : r'.msg1 j = t'.msg ∧ r'.e2 j = t'.reply ∧ r'.v3 j = none) :
    Keeps O K key share (logs.set (placeOf logs a.id) ρ') (ns.set (placeOf logs a.id) r') j x'
      { z with held := z.held.set i (bare (a, t')) } { s with held := s.held.set i (a, t') } where
  is := hx
  keys := h.keys
  held := by simp only [h.held, List.map_set]
  nodup := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 ha
    have := List.set_getElem_self (show i < (s.held.map (·.1.id)).length by simpa using lt)
    simp only [List.getElem_map, e] at this
    simpa only [List.map_set, this] using h.nodup
  few := by simpa using h.few
  live := fun b hb => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hb
    by_cases c : i = k
    · subst c
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hk
      obtain rfl := Option.some.inj hk
      exact (h.live _ (List.mem_of_getElem? ha)).set hρ hr e1 e2 e3 e4 (fun _ => e5) fun c => absurd rfl c
    · rw [List.getElem?_set_ne c] at hk
      exact (h.live _ (List.mem_of_getElem? hk)).set hρ hr e1 e2 e3 e4 (fun t => absurd t (h.apart ha hk (Ne.symm c))) fun _ => rfl
/-- Holder `j` ends one attempt. -/
theorem Keeps.drop {logs ns j x z s} (h : Keeps O K key share logs ns j x z s) {i x'}
    (hx : IsSigner O x' { s with held := s.held.eraseIdx i }) {ns'} (hl : ∀ k b, k ≠ i → s.held[k]? = some b → Live logs ns' j b) :
    Keeps O K key share logs ns' j x' { z with held := z.held.eraseIdx i } { s with held := s.held.eraseIdx i } where
  is := hx
  keys := h.keys
  held := by simp only [h.held, List.eraseIdx_map]
  nodup := h.nodup.sublist ((List.eraseIdx_sublist _ _).map _)
  few := (List.length_eraseIdx_le _ _).trans h.few
  live := fun b hb => by
    obtain ⟨k, ne, hk⟩ := List.mem_eraseIdx_iff_getElem?.1 hb
    exact hl k b ne hk
theorem IsSigner.congr {O O' : Oracles} (e : O'.digest = O.digest) {x} {s : Signer P} (h : IsSigner O x s) : IsSigner O' x s := by
  have e1 : firstLink O' = firstLink O := by funext n m; simp only [firstLink, e]
  have e2 : nextLink O' = nextLink O := by funext n m; simp only [nextLink, e]
  exact ⟨h.key, h.nonces, h.held.imp fun a b r => ⟨r.share, r.mine, by simpa only [e1, e2] using r.stage⟩, h.issued⟩
end Refine.GyreHelped
