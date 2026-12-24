import GyreHelped.Links.Statement.Stored
import GyreHelped.Links.Witness.Signs
/-! # Keys that honest parties hold: the events are not empty

On real links honest parties come to hold the key that counts (`holds`), a forgery under a key that a helper keeps can happen
(`held_wins`), and a play can stray: MACs that are guessed make a holder of setting B store any `ρ` and `t`, before the run counts
(`strays`) or beside helpers that keep the key that counts (`splits`). So `OneKey`
is false without its terms (`needs_terms`). `GyreHelped.Links.Witness.FalseRho` has a stray at a helper, in both settings. Each chance is
shown positive on one path, and no size is claimed. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open GyreHelped.Engine.Witness (zeroFix)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (cap : Cap p)

theorem ends_pos {S : ℕ} (C : Choice p L κ S) (n : ℕ) (hz : C.z ∈ (Kem.seeds κ (net p L).host).support) (y : Result p)
    (l : List (Move p L κ)) {φ : Result p → State p L → Prop} {u : Both p L κ} (go : follow C n H E sl l (.empty, .start) = u)
    (h : φ y u.1) : 0 < Kem.chance (net p L).host false (Net.onKem S (ends H E sl n φ fun _ => script y l)) :=
  reaches_pos C n H E sl hz y l (go ▸ h)
theorem verifies_of {pk : Rho × Vec 6 Fq} {m σ}
    (h : accepts (LowerBounds.Exact.fixedHash H) 55 (.of (pk.1, E pk.1) pk.2) m σ = pure True) : Verifies H E pk m σ := by
  unfold Verifies
  erw [h]
  simp [Env.Pr, Env.law_pure]
/-- **Witness: a helper that keeps a key has opened it**, so each run in which a helper ends key generation meets the first way
of holding a key. -/
theorem kept_opened (s : State p L) (r : Run p) (a : Fin p.M) (k) (hk : k ∈ s.helperKey E sl a r) :
    ∃ x V f pr pt, s.keyProc (.inl a) r = some x ∧ V ++ [.listed f, .sealed pr, .sealed pt] <+: x.core.view ∧
      (k.2.rho, k.2.t) = (Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨kid, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨W, hW, hf⟩ := OneKey.firstPass_spec ho
  have hp : x.core.party = .inl a ∧ x.core.run = r := by simpa using List.find?_some hx
  obtain ⟨W₁, U, o₁, hVe, -, hr⟩ := OneKey.keyAt_split hp.1 (X := x.core.keyAt E sl x.table W) rfl (.inr ⟨o, .inr hf⟩)
  have ho' : OneKey.Final o (x.core.keyAt E sl x.table W) := .inr hf
  rw [← hr] at ho'
  obtain ⟨c, δ, f, pr, pt, U', hU, h1, h2, -⟩ := OneKey.rest_final ho'
  refine ⟨x, .dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed], f, pr, pt, hx, List.IsPrefix.trans ⟨U', ?_⟩ hW, by rw [h1, h2]⟩
  rw [hVe, hU]; simp
/-- **Witness: honest parties hold the key that counts.** With no corrupt party, for each draw of the key and each KEM whose failure
is below one, the relay of `signs` ends with a positive chance in a state where each signer stores that draw's key, the key counts,
and the output verifies under it. -/
theorem holds (hS : 0 < cap.runs) (r : Run p) (t : TaskNo p) (T : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M))
    (l : Fin p.κ) (msg : Bytes) (w : Engine.Witness.Own p L) (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ cap.n)
    (hd : sl.d ≤ 32) (ht : t.val = 1) (hT : #T = p.T) (hl : level ∈ p.levels) (hs : p.D₀ + p.h + level - 1 < #senders)
    (hs' : p.M + p.h < 2 * #senders) (hκ : κ.failure < 1) (k : Gyre.Circuit.KeyDraw) :
    let pk := (k.2.2, image (E k.2.2) k.key)
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun y s =>
      (∀ j ∈ T, ∃ x ∈ s.holderKey E sl j r, x.2.2 = pk) ∧ s.Holds E sl r pk ∧ s.Counts E r pk ∧ Verifies H E pk msg y.2.2)
      (relaySigner (κ := κ) H E sl r t T level senders l msg))) := by
  have h0 : 0 < t.val := by omega
  obtain ⟨a, b⟩ := exists_meets L r hp hC (κ := κ) (⟨0, hS⟩ : Fin cap.runs)
  obtain ⟨z, hz, ho⟩ := b hκ
  obtain ⟨ω, d, σ, -, hF, hP⟩ := exists_passing H E sl t l msg w h0 hp ht (hS := hS) (a (flat z 0 r (.inr ())) (ho _ rfl)) 0 k 0 0 0
  obtain ⟨⟨-, -, -, born, key, -, -, lab, -, each⟩, out, acc⟩ := signs hp hC hM hd ht hT hl hs hs' _ hF k _ σ hP
  obtain ⟨j, hj⟩ : T.Nonempty := by rw [← card_pos, hT]; exact hp.2.1
  refine chance_pos_of (C := (flat z 0 r (.inr ())).dealing r ω d) (hz := hz)
    (y := (atEnd H E sl cap r t T level senders l msg ((flat z 0 r (.inr ())).dealing r ω d)).1)
    (u := (atEnd H E sl cap r t T level senders l msg ((flat z 0 r (.inr ())).dealing r ω d)).2) (hu := rfl) (hf := rfl)
    (hP := ⟨fun i hi => let ⟨_, e⟩ := (each i hi).1; ⟨_, e, rfl⟩, .inr (.inr ⟨j, let ⟨_, e⟩ := (each j hj).1; ⟨_, e, rfl⟩⟩),
      ⟨by rw [born]; exact List.mem_cons_self, key.symm⟩, by rw [out]; exact verifies_of H E acc⟩)

/-- **Witness: a forgery under a kept key can happen.** With no corrupt party and one name of a run, an adversary within some counts
ends with a positive chance with a signature under a key that a helper keeps, on a message that is not signed, within the caps. -/
theorem held_wins (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs)
    (hd : sl.d ≤ 32) {count : ℕ} (hc : 1 ≤ count) (n : ℕ) : ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧ 0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun y s =>
      (∃ a, ∃ k ∈ s.helperKey E sl a y.1, Verifies H E (k.2.rho, k.2.t) y.2.1 y.2.2) ∧ ¬ s.Signed y.1 y.2.1 ∧
        s.born.length ≤ count ∧ ∀ r ∈ s.born, #(s.lanes r) ≤ n) 𝒜)) := by
  let k : Gyre.Circuit.KeyDraw := (0, 0, fun _ => 0)
  let r : Run p := ⟨0, by omega⟩
  have hM' : p.M + p.N ≤ p.procs := hM.trans ((Nat.le_add_right ..).trans cap.room)
  obtain ⟨τ, hτ⟩ := Engine.Witness.keys_made (O := zeroFix p L) (H := H) (E := E) hp hC hM' hd (fun _ => rfl) k
  obtain ⟨st, hst⟩ := Engine.Witness.exists_keyTable (L := L) hp τ
  obtain ⟨I, hl, hs, hk, -⟩ := hτ _ r (hst (fun _ _ k => if k = 1 then st else 0) r fun _ => rfl)
  obtain ⟨z, hz⟩ := (Kem.seeds κ ((net p L).host (S := cap.runs))).support_nonempty
  let X : Stage p L κ cap.runs := ⟨z, Engine.Witness.tableOf fun _ _ k => if k = 1 then st else 0, r, .inr (), cap.n, H, E, sl, hp, hC, hS⟩
  have hI : Reached X.H X.E X.sl X.ω I := hl.reached
  have b : I.batches = [] := by rw [hs]; rfl
  obtain ⟨u, ⟨l, go⟩, h⟩ := lift_leads (X := X) (fun _ => rfl) hl ⟨by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    ⟨(keys_le h1 hI).1.trans hM, by simp [b]⟩, (keys_le h1 hI).2, by simp [b]⟩
  let a : Fin p.M := ⟨0, by have := hp.1.2.2.1; omega⟩
  obtain ⟨⟨kid, e⟩, -⟩ := h.helperKey hI (hk a)
  obtain ⟨σ, hσ⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (Engine.Witness.draw_short k)
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], σ) l,
    ends_pos H E sl (flat X.z X.ω X.r X.d) cap.n hz (r, [], σ) l go ?_⟩
  have born : u.1.born = [r] := h.born.trans (by rw [hs])
  have v : Verifies H E (k.2.2, image (E k.2.2) k.key) [] σ := verifies_of H E hσ
  exact ⟨⟨a, _, e, v⟩, by simp [State.Signed, h.rest.2.2.1], by simpa [born] using hc, by simp [State.lanes, h.rest.2.2.1]⟩

theorem strays_to (hp : p.Ok) (hB : p.settingA = false) (hn : 0 < cap.n) (hS : 0 < cap.runs) {i : Fin p.N} (hi : i ∉ p.Cs) (r : Run p)
    (pk : Rho × Vec 6 Fq) (φ : State p L → Prop) (hφ : ∀ s, (∃ x ∈ s.holderKey E sl i r, x.2.2 = pk) → s.born = [] → s.Strays E sl → φ s) :
    ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun _ s => φ s) 𝒜)) := by
  obtain ⟨z, hz⟩ := (Kem.seeds κ ((net p L).host (S := cap.runs))).support_nonempty
  obtain ⟨σ, -⟩ := GyreHelped.Witness.exists_accepted H ((0 : Gyre.Circuit.KeyDraw).2.2, E (0 : Gyre.Circuit.KeyDraw).2.2) (Engine.Witness.draw_short 0)
  obtain ⟨l, k, e₁⟩ := follow_linkUp (z := z) (ω := (0 : Table p L)) (r₀ := r) (d₀ := .inr ()) (B := Wires.start) hS (cap := cap.n) (H := H)
    (E := E) (sl := sl) (s := .empty) (x := .inr i) (r := r) ((party_honest hp _).2 hi) rfl (.inl rfl) (by simp [hB]) hn
  set x : Proc p L 1 := ⟨.start (.inr i) r 0 (fun _ => 0, 0), 0, 0, 0, none, none, 0, []⟩
  set B : Wires p L κ := ((Wires.start : Wires p L κ).1.put r (party (.inr i)) (.linked l k), [r])
  have up : Up B r (.inr i) := ⟨l, k, put_self⟩
  have rd : Ready B r (.inr ()) (.inr ()) x := ⟨up, .inr hB, .inl ⟨rfl, rfl⟩⟩
  let s₁ : State p L := { (State.empty : State p L) with keys := [Proc.read 0 (.inr ()) x true] }
  have e₂ : (step (flat z 0 r (.inr ())) cap.n H E sl (.step (.inr 0) .deal)
      ({ (State.empty : State p L) with keys := State.empty.keys ++ [x] }, B)).2 = (s₁, B) := by
    have hx : ({ (State.empty : State p L) with keys := State.empty.keys ++ [x] } : State p L).keys[0]? = some x := rfl
    have hi' : x.core.party = .inr i := rfl
    simp only [step, Links.answerWith, Links.procStep, hx, hi']
    rw [if_pos ⟨rfl, rfl⟩]
    simp only [exec_bind, op_prepare rd]; rfl
  have kp : s₁.keyProc (.inr i) r = some (Proc.read 0 (.inr ()) x true) := by
    simp [s₁, State.keyProc, Proc.read, x, Engine.Proc.start]
  obtain ⟨sh, e₃⟩ : ∃ sh, (step (flat z 0 r (.inr ())) cap.n H E sl (.receive i r 0 pk (fun _ => []) (fun _ => []) 0) (s₁, B)).2 =
      ({ s₁ with accepted := [(i, r, 0, sh, pk)] }, B) := ⟨_, by
    simp only [step, Links.answerWith]
    rw [if_pos ⟨hB, by rw [kp]; simp [Proc.read, x, Engine.Proc.start], rfl⟩]
    simp only [exec_bind, op_tested up, if_true, op_streams (d := .inr ()) up (.inr hB) (.inl ⟨rfl, rfl⟩)]
    rfl⟩
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], σ)
    (linkUp z ⟨0, hS⟩ (.inr i) r ++ [.step (.inr 0) .deal, .receive i r 0 pk (fun _ => []) (fun _ => []) 0]),
    ends_pos H E sl (flat z 0 r (.inr ())) cap.n hz _ _ (u := ({ s₁ with accepted := [(i, r, 0, sh, pk)] }, B)) ?_ ?_⟩
  · unfold follow at e₁ ⊢
    rw [List.foldl_append, e₁, List.foldl_cons, List.foldl_cons, List.foldl_nil, e₂, e₃]
  have hk : State.holderKey E sl { s₁ with accepted := [(i, r, 0, sh, pk)] } i r = some (0, sh, pk) := by simp [State.holderKey, hB]
  exact hφ _ ⟨_, hk, rfl⟩ rfl (.inl ⟨r, pk, .inr (.inr ⟨i, _, hk, rfl⟩), fun c => by cases c.1⟩)
/-- **Control: a play can stray.** In setting B, for each honest holder, run and `(ρ, t)`, an adversary within some counts makes that
holder store `(ρ, t)` with a positive chance while no run counts: it guesses the MACs of the links and of the helpers' last messages. -/
theorem strays (hp : p.Ok) (hB : p.settingA = false) (hn : 0 < cap.n) (hS : 0 < cap.runs) {i : Fin p.N} (hi : i ∉ p.Cs) (r : Run p)
    (pk : Rho × Vec 6 Fq) : ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun _ s =>
      (∃ x ∈ s.holderKey E sl i r, x.2.2 = pk) ∧ s.born = [] ∧ s.Strays E sl) 𝒜)) :=
  strays_to H E sl cap hp hB hn hS hi r pk _ fun _ a b c => ⟨a, b, c⟩
open Engine.Witness in
/-- Setting B in the ideal game: the helpers end key generation with the draw, each holder has dealt, and none has stored. -/
theorem helpers_end (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hB : p.settingA = false) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32)
    (k : Gyre.Circuit.KeyDraw) : ∃ τ : Key.Tape, ∀ (ω : Table p L) (r : Run p), KeyTable ω r τ →
    ∃ s, Leads (zeroFix p L) H E sl ω Engine.State.empty s ∧
      s = { (Engine.State.empty : Engine.State p L) with keys := s.keys, said := s.said, born := [r] } ∧
      (∀ j, helperKey E sl ω s j r = some ((keptLane sl p.N E k).map (pubAt j))) ∧
      ∀ i, ∃ x, s.keyProc (.inr i) r = some x ∧ x.dealNamed ≠ [] := by
  obtain ⟨τ, hτ⟩ := ends_keyPlan offNode_ne k
  refine ⟨τ, fun ω r hω => ?_⟩
  obtain ⟨s₀, h0, e0, hk0, hh0⟩ := holders_deal (O := zeroFix p L) (H := H) (E := E) (sl := sl) (ω := ω) hC hB hM r
  obtain ⟨s, W, ⟨h1, ⟨h2, h3, -, h4⟩, -⟩, h5, h6⟩ := key_run (O := zeroFix p L) (H := H) hp hC (fun _ => rfl) hω
    (.deal (hτ sl hp.2.2.2.1 hd p.M p.h p.levels E)) (idx := Fin.val) Fin.val_injective hk0
  have hl := h0.trans h1
  have hb : s.born = [r] := by
    rw [e0] at h3
    rcases h3 with e | ⟨-, e⟩
    · rw [e] at h5; cases h5
    · exact e
  have basic := (Engine.reaches p L sl H E ω hp).2 s hl.reached
  refine ⟨s, hl, by rw [← hb]; rw [e0] at h2; exact h2, fun j => ?_, fun i => ?_⟩
  · obtain ⟨x, hx, hxp, hxr, hf, -⟩ := h6 j
    have := (basic.keys _ x hx).2.1
    rw [hxp, hxr] at this
    rw [helperKey, this]; exact hf
  · obtain ⟨x, hx, hxp, hxr, hn⟩ := hh0 i
    have := (basic.keys _ x ((h4 _ fun j => by omega).trans hx)).2.1
    rw [hxp, hxr] at this
    exact ⟨x, this, hn⟩
/-- **Control: two honest parties can hold unlike keys of a run that counts.** In setting B with no corrupt party and one name of a
run, for each draw of the key, holder and `(ρ, t)`, an adversary within some counts ends with a positive chance in a state where the run
counts under the draw's key, each helper keeps that key, and the holder stores `(ρ, t)`. All MACs on the path are zero. -/
theorem splits (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hB : p.settingA = false) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n)
    (hS : 0 < cap.runs) (hd : sl.d ≤ 32) (k : Gyre.Circuit.KeyDraw) (i : Fin p.N) (r : Run p) (pk : Rho × Vec 6 Fq) :
    ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n (fun _ s =>
      s.Counts E r (k.2.2, image (E k.2.2) k.key) ∧
      (∀ a, ∃ x ∈ s.helperKey E sl a r, (x.2.rho, x.2.t) = (k.2.2, image (E k.2.2) k.key)) ∧
      ∃ x ∈ s.holderKey E sl i r, x.2.2 = pk) 𝒜)) := by
  have hM' : p.M + p.N ≤ p.procs := hM.trans ((Nat.le_add_right ..).trans cap.room)
  obtain ⟨τ, hτ⟩ := helpers_end (L := L) H E sl hp hC hB hM' hd k
  obtain ⟨st, hst⟩ := Engine.Witness.exists_keyTable (L := L) hp τ
  obtain ⟨I, hl, hs, hk, hh⟩ := hτ _ r (hst (fun _ _ k => if k = 1 then st else 0) r fun _ => rfl)
  obtain ⟨z, hz⟩ := (Kem.seeds κ ((net p L).host (S := cap.runs))).support_nonempty
  let X : Stage p L κ cap.runs := ⟨z, Engine.Witness.tableOf fun _ _ k => if k = 1 then st else 0, r, .inr (), cap.n, H, E, sl, hp, hC, hS⟩
  have hI : Reached X.H X.E X.sl X.ω I := hl.reached
  have b : I.batches = [] := by rw [hs]; rfl
  obtain ⟨⟨s, B⟩, go, h⟩ := lift_leads (X := X) (fun _ => rfl) hl ⟨by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    ⟨(keys_le h1 hI).1.trans hM, by simp [b]⟩, (keys_le h1 hI).2, by simp [b]⟩
  obtain ⟨w, hw, hn⟩ := hh i
  obtain ⟨x, hx, like⟩ := h.keyProc hw
  obtain ⟨-, p1, p2⟩ := keyProc_mem hw
  have up : Up B r (.inr i) := p1 ▸ p2 ▸ like.up
  have no : s.accepted = [] := List.map_eq_nil_iff.1 (h.accepted.trans (by rw [hs]; rfl))
  obtain ⟨sh, g⟩ : ∃ sh, Goes X (s, B) ({ s with accepted := s.accepted ++ [(i, r, 0, sh, pk)] }, B) := ⟨_,
    .one (.receive i r 0 pk (fun _ => []) (fun _ => []) 0) (by
      simp only [step, Links.answerWith]
      rw [if_pos ⟨hB, by rw [show s.keyProc (.inr i) r = _ from hx]; simpa [like.core.2.2.2.2] using hn, by rw [no]; rfl⟩]
      simp only [exec_bind, op_tested up, if_true, op_streams (d := .inr ()) up (.inr hB) (.inl ⟨rfl, rfl⟩)]
      rfl)⟩
  obtain ⟨l, e⟩ := go.trans g
  obtain ⟨σ, -⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (Engine.Witness.draw_short k)
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], σ) l, ends_pos H E sl (flat X.z X.ω X.r X.d) cap.n hz (r, [], σ) l e ?_⟩
  have born : s.born = [r] := h.born.trans (by rw [hs])
  have key : s.keyOf E r = ((k.2.2, E k.2.2), image (E k.2.2) k.key) := (h.keyOf hI r).trans
    (OneKey.helperKey_eq_keyOf hp ((Engine.reaches p L sl H E _ hp).2 I hl.reached) (hk ⟨0, by have := hp.1.2.2.1; omega⟩)).symm
  refine ⟨⟨by show r ∈ s.born; simp [born], key.symm⟩, fun a => ?_, (0, sh, pk), by simp [State.holderKey, hB, no], rfl⟩
  obtain ⟨⟨kid, e⟩, -⟩ := h.helperKey hI (hk a)
  exact ⟨_, e, rfl⟩
variable (κ) in
/-- **Control: `OneKey` needs its terms.** At 2 of 3 holders with five helpers apart, some adversary within some counts strays with a
positive chance. -/
theorem needs_terms : ∃ (𝒜 : Adversary setupB GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capB H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧ 0 < Kem.chance (net setupB _).host false
      (Net.onKem capB.runs (ends H E Key.designSlots capB.n (fun _ s => s.Strays E Key.designSlots) 𝒜)) :=
  strays_to H E _ capB setups_ok.2 rfl (by decide) Nat.one_pos (i := (0 : Fin 3)) (notMem_empty _) (0 : Fin 1) 0 _ fun _ _ _ c => c
end GyreHelped.Links.Witness
