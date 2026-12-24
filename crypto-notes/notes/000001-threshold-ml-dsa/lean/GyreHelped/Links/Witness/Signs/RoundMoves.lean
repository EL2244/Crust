import GyreHelped.Links.Witness.Signs.Ops
/-! # The moves of the hand-off and of the three rounds, one at a time

On a table whose pair keys meet, each move of a linked party gives what the table fixes: a nonce, a hand-off with its MACs, a take on the
XOR of the senders' MACs, and the message of each round under its pad. The pads of the signers add up to zero (`sum_padOf`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open Gyre.Online (cOf muOf)
open GyreHelped.Layer (Share KeyShare highOfPacked lockOf)
open Parts (shareOfVals)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p} {B : Wires p L κ}
  {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {α β : Type} {s s' s'' : State p L}

variable (C cap H E sl B) in
/-- The program leads from the first state of the parties to the second with the value `a`, and leaves the links alone. -/
def Runs (c : Prg p L κ α) (s : State p L) (a : α) (s' : State p L) : Prop := exec (step C cap H E sl) c (s, B) = (a, s', B)
theorem Runs.bind {c : Prg p L κ α} {f : α → Prg p L κ β} {a b} (h : Runs C B cap H E sl c s a s')
    (h' : Runs C B cap H E sl (f a) s' b s'') : Runs C B cap H E sl (c >>= f) s b s'' := by
  unfold Runs at *; rw [exec_bind, h]; exact h'
theorem runs_play {mv : Move p L κ} {a : mv.Reply} (h : step C cap H E sl mv (s, B) = (a, s', B)) : Runs C B cap H E sl (play mv) s a s' := h
theorem runs_each {n : ℕ} {f : Fin n → Prg p L κ α} {v : Fin n → α} (I : ℕ → State p L → Prop)
    (h : ∀ (i : Fin n) s, I i s → ∃ s', Runs C B cap H E sl (f i) s (v i) s' ∧ I (i + 1) s') (hs : I 0 s) :
    ∃ s', Runs C B cap H E sl (each n f) s v s' ∧ I n s' := by
  induction n generalizing I s with
  | zero => exact ⟨s, Prod.ext (Subsingleton.elim _ _) rfl, hs⟩
  | succ n ih =>
    obtain ⟨s₁, h1, h2⟩ := h 0 s hs
    obtain ⟨s₂, h3, h4⟩ := ih (v := fun i => v i.succ) (fun m => I (m + 1)) (fun i => h i.succ) h2
    exact ⟨s₂, h1.bind (h3.bind (Prod.ext (Fin.cons_self_tail v) rfl)), h4⟩
/-- One move for each member of a set, each of which turns its own fact `P` into `Q` and keeps the others' facts. -/
theorem runs_forEach {n : ℕ} {T : Finset (Fin n)} {f : Fin n → Prg p L κ α} {v : Fin n → α} (a : α) (F : State p L → Prop)
    (P Q : State p L → Fin n → Prop) (h : ∀ j ∈ T, ∀ s, F s → P s j → ∃ s', Runs C B cap H E sl (f j) s (v j) s' ∧ F s' ∧ Q s' j ∧
      ∀ i, i ≠ j → (P s i → P s' i) ∧ (Q s i → Q s' i)) (hs : F s) (h0 : ∀ j ∈ T, P s j) :
    ∃ s', Runs C B cap H E sl (forEach T f a) s (fun j => if j ∈ T then v j else a) s' ∧ F s' ∧ ∀ j ∈ T, Q s' j := by
  obtain ⟨s', h1, h2, h3⟩ := runs_each (C := C) (B := B) (cap := cap) (H := H) (E := E) (sl := sl)
    (f := fun j => if j ∈ T then f j else pure a) (v := fun j => if j ∈ T then v j else a)
    (fun m s => F s ∧ ∀ j ∈ T, (m ≤ j.val → P s j) ∧ (j.val < m → Q s j)) (fun i s ⟨a1, a2⟩ => by
      by_cases hi : i ∈ T
      · simp only [if_pos hi]
        obtain ⟨s', b1, b2, b3, b4⟩ := h i hi s a1 ((a2 i hi).1 le_rfl)
        refine ⟨s', b1, b2, fun j hj => ⟨fun e => (b4 j (by rintro rfl; omega)).1 ((a2 j hj).1 (by omega)), fun e => ?_⟩⟩
        by_cases q : j = i
        · exact q ▸ b3
        · exact (b4 j q).2 ((a2 j hj).2 (by have : j.val ≠ i.val := fun e => q (Fin.ext e); omega))
      · simp only [if_neg hi]
        refine ⟨s, rfl, a1, fun j hj => ⟨fun e => (a2 j hj).1 (by omega), fun e => (a2 j hj).2 ?_⟩⟩
        have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ hj)
        omega) (s := s) ⟨hs, fun j hj => ⟨fun _ => h0 j hj, fun e => by omega⟩⟩
  exact ⟨s', h1, h2, fun j hj => (h3 j hj).2 j.2⟩

/-! ## Replies -/

section Never
variable {φ : Mark p L κ} {u : Both p L κ}
theorem Never.bind {c : Prg p L κ α} {f : α → Prg p L κ β} (h : Never C cap H E sl φ c u)
    (h' : Never C cap H E sl φ (f (exec (step C cap H E sl) c u).1) (exec (step C cap H E sl) c u).2) :
    Never C cap H E sl φ (c >>= f) u := by
  induction c generalizing u with
  | ret a => exact h'
  | draw l k ih => exact ih _ h h'
  | ask mv k ih => exact ⟨h.1, ih _ h.2 h'⟩
theorem Runs.never {c : Prg p L κ α} {f : α → Prg p L κ β} {a} (h : Runs C B cap H E sl c s a s')
    (n : Never C cap H E sl φ c (s, B)) (n' : Never C cap H E sl φ (f a) (s', B)) : Never C cap H E sl φ (c >>= f) (s, B) :=
  n.bind (by unfold Runs at h; rw [h]; exact n')
/-- A loop of single moves gets no marked reply if its values are not marked. -/
theorem never_each {n : ℕ} {f : Fin n → Prg p L κ α} {χ : Fin n → α → Prop}
    (h : ∀ i u, χ i (exec (step C cap H E sl) (f i) u).1 → Never C cap H E sl φ (f i) u)
    (hv : ∀ i, χ i ((exec (step C cap H E sl) (each n f) u).1 i)) : Never C cap H E sl φ (each n f) u := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    simp only [each_succ, exec_bind, exec_pure] at hv
    rw [each_succ]
    exact (h 0 u (hv 0)).bind ((ih (χ := fun i => χ i.succ) (fun i => h i.succ) fun i => hv i.succ).bind trivial)
theorem Runs.quiet {n : ℕ} {T : Finset (Fin n)} {f : Fin n → Prg p L κ α} {v : Fin n → α} {a : α}
    (h : Runs C B cap H E sl (forEach T f a) s (fun j => if j ∈ T then v j else a) s')
    (hf : ∀ j ∈ T, ∀ u, (exec (step C cap H E sl) (f j) u).1 = v j → Never C cap H E sl φ (f j) u) :
    Never C cap H E sl φ (forEach T f a) (s, B) := by
  refine never_each (χ := fun j y => j ∈ T → y = v j) (fun j u e => ?_) fun j hj => ?_
  · by_cases hj : j ∈ T
    · rw [if_pos hj] at e ⊢; exact hf j hj u (e hj)
    · rw [if_neg hj]; trivial
  · exact (congrFun (congrArg Prod.fst h) j).trans (if_pos hj)
theorem never_play {mv : Move p L κ} {y} (h : φ mv y = false) (u) (e : (exec (step C cap H E sl) (play mv) u).1 = y) :
    Never C cap H E sl φ (play mv) u := ⟨(congrArg (φ mv) e).trans h, trivial⟩
/-- The moves of the hand-off and the rounds. -/
def late : Move p L κ → Bool | .nonce .. | .handoff .. | .accept .. | .round1 .. | .round2 .. | .round3 .. => true | _ => false
variable (φ) in
/-- The mark spares the replies of an honest run, in which round 3 is answered if `pass` holds. -/
structure Spares (pass : Prop) : Prop where
  early : ∀ mv y, late mv = false → φ mv y = false
  nonce : ∀ i r y, φ (.nonce i r) (some y) = false
  handoff : ∀ n rq x τ, φ (.handoff n rq) ([x], τ) = false
  accept : ∀ i r rid rq pub τ, φ (.accept i r rid rq pub τ) true = false
  round1 : ∀ a m y, φ (.round1 a m) (some y) = false
  round2 : ∀ a e y, φ (.round2 a e) (some y) = false
  round3 : ∀ a x y v, φ (.round3 a x y) (if pass then some v else none) = false
theorem spares_refused {pass : Prop} (h : pass) : Spares (refused : Mark p L κ) pass :=
  ⟨fun mv _ h => (by cases mv <;> first | rfl | cases h), fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => by rw [if_pos h]; rfl⟩
theorem spares_answered3 {pass : Prop} (h : ¬ pass) : Spares (answered3 : Mark p L κ) pass :=
  ⟨fun mv _ h => (by cases mv <;> first | rfl | cases h), fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => by rw [if_neg h]; rfl⟩
theorem Spares.hash {pass} (h : Spares φ pass) (x : Node p) (u) : Never C cap H E sl φ (hashOf x) u := ⟨h.early _ _ rfl, trivial⟩
end Never

/-! ## Pads -/

/-- Signer `j`'s pad, from the values of its pairs. -/
def padOf {Γ : Type} [AddCommGroup Γ] {N : ℕ} (T : Finset (Fin N)) (val : Fin N → Fin N → Γ) (j : Fin N) : Γ :=
  ∑ i, if i ∈ T.erase j then (if j < i then val j i else -val i j) else 0
/-- **The pads cancel.** -/
theorem sum_padOf {Γ : Type} [AddCommGroup Γ] {N : ℕ} (T : Finset (Fin N)) (val : Fin N → Fin N → Γ) : ∑ j ∈ T, padOf T val j = 0 := by
  have e (j : Fin N) : padOf T val j = ∑ i ∈ T, ((if j < i then val j i else 0) - if i < j then val i j else 0) := by
    rw [padOf, ← sum_ite_mem_eq T]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  simp only [e, sum_sub_distrib]
  rw [sum_comm (s := T) (t := T) (f := fun j i => if i < j then val i j else 0), sub_self]
theorem run_pad {Γ : Type} [AddCommGroup Γ] {j T} {read : Fin p.N → Bool → Code p L κ Γ} (val : Fin p.N → Fin p.N → Γ)
    (h : ∀ i, exec (op C) (read i true) B = (val j i, B) ∧ exec (op C) (read i false) B = (val i j, B)) :
    exec (op C) (pad (fun _ => True) j T read) B = (padOf T val j, B) := by
  rw [pad, exec_map, exec_each (v := fun i => if i ∈ T.erase j then (if j < i then val j i else -val i j) else 0) fun i => ?_]
  · rfl
  simp only [and_true]
  split
  · split
    · exact (h i).1
    · rw [exec_map, (h i).2]
  · rfl

/-! ## The moves -/

variable (C σ r) in
/-- The take of signer `i`, with the masks from the senders. -/
def takeOf (lab : Digest) (rq : Request p) (P : Pub p) (i : Fin p.N) : Take p L :=
  ⟨i, r, lab, rq, [P], fun g => [fun a => if a ∈ rq.senders then C.value σ r (.inl a) (.inr i) (.handoff lab 0) else 0].getD
    (rq.groups.idxOf g) 0⟩
variable (hm : C.Meets σ r)
theorem nonce_runs {i} (ht : C.Tied σ r B (.inr i)) (hk : (s.holderKey E sl i r).isSome) (hc : s.nonces.length < cap)
    (hn : ∀ e ∈ s.nonces, e.1 ≠ i) : Runs C B cap H E sl (play (.nonce i r)) s (some (s.nonces.length, C.nonce r (.inr i) (.inr 0)))
      { s with nonces := s.nonces ++ [(i, r, C.nonce r (.inr i) (.inr 0), true)] } := by
  have z (P : _ → Bool) (hP : ∀ e, P e → e.1 = i) : s.nonces.countP P = 0 := List.countP_eq_zero.2 fun e he q => hn e he (hP e q)
  refine runs_play ?_
  simp only [step, answerWith, if_pos (And.intro hk hc)]
  erw [exec_bind, run_nonce ht, z _ fun e he => (of_decide_eq_true he).1]
  rfl
include hm
theorem handoff_runs {b : Fin p.M} {x rid o kid key P} {rq : Request p} (ht : C.Tied σ r B (.inl b)) (hx : s.batches[b.val]? = some x)
    (hp : x.core.party = .inl b) (hr : x.core.run = r) (hi : x.rid = some rid) (h0 : 0 < x.core.task.val)
    (ho : x.signAt E x.core.view = .pass o) (hk : s.helperKey E sl b r = some (kid, key)) (hR : rq.Rules) (hb : b ∈ rq.senders)
    (hg : rq.groups = [0]) (hu : (b.val, 0) ∉ s.spent) (hP : pubOf (o ⟨0, h0⟩) = P) :
    let lab := C.digest (.label kid rid rq [P])
    Runs C B cap H E sl (play (.handoff b.val rq)) s
      ([Deal.handoffSent rq.signers (shareOfVals L rq.signers (o ⟨0, h0⟩).xi (o ⟨0, h0⟩).x (o ⟨0, h0⟩).e (fun i => ((o ⟨0, h0⟩).m i).value)
          fun i e => sl.elt (key.levels rq.level i e)) fun j => C.value σ r (.inl b) (.inr j) (.handoff lab 0)],
        fun j => if j ∈ rq.signers then C.mac σ r (.inl b) (.inr j) (.label lab) else 0)
      { s with spent := s.spent ++ [(b.val, 0)] } := by
  intro lab
  subst hr
  have e : (rq.groups.map fun g => ((if h : g < x.core.task.val then some (o ⟨g, h⟩) else none).map pubOf).getD
      fun _ => (true, 0)) = [P] := by simp [hg, h0, hP]
  refine runs_play ?_
  simp only [step, answerWith, hx, hp, hi, ho, hk]
  rw [if_pos ⟨hR, hb, by rw [hg]; simpa using ⟨h0, hu⟩⟩]
  simp only [exec_bind, run_hash, e]
  rw [exec_mapM (v := fun g j => if j ∈ rq.signers then C.value σ x.core.run (.inl b) (.inr j) (.handoff lab g) else 0) fun g =>
    exec_each fun j => by simp only [and_true]; split; exacts [run_use hm ht .., rfl]]
  erw [run_signal, exec_each (v := fun j => if j ∈ rq.signers then C.mac σ x.core.run (.inl b) (.inr j) (.label lab) else 0) fun j => by
    split; exacts [run_tag ht .., rfl]]
  simp only [exec_pure, Signal.own, hg, List.map_cons, List.map_nil, dif_pos h0, List.idxOf_cons_self, List.getD_cons_zero]
  refine congrArg (fun v => (([v], _), _, B)) ?_
  unfold Deal.handoffSent
  rw [sum_congr rfl fun j hj => if_pos hj]
  rfl
theorem accept_runs {i rid kid key P} {rq : Request p} (ht : C.Tied σ r B (.inr i)) (hk : s.holderKey E sl i r = some (kid, key))
    (hn : (i, r, rq.nonces i, true) ∈ s.nonces) (hR : rq.Rules) (hi : i ∈ rq.signers) (hg : rq.groups = [0]) :
    let lab := C.digest (.label kid rid rq [P])
    ∃ ns, Runs C B cap H E sl (play (.accept i r rid rq [P] (∑ b ∈ rq.senders, C.mac σ r (.inl b) (.inr i) (.label lab)))) s true
      { s with nonces := ns, takes := s.takes ++ [takeOf C σ r lab rq P i] } ∧ ∀ e ∈ s.nonces, e.1 ≠ i → e ∈ ns := by
  intro lab
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hn)
  refine ⟨s.nonces.set n (i, r, rq.nonces i, false), ?_, fun e he ne => ?_⟩
  · refine runs_play ?_
    simp only [step, answerWith, hk, hn', if_pos (And.intro hR hi), exec_bind, run_hash]
    erw [run_label hm ht]
    simp only [if_true, exec_bind]
    rw [exec_mapM (v := fun g a => if a ∈ rq.senders then C.value σ r (.inl a) (.inr i) (.handoff lab g) else 0) fun g =>
      exec_each fun a => by simp only [and_true]; split; exacts [run_use hm ht .., rfl]]
    simp only [takeOf, hg]
    rfl
  · obtain ⟨lt, e'⟩ := List.idxOf?_eq_some_iff.1 hn'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    refine List.mem_of_getElem? ((List.getElem?_set_ne (i := n) (j := k) ?_).trans (List.getElem?_eq_getElem hk))
    rintro rfl
    exact ne (by rw [e'.1])
variable {j : Fin p.N} {lab : Digest} {l : Fin p.κ} {y : Take p L} {d : Vec 6 Fq} (ht : C.Tied σ r B (.inr j))
  (hy : s.took (j, r, lab, 0, l) = some (y, d)) (hr : y.run = r)
include ht hy hr
theorem round1_runs (hl : y.lab = lab) {msg} (h1 : s.msg1 (j, r, lab, 0, l) = none) :
    let d₁ := C.digest (.attempt lab 0 l msg)
    Runs C B cap H E sl (play (.round1 (j, r, lab, 0, l) msg)) s
      (some ((y.share (j, r, lab, 0, l)).2.2.1 + padOf y.rq.signers (fun a b => C.value σ r (.inr a) (.inr b) (.pad1 d₁)) j))
      { s with msg1 := update s.msg1 (j, r, lab, 0, l) (some msg), chain := update s.chain (j, r, lab, 0, l) d₁ } := by
  intro d₁
  refine runs_play ?_
  simp only [step, answerWith, hy, h1, if_true, exec_bind, run_hash, hr, hl]
  erw [run_signal, run_pad (fun a b => C.value σ r (.inr a) (.inr b) (.pad1 d₁)) fun i => ⟨run_use hm ht .., run_use hm ht ..⟩]
  rfl
theorem round2_runs {msg kid key rho t e} (h1 : s.msg1 (j, r, lab, 0, l) = some msg) (hk : s.holderKey E sl j r = some (kid, key, rho, t))
    (h2 : s.e2 (j, r, lab, 0, l) = none) :
    let c := cOf H (muOf H (.of (rho, E rho) t) msg) (highOfPacked d e)
    let d₂ := C.digest (.reply (s.chain (j, r, lab, 0, l)) e)
    Runs C B cap H E sl (play (.round2 (j, r, lab, 0, l) e)) s
      (some (((y.share (j, r, lab, 0, l)).1 + 8 • scale c (Layer.weight y.rq.signers j • key.1),
        (y.share (j, r, lab, 0, l)).2.1 + 16 • (E rho).app (scale c (Layer.weight y.rq.signers j • key.1))) +
        padOf y.rq.signers (fun a b => C.value σ r (.inr a) (.inr b) (.pad2 d₂)) j))
      { s with e2 := update s.e2 (j, r, lab, 0, l) (some e), chain := update s.chain (j, r, lab, 0, l) d₂ } := by
  intro c d₂
  refine runs_play ?_
  have a (x e v) : exec (α := Vec 5 Fq × Vec 6 Fq) (op C) (signal (.round2 x e v)) B = (v, B) := rfl
  have b : exec (op C) (pad (Γ := Vec 5 Fq × Vec 6 Fq) (fun _ => True) j y.rq.signers fun i out => use r (.inr j) (.inr i) out (.pad2 d₂)) B =
      (padOf y.rq.signers (fun a b => C.value σ r (.inr a) (.inr b) (.pad2 d₂)) j, B) :=
    run_pad _ fun i => ⟨run_use hm ht .., run_use hm ht ..⟩
  simp only [step, answerWith, hy, h1, hk, h2, if_true, digest, pure_bind, exec_bind, run_hash, hr, a, d₂] at b ⊢
  rw [b]
  rfl
theorem round3_runs {msg kid key rho t e psi psi'} (h1 : s.msg1 (j, r, lab, 0, l) = some msg) (h2 : s.e2 (j, r, lab, 0, l) = some e)
    (hk : s.holderKey E sl j r = some (kid, key, rho, t)) (h3 : s.v3 (j, r, lab, 0, l) = none) :
    let c := cOf H (muOf H (.of (rho, E rho) t) msg) (highOfPacked d e)
    let d₃ := C.digest (.replies (s.chain (j, r, lab, 0, l)) psi psi')
    let g : L.F := C.value σ r (.inr j) (.inr j) (.draw d₃)
    Runs C B cap H E sl (play (.round3 (j, r, lab, 0, l) psi psi')) s
      (if Passes d t c (highOfPacked d e, psi, psi') then
        some (((y.share (j, r, lab, 0, l)).2.2.2.1 + C.plain (.lock d₃ j g), lockOf L y.rq.signers j (y.share (j, r, lab, 0, l)) key
          (((s.keyProc (keyDealer j) r).map (·.key)).getD 0) g c t (L.pack (e, psi, psi'))) +
          padOf y.rq.signers (fun a b => C.value σ r (.inr a) (.inr b) (.pad3 d₃)) j) else none)
      { s with v3 := update s.v3 (j, r, lab, 0, l) (some (psi, psi')) } := by
  intro c d₃ g
  refine runs_play ?_
  simp only [step, answerWith, hy, h1, hk, h2, h3, if_true, digest, pure_bind, hr]
  change (fun z : (Option (Layer.Third L p.N) × State p L) × Wires p L κ => (z.1.1, z.1.2, z.2))
    (exec (op C) (if Passes d t c (highOfPacked d e, psi, psi') then _ else _) B) = _
  split_ifs with ok
  · simp only [exec_bind, run_hash]
    erw [run_use hm ht]
    dsimp only
    erw [run_pad (fun a b => C.value σ r (.inr a) (.inr b) (.pad3 d₃)) fun i => ⟨run_use hm ht .., run_use hm ht ..⟩]
    rfl
  · rfl
end GyreHelped.Links.Witness
