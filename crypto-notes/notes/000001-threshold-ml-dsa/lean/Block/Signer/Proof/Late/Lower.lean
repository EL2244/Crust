import Block.Signer.Proof.Late.Spread
/-! # The second simulator over the box that redraws points -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure under second Redraw.Call Redraw.Call.Reply Redraw.write)
open Chain (ePoint)
open scoped ENNReal
attribute [local irreducible] ranked moved firstPassing pick digest
variable [S : Setting]

/-! ## Commitments -/
/-- The key and the attempt, if the commitment is allowed. -/
def opening (σ : State) (no : Name) (j : Slot) : Option (PK × Vec 6 Fq × Attempt) := match σ.key, σ.attempt no j with
  | some (pk, t), some τ@{ stage := .made, .. } => if σ.log.length < S.C.attempts then some (pk, t, τ) else none
  | _, _ => none
theorem opening_some {σ no j pk t τ} (h : opening σ no j = some (pk, t, τ)) :
    σ.key = some (pk, t) ∧ σ.attempt no j = some τ ∧ τ.stage = .made ∧ σ.log.length < S.C.attempts := by
  unfold opening at h
  split at h
  · split_ifs at h with c
    cases h; exact ⟨‹_›, ‹_›, rfl, c⟩
  · cases h
theorem opening_of [S : Setting] {σ : State} {no j pk t τ} (a : σ.key = some (pk, t)) (b : σ.attempt no j = some τ) (c : τ.stage = .made)
    (d : σ.log.length < S.C.attempts) : opening σ no j = some (pk, t, τ) := by
  obtain ⟨x, E, r, a', e, y, st⟩ := τ
  cases c
  simp only [opening, a, b, if_pos d]
def opened (σ : State) (no : Name) (j : Slot) (τ : Attempt) (msg mu : Bytes) (p : Option Pick) : State :=
  { σ.setAttempt no j { τ with stage := .opened p } with log := (msg, mu) :: σ.log }
def joint (k : Params) : PMF (Fp × Bool) := (unif Fp).bind fun v => (coin (publicChance k v)).map (v, ·)
theorem old_commit (i sd no j m r p σ T) : BlockSigner.simulate S.D S.R S.C i sd (.commit no j m r p) (σ, T) =
    (opening σ no j).elim (pure (none, σ, T)) fun x => digest T.read x.1 m >>= afterMu no j m r p σ T x.1 x.2.1 x.2.2 := by
  simp only [BlockSigner.simulate, opening]
  rcases σ.key with _ | ⟨pk, t⟩ <;> rcases σ.attempt no j with _ | ⟨x, E, r, a, e, y, _ | _ | _ | _⟩ <;> try rfl
  dsimp only; split_ifs <;> rfl
theorem new_commit (i sd no j m r p σ T D) : simulateLate S.D S.R S.C i sd (.commit no j m r p) ((σ, T), D) =
    (opening σ no j).elim (pure (none, (σ, T), D)) fun x => sample (unif Fp) >>= fun v =>
      sample (coin (publicChance no.2 v)) >>= fun b => (fun y => (y.1, y.2, update D (no, j) (v, b))) <$>
        if b then BlockSigner.simulate S.D S.R S.C i sd (.commit no j m r p) (σ, T) else digest T.read x.1 m >>= fun mu =>
          sample (unif (Vec 6 Fq)) >>= fun w => (fun k => (some w, opened σ no j x.2.2 m mu k, T)) <$> pick S.D (spots (σ.files no) x.1.A w r p) T.read mu := by
  simp only [simulateLate, opening]
  rcases σ.key with _ | ⟨pk, t⟩ <;> rcases σ.attempt no j with _ | ⟨x, E, r, a, e, y, _ | _ | _ | _⟩ <;> try rfl
  dsimp only; split_ifs
  · refine congrArg _ (funext fun v => congrArg _ (funext fun b => ?_))
    cases b <;> simp only [map_eq_pure_bind, if_true, if_false, Bool.false_eq_true, LawfulMonad.bind_assoc, pure_bind] <;> rfl
  · rfl

/-! ## The layer -/
abbrev Lower := Prog (Redraw.Call Bytes (Vec 6 Fq) ⊕ Oracle) (Two (Redraw.Call.Reply Out) Oracle.Answer)
def route : (z : Bytes ⊕ Oracle) → Lower (Side z) | .inl x => .ask (.inl (.ask x)) .ret | .inr z => .ask (.inr z) .ret
def listed (f : Bytes) (A : Mat) (mu : Bytes) (rest : Fin 768 → Fp) (pub : Digits) : PMF (List Bytes × Vec 6 Fq) :=
  (unif (Vec 6 Fq)).map fun w => let p := spots f A w rest pub
    (if Repeats S.D p then [] else (List.finRange 16).map (point p mu), w)
def lowHost : (x : Call) → Kept → Lower (x.Reply × Kept)
  | .commit no j m r p, (i, (σ, T), D) => (opening σ no j).elim (pure (none, i, (σ, T), D)) fun x => sample (unif Fp) >>= fun v =>
      sample (coin (publicChance no.2 v)) >>= fun b => (fun y => (y.1, i, y.2, update D (no, j) (v, b))) <$>
        if b then .ask (.inl (.set (.pure ([], 0)))) fun _ => (BlockSigner.simulate S.D S.R S.C i.1 i.2 (.commit no j m r p) (σ, T)).via route
        else (digest T.read x.1 m).via route >>= fun mu => .ask (.inl (.set (listed (σ.files no) x.1.A mu r p))) fun z =>
          (fun k => (some (z.elim 0 Prod.snd), opened σ no j x.2.2 m mu k, T)) <$>
            (pick S.D (spots (σ.files no) x.1.A (z.elim 0 Prod.snd) r p) T.read mu).via route
  | x, u => (spareHost x u).via route
def lower : Layer Unit Call.Reply Output Unit (Redraw.Call.Reply (X := Bytes) (S := Vec 6 Fq) Out) Bool :=
  ⟨Kept, Oracle, Oracle.Answer, Oracle.law, fun _ => (spareStart real).via route, lowHost, fun o u => (unwritten o u).via route⟩
theorem low_other {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u) : lowHost x u = (spareHost x u).via route := by
  cases x <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim

/-! ## Its code on fixed oracles -/
abbrev Both := (z : Oracle ⊕ Bytes) → Two Oracle.Answer (fun _ : Bytes => Out) z
def drop (G : Both) : Fixed | .inl x => G (.inr x) | .inr z => G (.inl z)
variable (new : Bool) (G : Both) {α β : Type}
def down (p : Lower α) (t : ℕ × Table) : PMF (α × ℕ × Table) := fixed G (p.serve (under Oracle.Answer (Shared.Gauss.Core.Anew.low S.C.attempts ePoint new)) t)
theorem down_bind (p : Lower α) (f : α → Lower β) (t) :
    down new G (p >>= f) t = (down new G p t).bind fun r => down new G (f r.1) r.2 := by
  rw [down, serve_seq, fixed_bind]; rfl
theorem down_map (f : α → β) (p : Lower α) (t) : down new G (f <$> p) t = (down new G p t).map fun r => (f r.1, r.2) :=
  down_bind new G p _ t
theorem down_pure (a : α) (t) : down new G (pure a : Lower α) t = .pure (a, t) := rfl
theorem down_sample (p : PMF α) (t) : down new G (sample p : Lower α) t = p.map (·, t) := rfl
theorem down_ask (x) (k : Redraw.Call.Reply Out x → Lower α) (t) : down new G (.ask (.inl x) k) t =
    (fixed (fun y => G (.inr y)) (Shared.Gauss.Core.Anew.low S.C.attempts ePoint new x t)).bind fun r => down new G (k r.1) r.2 :=
  (fixed_bind ..).trans (congrArg (PMF.bind · _) (Proof.OneKey.fixed_second' ..))
theorem down_via (p : Code α) (t) : down new G (p.via route) t = (fixed (laid (drop G) t.2) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    have e : down new G (route y) t = .pure (laid (drop G) t.2 y, t) := by
      rcases y with y | z
      · obtain ⟨n, T⟩ := t
        refine (down_ask ..).trans ?_
        simp only [Shared.Gauss.Core.Anew.low, laid, seenH]
        cases T y <;> exact PMF.pure_bind ..
      · rfl
    exact (down_bind new G (route y) _ t).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem down_set {p : PMF (List Bytes × Vec 6 Fq)} {t : ℕ × Table}
    (room : t.1 < S.C.attempts ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ePoint) (k : Option (List Bytes × Vec 6 Fq) → Lower α) :
    down new G (.ask (.inl (.set p)) k) t = p.bind fun z => (unif (Fin z.1.length → Out)).bind fun y =>
      down new G (k (some z)) (t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2) := by
  rw [down_ask, Shared.Gauss.Core.Anew.low, if_pos room]
  exact (PMF.bind_bind ..).trans (congrArg _ (funext fun z => (PMF.bind_bind ..).trans
    (congrArg _ (funext fun y => PMF.pure_bind ..))))
theorem room (f A mu rest pub) (x : Bytes) : ((listed f A mu rest pub).map fun z => x ∈ z.1) True ≤ .ofReal ePoint := by
  refine le_trans ?_ (point_rare f A mu rest pub x)
  rw [listed, PMF.map_comp, ← mean_ind_true, mean_map]
  refine mean_mono _ fun w _ => ind_mono fun h => ?_
  simp only [comp] at h; split_ifs at h
  · cases h
  · simpa only [List.mem_map, List.mem_finRange, true_and] using h
/-- The state of the layer with that of the box. -/
abbrev Mid := Kept × ℕ × Table
def mid (x : Call) (s : Mid) : PMF (x.Reply × Mid) := (down new G (lowHost x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem mid_other {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u n T₀) :
    mid new G x (u, n, T₀) = (fixed (laid (drop G) T₀) (spareHost x u)).map fun y => (y.1, y.2, n, T₀) := by
  rw [mid, low_other hx, down_via, PMF.map_comp]; rfl
theorem mid_refused {σ no j} (h : opening σ no j = none) (m r p i T D t) :
    mid new G (.commit no j m r p) ((i, (σ, T), D), t) = .pure (none, (i, (σ, T), D), t) := by
  simp only [mid, lowHost, h, Option.elim, down_pure, PMF.pure_map]
theorem mean_mid_commit {σ no j pk t τ n} (h : opening σ no j = some (pk, t, τ)) (hn : n < S.C.attempts) (m r p i T D T₀) (F) :
    mean (mid new G (.commit no j m r p) ((i, (σ, T), D), n, T₀)) F = mean (joint no.2) fun x => if x.2 then
      mean (fixed (laid (drop G) T₀) (BlockSigner.simulate S.D S.R S.C i.1 i.2 (.commit no j m r p) (σ, T))) fun y =>
        F (y.1, (i, y.2, update D (no, j) x), n + 1, T₀)
    else mean (unif (Vec 6 Fq)) fun w => mean (unif (Fin 16 → Out)) fun o =>
      let mu := muAt (seenH (laid (drop G) T₀) T) pk m; let y := spots (σ.files no) pk.A w r p
      let T₁ := if new then written T₀ y mu o else T₀; let H := seenH (laid (drop G) T₁) T
      F (some w, (i, (opened σ no j τ m mu (picked S.D H y fun l => H (point y mu l)), T), update D (no, j) x), n + 1, T₁) := by
  simp only [mid, lowHost, h, Option.elim, down_bind, down_sample, mean_map, mean_bind, joint, down_map]
  refine congrArg _ (funext fun v => congrArg _ (funext fun b => ?_))
  cases b
  · simp only [Bool.false_eq_true, if_false, down_bind, down_via, fixed_mu' (read_at _ T), PMF.pure_map, PMF.pure_bind]
    rw [down_set new G ⟨hn, room _ _ _ _ _⟩]
    simp only [listed, mean_bind, mean_map, down_map, down_via, fixed_pick (read_at _ T), PMF.pure_map, mean_pure, Option.elim]
    refine congrArg _ (funext fun w => ?_)
    generalize spots (σ.files no) pk.A w r p = y
    generalize muAt _ pk m = mu
    cases new
    · simp only [Bool.false_eq_true, if_false, mean_const]
    · simp only [if_true, written]
      refine (mean_map _ (Redraw.write T₀ _) fun T₁ : Table => F (some w, (i, (opened σ no j τ m mu (picked S.D (seenH (laid (drop G) T₁) T) y
        fun l => seenH (laid (drop G) T₁) T (point y mu l)), T), update D (no, j) (v, false)), n + 1, T₁)).symm.trans ?_
      have e (c : Prop) [Decidable c] (z : Fin 16 → Bytes) : (unif (Fin (if c then [] else (List.finRange 16).map z).length → Out)).map
          (Redraw.write T₀ (if c then [] else (List.finRange 16).map z)) = (unif (Fin 16 → Out)).map fun o => if c then T₀ else T₀.write z o := by
        by_cases h : c
        · rw [if_pos h]; simp only [h, if_true]; exact (PMF.map_const ..).trans (PMF.map_const ..).symm
        · rw [if_neg h]; simp only [h, if_false]; exact Proof.Chain.SetAt.unif_write T₀ z
      exact (congrArg (mean · _) (e _ _)).trans (mean_map ..)
  · simp only [if_true]
    rw [down_set new G ⟨hn, fun x => by rw [PMF.pure_map, PMF.pure_apply_of_ne _ _ (by simp)]; exact zero_le⟩]
    simp only [PMF.pure_bind, mean_bind, down_via, mean_map, Redraw.write, ite_self, mean_const]
end BlockSigner.Late
