import RimeCapped.Statement.Keygen.Claim
import Common.Hops.Proof.Basic
import Common.OracleGames.Proof.RelayTop
/-! # The signing form meets the premises of the proof for key generation -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Common.Hop
section General
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool} {n m : ℕ}
theorem calls_lift {p : Prog Q R α} (h : Law.Calls o p n) : Law.Calls o (liftM p : OptionT (Prog Q R) α).run n :=
  calls_add (m := 0) h fun _ => trivial
theorem calls_then {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (n : ℕ) {k : ℕ} (h : Law.Calls o p.run n)
    (h' : ∀ a, Law.Calls o (f a).run (k - n)) (l : n ≤ k := by omega) : Law.Calls o (p >>= f).run k :=
  Law.calls_mono (calls_optionBind h h') (by omega)
theorem calls_optionEach {k : ℕ} {f : Fin k → OptionT (Prog Q R) α} (h : ∀ i, Law.Calls o (f i).run n) :
    Law.Calls o (each k f).run (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact Law.calls_mono (calls_optionBind (h 0) fun _ => calls_optionBind (m := 0) (ih fun i => h i.succ) fun _ => trivial)
      (by ring_nf; omega)
end General
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T} {α β : Type}
theorem calls_ask (c) : Law.Calls (fun _ => true) (Code.ask D c) 1 := calls_one _
theorem calls_hash (y) : Law.Calls (fun _ => true) (Code.hash D y) 1 := calls_one _
theorem calls_own (y) : Law.Calls (fun _ => true) (Code.own D y) 1 := calls_one _
theorem calls_need {Q : Type} {R : Q → Type} {o : Q → Bool} {n} (x : Option α) :
    Law.Calls o (RimeCapped.need (M := Prog Q R) x).run n := trivial
theorem calls_test {Q : Type} {R : Q → Type} {o : Q → Bool} {n} (p : Prop) : Law.Calls o (RimeCapped.test (M := Prog Q R) p).run n := trivial
theorem calls_digest (k msg) : Law.Calls (fun _ => true) (digest (Code.hash D) k msg) 2 :=
  calls_add (n := 1) (m := 1) (calls_hash _) fun _ => calls_add (m := 0) (calls_hash _) fun _ => trivial
theorem calls_challenge (mu w) : Law.Calls (fun _ => true) (challengeOf (Code.hash D) mu w) 2 :=
  calls_add (n := 1) (m := 1) (calls_hash _) fun _ => calls_add (m := 0) (calls_hash _) fun _ => trivial
theorem calls_commit (A gid) : Law.Calls (fun _ => true) (commit D i A gid).run (ρ.K + 5) := by
  refine calls_then 0 (calls_lift (calls_sample _)) fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ =>
    calls_then 1 (calls_lift (calls_own _)) fun _ => calls_then (ρ.K * 1) (calls_lift (calls_each fun _ => Law.calls_map.2 (calls_ask _))) fun _ =>
    calls_then 0 trivial fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ =>
    calls_then 1 (calls_lift (calls_ask _)) fun _ => calls_then 0 trivial fun _ => calls_then 0 trivial fun _ => trivial
theorem calls_open (gid b s l x) : Law.Calls (fun _ => true) («open» D i gid b s l x).run 1 :=
  calls_then 0 trivial fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ => trivial
theorem calls_refine (A gid s sds es) : Law.Calls (fun _ => true) (refine D A gid s sds es).run (ρ.T + 2 * ρ.K) := by
  refine calls_then (ρ.T * 1) (calls_optionEach fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ => calls_then 0 trivial fun _ => trivial)
    fun _ => calls_then (ρ.K * 2) (calls_lift (calls_each fun _ => ?_)) fun _ => trivial
  refine calls_then 0 (calls_need _) fun _ => ?_
  refine calls_then 1 (calls_lift (calls_ask _)) fun _ => ?_
  generalize Row.places A _ _ _ = y
  exact calls_then 0 trivial fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ => calls_then 0 trivial fun _ => trivial
theorem calls_reveal (k s msg live) : Law.Calls (fun _ => true) (reveal D k s msg live).run 2 :=
  calls_then 0 trivial fun _ => calls_then 2 (calls_lift (calls_digest ..)) fun _ => trivial
theorem calls_sign (A gid x s sds) : Law.Calls (fun _ => true) (sign D A gid x s sds).run (ρ.T + 3 * ρ.K) := by
  refine calls_then (ρ.T * 1) (calls_optionEach fun _ => calls_then 1 (calls_lift (calls_ask _)) fun _ => calls_then 0 trivial fun _ => trivial)
    fun _ => Law.calls_mono (calls_lift (calls_each (n := 3) fun _ => ?_)) (by omega)
  exact calls_then 0 trivial fun _ => calls_then 0 trivial fun _ =>
    calls_then 2 (calls_lift (calls_challenge ..)) fun _ =>
    calls_then 1 (calls_lift (calls_ask _)) fun _ => calls_then 0 trivial fun _ => trivial
theorem calls_take {s : RimeCapped.State ρ} {h n} {f : Session ρ → RimeCapped.Step D (β × RimeCapped.State ρ)}
    (hf : ∀ u, Law.Calls (fun _ => true) (f u).run n) : Law.Calls (fun _ => true) (s.take D h f) n := Law.calls_map.2 (hf _)
theorem answer_calls (a x m s) : Law.Calls (fun _ => true) (RimeCapped.answer D i a x m s) (stepCalls ρ) := by
  unfold stepCalls
  cases m with
  | hash y => exact Law.calls_map.2 (Law.calls_mono (calls_hash _) (by omega))
  | ask c => exact Law.calls_map.2 (Law.calls_mono (calls_ask _) (by omega))
  | deal => trivial
  | name => trivial
  | commit =>
    simp only [RimeCapped.answer]
    cases s.gid with
    | none => trivial
    | some g => exact Law.calls_map.2 (Law.calls_mono (calls_commit (D := D) _ g) (by omega))
  | «open» =>
    simp only [RimeCapped.answer]; refine calls_take fun u => ?_
    cases u <;> first | trivial | exact calls_then 0 trivial fun _ => calls_then 1 (calls_open ..) fun _ => trivial
  | refine =>
    simp only [RimeCapped.answer]; refine calls_take fun u => ?_
    cases u <;> first | trivial | exact calls_then 0 trivial fun _ => calls_then _ (calls_refine ..) fun _ => trivial
  | reveal =>
    simp only [RimeCapped.answer]; refine calls_take fun u => ?_
    cases u <;> first | trivial | exact calls_then 0 trivial fun _ => calls_then 2 (calls_reveal ..) fun _ => trivial
  | sign =>
    simp only [RimeCapped.answer]; refine calls_take fun u => ?_
    cases u <;> first | trivial | exact calls_then 0 trivial fun _ => calls_then _ (calls_sign ..) fun _ => trivial
  | respond =>
    simp only [RimeCapped.answer]; refine calls_take fun u => ?_
    cases u <;> first | trivial | exact calls_then 0 trivial fun _ => calls_then 0 trivial fun _ => trivial
  | expire => exact Law.calls_map.2 (calls_take fun _ => trivial)
theorem step_calls (g a x l) : Law.Calls (fun _ => true) ((signer S W D).step g a x l) (stepCalls ρ) := by
  have := calls_via (c' := fun _ => true) (k := 1) (r := reach S W D) (answer_calls (D := D) (i := a.i) (g.rho, g.A) (a.E (rest S W a.i)) x
    { l with key := g.key, gid := g.gid }) (by rintro (_ | _ | _) <;> exact calls_one _)
  rwa [one_mul] at this
theorem step_free (g a x l) : Law.Calls (Hops.Barred a.i) ((signer S W D).step g a x l) 0 := by
  have := calls_via (c' := Hops.Barred a.i) (k := 0) (r := reach S W D) (answer_calls (D := D) (i := a.i) (g.rho, g.A) (a.E (rest S W a.i)) x
    { l with key := g.key, gid := g.gid }) (by rintro (_ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
  rwa [zero_mul] at this
theorem dealer_rest (i : Fin ρ.T) : dealer (rest S W i) = some i := by
  unfold dealer
  cases e : (List.finRange (setting S W).n).find? (· ∉ (rest S W i).1) with
  | none => simpa [rest] using List.find?_eq_none.1 e i (List.mem_finRange _)
  | some j => simpa [rest] using List.find?_some e
theorem fit (h : Premises S W D) (hi : i ∉ W.C) : Hops.Fit (signer S W D) (rest S W i) i (stepCalls ρ) where
  pos := i.pos
  le := le_rfl
  honest := h.honest
  sub j hj := mem_erase.2 ⟨fun e => hi (e ▸ hj), mem_univ _⟩
  lead := dealer_rest i
  alone j hj := mem_erase.2 ⟨hj, mem_univ _⟩
  small := h.runs
  count x := by have := h.coins; cases x <;> infer_instance
  sound := h.sound
  work g a x l := ⟨step_calls g a x l, step_free g a x l⟩
end RimeCapped.Keygen
