import GyreHelped.Engine.Witness.Relay.OwnG
/-! # Control: a simulator that does not plant the key

Under the hash that copies its input, the stock verifier accepts a signature only if its commitment hash begins with the seed of the
key (`copy_seed`). Both forgers fix their output, up to the blank one, once the relay of key generation ends. If a simulator's answers up to
then neither read the bare layer's key nor call that layer, the output is apart from the bare layer's seed, and it wins with chance at most
`2^-256` (`unplanted_loses`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image
open GyreHelped.Witness.LayerGame (blank blank_rejected)
open scoped BigOperators ENNReal

theorem take_copy {m : ℕ} (hm : m ≤ 256) (x : Bytes) :
    (take m (copyHash x)).length = m ∧ ∀ i < m, (take m (copyHash x)).getD i 0 = x.getD i 0 := by
  refine ⟨by rw [take, List.length_take, List.length_ofFn]; omega, fun i hi => ?_⟩
  rw [take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_ofFn, dif_pos (by omega)]
  rfl
/-- Under the hash that copies its input, an accepted signature begins with the seed of the key. -/
theorem copy_seed {pk : PK} {m : Bytes} {σ : Sig} (h : Accepted copyHash pk m σ) : (fun i : Fin 32 => σ.ct.getD i 0) = pk.rho := by
  rw [Accepted, Gyre.Online.accepts_fixed] at h
  have e := (of_eq_true (Prog.ret.inj h)).1.2
  funext i
  have hi := i.2
  have pre (x y : Bytes) (hx : i.val < x.length) : (x ++ y).getD i 0 = x.getD i 0 := List.getD_append _ _ _ _ hx
  rw [e, Gyre.Online.ctOf, (take_copy (by norm_num) _).2 i (by omega), Gyre.Online.muOf,
    pre _ _ (by rw [(take_copy (by norm_num) _).1]; omega), (take_copy (by norm_num) _).2 i (by omega),
    pre _ _ (by rw [(take_copy (by norm_num) _).1]; omega), (take_copy (by norm_num) _).2 i (by omega), PK.encode_form,
    pre _ _ (by rw [List.length_ofFn]; exact hi), List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]
  rfl

section Quiet
variable {Q Q' Z X α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem serve_quiet {o : Q → Bool} {o' : Q' → Bool} {c : Prog Q R α} (hc : c.Calls o 0) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, o x = false → (h x s).Calls o' 0) (s : σ) : (c.serve h s).Calls o' 0 := by
  induction c generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun x => ih x (hc x) s
  | ask x k ih =>
    have hx : o x = false := by have := hc.1; cases ho : o x <;> simp_all
    exact c0_bind (hh x s hx) fun r => ih r.1 (by simpa [hx] using hc.2 r.1) r.2
theorem keeps_quiet (ν : (z : Z) → PMF (V z)) (x : Q ⊕ Z) (T) (h : x.isLeft = false) :
    (keeps (V := R) ν x T).Calls (fun _ => true) 0 := by
  rcases x with x | z
  · cases h
  · simp only [keeps]
    split
    exacts [trivial, fun _ => trivial]
theorem Seldom.quiet [Fintype X] [Nonempty X] {ε : ℝ≥0∞} {P : γ → Prop} {c : Prog Q R β} (hc : c.Calls (fun _ => true) 0)
    (k : X → (x : Q) → σ → Prog Q' R' (R x × σ)) {f : X → β → Prog Q R α} {g : X → α × σ → Prog Q' R' γ}
    (h : ∀ b s, Seldom ε P fun x => (f x b).serve (k x) s >>= g x) (s : σ) : Seldom ε P fun x => (c >>= f x).serve (k x) s >>= g x := by
  have e (x) : c.serve (k x) s = c.serve (k (Classical.arbitrary X)) s := serve_congr hc (fun _ _ h => by cases h) s
  simp only [Prog.bind_eq, Prog.serve_bind, Prog.bind_assoc, e]
  exact Seldom.after _ fun y => h y.1 y.2
theorem served_leaves {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (z : σ) :
    Leaves (fun y => P y.1) (c.serve host z) := by
  induction c generalizing z with
  | ret a => exact h
  | draw l k ih => exact fun x => ih x (h x) z
  | ask x k ih => exact leaves_bind_all (host x z) fun y => ih y.1 (h y.1) y.2
end Quiet

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L}

/-- Outside signing the game's host calls nothing but its private oracles. -/
theorem answer_quiet {Q : Type} {R : Q → Type} (ω : Table p L) (mv : Move p L) (s : State p L) (h : kindOf mv = none) :
    (answer (Q := Q) (R := R) H E sl ω mv s).Calls Sum.isLeft 0 := by
  have proc (mv n) : (procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s).Calls Sum.isLeft 0 := by
    have step {κ : ℕ} {β : Type} (mk : Marks p κ) j cv sent (c : Plan κ Fq β) x said :
        (stepPlan (L := L) (Q := Q) (R := R) mk j cv sent c mv x said).Calls Sum.isLeft 0 := by
      unfold stepPlan
      split
      · exact Prog.Calls.pure _ _
      · split <;> first | exact Prog.Calls.pure _ _ | exact (Prog.Calls.call_zero rfl 0).map
    unfold procStep
    split
    · split
      · split
        · exact (step ..).map
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · split
      · split
        · exact (step ..).map
        · split <;> exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
  cases mv <;> first | exact (Option.some_ne_none _ h).elim | exact proc _ _ | exact Prog.Calls.pure _ _ | exact (Prog.Calls.call_zero rfl 0).map

theorem seed_rare (c : Rho) : mean (unif Rho) (fun ρ => ind (c = ρ)) ≤ .ofReal (1 / 2 ^ 256) := by
  simp only [eq_comm (a := c)]
  rw [mean_ind_eq, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), Nat.cast_pow,
    show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  simp

/-- A forger of the bare layer whose output, up to the blank one, is fixed by a part that reads no key and calls nothing. -/
theorem bare_blind (n : ℕ) {β : Type} (C : Table p L → Prog (BareQ copyHash E p L) (BareR copyHash E p L) β)
    (hC : ∀ ω, (C ω).Calls (fun _ => true) 0) (f : β → Sig)
    (D : (Rho × Mat) × Vec 6 Fq → Table p L → β → Prog (BareQ copyHash E p L) (BareR copyHash E p L) (Bytes × Sig))
    (hD : ∀ pk ω u, Leaves (fun y => y.2 = f u ∨ y.2 = blank) (D pk ω u)) : (Layer.W copyHash E).Pr
      (Bare.game copyHash E p.T p.Cs p.Cs' n fun pk => sample (unif (Table p L)) >>= fun ω => C ω >>= D pk ω) ≤ 1 / 2 ^ 256 := by
  refine Env.pr_le_ofReal Env.closed (by positivity) ((Env.law_true _ _).trans_le ((mean_pure _ _).trans_le ?_))
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans_le ((?_ : Seldom _ id _) Unit Env.closed.answer ())
  refine Seldom.after _ fun s => Seldom.after _ fun K₀ => Seldom.after _ fun hs =>
    Seldom.quiet (c := sample (unif (Table p L))) (fun _ => trivial) _ (fun ω st => Seldom.quiet (hC ω) _ (fun u st => ?_) st) _
  refine seldom_of_leaves (B := fun ρ => (fun i : Fin 32 => (f u).ct.getD i 0) = ρ) (fun ρ => ?_) (seed_rare _)
  refine leaves_bind (leaves_mono (served_leaves (hD _ ω u) _ _) ?_)
  rintro ⟨⟨m, sg⟩, st'⟩ h
  show Leaves _ (accepts (LowerBounds.Exact.fixedHash copyHash) 55 _ m sg >>= _)
  rw [accepts_eq]
  rintro ⟨ok, -⟩
  rcases h with rfl | rfl
  · exact copy_seed ok
  · rw [Accepted, blank_rejected] at ok
    exact ((Prog.ret.inj ok).symm ▸ trivial : False).elim

/-- An adversary that fixes its output, up to the blank one, once the relay of key generation ends. -/
theorem unplanted_of (r : Run p) {rest : KeyEnd p → Adversary p L} (f : KeyEnd p → Sig)
    (hf : ∀ K, Leaves (fun y => y.2.2 = f K ∨ y.2.2 = blank) (rest K)) (n : ℕ) :
    UnplantedLoses E sl (relayKey E sl w r >>= rest) n := by
  have all (σ : Type) (host : SimHost copyHash E p L σ) (z : σ) (hh : ∀ pk pk' ω mv z, kindOf mv = none →
      host pk ω mv z = host pk' ω mv z ∧ (host pk ω mv z).Calls Sum.isLeft 0) :
      bareChance copyHash E (relayKey E sl w r >>= rest) n host z ≤ 1 / 2 ^ 256 := by
    have key : (relayKey E sl w r).Calls (fun mv => (kindOf mv).isSome) 0 :=
      (relayKey_calls (a := 0) (b := 0) (fun st n _ => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) r (fun _ => rfl)
        fun _ _ => rfl).mono (by simp [kindOf])
    generalize relayKey E sl w r = c at key
    let pk₀ : (Rho × Mat) × Vec 6 Fq := ((0, 0), 0)
    have e (pk ω) : (aside Oracle.law ((c >>= rest).serve (host pk ω) z) >>= fun x => pure x.1.2) =
        ((c.serve (host pk₀ ω) z).serve (keeps Oracle.law) fun _ => none) >>= fun u =>
          ((rest u.1.1).serve (host pk ω) u.1.2).serve (keeps Oracle.law) u.2 >>= fun y => pure y.1.1.2 := by
      rw [aside, Prog.bind_eq c, Prog.serve_bind, Prog.serve_bind, serve_congr key fun mv s h => (hh pk pk₀ ω mv s (by simpa using h)).1]
      simp only [Prog.map_eq, Prog.bind_eq, Prog.bind_assoc]
      rfl
    show (Layer.W copyHash E).Pr (Bare.game copyHash E p.T p.Cs p.Cs' n fun pk => sample (unif (Table p L)) >>= fun ω =>
      aside Oracle.law ((c >>= rest).serve (host pk ω) z) >>= fun x => pure x.1.2) ≤ _
    simp only [e]
    exact bare_blind n _ (fun ω => serve_quiet (serve_quiet key (fun mv s h => (hh pk₀ pk₀ ω mv s (by simpa using h)).2) z)
      (keeps_quiet Oracle.law) _) (fun u => f u.1.1) _ fun pk ω u =>
        leaves_bind (leaves_mono (served_leaves (served_leaves (hf u.1.1) _ _) _ _) fun y hy => leaves_pure _ hy)
  refine ⟨all _ _ _ fun pk pk' ω mv z h => ?_, all _ _ _ fun _ _ ω mv z h => ⟨rfl, answer_quiet ω mv z h⟩, all⟩
  simp only [unplanted, if_pos h]
  exact ⟨trivial, (answer_quiet ω mv z.s h).map⟩

variable (E sl w) in
/-- **Control.** Under the hash that copies its input, a simulator that does not plant the bare layer's key seldom wins, against the forger
that relays a key generation and against the forger that relays an attempt too. -/
theorem unplanted_loses (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ)
    (msg out : Bytes) (n : ℕ) : UnplantedLoses E sl (relayForger copyHash E sl w r) n ∧
      UnplantedLoses E sl (relayThenForge copyHash E sl w r t S level senders l msg out) n :=
  ⟨unplanted_of r _ (fun _ => leaves_pure _ (.inl rfl)) n, unplanted_of r _ (fun _ => leaves_bind_all _ fun _ => leaves_pure _ (by
    dsimp only; split_ifs; exacts [.inl rfl, .inr rfl])) n⟩
end GyreHelped.Engine.Witness
