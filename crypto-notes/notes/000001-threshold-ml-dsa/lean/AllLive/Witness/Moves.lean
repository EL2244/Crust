import AllLive.Statement
/-! # The game answers, shows and counts what it says

The runs of `Witness/Statement` have no corrupt party, one session and one path. A bound survives each change that refuses a request off that
path, hides a reply or narrows the win. The claims here hold on each state and for each corrupt set. -/
noncomputable section
namespace AllLive.Witness.Moves
open Classical Common

/-- The adversary sees the keys of the honest parties, and the dealer encrypts to the keys that it names at corrupt places. -/
def Keys : Prop := ∀ (G : Setting) (ek ek' : G.Party → G.κ.EK) i, (i ∉ G.C → shown ek i = some (ek i)) ∧ (i ∈ G.C → merged ek ek' i = ek' i)
/-- Load runs on each parcel that it is given. Commit is taken within the cap, whatever states the party has. Reveal is taken while the party
has bound fewer than `qs` sessions, whatever others have bound and whatever is open. Flag shows the accept bits. -/
def Serves : Prop := ∀ (G : Setting) ek dealer loader (s : State G),
  (∀ d ∈ s.dealt, ∀ i ∉ G.C, s.signers i = none → ∀ p,
    Prod.fst <$> answer ek dealer loader (.load i p) s = Option.isSome <$> loader d i p) ∧
  (∀ i, ∀ a ∈ s.signers i, s.states.length < G.qc →
    Leaves (·.2.states.length = s.states.length + 1) (answer ek dealer loader (.commit i) s)) ∧
  (∀ n a c, s.states[n]? = some (a, .committed c) → (s.bound.filter (·.1 = a.i)).length < G.qs → ∀ ctx msg cms sum,
    Prod.fst <$> answer ek dealer loader (.reveal n ctx msg cms sum) s = Option.map (fun _ => c.sd) <$> reveal a c ctx msg cms sum) ∧
  ∀ n a c e, s.states[n]? = some (a, .revealed c e) → ∀ sds,
    Prod.fst <$> answer ek dealer loader (.flag n sds) s = Option.map (·.bits) <$> flag a c e sds
/-- A context and message stay open to forgery if each session on them lacks the binding of one honest party, which may differ from session
to session. Bindings on other contexts or messages do not count. -/
def Open : Prop := ∀ (G : Setting) (bound : List (Binding G)) ctx msg (miss : Dig → G.Party),
  (∀ ssid, miss ssid ∉ G.C ∧ (miss ssid, ssid, ctx, msg) ∉ bound) → Unbound bound ctx msg
/-- Under fixed oracles a signature that the stock verifier accepts wins on each open message and each context of at most 255 bytes. -/
def Wins : Prop := ∀ (G : Setting) (g : (z : Ora G.r G.κ) → z.Ans) (s : State G) ctx msg sig, ∀ d ∈ s.dealt, ctx.length ≤ 255 →
  Unbound s.bound ctx msg →
  fixed g (accepts fips 55 ⟨d.record.rho, g (.inr (.expandA d.record.rho)), d.record.t1⟩ (format ctx msg) sig) = .pure True →
  fixed g (verdict (ctx, msg, sig) s) = .pure true

theorem maps {Z α β γ : Type} {V : Z → Type} (p : Prog Z V α) (f : α → β) (g : β → γ) (h : α → γ) (e : ∀ a, g (f a) = h a) :
    g <$> (f <$> p) = h <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (e a)
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem after {Z α β : Type} {V : Z → Type} {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem fixed_bind {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem keys : Keys := fun G ek ek' i => ⟨fun h => by simp [shown, h], fun h => by simp [merged, h]⟩
theorem serves : Serves := fun G ek dealer loader s => by
  refine ⟨fun d hd i hi h p => ?_, fun i a ha h => ?_, fun n a c h r ctx msg cms sum => ?_, fun n a c e h sds => ?_⟩
  · simp only [answer, Option.mem_def.1 hd]
    rw [if_pos ⟨hi, h⟩]
    exact maps _ _ _ _ fun _ => by simp
  · simp only [answer, Option.mem_def.1 ha]
    rw [if_pos h]
    with_reducible refine after _ fun _ => after _ fun _ => ?_
    simp [pure, Leaves]
  · simp only [answer, h]
    rw [if_pos (by simpa only [Room, List.countP_eq_length_filter] using r)]
    exact maps _ _ _ _ fun x => by cases x <;> simp
  · simp only [answer, h]
    exact maps _ _ _ _ fun _ => by simp
theorem opens : Open := fun G bound ctx msg miss h => by
  unfold Unbound
  exact fun ssid => ⟨_, h ssid⟩
theorem wins : Wins := fun G g s ctx msg sig d hd l u a => by
  simp only [verdict, Option.mem_def.1 hd, fixed_bind, H, call, fixed, PMF.pure_bind, a, pure]
  simp [u, Nat.lt_succ_of_le l]
end AllLive.Witness.Moves
