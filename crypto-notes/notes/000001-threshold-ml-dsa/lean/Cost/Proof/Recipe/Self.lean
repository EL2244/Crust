import Cost.Statement.Recipe
import Cost.Proof.Stock.Runs
import Common.Tools.Prog
import Common.OracleGames.Proof.AlikeLaw
import Common.Ladder.Proof.Forgery
/-! # A run plays itself, and hosts with one law give served programs with one law -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Ladder
open Classical Common Common.Ladder Val Function
open Data (code)
variable {O : Oracles} {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Calls of a run, sent to the oracles. -/
def lower (O : Oracles) : (z : Val ⊕ ℕ × Val) → Prog O.Q O.R Val
  | .inl u => if h : Codes O.Q u then code <$> call (R := O.R) h.choose else pure (num 0)
  | .inr _ => pure (num 0)
theorem result_eq (c v) : O.result c v = Prod.fst <$> (run O.library c v).via (lower O) := by
  unfold Oracles.result; congr 2
theorem lower_code (x : O.Q) (k : Val → Prog O.Q O.R β) : (lower O (.inl (code x))).bind k = .ask x fun r => k (code r) := by
  have h : Codes O.Q (code x) := ⟨x, rfl⟩
  have e : h.choose = x := code_inj h.choose_spec
  refine (congrArg (Prog.bind · k) (dif_pos h)).trans ?_
  generalize h.choose = y at e
  subst e; rfl
theorem calls_code {x : O.Q} {k : Val → Run γ} : Law.Calls Sum.isRight ((Prog.ask (.inl (code x)) k : Run γ).via (down O.R)) 0 ↔
    ∀ r : O.R x, Law.Calls Sum.isRight ((k (code r)).via (down O.R)) 0 := by
  change Law.Calls _ (Prog.bind (down O.R (.inl (code x))) _) _ ↔ _
  rw [down_code]; exact ⟨fun u => u.2, fun u => ⟨le_rfl, u⟩⟩
theorem sim_self {P : γ → ℕ → Prop} : ∀ {m : Run γ} {j : ℕ}, Ends O.R O.library O.ρ P m j → Law.Calls Sum.isRight (m.via (down O.R)) 0 →
    Sim 0 O.port (fun a y g => a = y ∧ P y (j + g)) (m.via (lower O)) m
  | .ret a, _, h, _ => .ret ⟨rfl, h⟩
  | .draw l k, j, h, u => by
    have := Sim.drawn (δ := 0) (J := O.port) (P := fun a y g => a = y ∧ P y (j + g)) l id id (k := fun b => (k b).via (lower O)) (k' := k)
      fun b hb => sim_self (h b hb) (u b hb)
    rwa [PMF.map_id] at this
  | .ask (.inl v) k, j, ⟨⟨x, e⟩, h⟩, u => by
    subst e
    change Sim _ _ _ (Prog.bind (lower O (.inl (code x))) _) _
    rw [lower_code]
    have u := calls_code.1 u
    refine Sim.ask (J := O.port) (x := x) rfl fun r w hw => ?_
    obtain rfl : w = code r := hw
    exact (sim_self (h x rfl r (O.reply_fits x r)) (u r)).mono fun a y g ⟨p, p'⟩ => ⟨p, by
      rwa [add_comm g, ← add_assoc]⟩
  | .ask (.inr z) k, _, _, u => absurd u.1 (by simp)
theorem spends_self {P : γ → Prop} : ∀ {m : Run γ} {j : ℕ}, Ends O.R O.library O.ρ (fun a _ => P a) m j → Law.Calls Sum.isRight (m.via (down O.R)) 0 →
    Law.Spends (fun _ => false) (m.via (lower O)) 0 fun a _ => P a
  | .ret a, _, h, _ => h
  | .draw l k, j, h, u => fun b hb => spends_self (h b hb) (u b hb)
  | .ask (.inl v) k, j, ⟨⟨x, e⟩, h⟩, u => by
    subst e
    change Law.Spends _ (Prog.bind (lower O (.inl (code x))) _) _ _
    rw [lower_code]
    exact ⟨le_rfl, fun r => spends_self (h x rfl r (O.reply_fits x r)) (calls_code.1 u r)⟩
  | .ask (.inr z) k, _, _, u => absurd u.1 (by simp)
/-- A run that plays a program on the oracles makes no private call, and has the program's law. -/
theorem open_of_sim {P : β → γ → ℕ → Prop} {p : Prog O.Q O.R β} {m : Run γ} (h : Sim 0 O.port P p m) :
    Law.Calls Sum.isRight (m.via (down O.R)) 0 := by
  induction h with
  | ret _ => trivial
  | @ask P x u k k' hc _ ih => obtain rfl : u = .inl (code x) := hc; exact calls_code.2 fun r => ih r _ rfl
  | draw C _ _ _ ih =>
    intro b hb
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact ih z hz
  | alike _ h' _ ih => exact ((alike_via h' _).calls_iff 0).2 ih
theorem same_of_sim {P : β → γ → ℕ → Prop} {p : Prog O.Q O.R β} {m : Run γ} (h : Sim 0 O.port P p m) (f : γ → β)
    (hf : ∀ a y g, P a y g → f y = a) : Ladder.Same (f <$> m.via (lower O)) p := by
  refine (same_of_close fun σ g s _ φ hφ => ?_).symm
  have C : Couples O.port g (fun u t => lawWith g (lower O u) t) Eq := by
    rintro x _ s _ F G rfl rfl H
    beta_reduce
    rw [← Common.bind_ret (lower O _), lower_code]
    simp only [lawWith, avg_bind', avg_pure]
    exact avg_mono _ fun r _ => H r.1 _ _ _ rfl rfl
  rw [Common.lawWith_map, avg_map, lawWith_via]
  simpa using h.law C (G := fun r => φ (f r.1, r.2)) hφ 0 s s rfl fun a y n s' t' hP e => by simp [hf a y n hP, e]
theorem spends_bind' {F : α → Prop} {G : β → Prop} {f : α → Prog Q R β} (h : ∀ a, F a → Law.Spends (fun _ => false) (f a) 0 fun b _ => G b) :
    ∀ {p : Prog Q R α}, Law.Spends (fun _ => false) p 0 (fun a _ => F a) → Law.Spends (fun _ => false) (p.bind f) 0 fun b _ => G b
  | .ret a, u => h a u
  | .draw _ _, u => fun b hb => spends_bind' h (u b hb)
  | .ask _ _, u => ⟨u.1, fun r => spends_bind' h (u.2 r)⟩
theorem spends_map {F : α → Prop} {G : β → Prop} (f : α → β) (h : ∀ a, F a → G (f a)) {p : Prog Q R α}
    (u : Law.Spends (fun _ => false) p 0 fun a _ => F a) : Law.Spends (fun _ => false) (f <$> p) 0 fun b _ => G b :=
  spends_bind' (f := fun a => .ret (f a)) h u
theorem spends_any : ∀ p : Prog Q R α, Law.Spends (fun _ => false) p 0 fun _ _ => True
  | .ret _ => trivial | .draw _ k => fun b _ => spends_any (k b) | .ask _ k => ⟨le_rfl, fun r => spends_any (k r)⟩
theorem same_on {F : α → Prop} {f f' : α → Prog Q R β} (h : ∀ a, F a → Ladder.Same (f a) (f' a)) :
    ∀ {p : Prog Q R α}, Law.Spends (fun _ => false) p 0 (fun a _ => F a) → Ladder.Same (p.bind f) (p.bind f')
  | .ret a, u => h a u
  | .draw l _, u => Ladder.Same.sample_right l fun b hb => same_on h (u b hb)
  | .ask x _, u => Ladder.Same.right (call x) fun r => same_on h (u.2 r)
/-- A host whose state is read through π, on the states that meet an invariant. -/
theorem serve_same {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (π : σ → τ) (I : σ → Prop)
    (step : ∀ x s, I s → Ladder.Same ((fun r => (r.1, π r.2)) <$> h x s) (h' x (π s)))
    (keep : ∀ x s, I s → Law.Spends (fun _ => false) (h x s) 0 fun r _ => I r.2) (p : Prog Q R α) :
    ∀ s, I s → Ladder.Same ((fun r => (r.1, π r.2)) <$> p.serve h s) (p.serve h' (π s)) := by
  induction p with
  | ret a => exact fun s _ => .refl _
  | draw l k ih => exact fun s hs => Ladder.Same.right (sample l) fun b => ih b s hs
  | ask x k ih =>
    intro s hs
    refine .trans (.of_eq (bind_bind (h x s) _ _)) (.trans (same_on (fun r hr => ih r.1 r.2 hr) (keep x s hs)) ?_)
    exact .trans (.of_eq (Law.map_bind (fun r => (r.1, π r.2)) (h x s) fun r => (k r.1).serve h' r.2).symm) ((step x s hs).left _)
theorem serve_via' {Q₀ : Type} {R₀ : Q₀ → Type} (g : (x : Q') → Prog Q₀ R₀ (R' x)) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R β) (s : σ) :
    p.serve (fun x s => (host x s).via g) s = (p.serve host s).via g := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (Cost.via_bind _ _ _).symm
/-- Further oracles that a program does not call change nothing. -/
theorem lazy_hash (ν : (z : O.Z) → PMF (O.V z)) (ν' : (z : O.Q) → PMF (O.R z)) (e : ∀ x, ν' (.inl x) = unif Out) (p : P α) :
    ∀ T : (z : O.Q) → Option (O.R z), lazy ν' (p.via O.hash) T = law p fun x => T (.inl x) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun T => congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    intro T
    change lazy ν' (.ask (Sum.inl x) fun r => (k r).via O.hash) T = _
    rw [lazy, law]
    cases T (.inl x) with
    | some o => exact ih o T
    | none =>
      change (ν' (.inl x)).bind _ = (unif Out).bind _
      rw [e]
      refine congrArg _ (funext fun o => (ih o _).trans (congrArg _ (funext fun y => ?_)))
      by_cases hy : y = x
      · subst hy; simp
      · rw [update_of_ne hy, @update_of_ne _ _ (_) _ _ (show (Sum.inl y : O.Q) ≠ .inl x by simpa using hy)]
theorem pr_hash (ν : (z : O.Z) → PMF (O.V z)) (p : P Prop) : (World.romWith ν).Pr (p.via O.hash) = World.rom.Pr p := by
  rw [rom_pr]
  exact congrArg (fun l : PMF Prop => (l True).toReal) ((law_random _ _).trans (lazy_hash ν _ (fun _ => rfl) p _))
theorem accepts_hash (ω k m s) : (accepts call ω k m s : P Prop).via O.hash = accepts O.hash ω k m s := by
  simp only [accepts, verify, recompute, digest, Common.via_bind, Common.via_call, Common.via_pure]
theorem nma_hash (ν : (z : O.Z) → PMF (O.V z)) (χ) (B : KeyOnly World.rom) :
    World.rom.nma true χ 55 B = (World.romWith ν).nma true χ 55 fun k => (B k).via O.hash := by
  refine (nma_eq ..).trans ((pr_hash ν _).symm.trans (.trans ?_ (nma_eq (W := .romWith ν) ..).symm))
  refine congrArg (World.romWith ν).Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun s => ?_)))
  exact (Cost.via_bind O.hash (B (a, image a.2 s)) fun r => accepts call 55 (.of a (image a.2 s)) r.1 r.2).trans
    (congrArg (Prog.bind _) (funext fun r => accepts_hash _ _ _ _))
end Cost.Ladder
