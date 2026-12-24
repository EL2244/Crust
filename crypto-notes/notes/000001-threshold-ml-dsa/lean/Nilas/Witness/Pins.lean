import Nilas.Statement.LeakQuantum
import Nilas.Witness.Refuted
/-! # Nilas's game gives the adversary what it says

A bound on a game survives each change that takes a move from the adversary or makes a premise harder to meet. `Nilas.Shared.carries` fixes
the host and the win against the common game, and `Nilas.correct` the steps and the verifier. The claims here fix what these share with the game or
leave out: the strings that identity keys sign, what a corruption and a Leak show, whom it serves and what the win reads beside corrupt parties, what the counts count, and that the caps on calls hold large counts. -/
set_option exponentiation.threshold 300
noncomputable section
namespace Nilas.Witness
open Common ShortLived ShortLived.Witness Classical Function

/-- In each state, an uncorrupted identity key signs each string under another context, and under the context of vouches each string whose
byte for the number of signers is not the threshold's. -/
def SignsElsewhere : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) a (g : State P I) p k ctx M, g.keys[p]? = some k →
  p ∉ g.corrupt → ctx.length ≤ 255 → ctx ≠ vouchContext ∨ M[64]? ≠ some (Fin.ofNat 256 P.T) →
  (host P I a (.other p ctx M) g).via (signing P I g.keys) = (·, g) <$> onH P I (I.sign k.2 (formatted ctx M))
/-- In each state, a corruption shows the identity key and each run of the party as it stands, and a Leak shows the run as it stands. Each
changes nothing but its own list. -/
def ReadsShow : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) a (g : State P I),
  (∀ p k, g.keys[p]? = some k → ∃ l, host P I a (.corrupt p) g = pure (some (k.2, l), { g with corrupt := p :: g.corrupt }) ∧
    ∀ ℓ < g.next, ∀ r, g.runs ℓ = some r → r.p = p → r ∈ l) ∧
  ∀ seen ℓ r, g.runs ℓ = some r → Leak.host P I a (.inr ℓ) (g, seen) = pure (some r, g, ℓ :: seen)
/-- In each state, whoever else is corrupt, a request to a run of an uncorrupted party gets the reply of the party's step. -/
def OthersServe : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) a (g : State P I) ℓ r, g.runs ℓ = some r → r.p ∉ g.corrupt →
  (∀ S ds salt sum τ, (·.1) <$> host P I a (.open ℓ S ds salt sum τ) g = (·.1) <$> lift P I («open» P S ds salt sum τ r)) ∧
  (∀ n salt ds sum ctx M, (·.1) <$> host P I a (.reveal ℓ n salt ds sum ctx M) g = (·.1) <$> lift P I (reveal P a n salt ds sum ctx M r)) ∧
  ∀ n ops, (·.1) <$> host P I a (.answer ℓ n ops) g = (·.1) <$> lift P I (answer P a n ops r)
/-- Distinct signatures that the verifier takes win if an uncorrupted party of the signer set has fewer entries on their message. A party is marked only by
its corruption, and an entry comes only from a Reveal on its message to a run of its party. -/
def WinReads : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) a (g : State P I),
  (∀ (γ : (x : Point I.PK P.b) → x.Ans) (out : Output I) p k, ∀ j ∈ out.c.S, fixed γ (verifier P I a out) = .pure True → out.sigs.Nodup →
    g.keys[p]? = some k → out.L.key j = some k.1 → p ∉ g.corrupt →
    (g.log.countP fun e => e.1 = p ∧ e.2.2 = formatted out.ctx out.M) < out.sigs.length → fixed γ (Verified.wins P I a out g) = .pure True) ∧
  ∀ x, Leaves (fun y => y.2.keys = g.keys ∧ (∀ p ∈ y.2.corrupt, p ∈ g.corrupt ∨ x = .corrupt p) ∧ (y.2.log = g.log ∨
    ∃ ℓ n salt ds sum ctx M r v, x = .reveal ℓ n salt ds sum ctx M ∧ g.runs ℓ = some r ∧ y.2.log = (r.p, v, formatted ctx M) :: g.log)) (host P I a x g)
/-- It corrupts party 0, and signs a vouch for the key vector 0 with the key that it gets. -/
def vouchByTheft {P : Params} {I : SigScheme Bytes fun _ => Out} (L : Committee I.PK) (a : Rho × Mat) :
    Prog (Move P I) Move.Reply (Option I.Sig) := do
  match ← move (.corrupt 0) with
  | some x => do
    let h ← move (.point (.list L))
    (I.sign x.1 (formatted vouchContext (Vouch.bytes ⟨h, [1, 2], PK.of a 0, noTerms⟩))).via fun y => move (.point (.h y))
  | none => pure none
/-- The host that does not mark a corrupt party. -/
def hostUnmarked (P : Params) (I : SigScheme Bytes fun _ => Out) : Host P I := fun a x g =>
  (fun r => (r.1, { r.2 with corrupt := g.corrupt })) <$> host P I a x g
/-- **A corruption gives a key that vouches.** The thief wins for sure if corrupt parties are not marked, so the win must leave them out. -/
def TheftForges : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (k' : I.PK), P.T = 2 → Sure I →
  chanceWith P I (hostUnmarked P I) 1 (forging P I k' vouchByTheft) = 1
/-- The counts read what they name: calls of the oracles, all other moves, and Offers alone. Corruptions, Leaks and other signatures are capped by
the second count only. -/
def CountsName : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (q qS U w : ℕ),
  (∀ 𝒜 : Adversary P I, (∀ i, (𝒜 i).Calls (· matches .point _) q ∧ (𝒜 i).Calls (fun x => !(x matches .point _)) qS ∧
    (𝒜 i).Calls (· matches .offer ..) U ∧ Leaves (·.sigs.length ≤ w) (𝒜 i)) → Counted P I 𝒜 q qS U w ∧ Moves P I 𝒜 qS U w) ∧
  ∀ 𝒜 : Leak.Adversary P I, (∀ i, (𝒜 i).Calls (· matches .inl (.point _)) q ∧ (𝒜 i).Calls (fun x => !(x matches .inl (.point _))) qS ∧
    (𝒜 i).Calls (· matches .inl (.offer ..)) U ∧ Leaves (·.sigs.length ≤ w) (𝒜 i)) →
    Leak.Moves P I 𝒜 qS U w ∧ ∀ i, (𝒜 i).Calls Leak.Call.isOracle q
/-- The caps on calls in the bounds at the rows hold `2^127` calls, `2^96` other moves, parties and signatures, 128 signers and `2^16` passes. -/
def CapsHold : Prop := ∀ (w : Row) (T L n q qS m : ℕ), T ≤ 128 → L ≤ 2 ^ 16 → n ≤ 2 ^ 96 → q ≤ 2 ^ 127 → qS ≤ 2 ^ 96 → m ≤ 2 ^ 96 →
  let P := rowParams w T
  calls P n q qS m (2 * L + 4) ≤ 2 ^ 128 ∧ q + own P n qS m (2 * L + 4) ≤ 2 ^ 128 ∧
    calls P n (q + Leak.extra P qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4) ≤ 2 ^ 128

theorem signsElsewhere : SignsElsewhere := fun P I a g p k ctx M hk hp hc h => by
  have : ¬ Reserved P.T ctx M := by
    rintro ⟨e, v, hv, rfl⟩
    refine h.elim (· e) fun h => h ?_
    simp [Vouch.bytes, le, hv]
  simp only [host, hk]
  rw [if_pos ⟨hp, hc, this⟩, via_map, signBy, via_call]
  simp only [signing, hk]
theorem readsShow : ReadsShow := fun P I a g => by
  refine ⟨fun p k hk => ⟨_, by simp only [host, hk]; rfl, fun ℓ hℓ r e hp => ?_⟩, fun seen ℓ r e => by simp [Leak.host, e]⟩
  exact List.mem_filterMap.2 ⟨ℓ, List.mem_range.2 hℓ, by simp [e, hp]⟩
theorem othersServe : OthersServe := fun P I a g ℓ r e h => by
  refine ⟨fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_, fun _ _ => ?_⟩ 
  all_goals
    simp only [host, onRun, e, if_neg h]
    generalize lift P I _ = c
    induction c with
    | ret x => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem onRun_keeps {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type} (ℓ) (g : State P I) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    Leaves (fun y => y.2.keys = g.keys ∧ y.2.corrupt = g.corrupt ∧ y.2.log = g.log ∧ (g.runs ℓ = none → y.2.runs ℓ = none)) (onRun P I ℓ g f) := by
  unfold onRun
  split
  next r e =>
    split_ifs
    · exact ⟨rfl, rfl, rfl, id⟩
    · exact afterAny fun _ => ⟨rfl, rfl, rfl, fun c => by rw [e] at c; cases c⟩
  · exact ⟨rfl, rfl, rfl, id⟩
theorem winReads : WinReads := fun P I a g => by
  refine ⟨fun γ out p k j hj hv nd hk hL hp hc => ?_, fun x => ?_⟩
  · simp only [Verified.wins, G, fixed_bind, hv, fixed_call, fixed_pure, PMF.pure_bind]
    refine congrArg _ (eq_true ⟨trivial, nd, j, hj, p, k, hk, hp, hL, lt_of_le_of_lt ?_ hc⟩)
    exact List.countP_mono_left fun e _ h => by rw [beq_iff_eq.1 h]; simp
  have keep : ∀ {α : Type} (y : α × State P I), y.2.keys = g.keys ∧ y.2.corrupt = g.corrupt ∧ y.2.log = g.log → y.2.keys = g.keys ∧
      (∀ p ∈ y.2.corrupt, p ∈ g.corrupt ∨ x = .corrupt p) ∧ (y.2.log = g.log ∨ ∃ ℓ n salt ds sum ctx M r v, x = .reveal ℓ n salt ds sum ctx M ∧
        g.runs ℓ = some r ∧ y.2.log = (r.p, v, formatted ctx M) :: g.log) := fun y h => ⟨h.1, fun p hp => .inl (h.2.1 ▸ hp), .inl h.2.2⟩
  have run : ∀ {α : Type} ℓ (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)), Leaves (fun y => y.2.keys = g.keys ∧
      (∀ p ∈ y.2.corrupt, p ∈ g.corrupt ∨ x = .corrupt p) ∧ (y.2.log = g.log ∨ ∃ ℓ n salt ds sum ctx M r v, x = .reveal ℓ n salt ds sum ctx M ∧
        g.runs ℓ = some r ∧ y.2.log = (r.p, v, formatted ctx M) :: g.log)) (onRun P I ℓ g f) := fun ℓ f =>
    bind_pure (onRun P I ℓ g f) ▸ after (f := pure) (onRun_keeps ℓ g f) fun y h => keep y ⟨h.1, h.2.1, h.2.2.1⟩
  cases x with
  | point x => exact fun _ => keep _ ⟨rfl, rfl, rfl⟩
  | «open» => exact run ..
  | answer => exact run ..
  | commit => exact fun _ _ => run ..
  | finish ℓ ops =>
    refine after (onRun_keeps ℓ g _) fun y h => ?_
    split
    · exact fun _ => keep _ ⟨h.1, h.2.1, h.2.2.1⟩
    · exact keep _ ⟨h.1, h.2.1, h.2.2.1⟩
  | reveal ℓ n salt ds sum ctx M =>
    refine after (onRun_keeps ℓ g _) fun y h => ?_
    show _ ∧ _
    dsimp only
    split
    next v _ hv =>
      cases e : g.runs ℓ with
      | none => rw [h.2.2.2 e] at hv; cases hv
      | some r => exact ⟨h.1, fun p hp => .inl (h.2.1 ▸ hp), .inr ⟨_, _, _, _, _, _, _, r, v, rfl, e, by rw [← h.2.2.1]; rfl⟩⟩
    · exact keep y ⟨h.1, h.2.1, h.2.2.1⟩
  | offer p L i =>
    dsimp only [host]
    split
    · split_ifs
      · exact fun _ _ _ _ => ⟨rfl, fun _ => Or.inl, .inl rfl⟩
      · exact ⟨rfl, fun _ => Or.inl, .inl rfl⟩
    · exact ⟨rfl, fun _ => Or.inl, .inl rfl⟩
  | other p ctx M =>
    dsimp only [host]
    split
    · split_ifs
      · exact fun _ => ⟨rfl, fun _ => Or.inl, .inl rfl⟩
      · exact ⟨rfl, fun _ => Or.inl, .inl rfl⟩
    · exact ⟨rfl, fun _ => Or.inl, .inl rfl⟩
  | corrupt p =>
    dsimp only [host]
    split
    · exact ⟨rfl, fun q hq => (List.mem_cons.1 hq).elim (fun e => .inr (e ▸ rfl)) .inl, .inl rfl⟩
    · exact keep _ ⟨rfl, rfl, rfl⟩
theorem served_points {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type} (h : Host P I) (a keys) (s : State P I)
    (hp : ∀ x, h a (.point x) s = host P I a (.point x) s) (p : Prog Bytes (fun _ => Out) α) :
    ((p.via fun y => move (.point (.h y))).serve (h a) s).via (signing P I keys) = (·, s) <$> onH P I p := by
  induction p with
  | ret x => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    show ((h a (.point (.h x)) s).bind _).via _ = _
    rw [hp]
    exact congrArg (Prog.ask (Point.h x)) (funext ih)
theorem theftForges : TheftForges := fun P I k' hT hI => by
  have hp : ∀ a x s, hostUnmarked P I a (.point x) s = host P I a (.point x) s := fun _ _ _ => rfl
  refine won hT (hostUnmarked P I) hp k' vouchByTheft fun g a k hk r hr => ?_
  have e : (((vouchByTheft (pairOf k.1 k') a).serve (hostUnmarked P I a) ⟨[k], [], fun _ => none, 0, []⟩).via (signing P I [k])) =
      (G (.list (pairOf k.1 k')) >>= fun h => (·, (⟨[k], [], fun _ => none, 0, []⟩ : State P I)) <$>
        onH P I (I.sign k.2 (formatted vouchContext (Vouch.bytes ⟨h, [1, 2], PK.of a 0, noTerms⟩)))) :=
    congrArg (Prog.ask (Point.list _)) (funext fun h => served_points (hostUnmarked P I) a [k] _ (fun _ => hp ..) _)
  rw [e] at hr
  simp only [G, fixed_bind, fixed_map, fixed_call, PMF.pure_bind, fixed_onH, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  obtain ⟨σ, rfl, e⟩ := hI _ k hk _ x hx
  exact ⟨σ, _, _, rfl, e⟩
theorem countsName : CountsName := fun P I q qS U w => by
  have e1 : (Move.isOracle : Move P I → Bool) = (· matches .point _) := funext fun x => by cases x <;> rfl
  have e2 : (Move.isOffer : Move P I → Bool) = (· matches .offer ..) := funext fun x => by cases x <;> rfl
  have e3 : (Leak.Call.isOracle : Leak.Call P I → Bool) = (· matches .inl (.point _)) := funext fun x => by
    rcases x with x | x
    · cases x <;> rfl
    · rfl
  have e4 : (Leak.Call.isOffer : Leak.Call P I → Bool) = (· matches .inl (.offer ..)) := funext fun x => by
    rcases x with x | x
    · cases x <;> rfl
    · rfl
  refine ⟨fun 𝒜 h => ?_, fun 𝒜 h => ?_⟩
  · simp only [Counted, Moves, e1, e2]
    exact ⟨h, fun i => (h i).2⟩
  · simp only [Leak.Moves, e3, e4]
    exact ⟨fun i => (h i).2, fun i => (h i).1⟩
theorem capsHold : CapsHold := fun w T L n q qS m hT hL hn hq hS hm => by
  have a : ∀ x, x ≤ 2 ^ 98 → (x + n + 2) * (20 + 6 * T + (2 * L + 4)) ≤ 2 ^ 99 * 2 ^ 18 := fun x hx => Nat.mul_le_mul (by omega) (by omega)
  have b : (m + T) * (12 + (2 * L + 4)) ≤ 2 ^ 97 * 2 ^ 18 := Nat.mul_le_mul (by omega) (by omega)
  have c : qS * (T + 5 + (2 * L + 4)) ≤ 2 ^ 96 * 2 ^ 18 := Nat.mul_le_mul hS (by omega)
  have a1 := a qS (by omega)
  have a2 := a (2 * qS + n) (by omega)
  simp only [calls, own, Leak.extra, rowParams]
  omega
end Nilas.Witness
