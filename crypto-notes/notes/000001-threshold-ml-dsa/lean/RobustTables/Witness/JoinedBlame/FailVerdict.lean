import RobustTables.Statement.Joined.Blame
import RobustTables.Witness.Joined.Account
import RobustTables.Proof.Joined.Game.Fits
import RobustTables.Proof.Joined
import RobustTables.Proof.Blame.Quorum

/-! # Blame with joined accounts and the run on messages: the clerk clears an honest prover in the real game -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (RunWire Stage hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails)
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Knitting (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
variable {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y}

/-! ## The chain of an account -/
variable (g) in
/-- The message that `next` gives, with the coins of its chain. -/
def chat (next : (J.accounting C).Talk → (J.accounting C).Part) : ℕ → J.Y.Dg → (J.accounting C).Talk → (J.accounting C).Talk
  | 0, _, u => u
  | k + 1, d, u => chat next k (more g (.step (u.length + 1) d (next u))).1 (u ++ [(next u, (more g (.step (u.length + 1) d (next u))).2)])
/-- Each coin comes from a step of a chain. -/
def Coined (g : Fns J C) (u : (J.accounting C).Talk) : Prop := ∀ y ∈ u, ∃ r d e, y.2 = (more g (.step r d e)).2
theorem Coined.snoc {u} (h : Coined g u) (e r d) : Coined g (u ++ [(e, (more g (.step r d e)).2)]) := fun y hy =>
  (List.mem_append.1 hy).elim (h y) fun k => by rw [List.mem_singleton.1 k]; exact ⟨_, _, _, rfl⟩
theorem goes_on {S : J.Statement} (far : Far g S) {u} (h : Coined g u) : ¬ Checks.Stops (G := (J.accounting C).toChecks) (flat C S) u := by
  rintro ⟨c, i, lt, hi, k⟩
  rcases far c with z | z
  · rw [show (flat C S c).blocks = [] from z] at lt; exact Nat.not_lt_zero _ lt
  · obtain ⟨r, d, e, a⟩ := h _ (List.getElem_mem hi)
    rw [Checks.coin, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, a] at k
    exact z r d e k
theorem chat_form (next) (k d) (u : (J.accounting C).Talk) : let m := chat g next k d u
    m.length = u.length + k ∧ u <+: m ∧ ∀ i (h : i < m.length), u.length ≤ i → m[i].1 = next (m.take i) := by
  induction k generalizing d u with
  | zero => exact ⟨rfl, List.prefix_rfl, fun i h le => absurd h (not_lt.2 le)⟩
  | succ k ih =>
    obtain ⟨a, ⟨v, e⟩, c⟩ := ih (more g (.step (u.length + 1) d (next u))).1 (u ++ [(next u, (more g (.step (u.length + 1) d (next u))).2)])
    refine ⟨by rw [chat, a]; simp; omega, (List.prefix_append ..).trans ⟨v, e⟩, fun i h le => ?_⟩
    rcases le.eq_or_lt with rfl | lt
    · simp only [chat, ← e]; simp
    · exact c i h (by simpa using lt)
theorem chat_again {next next'} (k d) (u : (J.accounting C).Talk) (h : ∀ v, v <+: chat g next k d u → u.length ≤ v.length → v.length < u.length + k → next' v = next v) :
    chat g next' k d u = chat g next k d u := by
  induction k generalizing d u with
  | zero => rfl
  | succ k ih =>
    have e : next' u = next u := h u (chat_form next (k + 1) d u).2.1 le_rfl (by omega)
    rw [chat, chat, e]
    exact ih _ _ fun v a c f => h v a (by simp at c; omega) (by simp at f; omega)
theorem desk_chat {S : J.Statement} (far : Far g S) (next) (k d) {u} (old : Coined g u) :
    lawWith (desk g) (Checks.talk (G := (J.accounting C).toChecks) (flat C S) (fun r d e => lift (extra (.inl (.step r d e)))) (fun t => pure (next t)) k d u) (b, ()) =
      .pure (some (chat g next k d u), b, ()) := by
  induction k generalizing d u with
  | zero => rfl
  | succ k ih =>
    rw [Checks.talk, pure_bind, lawWith_seq, desk_lift, show fixed g (extra (.inl (.step (u.length + 1) d (next u)))) =
      .pure (more g (.step (u.length + 1) d (next u))) from rfl, PMF.pure_map, PMF.pure_bind]
    dsimp only
    rw [if_neg (goes_on far (old.snoc _ _ _)), ih _ (old.snoc _ _ _)]; rfl
theorem ends_chat {S : J.Statement} (far : Far g S) (next) (k d) {u} (old : Coined g u) (x : State J C) :
    Ends U w Q key g t (fun r x' b' => r = some (chat g next k d u) ∧ x' = x ∧ b' = b)
      (Checks.talk (G := (J.accounting C).toChecks) (flat C S) (fun r d e => does (.ask (.step r d e))) (fun t => pure (next t)) k d u) x b := by
  induction k generalizing d u with
  | zero => exact ends_pure ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [Checks.talk, pure_bind]
    refine ends_seq (on_ask (z := .step (u.length + 1) d (next u)) ?_)
    dsimp only
    rw [if_neg (goes_on far (old.snoc _ _ _))]
    exact ih _ (old.snoc _ _ _)

/-! ## One account -/
variable (U w key g t) in
/-- The hand of `l` in the account of `j`, with its masks. -/
def handIn (s : J.Inside C) (k : X.Side × J.Streams C) (j : p.Party) (c : J.Matter) (S : J.Statement) (l : p.Party) : (J.accounting C).Hand :=
  Accounting.masked t.1 j (more g (.name j c)) (flat C S) l (withKnown k.2 j (more g (.name j c)) S l
    (hand U (worldOf w key (routes g).low (keysIn g) s (sourcesOf c).1 (sourcesOf c).2 k.1) l))
variable (U w key g t) in
/-- The message of an honest prover. -/
def told (s : J.Inside C) (k : X.Side × J.Streams C) (j : p.Party) (c : J.Matter) (S : J.Statement) : (J.accounting C).Talk :=
  chat g (fun u => Groups.part (G := (J.accounting C).toChecks) S u (handIn U w key g t s k j c S j)) (Checks.depth (G := (J.accounting C).toChecks) (flat C S) + 2) (more g (.name j c)) []
/-- Steps 1 to 3, with the message written out. -/
theorem proved {j c k S} (hj : j ∉ C) (fix : O.fixed = some k) (new : O.proved j c = none) (known : s.1.2.1.known ≠ none)
    (claim : statedOf (routes g).low s K j c = some S) (admitted : Allowed C S) (sound : Zero U w key g s k.1 j c S) (far : Far g S) (signs : Signs b j) :
    Ends U w Q key g t (fun r u b' => u.1 = s ∧ u.2.1 = K ∧ u.2.2.fixed = some k ∧ ((∀ l ≠ j, u.2.2.proved l = O.proved l) ∧ u.2.2.proved j c ≠ none) ∧ b'.key = b.key ∧ ∃ σ, r = some (told U w key g t s k j c S, some σ) ∧
      J.Y.Γ.checks (b.key j).1 (signedText g j c S (told U w key g t s k j c S)) σ) (does (.prove j c)) (s, K, O) b := ends_call (.prove j c) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  have go : ¬ (j ∈ C ∨ (boardOf s K).known = none) := not_or.2 ⟨hj, known⟩
  rw [← boardOf] at hu
  simp only [deed, proving, fix, new, Option.elim_some, Option.elim_none, if_neg go] at hu
  rw [port_seq g t (fixed_stated j c), claim, Option.filter_some, if_pos (decide_eq_true admitted), Option.elim_some, port_seq g t (fixed_world ..),
    port_seq g t (v := more g (.name j c)) rfl] at hu
  have e : lawWith (bench g t) (act (.prove j (more g (.name j c)) S fun l => withKnown k.2 j (more g (.name j c)) S l
      (hand U (worldOf w key (routes g).low (keysIn g) s (sourcesOf c).1 (sourcesOf c).2 k.1) l))) (b, ()) = .pure (some (told U w key g t s k j c S), b, ()) := by
    rw [act, own, lawWith_call, bench, steps, Groups.real, Groups.prove, if_pos (sound _ fun _ => rfl)]
    exact desk_chat far _ _ _ nofun
  rw [lawWith_seq, e, PMF.pure_bind] at hu
  obtain ⟨v, hv, hu⟩ := mem_lawWith_seq.1 hu
  rw [mem_lawWith_pure.1 hu]
  rw [Option.elim_some, port_seq g t (v := more g (.summary (summed j c (more g (.name j c)) S _))) rfl, lawWith_map, bench_sign, PMF.map_comp,
    PMF.mem_support_map_iff] at hv
  obtain ⟨σ, hσ, rfl⟩ := hv
  obtain ⟨σ, rfl, ok⟩ := signs _ σ hσ
  exact ⟨rfl, rfl, rfl, ⟨fun l hl => update_of_ne hl _ _, by simp⟩, rfl, σ, rfl, ok⟩
variable (U w key g t) in
/-- The true answer of `l` on the summary `z`. -/
def valueOf (s : J.Inside C) (k : X.Side × J.Streams C) (z : J.Summary C) (l : p.Party) : J.Y.Vals := fun c =>
  z.points U k.2 (worldOf w key (routes g).low (keysIn g) s z.sources z.runs k.1) (more g (.summary z)) t.1 l c +
    veil (J.Y.points c) (J.Y.base c) z.prover (only (holding p.f C) (t.2 z.prover (more g (.summary z)) c)) l
/-- Step 4, with the values written out. -/
theorem answered {l k σ} {z : J.Summary C} (hl : l ∉ C) (fix : O.fixed = some k) (stands : (boardOf s K).Stands z.sources z.runs) (admitted : Allowed C z.claim)
    (len : z.talk.length = Checks.depth (G := (J.accounting C).toChecks) (flat C z.claim) + 2)
    (ok : J.Y.Γ.checks (b.key z.prover).1 (J.Y.code (.summary z.prover (more g (.summary z)))) σ) :
    Ends U w Q key g t (fun r u b' => r = some (valueOf U w key g t s k z l) ∧ u = (s, K, O) ∧ b' = b) (does (.answer l z σ)) (s, K, O) b := ends_call (.answer l z σ) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  rw [← boardOf] at hv
  simp only [answering, fix, Option.elim_some] at hv
  rw [if_pos ⟨hl, stands, admitted, len⟩, port_seq g t (v := more g (.summary z)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hv
  dsimp only at hv
  rw [if_pos ⟨ok, fun e => e.1⟩, port_seq g t (fixed_world ..)] at hv
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hv
  rw [act, own, lawWith_call] at ha
  rw [mem_lawWith_pure.1 ha]
  exact ⟨rfl, rfl, rfl⟩
/-- The true answers lie on one polynomial, whose value at the prover is its `Δ`. -/
theorem values_lie (fine : X.Fine C U.1 ε) (ok : J.Ok C) {j c k S} (admitted : Allowed C S) (m : (J.accounting C).Talk) (r : Ring) :
    let z := summed j c (more g (.name j c)) S m
    Lies (J.Y.points r) Set.univ p.f (fun l => valueOf U w key g t s k z l r) ∧
      valueOf U w key g t s k z j r = Groups.delta (G := (J.accounting C).toChecks) S m r (handIn U w key g t s k j c S j r) := by
  intro z
  obtain ⟨-, f₂, -, f₄⟩ := Knitting.fits p X J C U ε k.2 fine ok
  have slot := ((Knitting.fine_of ok).2.2 r).1
  obtain ⟨q, q₀, q₁, q₂⟩ := ((RobustTools.Proof.veilLaw p.Party _ (J.Y.points r) p.f (J.Y.base r) C ∅ j slot).1 (only (holding p.f C) (t.2 j (more g (.summary z)) r)) 0).1
  refine ⟨?_, ?_⟩
  · have := (RobustTools.Proof.liesClosed p.Party _ _ (J.Y.points r) (J.Y.points r) Set.univ p.f _ _ 0 1
      ((f₂ z (worldOf w key (routes g).low (keysIn g) s z.sources z.runs k.1) (more g (.summary z)) t.1 admitted.2.1).1 r) ⟨q, q₀, q₂⟩).1
    simp only [one_mul, add_zero] at this
    exact this
  · obtain ⟨y, y₁, y₂⟩ := f₄ j (sourcesOf c).1 (sourcesOf c).2 (more g (.name j c)) S m
      (worldOf w key (routes g).low (keysIn g) s (sourcesOf c).1 (sourcesOf c).2 k.1) (more g (.summary z))
    obtain ⟨v, -, v₁, v₂⟩ := y₁ r
    refine (congrArg₂ (· + ·) (y₂ t.1 j r) ((q₂ j trivial).symm.trans q₁)).trans ?_
    rw [show y j r = 0 from (v₂ j trivial).symm.trans v₁, add_zero, add_zero]; rfl

/-! ## Loops -/
/-- A loop over numbered parties, where each step changes what belongs to its party alone. -/
theorem ends_each {τ : Type} (π : State J C → p.Party → τ) {I : State J C → Keys J.Y → Prop} {A : p.Party → τ → Prop} {B : p.Party → β → τ → Prop} {k : ℕ} {e : Fin k → p.Party}
    (inj : Injective e) {f : Fin k → J.Player C β}
    (h : ∀ i u b, I u b → A (e i) (π u (e i)) → Ends U w Q key g t (fun x u' b' => I u' b' ∧ B (e i) x (π u' (e i)) ∧ ∀ l ≠ e i, π u' l = π u l) (f i) u b) {u}
    (i₀ : I u b) (a₀ : ∀ i, A (e i) (π u (e i))) :
    Ends U w Q key g t (fun x u' b' => I u' b' ∧ (∀ i, B (e i) (x i) (π u' (e i))) ∧ ∀ l, (∀ i, e i ≠ l) → π u' l = π u l) (each k f) u b := by
  induction k generalizing u b with
  | zero => exact ends_pure ⟨i₀, fun i => i.elim0, fun _ _ => rfl⟩
  | succ k ih =>
    refine ends_then (A := f 0) (h 0 u b i₀ (a₀ 0)) fun x u₁ b₁ ⟨i₁, c₁, s₁⟩ => ?_
    have ne (i : Fin k) : e i.succ ≠ e 0 := fun c => Fin.succ_ne_zero i (inj c)
    refine ends_map ((ih (e := fun i => e i.succ) (inj.comp (Fin.succ_injective k)) (fun i => h i.succ) i₁ fun i => by rw [s₁ _ (ne i)]; exact a₀ _).mono
      fun y u₂ b₂ m => ⟨m.1, Fin.cases ((m.2.2 _ ne).symm ▸ c₁) m.2.1, fun l hl => ?_⟩)
    rw [m.2.2 l fun i => hl _, s₁ l (hl 0).symm]
/-- A round beside cheaters whose answers are a function of the honest ones. -/
theorem ends_gather' {τ : Type} (π : State J C → p.Party → τ) {I : State J C → Keys J.Y → Prop} {A : p.Party → τ → Prop} {B : p.Party → Option β → τ → Prop} {S : Finset p.Party}
    {f : p.Party → J.Player C (Option β)} {Z : J.Cheats C} {k} {c : (p.Party → Option β) → p.Party → Option β} {N : J.Net Z.σ} (hk : ∀ a, k a = pure (c a, N))
    (h : ∀ j ∈ S \ C, ∀ u b, I u b → A j (π u j) → Ends U w Q key g t (fun x u' b' => I u' b' ∧ B j x (π u' j) ∧ ∀ l ≠ j, π u' l = π u l) (f j) u b) {u}
    (i₀ : I u b) (a₀ : ∀ j ∈ S \ C, A j (π u j)) :
    Ends U w Q key g t (fun r u' b' => r.2 = N ∧ I u' b' ∧ (∀ j ∈ S \ C, B j (r.1 j) (π u' j)) ∧ (∀ j ∉ S, r.1 j = none) ∧
      ∃ a, (∀ j ∈ S \ C, a j = r.1 j) ∧ ∀ j ∈ S ∩ C, r.1 j = c a j) (Knit.gather Z S f k) u b := by
  refine ends_then (ends_each π (I := I) (A := fun j o => j ∈ S \ C → A j o) (B := fun j x o => (j ∈ S \ C → B j x o) ∧ (j ∉ S \ C → x = none)) (e := id) injective_id
    (f := fun j => if j ∈ S \ C then f j else pure none) (fun j u b i a => ?_) i₀ a₀) fun a u' b' e => ?_
  · dsimp only [id]
    split_ifs with c
    · exact (h j c u b i (a c)).mono fun _ _ _ e => ⟨e.1, ⟨fun _ => e.2.1, fun d => (d c).elim⟩, e.2.2⟩
    · exact ends_pure ⟨i, ⟨fun d => (c d).elim, fun _ => rfl⟩, fun _ _ => rfl⟩
  · rw [hk, pure_bind]
    have out {j} (hj : j ∈ S \ C) : j ∉ S ∩ C := fun c => (mem_sdiff.1 hj).2 (mem_inter.1 c).2
    refine ends_pure ⟨rfl, e.1, fun j hj => ?_, fun j hj => ?_, a, fun j hj => (if_neg (out hj)).symm, fun j hj => if_pos hj⟩ <;> dsimp only
    · rw [if_neg (out hj)]; exact (e.2.1 j).1 hj
    · rw [if_neg fun c => hj (mem_inter.1 c).1]; exact (e.2.1 j).2 fun c => hj (mem_sdiff.1 c).1

/-! ## Verdicts -/
variable {Z : J.Cheats C}
variable (g) in
/-- The message on the account of a run whose parts come from `next`. -/
abbrev spoken (next : (J.accounting C).Talk → (J.accounting C).Part) (n : Name) (j : p.Party) (r : J.Record) : (J.accounting C).Talk :=
  chat g next (Checks.depth (G := (J.accounting C).toChecks) (flat C (J.account n j r)) + 2) (more g (.name j (.inr (n, r)))) []
/-- Beside cheaters that are silent in step 4, the verdict reads `Δ` at the prover, and the clerk notes the cheaters. -/
theorem judged (fine : X.Fine C U.1 ε) (ok : J.Ok C) (quiet : ∀ z σ a N, tell Z (.answer z σ a) N = pure (fun _ => none, N)) {j k σ next} {r : J.Record} {N : J.Net Z.σ}
    (at' : N.Stands (.inr (n, r))) (fix : O.fixed = some k) (stands : (boardOf s K).Stands (sourcesOf (J := J.toJoint) (.inr (n, r))).1 (sourcesOf (J := J.toJoint) (.inr (n, r))).2)
    (admitted : Allowed C (J.account n j r)) (far : Far g (J.account n j r)) (pass : J.Y.Γ.checks (b.key j).1 (signedText g j (.inr (n, r)) (J.account n j r) (spoken g next n j r)) σ) :
    Ends U w Q key g t (fun x u b' => x = (some (∀ c, Groups.delta (G := (J.accounting C).toChecks) (J.account n j r) (spoken g next n j r) c (handIn U w key g t s k j (.inr (n, r)) (J.account n j r) j c) = 0),
      { N with off := N.off ∪ C }) ∧ u = (s, K, O) ∧ b' = b) (Knit.verdict Z j (.inr (n, r)) ((spoken g next n j r).map (·.1), σ) N) (s, K, O) b := by
  have form := chat_form (g := g) next (Checks.depth (G := (J.accounting C).toChecks) (flat C (J.account n j r)) + 2) (more g (.name j (.inr (n, r)))) []
  have values := values_lie fine ok (w := w) (key := key) (g := g) (t := t) (s := s) (k := k) (j := j) (c := (.inr (n, r))) admitted (spoken g next n j r)
  rw [Knit.verdict, if_neg (not_not.2 at')]
  simp only [Knit.claimed, pure_bind]
  refine ends_seq (on_ask (z := .name j (.inr (n, r))) (ends_then (ends_chat (u := []) far _ _ _ (fun _ h => nomatch h) _) ?_))
  rintro x₀ u₀ b₀ ⟨e₁, e₂, e₃⟩
  subst x₀ u₀ b₀
  have len : (spoken g next n j r).length = Checks.depth (G := (J.accounting C).toChecks) (flat C (J.account n j r)) + 2 := form.1.trans (Nat.zero_add _)
  rw [chat_again (next := next)]
  swap
  · rintro v ⟨x, e⟩ - lt
    have lt' : v.length < (spoken g next n j r).length := form.1 ▸ lt
    have := form.2.2 v.length lt' (Nat.zero_le _)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt', Option.map_some, Option.getD_some]
    refine this.trans ?_
    rw [← e, List.take_left']; rfl
  change Ends _ _ _ _ _ _ _ (Option.elim (some (spoken g next n j r)) _ _) _ _
  generalize spoken g next n j r = m at len values pass ⊢
  rw [Option.elim_some]
  refine ends_seq (on_ask (z := .summary (summed j (.inr (n, r)) (more g (.name j (.inr (n, r)))) (J.account n j r) m)) (ends_seq (on_keys ?_)))
  rw [if_pos (by exact pass)]
  set z := summed j (.inr (n, r)) (more g (.name j (.inr (n, r)))) (J.account n j r) m
  refine ends_then (ends_gather' (fun _ _ => ()) (I := fun u b' => u = (s, K, O) ∧ b' = b) (A := fun _ _ => True) (B := fun l x _ => x = some (valueOf U w key g t s k z l))
    (c := fun _ _ => none) (fun a => quiet z σ a N) (fun l hl u b' i _ => ?_) ⟨rfl, rfl⟩ fun _ _ => trivial) ?_
  · rw [i.1, i.2]
    exact (answered (z := z) (mem_sdiff.1 hl).2 fix stands admitted len pass).mono fun _ _ _ e => ⟨e.2, e.1, fun _ _ => rfl⟩
  rintro ⟨a, M⟩ u₁ b₁ ⟨e₁, ⟨e₂, e₃⟩, got, -, a₀, -, none'⟩
  obtain rfl : M = N := e₁
  subst u₁ b₁
  dsimp only at got none' ⊢
  have true' (l) (hl : l ∉ C) : (a l).getD 0 = valueOf U w key g t s k z l := by rw [got l (by simp [hl])]; rfl
  have q (c) := Blame.quorum' p _ (J.Y.points c) C (fun l => valueOf U w key g t s k z l c) (fun l => (a l).getD 0 c) fine.ok.holders.1 (fine.card ▸ card_le_card fine.sub)
    (values c).1 fun l hl => by rw [true' l hl]
  have ex : ∃ T : Finset p.Party, 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ ∀ c, Firm.Fits (J.Y.points c) T fun l => (a l).getD 0 c :=
    ⟨univ \ C, (q .key).1.1, fun l hl => by rw [got l hl]; nofun, fun c => (q c).1.2⟩
  obtain ⟨a₁, -, a₃⟩ := ex.choose_spec
  rw [show ex.choose = Ledger.quorum a fun T => ∀ c, Firm.Fits (J.Y.points c) T fun l => (a l).getD 0 c from (dif_pos ex).symm] at a₁ a₃
  have value (l c) := ((q c).2 _ a₁ (a₃ c)).1 l
  refine ends_pure ⟨Prod.ext ?_ ?_, rfl, rfl⟩
  · dsimp only
    rw [if_neg fun e => by simp [e] at a₁]
    exact congrArg some (propext (forall_congr' fun c => by rw [value j c, (values c).2]))
  · dsimp only
    congr 2
    ext l
    by_cases hl : l ∈ C
    · simp [hl, none' l (by simp [hl])]
    · simp only [mem_filter, mem_univ, true_and, hl, iff_false, not_or, not_not]
      exact ⟨by rw [got l (by simp [hl])]; nofun, funext fun c => by rw [value l c, true' l hl]⟩
/-- An honest prover is cleared. -/
theorem cleared (fine : X.Fine C U.1 ε) (ok : J.Ok C) (quiet : ∀ z σ a N, tell Z (.answer z σ a) N = pure (fun _ => none, N)) {j k σ} {r : J.Record} {N : J.Net Z.σ}
    (at' : N.Stands (.inr (n, r))) (fix : O.fixed = some k) (stands : (boardOf s K).Stands (sourcesOf (J := J.toJoint) (.inr (n, r))).1 (sourcesOf (J := J.toJoint) (.inr (n, r))).2)
    (admitted : Allowed C (J.account n j r)) (sound : Zero U w key g s k.1 j (.inr (n, r)) (J.account n j r)) (far : Far g (J.account n j r))
    (pass : J.Y.Γ.checks (b.key j).1 (signedText g j (.inr (n, r)) (J.account n j r) (told U w key g t s k j (.inr (n, r)) (J.account n j r))) σ) :
    Ends U w Q key g t (fun x u b' => x = (some True, { N with off := N.off ∪ C }) ∧ u = (s, K, O) ∧ b' = b)
      (Knit.verdict Z j (.inr (n, r)) ((told U w key g t s k j (.inr (n, r)) (J.account n j r)).map (·.1), σ) N) (s, K, O) b := by
  have form := chat_form (g := g) (fun u => Groups.part (G := (J.accounting C).toChecks) (J.account n j r) u (handIn U w key g t s k j (.inr (n, r)) (J.account n j r) j))
    (Checks.depth (G := (J.accounting C).toChecks) (flat C (J.account n j r)) + 2) (more g (.name j (.inr (n, r)))) []
  refine (judged fine ok quiet at' fix stands admitted far pass).mono fun x _ _ e => ⟨e.1.trans (congrArg (fun y => (some y, _)) (eq_true ?_)), e.2⟩
  exact joinedTrue (J.accounting C).toChecks _ _ _ (Knitting.fine_of ok).1 admitted.1 (form.1.trans (Nat.zero_add _)) (fun i hi => form.2.2 i hi (Nat.zero_le _)) (sound _ fun _ => rfl)
end Failing

end RobustTables.Witness.Knitted
