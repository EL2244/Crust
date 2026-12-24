import Pingo.Witness.Signs.Moves
import Pingo.Game.Honest.Witness
import Pingo.Game.Honest.Rounds

/-! # Pingo: each honest run with ideal coins is also a run with the engine

At a table whose chain gives the digest of the job and no node, and on pages that give the fair bits of the functionality, the coordinator
in the game with the engine can reach the report and the states of each run of the printed network. -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest Game.Engine
open Pingo.Engine.Setting Pingo.Engine.Proof
variable {Γ : Family} {κ : Arith Γ} {J : Job Γ} {α β : Type} {g : (z : κ.Ora) → κ.Ans z} {S : κ.Pages}

/-- The table without the chain. -/
def left (g : (z : κ.Ora) → κ.Ans z) : Honest.Table Γ := fun z => g (.inl z)
theorem quiet_returns {pid Z bad i z z' out} {p : Code Γ α} {a} (h : Within (Quiet pid) Z p) (c : Can (codeRel (left g) bad i) p z a z') :
    z' = z ∧ Returns g i (z.tapes, S) (p.via (inward out)) a := by
  obtain ⟨_, c, e⟩ := follow_via (H' := fun x s r t => (r, t) ∈ (at' g i (z.tapes, S) x s).support) (k := inward out) (S := fun y _ => y = z)
    (u := ()) (fun x s r t _ q e k => by
      subst e
      rcases x with x | x
      · exact ⟨(), can_call.2 ((PMF.mem_support_pure_iff ..).2 (congrArg (·, ()) k.1)), k.2⟩
      cases x with
      | read A c => exact ⟨(), can_call.2 ((PMF.mem_support_pure_iff ..).2 (congrArg (·, ()) (Prod.mk.inj k).1)), (Prod.mk.inj k).2⟩
      | _ => exact q.elim) (h.mono (fun _ => id) fun _ _ => trivial) c rfl
  exact ⟨e, mem_lawWith.2 c⟩
theorem old_returns {bad i n x z z' o q} {s : Signer κ} (h : Plain (.step i n x))
    (c : Can (codeRel (left g) bad i) (s.state.step i n x) z (o, q) z') :
    z' = z ∧ Returns g i (z.tapes, S) (s.step i n (x.map id .old)) ((o, none), { s with state := q }) := by
  obtain ⟨pid, Z, w⟩ : ∃ pid Z, Within (Quiet pid) Z (s.state.step i n x) := by
    by_cases k : Special s.state i n x
    swap; · exact ⟨_, _, step_within k⟩
    unfold Special at k
    split at k
    · rw [step_name k]; exact ⟨none, _, only_map (Within.sample _)⟩
    · exact (h.1 _ rfl).elim
    · exact (h.2 rfl).elim
    · exact k.elim
  have e : s.step i n (x.map id .old) = s.old i n x none := by
    rcases x with t | y
    · rfl
    · cases y <;> first | rfl | exact (h.1 _ rfl).elim
  obtain ⟨a, b⟩ := quiet_returns (S := S) (out := none) w c
  exact ⟨a, e ▸ mem_lawWith_map.2 ⟨_, b, rfl⟩⟩
theorem code_keeps {g bad i z z'} {p : Code Γ α} {a} (c : Can (codeRel g bad i) p z a z') : z'.tapes = z.tapes ∧ z'.fair = z.fair :=
  c.keeps (I := fun y => y.tapes = z.tapes ∧ y.fair = z.fair) (fun x s r t e k => by
    cases x with
    | inl x => exact k.2 ▸ e
    | inr x => rw [show t = _ from congrArg Prod.snd k]; exact ⟨(answer_keeps ..).1.trans e.1, (answer_keeps ..).2.trans e.2⟩) ⟨rfl, rfl⟩

variable (J S) in
/-- The two games agree on the public values, the commands, the states and the tapes, nobody is corrupt, and the pages give the fair bits. -/
structure Alike (c : Config (scheme Γ)) (d : Config (whole κ)) : Prop where
  pub : d.log.pub = c.log.pub
  (bad : c.log.Corrupt = fun _ => False) (bad' : ∀ i, ¬ d.log.Corrupt i)
  started : ∀ i n t, d.log.Started i n t ↔ c.log.Started i n t
  state : ∀ i, (d.state i).state = c.state i
  (shared : d.shared = (c.shared.tapes, S)) (fair : c.shared.fair = κ.fair J.L S)
variable {c c' : Config (scheme Γ)} {d : Config (whole κ)}
theorem Alike.lets (e : Alike J S c d) {i n x x'} (l : ∀ t, x = .inl t ↔ x' = .inl t) : Lets d i n x' ↔ Lets c i n x := by
  have : x'.isLeft = x.isLeft := by
    rcases x with t | _ <;> rcases x' with t' | _ <;> first | rfl | exact nomatch (l _).1 rfl | exact nomatch (l _).2 rfl
  simp only [Lets, e.bad, e.bad', e.started, this]
theorem Alike.next (e : Alike J S c d) {i n x x' o o' q z} {q' : Signer κ} (l : ∀ t, x = .inl t ↔ x' = .inl t) (s : q'.state = q)
    (k : z.tapes = c.shared.tapes ∧ z.fair = c.shared.fair) : Alike J S (c.next i n x o q z) (d.next i n x' o' q' d.shared) :=
  ⟨e.pub, (funext fun _ => propext (Config.next_corrupt ..)).trans e.bad, fun j h => e.bad' j ((Config.next_corrupt ..).1 h),
    fun j m t => by rw [Config.next_started, Config.next_started, e.started, l], fun j => by
      by_cases h : j = i
      · subst h; rw [Config.next_self, Config.next_self, s]
      · rw [Config.next_ne _ _ _ _ _ _ _ h, Config.next_ne _ _ _ _ _ _ _ h, e.state],
    e.shared.trans (congrArg (·, S) k.1.symm), k.2.trans e.fair⟩
theorem Alike.alone (e : Alike J S c d) {i n y o} {q : Signer κ} (s : q.state = (d.state i).state) :
    Alike J S c (d.next i n (.inr y) o q d.shared) :=
  ⟨e.pub, e.bad, fun j h => e.bad' j ((Config.next_corrupt ..).1 h), fun j m t => by simp only [Config.next_started, e.started]; simp,
    fun j => by
      by_cases h : j = i
      · subst h; rw [Config.next_self, s, e.state]
      · rw [Config.next_ne _ _ _ _ _ _ _ h, e.state], e.shared, e.fair⟩
theorem plain_move (x c r c') (d : Config (whole κ)) (h : Plain x) (e : Alike J S c d) (k : game (scheme Γ) (left g) x c r c') :
    ∃ d', Can (game (whole κ) g) (lift κ x) d r d' ∧ Alike J S c' d' := by
  cases x with
  | oracle z => obtain ⟨rfl, rfl⟩ := game_oracle.1 k; exact ⟨d, can_call.2 (game_oracle.2 ⟨rfl, rfl⟩), e⟩
  | step i n x =>
    have l t : x = .inl t ↔ x.map id (Inbound.old (κ := κ)) = .inl t := by cases x <;> simp
    by_cases a : Lets c i n x
    · obtain ⟨o, q, z, m, rfl, rfl⟩ := ideal_step a k
      have m' := old_returns (S := S) (s := d.state i) h (e.state i ▸ m)
      exact ⟨_, can_map.2 ⟨_, can_call.2 ((whole_step ((e.lets l).2 a)).2 ⟨_, _, e.shared ▸ m'.2, rfl, rfl⟩), rfl⟩,
        e.next l rfl (code_keeps m)⟩
    · obtain ⟨rfl, rfl⟩ := (game_stop a).1 k
      exact ⟨d, can_map.2 ⟨none, can_call.2 ((game_stop fun b => a ((e.lets l).1 b)).2 ⟨rfl, rfl⟩), rfl⟩, e⟩
  | _ => exact h.elim

/-! ## Rounds -/
theorem next_other {O RO} {T : Scheme (types Γ) O RO} (c : Config T) {j l : Place Γ} (h : l ≠ j) (n x o q z) :
    (c.next (J.L.S j) n x o q z).state (J.L.S l) = c.state (J.L.S l) := Config.next_ne _ _ _ _ _ _ _ (J.L.S.injective.ne h)
/-- A round in both games. -/
theorem joint {x} {x' : Place Γ → _} {read : Said Γ → Option β} (l : ∀ j t, x = .inl t ↔ x' j = .inl t) {K : Ideal Γ → Ideal Γ → Prop}
    (refl : ∀ z, K z z) (trans : ∀ a b c, K a b → K b c → K a c) {Post : Place Γ → Says κ → Signer κ → Ideal Γ → Prop}
    (mono : ∀ j o q z z', K z z' → Post j o q z → Post j o q z') (e : Alike J S c d) (new : ∀ j, Lets c (J.L.S j) 0 x)
    (h : ∀ j z o q z', K c.shared z → z.tapes = c.shared.tapes →
      Can (codeRel (left g) (fun _ => False) (J.L.S j)) ((d.state (J.L.S j)).state.step (J.L.S j) 0 x) z (o, q) z' → K z z' ∧ ∃ o' q',
        Returns g (J.L.S j) d.shared ((d.state (J.L.S j)).step (J.L.S j) 0 (x' j)) ((o, o'), q') ∧ q'.state = q ∧ Post j (o, o') q' z')
    {a} (k : Can (game (scheme Γ) (left g)) (J.round 0 id x read) c a c') :
    ∃ b d', Can (game (whole κ) g) (round κ J x') d b d' ∧ Alike J S c' d' ∧ (K c.shared c'.shared ∧ d'.shared = d.shared) ∧
      ∀ j, a j = (b j).1.bind read ∧ Post j (b j) (d'.state (J.L.S j)) c'.shared := by
  obtain ⟨b, d', m, s, p⟩ := follow_every (H' := game (whole κ) g) (f' := fun j => (·.elim (none, none) (·.1)) <$>
      call (R := Move.Reply) (Move.step (S := whole κ) (J.L.S j) 0 (x' j)))
    (S := fun s u => Alike J S s u ∧ K c.shared s.shared ∧ u.shared = d.shared)
    (Pre := fun j s u => u.state (J.L.S j) = d.state (J.L.S j) ∧ Lets s (J.L.S j) 0 x)
    (Post := fun j a b s u => a = b.1.bind read ∧ Post j b (u.state (J.L.S j)) s.shared) (fun j s u a t ⟨e', k₁, k₂⟩ p m => by
      obtain ⟨_, m₁, rfl⟩ := can_map.1 m
      obtain ⟨o, q, z, m₂, rfl, rfl⟩ := ideal_step p.2 (can_call.1 m₁)
      obtain ⟨k₃, o', q', r, q₁, q₂⟩ := h j _ o q z k₁ (congrArg Prod.fst (e'.shared.symm.trans (k₂.trans e.shared)))
        (by rw [← p.1, e'.state, ← e'.bad]; exact m₂)
      refine ⟨(o, o'), _, can_map.2 ⟨_, can_call.2 ((whole_step ((e'.lets (l j)).2 p.2)).2 ⟨_, _, by rw [p.1, k₂]; exact r, rfl, rfl⟩), rfl⟩,
        ⟨e'.next (l j) q₁ (code_keeps m₂), trans _ _ _ k₁ k₃, k₂⟩, ⟨rfl, by rw [Config.next_self]; exact q₂⟩, fun i n => ⟨fun v => ⟨?_,
          fun w => v.2.1 ((Config.next_corrupt ..).1 w), fun w t s => ?_⟩, fun _ _ v => ⟨v.1, ?_⟩⟩⟩
      · rw [next_other _ n, v.1]
      · exact ((Config.next_started ..).1 s).elim (fun s => n (J.L.S.injective s.1)) (v.2.2 w t)
      · rw [next_other _ n]; exact mono _ _ _ _ _ k₃ v.2) k ⟨e, refl _, rfl⟩ fun j => ⟨rfl, new j⟩
  exact ⟨b, d', m, s.1, s.2, p⟩
/-- A round of the engine, while the other game waits. -/
theorem alone {y : Inbound κ} {o : Place Γ → Says κ} {q : Place Γ → Signer κ} (e : Alike J S c d)
    (h : ∀ j, Returns g (J.L.S j) d.shared ((d.state (J.L.S j)).step (J.L.S j) 0 (.inr y)) (o j, q j) ∧ (q j).state = (d.state (J.L.S j)).state) :
    ∃ d', Can (game (whole κ) g) (round κ J fun _ => .inr y) d o d' ∧ Alike J S c d' ∧ ∀ j, d'.state (J.L.S j) = q j := by
  obtain ⟨b, d', m, s, p⟩ := follow_every (H := game (scheme Γ) (left g)) (H' := game (whole κ) g) (f := fun _ => pure ())
    (f' := fun j => (·.elim (none, none) (·.1)) <$> call (R := Move.Reply) (Move.step (S := whole κ) (J.L.S j) 0 (.inr y)))
    (S := fun _ u => Alike J S c u ∧ u.shared = d.shared) (Pre := fun j _ u => u.state (J.L.S j) = d.state (J.L.S j))
    (Post := fun j _ b _ u => b = o j ∧ u.state (J.L.S j) = q j) (fun j s u a t ⟨e', k⟩ p _ =>
      ⟨o j, _, can_map.2 ⟨_, can_call.2 ((whole_step ⟨e'.bad' _, fun h => by cases h⟩).2 ⟨_, _, by rw [p, k]; exact (h j).1, rfl, rfl⟩), rfl⟩,
        ⟨e'.alone (p ▸ (h j).2), k⟩, ⟨rfl, Config.next_self ..⟩, fun i n =>
          ⟨(next_other _ n ..).trans, fun _ _ v => ⟨v.1, (next_other _ n ..).trans v.2⟩⟩⟩)
    (((Gives.every fun _ => .pure ()) _ c).2 ⟨rfl, rfl⟩) ⟨e, rfl⟩ fun _ => rfl
  exact ⟨d', funext (fun j => (p j).1) ▸ m, s.1, fun j => (p j).2⟩

/-- All signers run the engine on the true view `v`, and have sent on it. -/
def Along (J : Job Γ) (v : κ.own.View) (o : Place Γ → κ.Sent) (d : Config (whole κ)) : Prop :=
  IsTrue (κ.lay J.L) v.seen (values (κ.lay J.L) (allOf d.shared) v.pid) ∧ ∀ j, (d.state (J.L.S j)).state.desk.pool 0 = some ⟨J.L, j, .started v.pid⟩ ∧
    (d.state (J.L.S j)).view 0 = v ∧ o j = κ.sent (send (κ.lay J.L) j v (allOf d.shared))
theorem rounds_run (ok : κ.own.Ok) (hR : κ.own.circ.Reads) (no : Clean g J.L) (dg : ∀ z, (g (.inr z)).1 = J.dig) (n : ℕ) {v o}
    {d : Config (whole κ)} (e : Alike J S c d) (ha : Along J v o d) (len : v.len + n = last (G := κ.own) (κ.lay J.L)) (now : n = 0 → v.now = J.dig) :
    ∃ w o' d', Can (game (whole κ) g) (rounds κ J n v o) d (w, o') d' ∧ Alike J S c d' ∧ Along J w o' d' ∧
      w.len = last (G := κ.own) (κ.lay J.L) ∧ w.pid = v.pid ∧ w.now = J.dig := by
  induction n generalizing v o d with
  | zero => exact ⟨v, o, d, can_pure.2 ⟨rfl, rfl⟩, e, ha, len, rfl, now rfl⟩
  | succ n ih =>
    have lt : v.len < last (G := κ.own) (κ.lay J.L) := by omega
    have sum : (∑ j, ((o j).bind Sum.getLeft?).getD 0) = truth (κ.lay J.L) (v.len + 1) v.seen (values (κ.lay J.L) (allOf d.shared) v.pid) := by
      rw [← sum_message ok]
      exact sum_congr rfl fun j _ => by rw [(ha.2 j).2.2, send, if_pos lt]; rfl
    set τ := truth (κ.lay J.L) (v.len + 1) v.seen (values (κ.lay J.L) (allOf d.shared) v.pid) with hτ
    have kept : keep (κ.lay J.L) (v.len + 1) τ = τ := keep_term ..
    let y : Dig × κ.bare.Coins := g (.inr (v.len + 1, v.now, τ))
    obtain ⟨d₁, m₁, e₁, s₁⟩ := alone (g := g) (y := .reply τ) (o := fun j => (none, κ.sent (send (κ.lay J.L) j (v.snoc τ y.2 y.1) (allOf d.shared))))
      (q := fun j => { d.state (J.L.S j) with view := update (d.state (J.L.S j)).view 0 (v.snoc τ y.2 y.1) }) e fun j => by
        obtain ⟨b1, b2, -⟩ := ha.2 j
        refine ⟨?_, rfl⟩
        rw [Returns, at_reply b1 (b2 ▸ lt) (b2 ▸ kept) no (a := y) (b2 ▸ rfl) (v := v.snoc τ y.2 y.1) (b2 ▸ rfl), PMF.mem_support_pure_iff]
    have z : d₁.shared = d.shared := e₁.shared.trans e.shared.symm
    have tr : IsTrue (κ.lay J.L) (v.snoc τ y.2 y.1).seen (values (κ.lay J.L) (allOf d.shared) v.pid) := fun r r1 r2 => by
      rw [snoc_seen] at r2 ⊢
      rw [List.length_append, List.length_singleton] at r2
      rw [truth, term_append hR _ _ _ _ _ r2]
      rcases r2.eq_or_lt with rfl | r2
      · rw [reply_snoc, seen_length]; rfl
      · rw [reply_append _ _ r1 (by omega)]; exact ha.1 r r1 (by omega)
    obtain ⟨w, o', d', m, r⟩ := ih (v := v.snoc τ y.2 y.1) (o := fun j => κ.sent (send (κ.lay J.L) j (v.snoc τ y.2 y.1) (allOf d.shared))) e₁
      ⟨z ▸ tr, fun j => by rw [s₁, z]; exact ⟨(ha.2 j).1, by simp only [update_self], rfl⟩⟩ (by rw [snoc_len]; omega)
      fun _ => (snoc_now ..).trans (dg _)
    rw [rounds, sum]
    exact ⟨w, o', d', can_bind.2 ⟨_, d₁, m₁, can_bind.2 ⟨y, d₁, can_call.2 (game_oracle.2 ⟨rfl, rfl⟩), m⟩⟩, r⟩
theorem game_ideal {g : Honest.Table Γ} {x r} (k : game (scheme Γ) g (.ideal none x) c r c') :
    r = some (c.shared.answer c.log.Corrupt none x).1 ∧ c' = { c with shared := (c.shared.answer c.log.Corrupt none x).2 } := by
  rw [game, hosted, Model.answer, if_pos nofun] at k
  obtain ⟨a, m, e⟩ := can_map.1 k
  obtain ⟨rfl, -⟩ := can_pure.1 m
  exact Prod.mk.inj e
theorem passes {pid v} (none : ∀ i, c.shared.passed pid J.L i = none) (all : ∀ j, c.shared.started pid J.L (J.L.S j))
    (k : Can (game (scheme Γ) (left g)) (every (β := Option Unit) fun j => Honest.resource (.pass pid J.L (J.L.S j) J.dig)) c v c') :
    (∀ j, c'.shared.passed pid J.L (J.L.S j) = some J.dig) ∧ c'.shared.started = c.shared.started ∧ (Alike J S c d → Alike J S c' d) :=
  k.every (σ := Config (scheme Γ)) (Pre := fun j s => s.shared.passed pid J.L (J.L.S j) = .none ∧ s.shared.started = c.shared.started)
    (Post := fun j _ s => s.shared.passed pid J.L (J.L.S j) = some J.dig)
    (L := fun s t => t.shared.started = s.shared.started ∧ (Alike J S s d → Alike J S t d)) (fun _ => ⟨rfl, id⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, b.2 ∘ a.2⟩) (fun j s r t e k => by
      obtain ⟨-, rfl⟩ := game_ideal (can_call.1 k)
      simp only [Ideal.answer]
      rw [if_pos ⟨trivial, by rw [e.2]; exact fun j _ => all j, e.1⟩]
      refine ⟨by simp, ⟨rfl, fun a => ⟨a.pub, a.bad, a.bad', a.started, a.state, a.shared, a.fair⟩⟩, fun j' n => ?_⟩
      have n' : J.L.S j' ≠ J.L.S j := fun e => n (J.L.S.injective e)
      simp [n']) fun j => ⟨none _, rfl⟩

/-- Steps 1 to 3 of the printed network are followed through the engine. -/
theorem engine_run (h : κ.Runs J.L ∅) (no : Clean g J.L) (dg : ∀ z, (g (.inr z)).1 = J.dig) (e : Alike J S c d)
    (new : ∀ i n t, ¬ c.log.Started i n t) (none : ∀ p i, c.shared.passed p J.L i = none) {m}
    (k : Can (game (scheme Γ) (left g)) J.pool c m c') : ∃ v r c₁ d₁, Can (game (whole κ) g) (engine κ J) d (v, r) d₁ ∧ Alike J S c₁ d₁ ∧
      Can (game (scheme Γ) (left g)) (readying J v.pid v.now (curry (shownCoins v.seen)) r) c₁ m c' := by
  obtain ⟨hr, hκ, -, p1, p2⟩ := h.on
  have size := (Coin.Proof.rowSizes.2 _ h.1).corrupt
  have ok : κ.own.Ok := setting_ok hr (by simp) hκ
  have good : κ.own.circ.Good := by
    obtain ⟨a, b, c⟩ := hr.chain
    have := (Pingo.Engine.circuitClaim Γ.row.active _ _ a b).1
    rwa [c] at this
  have lets {c : Config (scheme Γ)} {d : Config (whole κ)} (e : Alike J S c d) y j : Lets c (J.L.S j) 0 (.inr y) := ⟨by simp [e.bad], fun h => by cases h⟩
  rw [Job.pool] at k
  -- Name
  obtain ⟨a₁, c₁, r₁, k₁⟩ := can_bind.1 k
  obtain ⟨b₁, d₁, m₁, e₁, ⟨z₁, -⟩, q₁⟩ := joint (S := S) (x' := fun _ => .inl (.other (some J.L))) (fun _ _ => by simp) (K := Eq) (fun _ => rfl)
    (fun _ _ _ => Eq.trans) (Post := fun j o q _ => ∃ ν, o.1 = some (.fresh ν) ∧ q.state.desk.pool 0 = some ⟨J.L, j, .named ν⟩)
    (fun _ _ _ _ _ _ => id) e (fun j => ⟨by simp [e.bad], fun _ => new _ _⟩) (fun j z o q z' _ t k => by
      obtain ⟨a, b⟩ := old_returns (S := S) (x := .inl _) trivial k
      rw [t, ← e.shared] at b
      obtain ⟨ν, s⟩ := at_name ⟨⟨j, rfl⟩, p1, p2⟩ _ b
      obtain ⟨s₁, s₂⟩ := Prod.mk.inj s
      exact ⟨a.symm, _, _, b, rfl, ν, congrArg Prod.fst s₁, by rw [s₂]; simp only [moved, Desk.after, update_self]⟩) r₁
  choose s₁ list t₁ u₁ using q₁
  rw [needs_some (u := list) fun j => by rw [s₁, t₁]; rfl] at k₁
  obtain rfl : list = fun j => bytesIn (b₁ j).1 := funext fun j => by rw [t₁]; rfl
  set list := fun j => bytesIn (b₁ j).1
  -- Coins
  obtain ⟨pid, hp⟩ : ∃ pid : Dig, g (κ.name J.L list) = pid := ⟨_, rfl⟩
  obtain ⟨a₂, c₂, r₂, k₂⟩ := can_bind.1 k₁
  obtain ⟨b₂, d₂, m₂, e₂, ⟨z₂, z₂'⟩, q₂⟩ := joint (S := S) (x' := fun _ => .inr (.old (.coins list))) (fun _ _ => by simp)
    (K := fun z z' => z'.passed = z.passed ∧ ∀ p M i, z.started p M i → z'.started p M i)
    (fun _ => ⟨rfl, fun _ _ _ => id⟩) (fun _ _ _ a b => ⟨b.1.trans a.1, fun p M i k => b.2 p M i (a.2 p M i k)⟩)
    (Post := fun j o q z => o = (some .done, κ.sent (send (κ.lay J.L) j ⟨pid, []⟩ (allOf d₁.shared))) ∧
      q.state.desk.pool 0 = some ⟨J.L, j, .started pid⟩ ∧ q.view 0 = ⟨pid, []⟩ ∧ z.started pid J.L (J.L.S j))
    (fun _ _ _ _ _ i k => ⟨k.1, k.2.1, k.2.2.1, i.2 _ _ _ k.2.2.2⟩) e₁ (lets e₁ _) (fun j z o q z' _ _ k => by
      rw [step_coins (u₁ j), if_pos rfl] at k
      obtain ⟨_, _, k₁, k'⟩ := can_bind.1 k
      obtain ⟨e', rfl⟩ := can_call.1 k₁
      obtain rfl := e'.trans hp
      obtain ⟨_, _, k₂, k''⟩ := can_bind.1 k'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (can_call.1 k₂)
      obtain ⟨s, rfl⟩ := can_pure.1 k''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj s
      exact ⟨⟨rfl, fun _ _ _ => .inl⟩, _, _, by rw [Returns, at_coins (u₁ j) hp, PMF.mem_support_pure_iff], rfl, rfl,
        by simp only [moved, Desk.after, update_self], by simp only [update_self], .inr ⟨rfl, rfl, rfl, id⟩⟩) r₂
  rw [needs_some (u := fun _ => ()) fun j => by rw [(q₂ j).1, (q₂ j).2.1]; rfl] at k₂
  obtain ⟨_, _, r₃, k₃⟩ := can_bind.1 k₂
  obtain ⟨e₃, rfl⟩ := game_oracle.1 (can_call.1 r₃)
  obtain rfl := (e₃.trans hp).symm
  obtain ⟨_, c₄, r₄, k₄⟩ := can_bind.1 k₃
  obtain ⟨pass, st, e₄⟩ := passes (g := g) (S := S) (d := d₂) (pid := pid) (fun i => by rw [z₂.1, ← z₁, none]) (fun j => (q₂ j).2.2.2.2) r₄
  replace e₄ := e₄ e₂
  obtain ⟨_, _, r₅, k₅⟩ := can_bind.1 k₄
  obtain ⟨rfl, rfl⟩ := game_ideal (can_call.1 r₅)
  rw [show (some (c₄.shared.answer c₄.log.Corrupt .none (.peek _ J.L)).1).bind id = some (c₄.shared.coins pid J.L) from
    if_pos ⟨_, st ▸ (q₂ ⟨0, by omega⟩).2.2.2.2⟩, Option.elim_some] at k₅
  -- The engine
  obtain ⟨w, v, d₃, m₃, e₃, w3, w1, w2, w4⟩ := rounds_run ok good.1 no dg _ (v := ⟨pid, []⟩) (o := fun j => (b₂ j).2) e₄
    ⟨fun r r1 r2 => absurd (r1.trans r2) (by simp [View.seen]), fun j => ⟨(q₂ j).2.2.1, (q₂ j).2.2.2.1, z₂' ▸ congrArg Prod.snd (q₂ j).2.1⟩⟩
    (zero_add _) fun z => absurd z (Nat.succ_ne_zero _)
  have lt : ¬ w.len < last (G := κ.own) (κ.lay J.L) := by omega
  have e' : w.seen.length = last (G := κ.own) (κ.lay J.L) := (seen_length w).trans w1
  have zero : delta (κ.lay J.L) w.seen (values (κ.lay J.L) (allOf d₃.shared) w.pid) = 0 := by
    have := complete _ ok good.1 (κ.lay J.L) w.seen _ _ (by rw [e', last]; omega) e'.le w3.1
    rwa [error, if_neg (by omega)] at this
  have out := ((isTrue_iff ok good e' (fun r r1 r2 => by rw [w3.1 r r1 r2]; exact keep_term ..) _ _).1 w3.1).2
  have cs : c₄.shared.coins pid J.L = curry (shownCoins w.seen) := by
    rw [← (coinsAgree Γ κ J.L (by omega)).1 _ S pid e₃.fair, ← e₃.shared, ← out, w2]; rfl
  -- Roots
  obtain ⟨a₆, c₆, r₆, k₆⟩ := can_bind.1 k₅
  obtain ⟨b₆, d₆, m₆, e₆, -, q₆⟩ := joint (S := S) (x' := fun l => .inr (.verdict (∑ j ∈ univ.erase l, ((v j).bind Sum.getRight?).getD 0 l)))
    (fun _ _ => by simp) (K := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans) (Post := fun _ _ _ _ => True) (fun _ _ _ _ _ _ => id) e₃ (lets e₃ _)
    (fun j z o q z' i _ k => by
      obtain ⟨b1, b2, -⟩ := w3.2 j
      have sum : (∑ l ∈ univ.erase j, ((v l).bind Sum.getRight?).getD 0 j) = toward (κ.lay J.L) w (allOf d₃.shared) j j := by
        rw [← sum_toward ok _ _ _ _ zero]
        refine sum_congr (by congr) fun l hl => ?_
        rw [(w3.2 l).2.2, send, if_neg lt]; exact if_neg (ne_of_mem_erase hl).symm
      subst i
      rw [step_roots b1] at k
      obtain ⟨_, _, k₁, k'⟩ := can_bind.1 k
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_call.1 k₁)
      simp only [Option.bind_some, w2, pass j, Option.map_some, cs, ← w4, Option.elim_some] at k'
      obtain ⟨a, b⟩ := quiet_returns (S := S) (out := some (curry (shownCoins w.seen), w.now)) (rooting_within ..) k'
      refine ⟨a.symm, .none, { d₃.state (J.L.S j) with state := q }, ?_, rfl, trivial⟩
      rw [Returns, sum, ← b2, at_verdict b1 (b2 ▸ lt), b2, w2, e₃.shared]
      exact mem_lawWith_map.2 ⟨_, b, rfl⟩) r₆
  refine ⟨w, a₆, c₆, d₆, can_bind.2 ⟨b₁, d₁, m₁, can_bind.2 ⟨b₂, d₂, m₂, can_bind.2 ⟨pid, d₂, can_call.2 (game_oracle.2 ⟨hp.symm, rfl⟩),
    can_bind.2 ⟨(w, v), d₃, m₃, can_bind.2 ⟨b₆, d₆, m₆, can_pure.2 ⟨congrArg _ (funext fun j => (q₆ j).1), rfl⟩⟩⟩⟩⟩⟩, e₆, ?_⟩
  rw [w2, w4, ← cs]
  exact k₆

/-- **Each run of the printed network with all parties honest is followed in the game with the engine**, at each table whose chain gives
the digest of the job and no node at a level. -/
theorem follows (h : κ.Runs J.L ∅) (no : Clean g J.L) (dg : ∀ z, (g (.inr z)).1 = J.dig) {r} (m : r ∈ (fixed (left g) (J.run ∅)).support) :
    ∃ r' ∈ (fixed g ((model (whole κ)).play ∅ (network κ J))).support, r'.1 = r.1.1 ∧ r'.2.log.pub = r.2.log.pub ∧
      ∀ i, (r'.2.state i).state = (r.1.2 i).getD (r.2.state i) := by
  obtain ⟨⟨rep, K⟩, c⟩ := r
  obtain ⟨y, _, s, k⟩ := can_bind.1 (mem_fixed.1 m)
  obtain ⟨a, ha, s₁⟩ := can_draw.1 s
  obtain ⟨d, hd, s₂⟩ := can_draw.1 s₁
  obtain ⟨T, hT, s₃⟩ := can_draw.1 s₂
  obtain ⟨E, -, s₄⟩ := can_draw.1 s₃
  obtain ⟨rfl, -⟩ := can_pure.1 s₄
  obtain ⟨S, hS, fair⟩ : ∃ S ∈ (unif κ.Pages).support, κ.fair J.L S = E := by
    rw [← PMF.mem_support_map_iff, (coinsAgree Γ κ J.L (by have := (Coin.Proof.rowSizes.2 _ h.1).corrupt; omega)).2]
    exact PMF.mem_support_uniformOfFintype _
  obtain ⟨_, k₁, rfl, rfl⟩ := (can_serve.1 (can_hosted.1 k)).follow (H' := game (scheme Γ) (left g)) (u := _)
    (S := fun y u => y.1 = (fun _ => none) ∧ u = y.2) (fun x s r t u ⟨e, e'⟩ k => by
      have : obeying x s.1 = (·, s.1) <$> call x := by cases x <;> simp only [obeying, e, Option.elim]
      rw [this] at k
      obtain ⟨_, k', q⟩ := can_map.1 k
      obtain ⟨rfl, q'⟩ := Prod.mk.inj q
      exact ⟨t.2, e' ▸ can_call.1 k', q'.trans e, rfl⟩) ⟨funext fun _ => by simp, rfl⟩
  obtain ⟨made, c₁, k₂, k₃⟩ := can_bind.1 (coordinate_eq J _ ▸ k₁)
  let x := dealt a d
  obtain ⟨v, o, c₂, d₂, m₁, e, k₄⟩ := engine_run (S := S) (d := ⟨⟨x.1, (∅ : Finset _).toList.map .corrupt⟩, fun i => { state := x.2 i }, T, S⟩) h no dg
    ⟨rfl, by funext i; simp [Log.Corrupt], by simp [Log.Corrupt], by simp [Log.Started], fun _ => rfl, rfl, fair.symm⟩
    (by simp [Log.Started]) (fun _ _ => rfl) k₂
  obtain ⟨d₃, m₂, e'⟩ := follow_via plain_move (plain_rest ..) (can_bind.2 ⟨_, _, k₄, k₃⟩) e
  refine ⟨(rep, d₃), mem_fixed.2 (can_bind.2 ⟨(x.1, fun i => { state := x.2 i }, T, S), (), ?_,
    can_hosted.2 (can_bind.2 ⟨_, d₂, m₁, m₂⟩)⟩), rfl, e'.pub, e'.state⟩
  exact can_draw.2 ⟨a, ha, can_draw.2 ⟨d, hd, can_draw.2 ⟨T, hT, can_draw.2 ⟨E, PMF.mem_support_uniformOfFintype _,
    can_draw.2 ⟨S, hS, can_pure.2 ⟨rfl, rfl⟩⟩⟩⟩⟩⟩
end Pingo.Witness.Signs
