import ExactSeeds.Joined.Proof.TurnsKept
/-! # Honest runs on shares in turn, up to the first signature -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Turns
open Classical Finset Function Common
open Shares Shares.Engine Shares.Proof Shares.Proof.Trial
open Protocol (MayStart Started)
open ExactSeeds.Proof.Runs (Scene Ready output)
open TheRun (rest)
open scoped ENNReal

/-- The first output among the runs on the requests `r n`, from number `n` on. -/
def outputs (E : Scene) (r : ℕ → RunReq E.Γ.N) (h : Held E.ρ) : ℕ → ℕ → Option Sig
  | 0, _ => none
  | left + 1, n => (output (r n) h).elim (outputs E r h left (n + 1)) some

variable (Y : Trial) (d : Y.Mem) (r : ℕ → RunReq Y.Γ.N) (no : (Y.G.H → Y.G.Answer Y.ρ) → Prop)
/-- The runs in turn. The coordinator gives a run up if `no` holds of the answers to its starts. -/
def inTurn : ℕ → ℕ → Y.Drive (Option Sig)
  | 0, _ => pure none
  | left + 1, n => (toAll Y.H Y.E Y.C (r n).O (.start · (r n)) >>= fun o =>
      if no o then pure none else Prod.fst <$> rest Y (r n) n d o) >>= fun o => o.elim (inTurn left (n + 1)) fun σ => pure (some σ)
variable (t : ℕ) (msg : Bytes) (O : Finset Y.G.H) (st : Y.St)
/-- Each of `t` requests on one message could start first, and they name items of their own. -/
structure Plan : Prop where
  ready : ∀ n < t, Ready (E := Y.scene) (r n) 0 st
  within : ∀ n < t, Within d st.values (r n)
  same : ∀ n, (r n).msg = msg ∧ (r n).O = O ∧ (r n).again = false
  apart : ∀ i n, i < n → (∀ a ∈ (r n).attempts, a ∉ (r i).attempts) ∧ ∀ y ∈ (r n).gates, y ∉ (r i).gates
  fine : ∀ o, (∀ j ∈ O \ Y.C, (∃ z, o j = .macs z) ∨ ∃ z, o j = .sent z) → ¬ no o
/-- The state after `n` runs with no signature. -/
structure Before (n : ℕ) (s : Y.Full) : Prop where
  agree : Agree d s.1.1
  length : ∀ j ∈ O \ Y.C, (s.1.1.runs j).length = n ∧ (s.1.2.party j).runs.length = n
  calm : Calm s.2
  same : s.1.2.values = st.values ∧ s.1.2.batches = st.batches ∧ s.1.2.owner = st.owner ∧ s.1.2.errors = st.errors
  spares : ∀ j i, n ≤ i → (∀ a ∈ (r i).attempts, (st.party j).ready a = true → (s.1.2.party j).ready a = true) ∧
    (∀ y ∈ (r i).gates, (st.party j).hold .gate y = .free → (s.1.2.party j).hold .gate y = .free) ∧
    (s.1.2.party j).approves = (st.party j).approves
  given : ∀ y, y ∉ s.1.2.given
  signed : (∀ z ∈ s.1.2.signed, z = msg) ∧ (msg ∈ s.1.2.signed ∨ (n = 0 ∧ s.1.2.settled = fun _ => none))
  olds : ∀ j, ∀ u ∈ (s.1.2.party j).runs, u.live = false ∧ ∃ i < n, u.req = r i ∧ ∀ b, Y.scene.stepAt (r i) u.view ≠ .release b
/-- The state after the last run. -/
structure Done (o : Option Sig) (s : Y.St) : Prop where
  given : ∀ y, y ∈ s.given ↔ ∃ σ ∈ o, y = (msg, σ)
  signed : (∀ z ∈ s.signed, z = msg) ∧ msg ∈ s.signed
  values : s.values = st.values
  runs : ∀ j, ∀ u ∈ (s.party j).runs, ∃ i < t, u.req = r i ∧ ∀ b, Y.scene.stepAt (r i) u.view = .release b →
    Started Y.Γ Y.C s O (r i) ∧ (msg, Y.scene.sigAt (r i) st.values u.view b) ∈ s.given

variable {Y d r no t msg O st} {n : ℕ} {s : Y.Full} (P : Plan Y d r no t msg O st) (B : Before Y d r msg O st n s)
include P B
theorem Before.ready (l : n < t) : Ready (E := Y.scene) (r n) n s.1.2 := by
  have R := P.ready n l
  refine ⟨R.online, fun j hj => ?_, fun j hj => (B.length j ((P.same n).2.1 ▸ hj)).2, B.same.2.2.1 ▸ R.own,
    fun a b => B.same.2.2.2 ▸ R.clean a b⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, rdy, free, src, ok, -⟩ := R.may j hj
  obtain ⟨k₁, k₂, k₃⟩ := B.spares j n le_rfl
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun a ha => k₁ a ha (rdy a ha), fun y hy => k₂ y hy (free y hy), ?_, k₃ ▸ ok,
    by rw [(P.same n).2.2]; nofun⟩
  simpa only [Protocol.State.From, B.same.2.1] using src
theorem Before.ne {i} (l : n < t) (hi : i < n) : r i ≠ r n := fun e => by
  obtain ⟨j, hj⟩ := (P.ready n l).online.honest
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ((P.ready n l).may j hj).2.2.2.2.1
  exact (P.apart i n hi).1 a ha (e ▸ ha)
/-- One more run leaves a signature with its marks, or the state before the next run. -/
theorem Before.step (l : n < t) {o v s'} (ends : Over d s.1.2 (r n) n (o, v) s')
    (k : Kept (fun u => ∃ i < n, u.req = r i ∧ ∀ b, Y.scene.stepAt (r i) u.view ≠ .release b) (r n) n s.1.2 s'.1.2) :
    o = output (E := Y.scene) (r n) st.values ∧ (o ≠ none → Done Y r t msg O st o s'.1.2) ∧
      (o = none → Before Y d r msg O st (n + 1) s') := by
  obtain ⟨ran, agree, len, calm, dead⟩ := ends
  obtain ⟨em, eo, ea⟩ := P.same n
  have given (y) : y ∈ s'.1.2.given ↔ ∃ σ ∈ o, y = (msg, σ) := em ▸ (ran.given y).trans (or_iff_right (B.given y))
  have signed : (∀ z ∈ s'.1.2.signed, z = msg) ∧ msg ∈ s'.1.2.signed := by
    refine ⟨fun z hz => (ran.settles.only z hz).elim (B.signed.1 z) (·.trans em), B.signed.2.elim (ran.settles.more ·) fun c => ?_⟩
    obtain ⟨j, hj⟩ := (P.ready n l).online.honest
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ((P.ready n l).may j hj).2.2.2.2.1
    exact em ▸ ran.settles.new a (by rw [c.2]) (ran.settled ea a ha)
  have marked j (u) (hu : u ∈ (s'.1.2.party j).runs) (q : u.req = r n) b (e : Y.scene.stepAt (r n) u.view = .release b) :
      (msg, Y.scene.sigAt (r n) st.values u.view b) ∈ s'.1.2.given :=
    k.given j u hu q _ (by rw [e, B.same.1, ← em]; exact List.mem_singleton_self _)
  refine ⟨B.same.1 ▸ ran.out, fun _ => ⟨given, signed, k.values.trans B.same.1, fun j u hu => ?_⟩, fun e => ⟨agree,
    fun j hj => ⟨len j (eo ▸ hj), k.length j (eo ▸ hj)⟩, calm, ⟨k.values.trans B.same.1, ran.same.2.1.trans B.same.2.1,
      ran.same.2.2.2.1.trans B.same.2.2.1, ran.same.2.2.2.2.trans B.same.2.2.2⟩, fun j i hi => ?_, fun y hy => ?_,
    ⟨signed.1, .inl signed.2⟩, fun j u hu => ?_⟩⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
    obtain ⟨-, q, -⟩ | ⟨-, ⟨i, li, q, quiet⟩, -⟩ := k.only j i u hi
    · exact ⟨n, l, q, fun b e => ⟨eo ▸ k.started, marked j u hu q b e⟩⟩
    · exact ⟨i, li.trans l, q, fun b e => absurd e (quiet b)⟩
  · obtain ⟨k₁, k₂, k₃⟩ := B.spares j i (by omega)
    obtain ⟨m₁, m₂, m₃⟩ := k.spares j
    exact ⟨fun a ha c => m₁ a ((P.apart n i hi).1 a ha) (k₁ a ha c), fun y hy c => m₂ y ((P.apart n i hi).2 y hy) (k₂ y hy c),
      m₃.trans k₃⟩
  · simpa [e] using (given y).1 hy
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
    obtain ⟨rfl, q, hj⟩ | ⟨off, ⟨i, li, q⟩, -⟩ := k.only j i u hi
    · exact ⟨by cases hi.symm.trans (dead j hj); rfl, i, Nat.lt_succ_self _, q, fun b c => by
        simpa [e] using (given _).1 (marked j u hu q b c)⟩
    · exact ⟨off, i, Nat.lt_succ_of_lt li, q⟩
omit B in
/-- The runs give the first output of the values, but for their tolls. -/
theorem likely_turns {ε : ℝ≥0∞} (toll : ∀ n, Y.toll (r n) ≤ ε) : ∀ (left n : ℕ) (s : Y.Full), n + left = t → 0 < t →
    Before Y d r msg O st n s → Y.Likely (left * ε) (inTurn Y d r no left n) s fun o s' =>
      o = outputs Y.scene r st.values left n ∧ Done Y r t msg O st o s'.1.2
  | 0, n, s, e, pos, B => .pure ⟨rfl, fun y => by simpa using B.given y, ⟨B.signed.1, B.signed.2.resolve_right fun c => by omega⟩,
      B.same.1, fun j u hu => let ⟨_, i, li, q, quiet⟩ := B.olds j u hu; ⟨i, by omega, q, fun b c => absurd c (quiet b)⟩⟩
  | left + 1, n, ⟨⟨m, x⟩, T⟩, e, pos, B => by
    have l : n < t := by omega
    refine ((likely_turn (old := fun u => ∃ i < n, u.req = r i ∧ ∀ b, Y.scene.stepAt (r i) u.view ≠ .release b) (B.ready P l)
      (B.same.1 ▸ P.within n l) B.agree (fun j hj => (B.length j ((P.same n).2.1 ▸ hj)).1)
      (fun j u hu => let ⟨off, i, li, q⟩ := B.olds j u hu; ⟨off, ⟨i, li, q⟩, q.1 ▸ B.ne P l li⟩) B.calm
      fun o fine => if_neg (P.fine o ((P.same n).2.1 ▸ fine))).bind (ε' := left * ε) ?_).mono (fun _ _ => id)
      (by rw [Nat.cast_succ, add_one_mul, add_comm]; exact add_le_add le_rfl (toll n))
    rintro o s' ⟨⟨v, ends⟩, k⟩
    obtain ⟨out, done, next⟩ := B.step P l ends k
    rw [outputs, ← out]
    cases o with
    | none => exact likely_turns toll left (n + 1) s' (by omega) pos (next rfl)
    | some σ => exact .pure ⟨rfl, done nofun⟩
end ExactSeeds.Joined.Proof.Turns
