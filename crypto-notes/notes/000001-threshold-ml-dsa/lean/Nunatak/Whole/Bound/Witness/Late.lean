import Nunatak.Whole.Bound.Main
import Nunatak.Whole.Bound.Witness.Play
/-! # Openings after a run, and the game on one pair

The forger of `winnable` is changed in one step. If it opens an instance of its pair, in either stage, its win does not count,
though the forgery after an opening in the first stage is valid. If it opens an unused instance of another pair, its win counts. On the
one pair that it names, the game is won, and the one term of `Reduces` keeps the win. With too small a count for the first stage, the
bound of `Reduces` fails. -/
noncomputable section
namespace Nunatak.Whole.Bound.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (draws chance_eq at_note note_at openAt third_facts peer_of byOracle byFunction law_leaves)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α β : Type} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)
open Nunatak.Engine.Keygen.Bind.Witness

/-! ## Openings -/
/-- The forger of `winnable` on the pair with party `a`'s instance in run 0. At the end of its first stage it opens party `a`'s instance
in run `j`. -/
def late (j : ℕ) (a : Party) (ρ : Roles) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨Unit, (fun _ => (across c a, ())) <$> (follow c D nm Mac prf expandA a ρ >>= fun _ => ask (.opens j a)),
    fun _ pk _ => pure ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ)⟩
/-- The same forger, which opens party `j`'s instance of its pair in the second stage. -/
def opensLater (a j : Party) (ρ : Roles) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨Unit, (fun _ => (across c a, ())) <$> follow c D nm Mac prf expandA a ρ, fun _ pk _ =>
    call (R := Two (BindReply G κ L) (BatchReply F M (.plain H expandA))) (.inl (.inr (.opens (pairAt c (across c a) j) j))) >>= fun _ =>
      pure ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ)⟩
theorem late_calls {o : BindCall G κ L → Bool} {l b : ℕ} (hl : ∀ x, (o (.inl x)).toNat ≤ l)
    (hb : ∀ k i bad peer d src xs, (o (.inr (.deliver k i bad peer d src xs))).toNat ≤ b) (h : ∀ k i, o (.inr (.opens k i)) = false)
    (j a ρ) : (follow c D nm Mac prf expandA a ρ >>= fun _ => ask (.opens j a)).Calls o
      (2 * (o (.inr (.start ρ))).toNat + 10 * (2 * b + l * 216)) :=
  (follow_calls c D nm Mac prf expandA hl hb a ρ).bind_le (b := 0) (fun _ => Prog.Calls.call_zero (h ..) 0) le_rfl
variable [EarlyRule] (strong : Bool)
/-- After the opening the forgery is valid, and the notes are those of the honest run with one more mark. -/
theorem late_then (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {j : ℕ} (hj : j ≤ 1) {a : Party} (ha : a ≠ c) (ρ : Roles)
    (E : ℕ × Prop → List (Bind.Note κ) → Prop) (h : ∀ (s : State G κ L L') r (g : Prop), Met c (across c a) s → s[j]? = some r → g →
      E (across c a, g) ((s.set j (openAt r a)).map Bind.Run.note)) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg E
      (outside c e e' Fw expandA H C strong (late c D nm Mac prf expandA H j a ρ)) := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  have e₁ : outside c e e' Fw expandA H C strong (late (κ := κ) c D nm Mac prf expandA H j a ρ) =
      follow c D nm Mac prf expandA a ρ >>= fun _ => ask (.opens j a) >>= fun _ => (across c a, ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c a) fun pk _ => pure ([], out pk) := by
    rw [outside_eq, late, via_map, via_guard (late_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) j a ρ), bind_map_left, LawfulMonad.bind_assoc]
    rfl
  rw [e₁]
  refine follow_then c D nm Mac prf expandA dg hd a ρ _ _ fun own s hs w => ?_
  obtain ⟨n₁, n₂, -⟩ := third_facts a c ha
  obtain ⟨r₀, e₀⟩ : ∃ r, s[j]? = some r := by
    obtain ⟨r, er, -⟩ := w.2 _ n₁
    rw [across_at c a n₁, if_neg n₂] at er
    exact ⟨_, List.getElem?_eq_getElem (hj.trans_lt (List.getElem?_eq_some_iff.1 er).1)⟩
  obtain ⟨st, key, hs, ho, hk, hr⟩ := hs
  have op : (ask (.opens j a) : Bind.Adversary G κ (Raw L) _).serve (real c D nm Mac prf expandA dg) s =
      pure (some (r₀.run.party a, r₀.run.coins a), s.set j (openAt r₀ a)) := by
    simp only [ask, serve_call, Bind.hostOn, e₀, if_neg ha]
    rfl
  have h' : Ended c expandA (across c a) own (s.set j (openAt r₀ a)) :=
    ⟨st, key, hs, ho, hk, fun i hi => ⟨(hr i hi).1,
      set_at (P := fun r => r.run.party i = st i) (r' := openAt r₀ a) e₀ id (hr i hi).2⟩⟩
  obtain ⟨u, v, ag, e₂⟩ := after_ended c e e' Fw D nm Mac prf expandA dg H C strong out h'
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  rw [serve_seq, op, pure_bind, serve_map, e₂]
  refine h s r₀ _ w e₀ (epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩)
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
/-- **A win counts beside an opened instance of another pair** that took no delivery, but for the failures of ML-KEM. -/
theorem beside_wins (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {a : Party} (ha : a ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ (late c D nm Mac prf expandA H 1 a ρ) := by
  rw [chance_univ]
  refine late_then c e e' Fw D nm Mac prf expandA dg H C strong hd le_rfl ha ρ _ fun s r g w er hg => ?_
  obtain ⟨r₀, e₀, pa⟩ := w.2 a ha
  have k₀ : pairAt c (across c a) a = 0 := (across_at c a ha).trans (if_pos rfl)
  refine ⟨hg, a, r₀.note, at_note (by rw [k₀] at e₀ ⊢; exact (List.getElem?_set_ne one_ne_zero).trans e₀), pa,
    by simp [w.1 r₀ (List.mem_of_getElem? e₀)], fun b n' _ eb => ?_⟩
  obtain ⟨u, eu, rfl⟩ := note_at eb
  rcases List.mem_or_eq_of_mem_set (List.mem_of_getElem? eu) with x | rfl
  · simp [w.1 u x]
  · simp [openAt, update_of_ne (third_facts a c ha).2.1, w.1 r (List.mem_of_getElem? er)]
/-- **The twin that opens an instance of its own pair forges**: the game's test passes (`late_bad` is the control), and party `a`'s instance passed its check and
is opened, but for the failures of ML-KEM. -/
theorem late_forges (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {a : Party} (ha : a ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg
      (fun y N => y.2 ∧ ∃ n, N[pairAt c y.1 a]? = some n ∧ n.passed a = some (pairAt c y.1 (third a c)) ∧ n.opened a)
      (outside c e e' Fw expandA H C strong (late (κ := κ) c D nm Mac prf expandA H 0 a ρ)) := by
  refine late_then c e e' Fw D nm Mac prf expandA dg H C strong hd zero_le_one ha ρ _ fun s r g w er hg => ?_
  obtain ⟨r₀, e₀, pa⟩ := w.2 a ha
  have k₀ : pairAt c (across c a) a = 0 := (across_at c a ha).trans (if_pos rfl)
  rw [k₀] at e₀
  obtain rfl := Option.some.inj (er.symm.trans e₀)
  exact ⟨hg, (openAt r a).note, at_note (by rw [k₀]; exact set_self er _), pa, by simp [openAt]⟩
theorem small {B : Forger (paired G κ L c) F M (.plain H expandA)} (g : Generates c B 20 2160) :
    collides c e e' Fw D nm Mac prf expandA byOracle H C strong B + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 ≤ 1 / 2 ^ 252 :=
  (add_le_add_left (rare' H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong B 20 2160 g) _).trans (by norm_num)
/-- **Its win does not count**, but with three times ML-KEM's rate of failure and `2^-252` under a random oracle. -/
theorem late_uncounted {a : Party} (ha : a ≠ c) (ρ : Roles) :
    chance c e e' Fw D nm Mac prf expandA byOracle H C strong Set.univ (late (κ := κ) c D nm Mac prf expandA H 0 a ρ) ≤
      3 * κ.fails + 1 / 2 ^ 252 := by
  have calls {o : BindCall G κ L → Bool} {l b : ℕ} hl hb h := quiet_calls (F := F) (M := M) (W := .plain H expandA) c
    (out := fun (_ : Unit) pk => ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ))
    (Prog.Calls.map (f := fun _ => (across c a, ())) (late_calls c D nm Mac prf expandA (o := o) (l := l) (b := b) hl hb h 0 a ρ))
  refine (opened_any c e e' Fw D nm Mac prf expandA byOracle H C strong _ (n := 2)
    (calls (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)
    ((late_forges c e e' Fw D nm Mac prf expandA byOracle H C strong (.inl rfl) ha ρ).trans ?_)).trans
    (add_le_add_right (small c e e' Fw D nm Mac prf expandA H C strong
      ⟨calls (l := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl,
        calls (l := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl⟩) _)
  rw [chance_eq, chance_eq]
  exact Env.pr_mono_map _ _ fun y _ ⟨_, n, en, _, o⟩ => ⟨a, ha, n, en, o⟩
theorem later_marks (out : Nunatak.Key → Sig) {k : ℕ} {j : Party} (hj : j ≠ c) {own : PState G κ} {s : State G κ L L'}
    (h : Ended c expandA k own s) : Leaves (fun y => Marked (pairAt c k j) j y.2)
      ((after (X := paired G κ L c) c e e' Fw H expandA C strong k fun pk _ =>
        call (R := Two (BindReply G κ L) (BatchReply F M (.plain H expandA))) (.inl (.inr (.opens (pairAt c k j) j))) >>= fun _ =>
          pure ([], out pk)).serve (real c D nm Mac prf expandA dg) s) := by
  have l : pairAt c k j < s.length := by
    obtain ⟨st, key, -, -, -, hr⟩ := h
    obtain ⟨-, r, er, -⟩ := hr j hj
    exact (List.getElem?_eq_some_iff.1 er).1
  obtain ⟨u, v, w, ag, -, -, -, r1, r2, ⟨keys, -, r3⟩, y, r4⟩ := ended_reads c D nm Mac prf expandA dg h
  obtain ⟨h1, h2, -⟩ := Control.parties c
  simp only [Whole.after_eq, serve_seq, r1, r2, pure_bind, if_pos ag, handed, r3, r4 _ h1, r4 _ h2, batches, aside,
    serve_call, keeps, pairRead, bind_map_left, _root_.map_bind, serve_pure, LawfulApplicative.map_pure, LawfulMonad.bind_assoc]
  exact leaves_bind (opens_marks c D nm Mac prf expandA dg hj l) fun _ m => m
/-- **An opening in the second stage is noted too.** The forger that opens an instance of its pair there wins with at most three times
ML-KEM's rate of failure and `2^-252` under a random oracle. -/
theorem later_lost (a : Party) {j : Party} (hj : j ≠ c) (ρ : Roles) :
    chance c e e' Fw D nm Mac prf expandA byOracle H C strong Set.univ (opensLater (κ := κ) c D nm Mac prf expandA H a j ρ) ≤
      3 * κ.fails + 1 / 2 ^ 252 := by
  have e₁ : outside c e e' Fw expandA H C strong (opensLater (κ := κ) c D nm Mac prf expandA H a j ρ) =
      follow c D nm Mac prf expandA a ρ >>= fun _ => (across c a, ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c a) fun pk _ =>
          call (R := Two (BindReply G κ L) (BatchReply F M (.plain H expandA))) (.inl (.inr (.opens (pairAt c (across c a) j) j))) >>=
            fun _ => pure ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ) := by
    rw [outside_eq, opensLater, via_map, via_guard (follow_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) a ρ), bind_map_left]
    rfl
  have calls {o : BindCall G κ L → Bool} {l b : ℕ} (hl hb) (h : ∀ k i, o (.inr (.opens k i)) = false) :
      (opensLater (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a j ρ).KeyCalls o
        (2 * (o (.inr (.start ρ))).toNat + 10 * (2 * b + l * 216)) := fun _ _ =>
    (calls_inl (follow_calls c D nm Mac prf expandA hl hb a ρ).map).bind_le (b := 0)
      (fun _ => bind0 (Prog.Calls.call_zero (o := Sum.elim o fun _ => false) (x := .inl (.inr (.opens _ j))) (h ..) 0)
        fun _ => trivial) le_rfl
  refine (opened_any c e e' Fw D nm Mac prf expandA byOracle H C strong _ (n := 2)
    (calls (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl) ?_).trans
    (add_le_add_right (small c e e' Fw D nm Mac prf expandA H C strong
      ⟨calls (l := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl,
        calls (l := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl⟩) _)
  rw [e₁]
  refine follow_then c D nm Mac prf expandA byOracle (.inl rfl) a ρ _ _ fun own s h _ => ?_
  rw [serve_map]
  exact leaves_map _ (leaves_mono (later_marks c e e' Fw D nm Mac prf expandA byOracle H C strong _ hj h)
    fun y ⟨r, er, o⟩ => ⟨j, hj, _, at_note er, o⟩)

/-! ## One pair, and the count of the first stage -/
omit [EarlyRule] in
theorem pairs_one {k n₁ : ℕ} (h : k < n₁ ^ 2) : pairs {k} n₁ = {k} := by
  ext j; simp only [pairs, Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff, Finset.mem_singleton]
  exact ⟨fun x => x.2, fun x => ⟨x ▸ h, x⟩⟩
/-- **The game on one pair can be won**, but for the failures of ML-KEM. -/
theorem win_single (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) :
    ∃ out, 1 - 3 * κ.fails ≤ chance c e e' Fw D nm Mac prf expandA dg H C strong {across c a}
      (follower c D nm Mac prf expandA H a ρ out) := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  refine ⟨out, ?_⟩
  rw [chance, follower_outside]
  refine follow_then c D nm Mac prf expandA dg hd a ρ _ _ fun own s h w => ?_
  obtain ⟨u, v, ag, e₁⟩ := after_ended c e e' Fw D nm Mac prf expandA dg H C strong out h
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  rw [serve_map, e₁]
  refine ⟨⟨epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩, (w.wins c).2⟩, rfl⟩
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
/-- **The one term of `Reduces` at that pair keeps the win.** -/
theorem one_term_large (a : Party) (ρ : Roles) : ∃ out, 1 - 3 * κ.fails - 1 / 2 ^ 252 ≤
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0}
      (onPair c D nm Mac prf expandA byOracle (across c a) (follower (κ := κ) c D nm Mac prf expandA H a ρ out)) := by
  obtain ⟨out, h⟩ := win_single c e e' Fw D nm Mac prf expandA (byOracle (κ := κ)) H C strong (.inl rfl) a ρ
  refine ⟨out, ?_⟩
  obtain ⟨s, g, -⟩ := met c D nm Mac prf expandA H (κ := κ) (F := F) (M := M) a ρ out 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have r := reduces' H expandA G κ F M e e' L L' C D nm Mac Fw prf c byOracle strong _ {across c a} 2 2 s
  have b := rare' H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong _ 20 2160 g
  rw [pairs_one ((by decide : ∀ c a : Party, across c a < 2 ^ 2) c a), Finset.sum_singleton] at r
  have x : (((2160 : ℕ) : ℝ) + 301 * (20 : ℕ)) ^ 2 / 2 ^ 512 + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 ≤ 1 / 2 ^ 252 := by norm_num
  linarith
omit [EarlyRule] in
/-- A scheme in place of ML-KEM that never fails and hides nothing. -/
def toy : Keygen.Kem := ⟨Unit, Unit, Str32, Str32, fun _ => ((), ()), fun _ k => (k, k), fun _ k => k⟩
omit [EarlyRule] in
theorem toy_fails : toy.fails = 0 := by
  unfold Kem.fails; simp [toy, ind, mean]
/-- **A forger that fixes its pair ahead** wins on all pairs no more often than on that pair. -/
theorem fixed (B : Forger (paired G κ L c) F M (.plain H expandA)) (k : ℕ) (hB : Leaves (fun r => r.1 = k) B.first) :
    chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ B ≤ chance c e e' Fw D nm Mac prf expandA dg H C strong {k} B := by
  have h : Leaves (fun y => y.1.1 = k) ((outside c e e' Fw expandA H C strong B).serve
      (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []) := by
    refine Whole.leaves_served (P := fun r : ℕ × Prop => r.1 = k) ?_ _ _
    rw [outside_eq]
    exact Whole.leaves_bind (Whole.leaves_via hB _) fun r hr => Whole.leaves_map _ (Whole.leaves_all (fun _ => hr) _)
  rw [chance_univ, chance, chance_eq, chance_eq]
  exact Env.pr_mono_map _ _ fun y hy w => ⟨w, law_leaves _ h y hy⟩
open Nunatak.Whole.Bytes in
theorem zero_of_ne (B : Whole.Forger (paired G κ L c) F M (.plain H expandA)) (k₀ k : ℕ) (hk : k ≠ k₀)
    (hB : Leaves (fun r => r.1 = k₀) B.first) :
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) = 0 := by
  refine le_antisymm ((Prog.Below.pr (below_of_leaves (P := False).2 (Whole.leaves_map _ (Whole.leaves_served ?_ _ _))) _).trans_eq
    (by show ((Env.random Keygen.Call.law).law (pure False) True).toReal = 0; rw [Env.law_pure]; simp)) (Env.pr_nonneg _ _)
  rw [outer_eq]
  have h1 : Leaves (fun r => r.1.1 = 1) (onPair c D nm Mac prf expandA dg k B).one := by
    unfold Whole.Forger.one
    refine Whole.leaves_served (P := fun r : ℕ × _ => r.1 = 1) ?_ _ _
    refine Whole.leaves_map _ (Whole.leaves_served (P := fun r : (ℕ × B.σ) × List ℕ => (if r.1.1 = k then 0 else 1) = 1) ?_ _ _)
    refine Whole.leaves_served (P := fun r : ℕ × B.σ => (if r.1 = k then 0 else 1) = 1) (Whole.leaves_mono hB fun r hr => ?_) _ _
    rw [if_neg (hr ▸ hk.symm)]
  refine Whole.leaves_bind h1 fun r hr => ?_
  rw [restOf, if_neg fun h => by have := h.1; rw [hr] at this; simp at this]
  exact not_false
/-- **The count of the first stage carries weight.** With 1 in place of the follower's 2 starts, the bound of `Reduces` fails. -/
theorem first_needed (ρ : Roles) : ∃ B : Forger (paired G toy L c) F M (.plain H expandA), Starts c B 2 2 ∧
    ¬ chance c e e' Fw D nm Mac prf expandA byOracle H C strong Set.univ B ≤
      ∑ k ∈ pairs Set.univ 1, Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA byOracle k B) +
        collides c e e' Fw D nm Mac prf expandA byOracle H C strong B + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 := by
  obtain ⟨out, h⟩ := winnable c e e' Fw D nm Mac prf expandA (byOracle (κ := toy)) H C strong (.inl rfl) c ρ
  obtain ⟨s, g, -⟩ := met c D nm Mac prf expandA H (κ := toy) (F := F) (M := M) c ρ out 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨_, s, fun r => ?_⟩
  have b := rare' H expandA G toy F M e e' L L' C D nm Mac Fw prf c strong _ 20 2160 g
  have p : pairs Set.univ 1 = {0} := by simp [pairs]
  rw [p, Finset.sum_singleton, zero_of_ne c e e' Fw D nm Mac prf expandA byOracle H C strong _ (across c c) 0 ((by decide : ∀ c : Party, 0 ≠ across c c) c)
    (Whole.leaves_map _ (Whole.leaves_all (fun _ => rfl) _))] at r
  rw [toy_fails] at h
  have x : (((2160 : ℕ) : ℝ) + 301 * (20 : ℕ)) ^ 2 / 2 ^ 512 + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 < 1 := by norm_num
  linarith

/-! ## The terms of the binding -/
omit [EarlyRule] in
theorem fn_ne (ρ : Roles) (f) : (byFunction f : Bind.Digest G κ) ≠ byOracle := fun h => by
  have := congrFun (congrFun h ρ) (fun _ => default)
  cases this
theorem binding_oracle (B) (n d q : ℕ) : binding c e e' Fw D nm Mac prf expandA (byOracle (κ := κ)) H C strong B n d q =
    (q + 301 * d : ℝ) ^ 2 / 2 ^ 512 + n ^ 2 / 2 ^ 255 := by
  unfold binding; rw [if_pos rfl]
/-- **At the random oracle the terms of the binding are small**: under `2^-214` at `2^20` runs, `2^64` deliveries and `2^128` calls. -/
theorem binding_small (B) : binding c e e' Fw D nm Mac prf expandA (byOracle (κ := κ)) H C strong B (2 ^ 20) (2 ^ 64) (2 ^ 128) <
    1 / 2 ^ 214 := by
  rw [binding_oracle]; norm_num
/-- **At a constant digest they carry the replay**, so they are near 1. -/
theorem binding_const (δ : Str64) {i : Party} (hi : i ≠ c) (lt : third i c < i) (ρ : Roles) (d q : ℕ) :
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ binding c e e' Fw D nm Mac prf expandA (byFunction fun _ _ => δ) H C strong
      (replayer (κ := κ) c D nm Mac prf expandA H i ρ) 2 d q := by
  refine (replay_wins c e e' Fw D nm Mac prf expandA H C strong δ hi lt ρ).trans ?_
  unfold binding
  rw [if_neg (fn_ne ρ _)]
  have n₁ := (third_facts i c hi).1
  have e₁ : (across c (third i c), ·) <$> twoRuns ρ (replayed (κ := κ) c D nm Mac prf expandA i ρ) =
      opener ρ [third i c] (across c (third i c))
        (sample (unif Str32) >>= fun f => sample (unif (Party → κ.Coins)) >>= fun cs => pure (f, cs))
        (fun t => Bind.Witness.asks (.start ρ) >>= fun _ => carried c D nm Mac prf expandA (fun _ => 0) 2 ρ t.1 t.2 >>= fun _ => pure t)
        (fun t shown =>
          let y := (shown.headD none).getD (.init c ρ t.1, t.2)
          (List.range 10).foldlM (fun u _ => against c D nm Mac prf expandA i t.2 y.2 u)
            (.init c ρ t.1, .init (third i c) ρ y.1.fresh, fun _ => (fun _ => none, none)) >>= fun u => pure (u.1, u.2.1)) := by
    simp only [opener, twoRuns, replayed, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, _root_.map_bind]
    rfl
  have calls {o : BindCall G κ L → Bool} {l b : ℕ} hl hb h := quiet_calls (F := F) (M := M) (W := .plain H expandA) c
    (out := fun u pk => ([], signHeld c H u pk))
    (Prog.Calls.map (f := (across c (third i c), ·)) (replay_calls c D nm Mac prf expandA (o := o) (l := l) (b := b) hl hb h i ρ))
  have a := opened_one c e e' Fw D nm Mac prf expandA (byFunction fun _ _ => δ) H C strong ρ n₁ ((across_at c _ n₁).trans (if_pos rfl)) _ _ _ _ 2
    (e₁ ▸ calls (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)
  rw [← e₁] at a
  exact a
end Nunatak.Whole.Bound.Witness
