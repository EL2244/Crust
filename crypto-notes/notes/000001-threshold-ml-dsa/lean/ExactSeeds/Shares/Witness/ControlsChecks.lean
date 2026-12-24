import ExactSeeds.Shares.Witness.ControlsCoins
import ExactSeeds.Proof.RulesBase
import Common.Tools.Challenge
import Common.Tools.Rounding
/-! # Control: check 2 is left out

After Low a party counts hints on the reply, and check 2 tests this reply before Band or Release. If the check is left out, the
coordinator answers Low with one fixed value at all places. For `f ≤ 58` no place then hints, and the parties send Release,
whatever the true reply is. So a response opens also for an attempt with too many hints, which the ideal engine closes. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open Protocol (State)
open ExactSeeds.Proof (chalOf hintOf challenges_eq leaves_bind leaves_then leaves_map leaves_all)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ}

/-! ## The schedule around Low -/

variable (Γ) in
/-- The replies `v` of a run in the long schedule, up to the pass of check 1 on its first attempt with no mark, at position `a`. -/
structure Passed (r : RunReq Γ.N) (w : ℕ → Tops) (a : ℕ) (more : List ℕ) (v : List Reply) : Prop where
  long : Γ.short r = false
  gates : r.gates ≠ []
  view : ∃ s φ s' φ', v = [.tops w, .shifts s, .marks φ, .shifts s', .marks φ', .tick, .pass] ∧ unmarked r [φ, φ'] = a :: more
section Schedule
variable {r : RunReq Γ.N} {w : ℕ → Tops} {a : ℕ} {more : List ℕ} {v : List Reply} (h : Passed Γ r w a more v) (e : ℕ → Vec 6 ℤ)
  {x : Vec 6 Fq}
include h
theorem Passed.head (l : List Reply) : (v ++ l).head? = some (.tops w) := by obtain ⟨_, _, _, _, rfl, -⟩ := h.view; rfl
theorem Passed.gate : ¬ r.gates.length ≤ 0 := by simpa using h.gates
theorem Passed.low : step Γ r e v = .low a 0 := by
  obtain ⟨_, _, _, _, rfl, m⟩ := h.view
  simp only [step, m, h.long]
  exact if_neg h.gate
theorem Passed.second (n : ¬ Shut Γ.setting.B (w a) (e a) (lift x)) : step Γ r e (v ++ [.low x]) = .verdict .second a 0 := by
  obtain ⟨_, _, _, _, rfl, m⟩ := h.view
  simp only [List.cons_append, List.nil_append, step, m, h.long]
  exact (if_neg h.gate).trans (if_neg n)
theorem Passed.release (n : ¬ Shut Γ.setting.B (w a) (e a) (lift x)) (d : Decided Γ.setting.B (w a) (e a) (lift x)) :
    step Γ r e (v ++ [.low x] ++ [.pass]) = .release a := by
  obtain ⟨_, _, _, _, rfl, m⟩ := h.view
  simp only [List.cons_append, List.nil_append, step, m, h.long]
  exact (if_neg h.gate).trans ((if_neg n).trans ((if_pos d).trans (if_pos rfl)))
/-- On a reply that closes the last attempt, the run stops. -/
theorem Passed.stop (n : Shut Γ.setting.B (w a) (e a) (lift x)) (last : more = []) : step Γ r e (v ++ [.low x]) = .stop := by
  obtain ⟨_, _, _, _, rfl, m⟩ := h.view
  simp only [List.cons_append, List.nil_append, step, m, h.long, last]
  exact (if_neg h.gate).trans (if_pos n)
end Schedule

/-! ## A reply that reads nothing -/

/-- The value `γ₂` at all places. -/
def middle : Vec 6 Fq := fun _ => 261888
theorem hint_small (H : Bytes → Out) (pk : Online.Key) (r : RunReq Γ.N) (o : Option Reply) (a k) : |hintOf Γ H pk r o a k| ≤ 200704 := by
  have z : |scale (0 : Chal) (low pk.2) k| ≤ 200704 := by simp [scale, ringMul]
  have y (o) : |scale (sampleInBall o) (low pk.2) k| ≤ 200704 := by
    simpa using size_le_iff_abs.1 (size_scale_challenge_int o (size_low_le pk.2)) k
  unfold hintOf chalOf
  split
  · split_ifs
    · dsimp only; exact y _
    · exact z
  · exact z
/-- For `f ≤ 58` no place hints on this reply, so the count lets each attempt go on to Release. -/
theorem middle_goes (f : Γ.f ≤ 58) (w : Tops) {e : Vec 6 ℤ} (h : ∀ k, |e k| ≤ 200704) :
    ¬ Shut Γ.setting.B w e (lift middle) ∧ Decided Γ.setting.B w e (lift middle) := by
  have l (k) : lift middle k = 261888 := rfl
  have B : (Γ.setting.B : ℤ) = (Γ.f + 1) * 1023 := by simp [Online.Setting.B, Profile.setting]
  have q (k) : Quiet Γ.setting.B (w k) (e k) 261888 := by
    have := abs_le.1 (h k)
    simp only [Quiet, Hints, lowEnd, highEnd, B, ExactSeeds.G]
    split_ifs <;> omega
  have s : sure Γ.setting.B w e (lift middle) = ∅ := filter_eq_empty_iff.2 fun k _ z => (q k).2.1 z.1
  have d : doubt Γ.setting.B w e (lift middle) = ∅ := filter_eq_empty_iff.2 fun k _ z => z.elim ((q k).2.1 ·.1) ((q k).2.2 ·.1)
  exact ⟨fun z => z.elim (fun ⟨k, z⟩ => z (q k).1) (by simp [s]), by simp [Decided, s, d]⟩
/-- The true reply is the low part `u` plus a gate `m`. It closes the attempt if more than 55 places hint by a margin. -/
theorem true_shut {B : ℤ} {w : Tops} {e u m : Vec 6 ℤ} (gate : ∀ k, 0 ≤ m k ∧ m k ≤ B) (P : Finset (Fin (6 * 256))) (many : 55 < #P)
    (h : ∀ k ∈ P, 197 ≤ u k ∧ u k + B < e k) : Shut B w e (u + m) :=
  .inr (many.trans_le (card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, by
    have := gate k; have := h k hk
    simp only [Hints, lowEnd, highEnd, Pi.add_apply]
    constructor <;> left <;> omega⟩))

/-! ## Views at Low -/

section Low
variable {t₀ : Vec 6 Fq} {u : G.Sight} {w : ℕ → Tops} {a : Fin G.most} {more : List ℕ} (h : Passed Γ u.req w a more u.view)
  (x : Vec 6 Fq) (ch : ℕ → Bytes × Chal) (y : G.Dg × G.Coins)
include h
theorem low_took : (u.took t₀ (lowReply a x) ch).view = u.view ++ [.low x] := by
  have now : u.step t₀ = .low a 0 := h.low _
  simp only [Sight.took, Sight.Ends, Sight.said, now, if_true, Msg.on, a.2, dite_true, lowReply, Pi.single_eq_same]
/-- After a reply to Low that does not close the attempt, the party holds this reply and sends the Verdict of check 2. -/
theorem low_goes (n : ¬ Shut Γ.setting.B (w a) (scale (ch a).2 (low t₀)) (lift x)) :
    (u.next t₀ (lowReply a x) ch y).view = u.view ++ [.low x] ∧ (u.next t₀ (lowReply a x) ch y).step t₀ = .verdict .second a 0 := by
  have now : (u.took t₀ (lowReply a x) ch).step t₀ = .verdict .second a 0 := by rw [Sight.step, low_took h]; exact h.second _ n
  have skips : (u.took t₀ (lowReply a x) ch).skips t₀ = [] := by simp only [Sight.skips, now]
  refine ⟨by simp only [Sight.next, skips, List.append_nil, low_took h], ?_⟩
  simp only [Sight.step, Sight.next, skips, List.append_nil]; exact now
/-- After a reply to Low that closes the last attempt, the party stops. -/
theorem low_stops (n : Shut Γ.setting.B (w a) (scale (ch a).2 (low t₀)) (lift x)) (last : more = []) :
    (u.next t₀ (lowReply a x) ch y).step t₀ = .stop := by
  have now : (u.took t₀ (lowReply a x) ch).step t₀ = .stop := by rw [Sight.step, low_took h]; exact h.stop _ n last
  have skips : (u.took t₀ (lowReply a x) ch).skips t₀ = [] := by simp only [Sight.skips, now]
  simp only [Sight.step, Sight.next, skips, List.append_nil]; exact now
end Low
/-- Such views exist: a run on one attempt and one gate with folds, in which no slot is marked. -/
theorem low_exists (folds : Γ.fast = false) (t₀ : Vec 6 Fq) (a : Fin G.most) (first : a.val = 0) (u : G.Sight) (O : #u.req.O = Γ.T)
    (one : u.req.attempts.length = 1) (gate : u.req.gates ≠ []) (w s s') (fresh : (u.seen a).got = 0) :
    let v : G.Sight := { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .tick, .pass] }
    Passed Γ v.req w a [] v.view ∧ AtLow Γ t₀ v a 0 fun b => ((u.seen b).ct, (u.seen b).c) := by
  have p : Passed Γ u.req w a [] [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .tick, .pass] :=
    ⟨by simp [Profile.short, folds], gate, _, _, _, _, rfl, by simp [unmarked, one, first]⟩
  exact ⟨p, p.low _, O, fun _ => congrFun fresh _, rfl⟩

/-! ## The parties without check 2 -/

section Front
variable (ρ : Rule) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (H : Bytes → Out) (a : Rho × Mat) (s : Pair)
  (hid : G.Streams)
/-- The parties, but that each sum passes check 2. -/
def unchecked : G.Side ρ Q R (State Γ.N (Held ρ)) :=
  { parties ρ C cap (fun x => pure (H x)) a s hid with
    passes := fun m i u y st => if ∃ b, u.check (image a.2 s) = some (.second, b) then pure (True, st)
      else (parties ρ C cap (fun x => pure (H x)) a s hid).passes m i u y st }
variable {ρ}
theorem chal (pk : Online.Key) (r : RunReq Γ.N) (v : List Reply) :
    Protocol.challenges (Q := Q) (R := R) Γ (fun x => pure (H x)) pk r v = pure (chalOf Γ H pk r v.head?) :=
  challenges_eq (H := H) (hH := fun _ => rfl) ..
theorem reply_values (i n x) (st : State Γ.N (Held ρ)) :
    Leaves (fun r => r.2.values = st.values) (memory (G := G) (Q := Q) (R := R) ρ C cap (fun x => pure (H x)) a s (.reply i n x) st) := by
  simp only [memory]
  split
  · refine leaves_then fun c => ?_
    split <;> rfl
  · rfl
variable (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans)
variable {C cap H a s hid} {m : G.Mem ρ} {i : G.H} {n : ℕ} {u : G.Sight} {w : ℕ → Tops} {b : ℕ} {more : List ℕ} {v : List Reply} {x : Vec 6 Fq}
/-- **Control.** A party holds any reply `x` to Low on which the count lets the attempt go on. Without check 2 it answers any sum
`y` with the message of Release, and the game counts a signature as given if all honest online parties have started. -/
theorem unchecked_releases (run : (m.runs i)[n]? = some (some (true, u))) (h : Passed Γ u.req w b more v) (view : u.view = v ++ [.low x])
    (c : (u.seen b).c = (chalOf Γ H (a, image a.2 s) u.req (some (.tops w)) b).2)
    (go : ¬ Shut Γ.setting.B (w b) (hintOf Γ H (a, image a.2 s) u.req (some (.tops w)) b) (lift x) ∧
      Decided Γ.setting.B (w b) (hintOf Γ H (a, image a.2 s) u.req (some (.tops w)) b) (lift x))
    (e : G.Msg) (y : G.Ver) (st : State Γ.N (Held ρ)) :
    Leaves (fun r => ∃ z, let u' := u.next (image a.2 s) (u.keep (image a.2 s) e) (chalOf Γ H (a, image a.2 s) u.req (some (.tops w))) z
        u'.step (image a.2 s) = .release b ∧
        r.1 = .sent (speech a.2 (image a.2 s) ⟨Wire.value a.2 s st.values, m.named⟩ (hid.mix C m.streams) u' i) ∧
        ((st.party i).runs[n]? = some ⟨u.req, true, u.view, true⟩ → Protocol.Started Γ C r.2.2 u.req.O u.req →
          ∃ σ, (u.req.msg, σ) ∈ r.2.2.given))
      (front up oracle (fun x => pure (H x)) (a, image a.2 s) (unchecked ρ C cap H a s hid) (.inr (.reply i n e (some y))) (m, st)) := by
  have now : u.step (image a.2 s) = .verdict .second b 0 := by
    rw [Sight.step, view]; exact h.second _ (by rw [c]; exact go.1)
  have check : u.check (image a.2 s) = some (.second, b) := by simp only [Sight.check, now]
  have said (e) : u.said (image a.2 s) e = .pass := by simp only [Sight.said, now]
  have ends : u.Ends (image a.2 s) := by simp only [Sight.Ends, now]
  have flat (c) : u.level (image a.2 s) c = none := by simp only [Sight.level, Sight.clock, now, Option.bind_none]
  have head : (u.view ++ [Reply.pass]).head? = some (.tops w) := by rw [view, List.append_assoc]; exact h.head _
  have took (e) : (u.took (image a.2 s) e (chalOf Γ H (a, image a.2 s) u.req (some (.tops w)))).step (image a.2 s) = .release b := by
    simp only [Sight.step, Sight.took, if_pos ends, said, view]; exact h.release _ go.1 go.2
  have skips (e) : (u.took (image a.2 s) e (chalOf Γ H (a, image a.2 s) u.req (some (.tops w)))).skips (image a.2 s) = [] := by
    simp only [Sight.skips, took]
  have next (e z) : (u.next (image a.2 s) e (chalOf Γ H (a, image a.2 s) u.req (some (.tops w))) z).step (image a.2 s) = .release b := by
    simp only [Sight.step, Sight.next, skips, List.append_nil]; exact took e
  simp only [front, run, check, reduceCtorEq, if_false, Option.elim_some, unchecked, Option.some.injEq, Prod.mk.injEq,
    true_and, exists_eq', if_true, pure_bind, not_true]
  refine leaves_then fun z => ?_
  simp only [Sight.Stops, flat, ne_eq, not_true, false_and, exists_false, if_false, chal, said, head, pure_bind,
    Sight.replies, if_pos ends, skips, List.append_nil, List.foldlM_cons, List.foldlM_nil, bind_pure, next, reduceCtorEq]
  by_cases live : (st.party i).runs[n]? = some ⟨u.req, true, u.view, true⟩
  · simp only [parties, memory, live, chal, head, pure_bind]
    erw [view, h.release _ go.1 go.2]
    exact ⟨z, trivial, rfl, fun _ k => ⟨_, (congrArg (_ ∈ ·) (if_pos k)).mpr List.mem_cons_self⟩⟩
  · exact leaves_bind (reply_values C cap H a s i n .pass st) fun r e => ⟨z, trivial, e ▸ rfl, fun l => (live l).elim⟩
/-- For `f ≤ 58` the reply `middle` serves, for each hash, key, nonce and gate. -/
theorem middle_releases (f : Γ.f ≤ 58) (run : (m.runs i)[n]? = some (some (true, u))) (h : Passed Γ u.req w b more v)
    (view : u.view = v ++ [.low middle]) (c : (u.seen b).c = (chalOf Γ H (a, image a.2 s) u.req (some (.tops w)) b).2)
    (e : G.Msg) (y : G.Ver) (st : State Γ.N (Held ρ)) :
    Leaves (fun r => ∃ z, let u' := u.next (image a.2 s) (u.keep (image a.2 s) e) (chalOf Γ H (a, image a.2 s) u.req (some (.tops w))) z
        u'.step (image a.2 s) = .release b ∧
        r.1 = .sent (speech a.2 (image a.2 s) ⟨Wire.value a.2 s st.values, m.named⟩ (hid.mix C m.streams) u' i) ∧
        ((st.party i).runs[n]? = some ⟨u.req, true, u.view, true⟩ → Protocol.Started Γ C r.2.2 u.req.O u.req →
          ∃ σ, (u.req.msg, σ) ∈ r.2.2.given))
      (front up oracle (fun x => pure (H x)) (a, image a.2 s) (unchecked ρ C cap H a s hid) (.inr (.reply i n e (some y))) (m, st)) :=
  unchecked_releases up oracle run h view c (middle_goes f _ (hint_small H _ _ _ b)) e y st
/-- The messages of Release sum to the response `y + c s₁`. -/
theorem release_shows (V : G.Valid) {A t₀ t} {b : Fin G.most} (h : u.step t₀ = .release b) (o : #u.req.O = Γ.T) (held : Held ρ)
    (named : G.H → G.Wires) (k) : heard A t₀ ⟨Wire.value A s held, named⟩ t u b (.plain .long (.release k)) =
      (modq (join (held.kept (u.seen b).kept) (held.fresh (u.seen b).fresh)) + scale (u.seen b).c (modq s.1)) k := by
  have e (d : Dealt G) (o) : termAt A d t u b (.plain .long (.release k)) o =
      (u.seen b).line A (d.hand t (u.seen b).tag o) .long (.release k) := by
    simp only [termAt, Seen.term, Seen.cross, Hand.masked, zero_add, sub_zero]
  refine (heard_eq (n := Γ.f) ?_ ?_).trans ((e _ none).trans ?_)
  · rw [funext (e _)]; exact lies_long V _ t _ A _ _
  · rw [Sight.senders, if_pos (show u.Holds t₀ b (.plain .long (.release k)) from h)]; exact (V.releases _ k o).2
  · simp only [Seen.line, Seen.nonce, Pi.add_apply, modq, join]
    split_ifs <;> rfl

/-- **With the rule, over the ideal engine.** The pass of check 2 is refused unless Low has shown just this reply. -/
theorem ideal_refuses {τ : Type} {r : RunReq Γ.N} (pk : Online.Key) (val : Values Q R Γ.N ρ τ) (st : State Γ.N τ)
    (h : Passed Γ r w b more v) (run : (st.party i).runs[n]? = some ⟨r, true, v ++ [.low x], true⟩)
    (go : ¬ Shut Γ.setting.B (w b) (hintOf Γ H pk r (some (.tops w)) b) (lift x)) (unseen : (r, v, b, .residues x) ∉ st.seen) :
    Protocol.host Γ ρ C cap up (fun x => pure (H x)) pk val (.inr (.reply i n .pass)) st = pure (.refused, st) := by
  have head : (v ++ [Reply.low x] ++ [Reply.pass]).head? = some (.tops w) := by rw [List.append_assoc]; exact h.head _
  have now := h.second (x := x) (hintOf Γ H pk r (some (.tops w))) go
  simp only [Protocol.host, run, chal, head, pure_bind]
  refine ite_eq_left_iff.2 fun _ => if_neg fun ok => unseen ?_
  erw [now] at ok
  obtain ⟨_, _, _, _, rfl, -⟩ := h.view
  obtain ⟨-, ⟨y, e | e, z⟩, -⟩ := ok trivial
  · cases e; exact z
  · cases e
end Front

/-- **With the rule, on shares.** If the reply to Low that a party holds is false, uniform weights leave the tested wire zero with
chance at most `2/k`. -/
theorem false_low (V : G.Valid) (A : Mat) (s : G.Seen) (h : G.Hand) (one : Bool) (w : (c : Rg) → G.Wt c)
    (wrong : ∃ k, s.got (.plain .long (.low k)) ≠ s.term A h one (.plain .long (.low k))) :
    mean (unif (G.Wt .long)) (fun z => ind (s.tested A h one .second (update w .long z) .long none = 0)) ≤
      2 / Fintype.card (G.K .long) := by
  simp only [tested_low, update_self]
  refine fixed_errors V fun z => wrong.elim fun k n => n ?_
  have z := congrFun z k
  simp only [Seen.row, Seen.rest, Seen.term, Seen.cross, Hand.masked, zero_add, sub_zero, Pi.zero_apply, sub_eq_zero] at z ⊢
  exact z.symm
end ExactSeeds.Shares.Witness
