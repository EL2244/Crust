import RobustTables.Witness.BothAccount
import RobustTables.Witness.BothRecords
import RobustTables.Witness.BothMet

/-! # Control: an entry must not stand in an account before it is revealed

The statement of an account holds the entry as a constant, and the signature is on a digest of the statement. So anyone who sees the message and the signature can test a guess. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTables.Both (Fns Hid Records more keysIn mid statedOf Kept)
open RobustTables.Rowing (Roomy)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
open Joined
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Guessing

/-- The record with the entry `e` in it. -/
def entering (r : J.Record) (e : J.R.Λ) : J.Record := { r with entry := some e }
/-- The summary and the signed text of the account of `j` on the record `r` of the batch `n`, with the message `m`. -/
def summary (g : Fns J C) (j : p.Party) (n : Name) (r : J.Record) (m : (J.accounting C).Talk) : J.Summary C :=
  summed j (.inr (n, r)) (more g (.name j (.inr (n, r)))) (onRun n j r) m
def text (g : Fns J C) (j : p.Party) (n : Name) (r : J.Record) (m : (J.accounting C).Talk) : Bytes := signedText g j (.inr (n, r)) (onRun n j r) m
/-- The public test of a guess. It reads the record `r` with the guess in it, the message and the signature, asks for two digests, and runs the test for signatures. -/
def test (j : p.Party) (n : Name) (r : J.Record) (m : (J.accounting C).Talk) (σ : J.Y.Γ.Sig) : J.Player C Prop := do
  let st : J.Y.Dg ← call' (.ask (.name j (.inr (n, r))))
  let sm : J.Y.Sm ← call' (.ask (.summary (summed j (.inr (n, r)) st (onRun n j r) m)))
  let pk : p.Party → J.Y.Γ.PK ← call' .keys
  pure (J.Y.Γ.checks (pk j) (J.Y.code (.summary j sm)) σ)
/-- The account on the record with the entry `e`, and then the test of the guess `e'`. The request names `e`, since the game tells a party what it proves. The test does not read it. -/
def tried (j : p.Party) (n : Name) (r : J.Record) (e e' : J.R.Λ) : J.Player C (Option ((J.accounting C).Talk × J.Y.Γ.Sig × Prop)) := do
  match ← call' (.prove j (.inr (n, entering r e))) with
  | some (m, some σ) => (fun v => some (m, σ, v)) <$> test j n (entering r e') m σ
  | _ => pure none
/-- Two different summaries have one digest. -/
def Clash (g : Fns J C) (z z' : J.Summary C) : Prop := z ≠ z' ∧ more g (.summary z) = more g (.summary z')
/-- A signature passes on one text at most. -/
def Binds (Γ : Scheme) : Prop := ∀ k m m' σ, Γ.checks k m σ → Γ.checks k m' σ → m = m'
/-- The test passes on the entry. On another guess it passes only by a collision, an earlier signature on this text or a forgery, and only by a collision if signatures bind. -/
def Tells (g : Fns J C) (j : p.Party) (n : Name) (r : J.Record) (e e' : J.R.Λ) (b : Keys J.Y) (a : Option ((J.accounting C).Talk × J.Y.Γ.Sig × Prop)) (b' : Keys J.Y) : Prop :=
  ∃ m σ v, a = some (m, σ, v) ∧ (e' = e → v) ∧ (e' ≠ e → v → let z := summary g j n (entering r e) m; let z' := summary g j n (entering r e') m
    let y := text g j n (entering r e') m
    (Clash g z z' ∨ (j, y) ∈ b.signed ∨ b'.Forged j y σ) ∧ (Binds J.Y.Γ → Clash g z z'))

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {ε : ℝ}
  {j : p.Party} {n : Name} {r : J.Record}
omit [Fintype X.R.R₁] in
theorem entry_inj (inj : Injective J.ι) {e e' : J.R.Λ} (h : onRun n j (entering r e) = onRun n j (entering r e')) : e = e' := by
  have := congrArg (fun S : J.Statement => (S .word).rows) h
  simp only [onRun, entering, Option.map_some, Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true] at this
  have := congrArg (·.rest 0) this
  unfold onEntry at this
  cases c : J.R.blocks n <;> simp only [c, sub_right_inj] at this <;> exact inj this
theorem test_ends {u m σ} : Ends U w Q key g t (fun v _ b' => (v ↔ J.Y.Γ.checks (b.key j).1 (text g j n r m) σ) ∧ b' = b) (test j n r m σ) u b := by
  refine ends_then (T := fun v u' b' => v = more g (.name j (.inr (n, r))) ∧ u' = u ∧ b' = b) (on_ask (z := .name j (.inr (n, r))) ⟨rfl, rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine ends_then (T := fun v u'' b'' => v = more g (.summary (summary g j n r m)) ∧ u'' = _ ∧ b'' = _) (on_ask (z := .summary (summary g j n r m)) ⟨rfl, rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine ends_then (T := fun v u'' b'' => v = (fun j => (b''.key j).1) ∧ b'' = _) (on_keys ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  exact ends_pure ⟨.rfl, rfl⟩
/-- From a state in which the record holds the entry. -/
theorem tried_ends (fine : X.Fine C U.1 ε) (ok : J.Ok C) (kept : Kept U w key (routes g).low s K) (hj : j ∉ C) {e} (held : K j n = some (entering r e))
    (fix : O.fixed ≠ none) (new : O.proved j (.inr (n, entering r e)) = none) (admitted : Admitted C (onRun n j (entering r e))) (far : Far g (onRun n j (entering r e)))
    (signs : Signs b j) (hidden : j ∉ b.shown) (e') : Ends U w Q key g t (fun a _ b' => Tells g j n r e e' b a b') (tried j n r e e') (s, K, O) b := by
  obtain ⟨k, fix⟩ := Option.ne_none_iff_exists'.1 fix
  have known : s.1.2.1.known ≠ none := fun c => by
    obtain ⟨-, -, -, G, ground, -⟩ := kept.records j n _ held
    simp [Both.groundOf, c] at ground
  have claim : statedOf (routes g).low s K j (.inr (n, entering r e)) = some (onRun n j (entering r e)) := if_pos held
  refine ends_then (prove_ends hj fix new known claim admitted
    ((kept_zero fine ok kept known claim).2 k.1) far signs) ?_
  rintro _ u _ ⟨-, -, -, m, σ, rfl, -, pass, rfl⟩
  refine ends_map (test_ends.mono ?_)
  rintro v _ _ ⟨hv, rfl⟩
  refine ⟨m, σ, v, rfl, fun c => hv.2 (c ▸ pass), fun ne c => ?_⟩
  have clash (h : text g j n (entering r e') m = text g j n (entering r e) m) :
      Clash g (summary g j n (entering r e) m) (summary g j n (entering r e') m) :=
    ⟨fun a => ne (entry_inj ok.rings.2.2 (congrArg (·.claim) a)).symm, (Text.summary.inj (ok.ledger.code h)).2.symm⟩
  refine ⟨?_, fun binds => clash (binds _ _ _ _ (hv.1 c) pass)⟩
  by_cases old : (j, text g j n (entering r e') m) ∈ b.signed
  · exact .inr (.inl old)
  · by_cases same : text g j n (entering r e') m = text g j n (entering r e) m
    · exact .inl (clash same)
    · exact .inr (.inr ⟨hv.1 c, hidden, fun a => (List.mem_cons.1 a).elim (fun a => same (Prod.mk.inj a).2) old⟩)
/-- The entry to which a party has committed may be put into its record, and the record stays true. -/
theorem kept_early {a} (kept : Kept U w key a s K) (held : K j n = some r) (run : s.1.2.1.runs j n = some (r.now, .committed)) {x}
    (seat : s.2.1.seat r.now.last j = some x) : Kept U w key a s (update K j (update (K j) n (some (entering r (x.m ()))))) := by
  refine { kept with records := fun l c v e => ?_ }
  by_cases h : l = j ∧ c = n
  · obtain ⟨rfl, rfl⟩ := h
    rw [update_self, update_self] at e
    cases e
    obtain ⟨crew, first, now, G, ground, said, -⟩ := kept.records l c r held
    obtain ⟨G', ground', x', seat', own⟩ := kept.seats l c _ run
    obtain rfl : G' = G := Option.some.inj (ground'.symm.trans ground)
    obtain rfl : x' = x := Option.some.inj (seat'.symm.trans seat)
    exact ⟨crew, first, now, G', ground, said, fun e he => (Option.some.inj he).symm.trans (congrFun own ())⟩
  · refine kept.records l c v (Eq.trans ?_ e)
    by_cases h' : l = j
    · subst h'; rw [update_self, update_of_ne fun k => h ⟨rfl, k⟩]
    · rw [update_of_ne h']
theorem early_admitted (ok : J.Ok C) (room : Roomy J) {α : Type} {A : J.Player C α} {y} (hy : y ∈ (run U w Q key g t A (State.first J C) b).support)
    (held : y.1.2.2.1 j n = some r) (e) : Admitted C (onRun n j (entering r e)) := by
  have short := lawWith_leaves (records_short U w.1 w.2 Q key A) _ y (run_eq (U := U) (w := w) (Q := Q) (key := key) (g := g) (t := t) (b := b) A _ ▸ hy) j n r held
  refine Rowing.roomyAdmitted p X J C n j _ ok room (short.trans ?_)
  have := ok.course.blocks n
  rw [Course.Sight.rounds]
  cases c : J.R.blocks n <;> simp only [c, Option.elim] at this ⊢ <;> omega
theorem put_seat {H : Type} [Fintype H] {S : RobustTools.Committing H} (τ : S.State) (κ j x) : (τ.put κ j x).seat κ j = some x := by
  simp [RobustTools.Committing.State.put]

/-- The script up to the commit of `j` in the tally, on a batch with no fold. -/
def committing (j : p.Party) (n : Name) : J.Player C Unit := do
  let _ ← lifted (Run.prepare n); call' (.fix {} 0)
  let _ ← play' (.inr (.start j n [])); let _ ← play' (.inr (.reply j n (.first 0 ∅)))
/-- The scheme in which a signature is the text itself. -/
def echo : Scheme := { PK := Unit, SK := Unit, Sig := Bytes, keygen := .pure ((), ()), sign _ m := .pure (some m), checks _ m σ := σ = m }
end Guessing
open Guessing

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {ε : ℝ} {j : p.Party} {n : Name}
/-- **The statement of an account fixes the entry in it.** Records that differ in the entry alone give different statements. -/
theorem entry_shows (ok : J.Ok C) (r : J.Record) {e e' : J.R.Λ} (ne : e ≠ e') : onRun n j (entering r e) ≠ onRun n j (entering r e') :=
  fun h => ne (entry_inj ok.rings.2.2 h)
/-- **An entry in an account can be tested by anyone.** Let any adversary run from the first state, under fixed oracles, streams and keys. At its end let the honest party `j` have committed
to an entry in the tally, revealed or not, and put this entry into its record. Then `j` gives the account on request, and a test that reads public values and a guess alone passes on the
entry. On another guess it passes only by a collision of digests, an earlier signature on this text or a forgery. It needs caps with room, named streams, coins that meet no node, a
signer whose signatures pass and a key that has not been shown. -/
theorem early_entry_tested (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Roomy J) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) {α : Type} (A : J.Player C α) (hj : j ∉ C) :
    ∀ y ∈ (run U w Q key g t A (State.first J C) b).support, let s := y.1.2.1; let K := y.1.2.2.1; let O := y.1.2.2.2; let b := y.2.1
      ∀ r x, K j n = some r → s.1.2.1.runs j n = some (r.now, .committed) → s.2.1.seat r.now.last j = some x → let e := x.m (); let r' := entering r e
      O.fixed ≠ none → O.proved j (.inr (n, r')) = none → Far g (onRun n j r') → Signs b j → j ∉ b.shown →
        ∀ e', ∀ z ∈ (run U w Q key g t (tried j n r e e') (s, update K j (update (K j) n (some r')), O) b).support, Tells g j n r e e' b z.1.1 z.2.1 := by
  intro y hy
  dsimp only
  intro r x held run seat fix new far signs hidden e'
  exact tried_ends fine ok (kept_early (ends_kept fine A (first_kept fine) y hy) held run seat) hj (by simp) fix new (early_admitted ok room hy held _) far signs hidden e'
/-- **A state with a commit and no reveal is reached.** On a batch with no fold and for a key that passes its test, the script ends in a state in which the honest preparer `j` has
committed in the tally and has taken no root. Its record holds no entry, the streams are named, no account was given and the keys for claims stand as at the start. -/
theorem commit_reached (ok : X.Ok ε) (hk : KeyTest key.2) (flat : J.R.blocks n = none) (hj : j ∈ X.crew n \ C) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) :
    ∀ y ∈ (run U w Q key g t (committing j n) (State.first J C) b).support, let s := y.1.2.1; let K := y.1.2.2.1; let O := y.1.2.2.2
      ∃ r x, K j n = some r ∧ s.1.2.1.runs j n = some (r.now, .committed) ∧ s.2.1.seat r.now.last j = some x ∧ x.root = none ∧ r.entry = none ∧
        O.fixed ≠ none ∧ O.proved = (fun _ _ => none) ∧ y.2.1 = b := by
  show Ends U w Q key g t (fun _ u b' => ∃ r x, u.2.1 j n = some r ∧ u.1.1.2.1.runs j n = some (r.now, .committed) ∧ u.1.2.1.seat r.now.last j = some x ∧
    x.root = none ∧ r.entry = none ∧ u.2.2.fixed ≠ none ∧ u.2.2.proved = (fun _ _ => none) ∧ b' = b) (committing j n) (Both.first J C, fun _ _ => none, {}) b
  refine ends_then (T := fun _ u b' => (∃ μ, Run.Prepared key n μ (outOf u.1)) ∧ u.2 = (fun _ _ => none, {}) ∧ b' = b)
    (ends_lifted (plain_prepare n) ((Run.prepare_ends ok hk n).mono fun _ _ h => ⟨h, rfl, rfl⟩)) ?_
  rintro _ ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, _⟩ b ⟨⟨μ, h⟩, rfl, rfl⟩
  have sj := h.stands hj
  obtain rfl : T = _ := h.track
  obtain rfl : τ = _ := h.tallies
  refine ends_seq (A := call' (.fix {} 0)) (on_fix ?_)
  refine ends_seq (A := play' (.inr (.start j n []))) (on_turn (x := .start j n []) (Run.on_start sj (by simp) ?_))
  refine ends_seq (A := play' (.inr (.reply j n (.first 0 ∅)))) (on_turn (x := .reply j n (.first 0 ∅)) (Run.on_last (u := (fixedOf w g).opening n [])
    ⟨sj.known, sj.offers, sj.stage⟩ (by simp [Course.Track.put]) ⟨rfl, empty_subset _⟩ (fun c => c.1.elim nofun) (by simp [Course.Sight.rounds, flat]) trivial hj rfl
    fun salt => ends_pure ?_))
  simp only [Both.recordOf, update_self, Option.elim_some, Run.Fixed.next, Run.Fixed.coins]
  rw [Run.hashed_all]
  refine ⟨_, _, rfl, (congrFun (update_self ..) n).trans (update_self ..), put_seat .., ?_⟩
  exact ⟨rfl, rfl, nofun, trivial, trivial⟩
/-- **A wrong guess can fail.** There is a scheme whose keys sign and whose signatures bind. With two or more digests, summaries on two different statements can have different digests
while all other functions stay. -/
theorem guess_met : (Binds echo ∧ ∀ k k' m, ∀ s ∈ (echo.sign k m).support, ∃ σ, s = some σ ∧ echo.checks k' m σ) ∧
    ∀ (g : Fns J C) (S : J.Statement), 1 < Fintype.card J.Y.Sm → ∃ g' : Fns J C, routes g' = routes g ∧ keysIn g' = keysIn g ∧
      (∀ z, (∀ s, z ≠ .summary s) → more g' z = more g z) ∧ ∀ z z' : J.Summary C, z.claim = S → z'.claim ≠ S → ¬ Clash g' z z' := by
  refine ⟨⟨fun _ _ _ _ a b => a.symm.trans b, fun _ _ m s h => ⟨m, (PMF.mem_support_pure_iff ..).1 h, rfl⟩⟩, fun g S h => ?_⟩
  obtain ⟨d, d', ne⟩ := Fintype.exists_pair_of_one_lt_card h
  refine ⟨fun | .inr (.inl (.summary z)) => if z.claim = S then d else d' | z => g z, funext fun z => ?_, rfl, fun z hz => ?_, fun z z' a a' c => ne ?_⟩
  · rcases z with (((z | z | l | z | z) | (z | z | z | l) | z) | z) | z <;> rfl
  · cases z <;> first | rfl | exact (hz _ rfl).elim
  · simpa only [more, if_pos a, if_neg a'] using c.2
/-- **The control is met among 4 honest holders,** with a stock key, a batch with no fold and the scheme in which a signature is the text. After the script up to the commit, put the
entry that was not revealed into the record. For some digests of summaries, with all other functions as they were, the test passes just on this entry. -/
theorem early_entry_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (J : X.Joint) (U : Sets p.Party p.f) (key : Key) (n : Name) (j : p.Party)
    (g : Fns J ∅), p.N = 4 ∧ p.f = 1 ∧ JointFits J ∅ U echo 48 ∧ key.2 ∈ Stock.key.support ∧ ∀ w Q t (b : Keys J.Y), b.shown = ∅ →
      ∀ y ∈ (run U w Q key g t (committing j n) (State.first J ∅) b).support, let s := y.1.2.1; let K := y.1.2.2.1; let O := y.1.2.2.2
        ∃ r x, K j n = some r ∧ r.entry = none ∧ s.2.1.seat r.now.last j = some x ∧ x.root = none ∧ let e := x.m ()
          ∃ g' : Fns J ∅, routes g' = routes g ∧ keysIn g' = keysIn g ∧ (∀ z, (∀ s, z ≠ .summary s) → more g' z = more g z) ∧
            ∀ e', ∀ z ∈ (run U w Q key g' t (tried j n r e e') (s, update K j (update (K j) n (some (entering r e))), O) b).support,
              ∃ m σ v, z.1.1 = some (m, σ, v) ∧ (v ↔ e' = e) := by
  obtain ⟨p, X, _, _, key, hN, hf, hs, hk, all⟩ := joint_flat_met
  obtain ⟨n, -, U, J, j, -, fits, crew, flat, -⟩ := all echo 48
  obtain ⟨g, -, -, -, -, far⟩ := both_far_met fits.large.2 fun z => (Both.laws J ∅ (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
  have good : Binds J.Y.Γ ∧ ∀ k k' m, ∀ s ∈ (J.Y.Γ.sign k m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k' m σ := fits.scheme ▸ (guess_met (J := J) (C := ∅)).1
  refine ⟨p, X, ‹_›, ‹_›, J, U, key, n, j, g, hN, hf, fits, hs, fun w Q t b hb y hy => ?_⟩
  obtain ⟨r, x, held, run, seat, root, entry, fix, new, -⟩ := commit_reached fits.fine.ok hk flat (by simp [crew]) g t b y hy
  obtain ⟨g', same, keys, rest, apart⟩ := (guess_met (J := J) (C := ∅)).2 g (onRun n j (entering r (x.m ()))) (by rw [fits.digests.2]; norm_num)
  refine ⟨r, x, held, entry, seat, root, g', same, keys, rest, fun e' z hz => ?_⟩
  obtain ⟨m, σ, v, e, yes, no⟩ := tried_ends fits.fine fits.ok (same ▸ kept_early (ends_kept fits.fine _ (first_kept fits.fine) y hy) held run seat) (notMem_empty j) (by simp) fix
    (by rw [new]) (early_admitted fits.ok fits.roomy hy held _) (fun c => (far _ c).imp_right fun h r d e => by rw [rest (.step r d e) fun _ a => nomatch a]; exact h r d e) (good.2 _ _)
    (by simp [hb]) e' z hz
  exact ⟨m, σ, v, e, fun c => by_contra fun ne => apart _ _ rfl (entry_shows fits.ok r ne) ((no ne c).2 good.1), yes⟩

end RobustTables.Witness
