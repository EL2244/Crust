import RobustTables.Witness.BothFrame
import RobustTables.Proof.Both.Ports
import RobustTables.Proof.Both.KeepsCore
import RobustTables.Proof.Both.KeepsMove
import RobustTables.Proof.Both.KeepsTurn
import RobustTables.Proof.Both.Truth
import RobustTables.Proof.Both.Rows

/-! # Accounts beside the run: an honest account is given and answered -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Checks Accounting)
open RobustTables.Both (Fns Hid Records more keysIn mid low boardOf worldOf statedOf Kept keepsCore keepsMove_of keepsTurn_of truth_of)
open RobustTables.Sworn (Keys IsPad)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Joined
variable {α β : Type}

/-- The summary of `j` on the matter `c`, with the digest `st`, the statement `S` and the message `m`. -/
def summed (j : p.Party) (c : J.Matter) (st : J.Y.Dg) (S : J.Statement) (m : (J.accounting C).Talk) : J.Summary C :=
  ⟨j, (sourcesOf c).1, (sourcesOf c).2, st, S, m, fun _ => [], fun _ => (0, 0)⟩
/-- The account of `j` on the matter `c` with the statement `S`, and the answer of holder `l` on its summary. -/
def account (S : J.Statement) (j l : p.Party) (c : J.Matter) :
    J.Player C (Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) × Option ((c : Ring) → J.Y.carrier c)) := do
  let r ← call' (.prove j c)
  let st : J.Y.Dg ← call' (.ask (.name j c))
  match r with
  | some (m, some σ) => (r, ·) <$> call' (.answer l (summed j c st S m) σ)
  | _ => pure (r, none)
/-- The text that `j` signs for this summary. -/
def signedText (g : Fns J C) (j : p.Party) (c : J.Matter) (S : J.Statement) (m : (J.accounting C).Talk) : Bytes :=
  J.Y.code (.summary j (more g (.summary (summed j c (more g (.name j c)) S m))))

/-! ## The chain of an account -/
section Chain
variable (g : Fns J C) (t : J.Streams C)
theorem desk_talk {S : J.Statement} (far : Far g S) (next : (J.accounting C).Talk → (J.accounting C).Part) (b : Keys J.Y) (n d) (u : (J.accounting C).Talk)
    (old : ∀ y ∈ u, ∃ r d e, y.2 = (more g (.step r d e)).2) : ∃ m : (J.accounting C).Talk, m.length = u.length + n ∧
    lawWith (desk g) (Checks.talk (G := (J.accounting C).toChecks) S (fun r d e => lift (extra (.inl (.step r d e)))) (fun t => pure (next t)) n d u) (b, ()) =
      .pure (some m, b, ()) := by
  induction n generalizing d u with
  | zero => exact ⟨u, rfl, rfl⟩
  | succ n ih =>
    have new : ∀ y ∈ u ++ [(next u, (more g (.step (u.length + 1) d (next u))).2)], ∃ r d e, y.2 = (more g (.step r d e)).2 := fun y hy =>
      (List.mem_append.1 hy).elim (old y) fun k => by rw [List.mem_singleton.1 k]; exact ⟨_, _, _, rfl⟩
    obtain ⟨m, l, e⟩ := ih _ _ new
    refine ⟨m, by simp at l; omega, ?_⟩
    rw [Checks.talk, pure_bind, lawWith_seq, desk_lift, show fixed g (extra (.inl (.step (u.length + 1) d (next u)))) =
      .pure (more g (.step (u.length + 1) d (next u))) from rfl, PMF.pure_map, PMF.pure_bind]
    dsimp only
    rw [if_neg, e]
    rintro ⟨c, i, lt, hi, k⟩
    rcases far c with z | z
    · rw [z] at lt; exact Nat.not_lt_zero _ lt
    · obtain ⟨r, d, e, a⟩ := new _ (List.getElem_mem hi)
      rw [Checks.coin, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, a] at k
      exact z r d e k
theorem bench_prove {S : J.Statement} (far : Far g S) {j st h} (sound : ∀ v, let a := Accounting.masked v j st S j (h j)
      Checks.Sound (G := (J.accounting C).toChecks) S a (Checks.part (G := (J.accounting C).toChecks) S [] a))
    (b : Keys J.Y) : ∃ m : (J.accounting C).Talk, m.length = Checks.depth (G := (J.accounting C).toChecks) S + 2 ∧
    lawWith (bench g t) (act (.prove j st S h)) (b, ()) = .pure (some m, b, ()) := by
  obtain ⟨m, l, e⟩ := desk_talk g far (fun u => Checks.part (G := (J.accounting C).toChecks) S u (Accounting.masked t.1 j st S j (h j))) b
    (Checks.depth (G := (J.accounting C).toChecks) S + 2) st [] nofun
  refine ⟨m, by simpa using l, ?_⟩
  rw [act, own, lawWith_call, bench, steps, Accounting.real, Checks.prove, if_pos (sound _), e]
end Chain

/-! ## The true wires and statements -/
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {ε : ℝ}
theorem routes_base (z) (hz : ¬ IsPad z) : (routes g).low z = low g z := by
  rcases z with ((z | z | l | z | z) | (z | z | z | l) | z) | z
  case inl.inl.inr.pads => exact (hz ⟨l, .inl rfl⟩).elim
  case inl.inr.inl.known => exact (hz ⟨l, .inr rfl⟩).elim
  all_goals rfl
theorem fixed_world (src runs side) : fixed g ((truePorts w.1 w.2 key s).world src runs side) =
    .pure (worldOf w key (routes g).low (keysIn g) s src runs side) := by
  have : After.Gives (After.byFun g) ((truePorts w.1 w.2 key s).world src runs side) (worldOf w key (routes g).low (keysIn g) s src runs side) := by
    refine After.Gives.map (v := Sworn.worldOf key (routes g).low (keysIn g) s.1.1.1 s.1.1.2.2 src side) (fun u => ?_) _
    rw [lawWith_via]
    refine Both.old_world (fun z h u => ?_) (fun u => ?_) s.1.1 src side u
    · rw [lawWith_call, routes_base z h]; exact lawWith_call (After.byFun g) (.inl (.inl z)) u
    · rw [Ledger.extra, own, lawWith_call]; exact Both.true_extra (.inr ()) u
  rw [fixed_eq_lawWith]
  exact (congrArg (PMF.map Prod.fst) (this ())).trans (PMF.pure_map ..)
theorem fixed_stated (j c) : fixed g (stated (truePorts w.1 w.2 key s) (boardOf s K) j c) = .pure (statedOf (routes g).low s K j c) := by
  rcases c with c | c
  · rw [stated, statedOf, fixed_bind, show fixed g ((truePorts w.1 w.2 key s).told j c) = .pure (Sworn.Told s.1.1 j c) from rfl, PMF.pure_bind]
    split_ifs
    · rcases c with (_ | _) | (_ | _) <;> rfl
    · rfl
  · rfl

/-! ## From a stated state -/
variable (U w key g) in
/-- The rows of the statement are zero on the true points of `j`, with true inputs. -/
def Zero (s : J.Inside C) (side : X.Side) (j : p.Party) (c : J.Matter) (S : J.Statement) : Prop := ∀ h : (J.accounting C).Hand,
  (∀ r, (h r).1 = hand U (worldOf w key (routes g).low (keysIn g) s (sourcesOf c).1 (sourcesOf c).2 side) j r) →
    Checks.Sound (G := (J.accounting C).toChecks) S h (Checks.part (G := (J.accounting C).toChecks) S [] h)
/-- Steps 1 to 3. The prover sends a message, and signs the text of its summary alone. -/
theorem prove_ends {j c k S} (hj : j ∉ C) (fix : O.fixed = some k) (new : O.proved j c = none) (known : s.1.2.1.known ≠ none)
    (claim : statedOf (routes g).low s K j c = some S) (admitted : Admitted C S) (sound : Zero U w key g s k.1 j c S) (far : Far g S) (signs : Signs b j) :
    Ends U w Q key g t (fun r u b' => u.1 = s ∧ u.2.1 = K ∧ u.2.2.fixed = some k ∧ ∃ m σ, r = some (m, some σ) ∧
      m.length = Checks.depth (G := (J.accounting C).toChecks) S + 2 ∧ J.Y.Γ.checks (b.key j).1 (signedText g j c S m) σ ∧
      b' = { b with signed := (j, signedText g j c S m) :: b.signed }) (call' (.prove j c)) (s, K, O) b := ends_call (.prove j c) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  have go : ¬ (j ∈ C ∨ (boardOf s K).known = none) := not_or.2 ⟨hj, known⟩
  rw [← boardOf] at hu
  simp only [deed, proving, fix, new, Option.elim_some, Option.elim_none, if_neg go] at hu
  rw [port_seq g t (fixed_stated j c), claim, Option.filter_some, if_pos (decide_eq_true admitted), Option.elim_some, port_seq g t (fixed_world ..),
    port_seq g t (v := more g (.name j c)) rfl] at hu
  obtain ⟨m, len, e⟩ := bench_prove g t far (j := j) (st := more g (.name j c)) (h := fun l => withKnown k.2 j (more g (.name j c)) S l
    (hand U (worldOf w key (routes g).low (keysIn g) s (sourcesOf c).1 (sourcesOf c).2 k.1) l)) (fun v => sound _ fun _ => rfl) b
  rw [lawWith_seq, e, PMF.pure_bind] at hu
  obtain ⟨v, hv, hu⟩ := mem_lawWith_seq.1 hu
  rw [mem_lawWith_pure.1 hu]
  rw [Option.elim_some, port_seq g t (v := more g (.summary (summed j c (more g (.name j c)) S m))) rfl, lawWith_map, bench_sign, PMF.map_comp,
    PMF.mem_support_map_iff] at hv
  obtain ⟨σ, hσ, rfl⟩ := hv
  obtain ⟨σ, rfl, ok⟩ := signs _ σ hσ
  exact ⟨rfl, rfl, rfl, m, σ, rfl, len, ok, rfl⟩
/-- Step 4. An honest holder sends values on a summary with a signature that passes. -/
theorem answer_ends {l k σ} {z : J.Summary C} (hl : l ∉ C) (fix : O.fixed = some k) (stands : (boardOf s K).Stands z.sources z.runs) (admitted : Admitted C z.claim)
    (len : z.talk.length = Checks.depth (G := (J.accounting C).toChecks) z.claim + 2)
    (ok : J.Y.Γ.checks (b.key z.prover).1 (J.Y.code (.summary z.prover (more g (.summary z)))) σ) :
    Ends U w Q key g t (fun r u b' => r ≠ none ∧ u = (s, K, O) ∧ b' = b) (call' (.answer l z σ)) (s, K, O) b := ends_call (.answer l z σ) fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  rw [← boardOf] at hv
  simp only [answering, fix, Option.elim_some] at hv
  rw [if_pos ⟨hl, stands, admitted.1, admitted.2.1, len⟩, port_seq g t (v := more g (.summary z)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hv
  dsimp only at hv
  rw [if_pos ⟨ok, fun e => e.1⟩, port_seq g t (fixed_world ..)] at hv
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hv
  rw [act, own, lawWith_call] at ha
  rw [mem_lawWith_pure.1 ha]
  exact ⟨nofun, rfl, rfl⟩
/-- **From a state in which the values of the matter were sent,** if the rows are zero on the true points of the prover. The game below and the records stay. -/
theorem account_ends {j l c k S} (hj : j ∉ C) (hl : l ∉ C) (fix : O.fixed = some k) (new : O.proved j c = none)
    (stands : (boardOf s K).Stands (sourcesOf c).1 (sourcesOf c).2) (claim : statedOf (routes g).low s K j c = some S) (admitted : Admitted C S)
    (sound : Zero U w key g s k.1 j c S) (far : Far g S) (signs : Signs b j) :
    Ends U w Q key g t (fun r u _ => Served r ∧ u.1 = s ∧ u.2.1 = K) (account S j l c) (s, K, O) b := by
  refine ends_then (prove_ends hj fix new stands.2.1 claim admitted sound far signs) ?_
  rintro _ ⟨s', K', O'⟩ b' ⟨e, e', fix', m, σ, rfl, len, ok, keys⟩
  obtain rfl : s = s' := e.symm
  obtain rfl : K = K' := e'.symm
  have ok' : J.Y.Γ.checks (b'.key j).1 (signedText g j c S m) σ := by rw [keys]; exact ok
  have last := answer_ends (U := U) (w := w) (Q := Q) (key := key) (t := t) (O := O') (b := b') (z := summed j c (more g (.name j c)) S m) hl fix' stands admitted len ok'
  refine ends_then (T := fun r u b'' => r = more g (.name j c) ∧ u = (s, K, O') ∧ b'' = b') (on_ask (z := .name j c) ⟨rfl, rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine ends_then last fun r _ _ h => ends_pure ?_
  rw [h.2.1]; exact ⟨⟨⟨m, σ, rfl⟩, h.1⟩, rfl, rfl⟩

/-! ## After each run -/
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem residues_trimmed {x : X.Move} {y m n} (e : Ledger.trimmed x = .name y m n) : Residues m := by
  cases x <;> cases e
  exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
/-- Each run keeps the invariant of the game below and of the records. -/
theorem ends_kept (fine : X.Fine C U.1 ε) (A : J.Player C α) {u : State J C} (h : Kept U w key (routes g).low u.1 u.2.1) :
    Ends U w Q key g t (fun _ u _ => Kept U w key (routes g).low u.1 u.2.1) A u b :=
  ends_inv (fun _ s K _ h r hr => (keepsMove_of keepsCore p X J C U w Q ε key _ _ s K fine h (fun _ _ _ => residues_trimmed) r hr).1)
    (fun x s K h r hr => ((keepsTurn_of keepsCore p X J C U w Q ε key _ s K fine h).1 x r hr).1) A h
theorem first_kept (fine : X.Fine C U.1 ε) : Kept U w key (routes g).low (State.first J C).1 (State.first J C).2.1 := (keepsCore p X J C U w 0 ε key _ fine).1
/-- In a state that meets the invariant, what a party has sent is named, and its rows are zero. -/
theorem kept_zero (fine : X.Fine C U.1 ε) (ok : J.Ok C) (kept : Kept U w key (routes g).low s K) {j c S} (known : s.1.2.1.known ≠ none)
    (claim : statedOf (routes g).low s K j c = some S) : (boardOf s K).Stands (sourcesOf c).1 (sourcesOf c).2 ∧ ∀ side, Zero U w key g s side j c S := by
  obtain ⟨named, sound⟩ := truth_of runRows p X J C U w ε key _ (keysIn g) s K j c S fine ok kept known claim
  refine ⟨⟨⟨named.1.1, named.1.2, le_trans ?_ ok.ledger.room.2.2.1⟩, known, fun n hn e => named.2.2 n hn (Option.map_eq_none_iff.1 e)⟩, sound⟩
  rcases c with ((_ | _) | (_ | _)) | _ <;> simp [sourcesOf, Ledger.sourcesOf]
/-- In such a state each admitted account is given and answered. -/
theorem kept_ends (fine : X.Fine C U.1 ε) (ok : J.Ok C) (kept : Kept U w key (routes g).low s K) {j l c S} (hj : j ∉ C) (hl : l ∉ C)
    (fix : O.fixed ≠ none) (known : s.1.2.1.known ≠ none) (new : O.proved j c = none) (claim : statedOf (routes g).low s K j c = some S) (admitted : Admitted C S)
    (far : Far g S) (signs : Signs b j) : Ends U w Q key g t (fun r u _ => Served r ∧ u.1 = s ∧ u.2.1 = K) (account S j l c) (s, K, O) b :=
  let ⟨_, fix⟩ := Option.ne_none_iff_exists'.1 fix
  let ⟨stands, sound⟩ := kept_zero fine ok kept known claim
  account_ends hj hl fix new stands claim admitted (sound _) far signs
theorem exists_far {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (h : 15 < residues Λ) (ν : ℕ → Λ) : ∃ z, ¬ SeedEngine.Meets ν z := by
  have := Fintype.ofSurjective _ (IsLocalRing.residue_surjective (R := Λ))
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := (range 15).image fun m => IsLocalRing.residue Λ (ν m)) (t := univ)
    (card_image_le.trans_lt (by rwa [card_range, card_univ, ← Nat.card_eq_fintype_card]))
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨z, fun ⟨m, lt, e⟩ => hx (mem_image.2 ⟨m, mem_range.2 lt, ?_⟩)⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, not_not, map_sub, sub_eq_zero] at e
  exact e.symm
end Joined
open Joined

/-- **Each admitted account of an honest party is given and answered, the account of a run among them.** Let any adversary `A` run from the first state, under fixed oracles, streams
and keys. At its end let the known streams of accounts and of words be named, let the honest party `j` have sent the values of the matter `c` and given no account on it, and let the
statement `S` on them be within the caps. Then on request `j` sends a message with a signature, and each honest holder `l` sends values on the summary. It needs coins that meet no
node, and a signer whose signatures pass. -/
theorem both_account_given {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : J.Ok C) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (t : J.Streams C)
    (b : Keys J.Y) {α : Type} (A : J.Player C α) {j l : p.Party} (hj : j ∉ C) (hl : l ∉ C) (c : J.Matter) (S : J.Statement) :
    ∀ y ∈ (run U w Q key g t A (State.first J C) b).support, let s := y.1.2.1; let K := y.1.2.2.1; let O := y.1.2.2.2
      O.fixed ≠ none → s.1.2.1.known ≠ none → O.proved j c = none → statedOf (routes g).low s K j c = some S → Admitted C S → Far g S → Signs y.2.1 j →
        ∀ z ∈ (run U w Q key g t (account S j l c) (s, K, O) y.2.1).support, Served z.1.1 := fun y hy fix known new claim admitted far signs z hz =>
  (kept_ends fine ok (ends_kept fine A (first_kept fine) y hy) hj hl fix known new claim admitted far signs z hz).1
/-- **Coins that meet no node can be met,** for all statements at once, if each check ring has more than 15 residues. All other functions stay. -/
theorem both_far_met (h : ∀ c, 15 < residues (J.Y.carrier c)) (g : Fns J C) : ∃ g' : Fns J C, mid g' = mid g ∧ keysIn g' = keysIn g ∧ routes g' = routes g ∧
    (∀ z, (∀ r d e, z ≠ .step r d e) → more g' z = more g z) ∧ ∀ S, Far g' S := by
  choose x hx using fun c => exists_far (h c) (J.Y.node c)
  refine ⟨fun | .inr (.inl (.step _ d _)) => (d, fun c => (0, x c)) | z => g z, rfl, rfl, funext fun z => ?_, fun z hz => ?_, fun S c => .inr fun _ _ _ => hx c⟩
  · rcases z with (((z | z | l | z | z) | (z | z | z | l) | z) | z) | z <;> rfl
  · cases z <;> first | rfl | exact (hz _ _ _ rfl).elim

end RobustTables.Witness
