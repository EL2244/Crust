import Refine.SeedEngineFirm.Proof.Dispute.Marks
import Refine.SeedEngineFirm.Proof.Claiming.Lengths
/-! # Each step names holders alone -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {v : View R} {W : Walk R}

/-- A question is that of the new state, and any other step is bounded. -/
def Good (P : Plan) (y : Out R) : Prop := match y.1 with
  | .ask U q => y.2.asked = U ∧ q = y.2.ask.encode
  | x => x.Within P
theorem names_le {U : ℕ} (h : U < 2 ^ 32) (bad : ℕ → Prop) : names U bad ≤ U := by
  conv_rhs => rw [← names_all U h, ← List.zipIdx_map_fst 0 (listed U), List.map_map]
  exact (List.filter_sublist.map _).sum_le_sum (by simp)
theorem signer_lt {n : ℕ} {l : List Entry} (h : ∀ e ∈ l, e.by' < n) : signerSet l < 2 ^ n := by
  have : ∀ U, U < 2 ^ n → l.foldl (fun U e => U ||| 2 ^ e.by') U < 2 ^ n := by
    induction l with
    | nil => exact fun _ k => k
    | cons a l ih => exact fun U k => ih (fun e m => h e (.tail _ m)) _ (Nat.or_lt_two_pow k (Nat.pow_lt_pow_right (by omega) (h a (.head _))))
  exact this _ (Nat.two_pow_pos _)
theorem le_len (k x : ℕ) : (le k x).length = k := by simp [le]
theorem Good.within {y : Out R} (h : Good v.P y) (ok : y.2.Ok C v) (hp : preparers v.P < 2 ^ v.P.terms.n.val) : y.1.Within v.P := by
  unfold Good at h
  split at h
  · next U q e =>
    rw [e]
    exact ⟨h.1 ▸ ok.ask.2.2 ▸ Nat.and_le_right.trans_lt hp, by simp [h.2, Ask.encode, List.length_flatMap, le_len, ok.ask.2.1]⟩
  · exact h
variable (hn : v.P.terms.n.val ≤ 31)
theorem good_put (U kind n w) : Good v.P (put W U kind n w) := ⟨rfl, rfl⟩
theorem good_order : Good v.P (stop W .order) := trivial
theorem good_naming {U k} (h : U < 2 ^ v.P.terms.n.val) (hk : Good v.P k) : Good v.P (naming W U k) := by
  unfold naming; split; exacts [hk, h]
include hn in
theorem names_lt {U : ℕ} (h : U < 2 ^ v.P.terms.n.val) (bad) : names U bad < 2 ^ v.P.terms.n.val :=
  (names_le (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) bad).trans_lt h
theorem good_elim {α : Type} {o : Option α} {a : Out R} {f : α → Out R} (ha : Good v.P a) (hf : ∀ x ∈ o, Good v.P (f x)) : Good v.P (o.elim a f) := by
  cases o; exacts [ha, hf _ rfl]
variable (hp : preparers v.P < 2 ^ v.P.terms.n.val)
include hn hp
theorem good_cut (k a b y) : Good v.P (cut C v W k a b y) := good_elim good_order fun S _ => by
  dsimp only; split; exacts [names_lt hn hp _, good_put ..]
theorem good_descend (a) {y} (h : ByRank v.P y) : Good v.P (descend C v W a y) := by
  unfold descend
  split
  · exact h
  · dsimp only
    split
    · exact (List.length_map _).trans h
    · split; exacts [h, good_cut hn hp ..]
omit hn hp in
theorem good_rows (a b y) : Good v.P (onRows v W a b y) := by
  unfold onRows; split; exact good_order; split <;> exact good_put ..
omit hn hp in
theorem good_key (p i B two a b) : Good v.P (toKey v W p i B two a b) := good_elim good_order fun _ _ => good_put ..
omit hp in
theorem good_reading (ha : W.asked < 2 ^ v.P.terms.n.val) (y forms) {k} (hk : ∀ c : List (List R), c.length = y.length → Good v.P (k c)) :
    Good v.P (reading C W y forms k) := good_naming (names_lt hn ha _) (hk _ (List.length_map _))
variable (ha : W.asked < 2 ^ v.P.terms.n.val) {y : List Bytes}
include ha
theorem good_start (hy : ByRank v.P y) (entry) : Good v.P (start C v W entry y) := by
  refine good_reading hn ha _ _ fun c hc => good_naming (names_lt hn hp _) ?_
  have col : ∀ k, ByRank v.P (column c k) := fun k => (column_length c k).trans (hc.trans hy)
  split
  · exact col 0
  refine good_elim good_order fun i _ => ?_
  split
  · exact good_descend hn hp _ (col _)
  · split; exact good_put ..
    split; exacts [good_put .., good_rows ..]
theorem good_levels (hy : ByRank v.P y) (left parts) : Good v.P (onLevelsOf C v W left parts y) := by
  refine good_reading hn ha _ _ fun c hc => good_naming (names_lt hn hp _) ?_
  dsimp only
  split
  · exact good_cut hn hp ..
  split
  · exact good_put ..
  split
  · exact good_rows ..
  · split; exacts [good_put .., good_descend hn hp _ ((column_length c _).trans (hc.trans hy))]
theorem good_parts (before) (hy : W.ask.kind ≠ 3 → W.ask.kind ≠ 7 → ByRank v.P y) : Good v.P (onParts C v W before y) := by
  refine good_reading hn ha _ _ fun c hc => good_naming (names_lt hn ha _) ?_
  split
  · exact good_elim good_order fun _ _ => good_rows ..
  split
  · exact good_elim good_order fun _ _ => by split; exacts [good_key .., good_put ..]
  split
  · exact good_elim good_order fun _ _ => good_descend hn hp _ ((column_length c _).trans (hc.trans (hy ‹_› ‹_›)))
  · exact good_elim good_order fun _ _ => good_put ..
theorem good_row (hy : ByRank v.P y) (ho : ∀ F ∈ v.P.firm, ∀ a ∈ F.owners.val, a.2.val < v.P.terms.n.val) (term before) :
    Good v.P (onRow C v W term before y) := by
  refine good_reading hn ha _ _ fun c hc => good_naming (names_lt hn hp _) ?_
  split
  · exact good_descend hn hp _ ((column_length c _).trans (hc.trans hy))
  refine good_naming ?_ (by split; split; exacts [good_put .., good_order, good_order])
  cases e : (v.P.firm.elim [] (·.owners.val)).find? (·.1.val = W.ask.n[0]!) with
  | none => exact Nat.two_pow_pos _
  | some a =>
    have m := List.mem_of_find?_eq_some e
    cases f : v.P.firm with
    | none => simp [f] at m
    | some F => exact Nat.pow_lt_pow_right (by omega) (ho F f a (by simpa [f] using m))
omit hp in
theorem good_pads (log terms) : Good v.P (onPadsOf C v W log terms y) := good_elim good_order fun c _ => by
  refine good_naming (names_lt hn ha _) ?_
  extract_lets parts mine claims first
  split
  · exact good_elim good_order fun _ _ => good_put ..
  · exact good_elim good_order fun _ _ => good_key ..
omit ha in
theorem good_ties (log gap) : Good v.P (onTiesOf C v W log gap y) := by
  refine good_naming (names_lt hn hp _) ?_
  dsimp only
  split
  · exact good_cut hn hp ..
  split
  · exact good_put ..
  · exact good_naming (names_lt hn (Nat.sub_lt (Nat.two_pow_pos _) one_pos) _) good_order
omit hp in
theorem good_sworn {board setup} {q : Site} (hq : (spotBytes q).length = 147 ∧ Bounded q) (h2 : (members W.asked).card = 2) (a b) :
    Good v.P (onSworn W board setup q a b y) := by
  unfold onSworn naming
  dsimp only
  split
  swap; · exact names_lt hn ha _
  next z =>
  have l : (listed W.asked).length = 2 := (listed_length _).trans h2
  obtain ⟨-, -, -, a1, a2⟩ := not_not.1 fun k => names_pos (j := 0) (by omega) k z
  obtain ⟨-, -, -, b1, b2⟩ := not_not.1 fun k => names_pos (j := 1) (by omega) k z
  have s1 := SeedEngineFirm.Proof.signs_length a2
  have s2 := SeedEngineFirm.Proof.signs_length b2
  have : valueBytes q ≤ 2000 := by
    have c : q.count ≤ 512 := hq.2.2.2.1.trans (by split <;> omega)
    have w : valueBits q ≤ 23 := by unfold valueBits; cases q.kind <;> simp [classNo]
    have := Nat.mul_le_mul c w
    unfold valueBytes; omega
  show (requestOf ..).length < _
  simp only [if_true, one_ne_zero, if_false] at a1 b1 s1 s2
  simp only [requestOf, Entry.bytes, List.length_append, hq.1, le_len, a1, b1, s1, s2]
  omega
omit hp ha in
theorem good_point {setup q a b U answers} (hU : U < 2 ^ v.P.terms.n.val) (h : a.by' < v.P.terms.n.val ∧ b.by' < v.P.terms.n.val) :
    Good v.P (stop W (onKey v setup q a b U answers)) := by
  have n := names_lt hn hU
  unfold onKey
  dsimp only
  split
  · next S e =>
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 e
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ((Nat.sub_le ..).trans_lt (n _)) ?_) (n _)
    exact signer_lt fun e m => by rcases List.mem_pair.1 (List.mem_filter.1 m).1 with rfl | rfl; exacts [h.1, h.2]
  · split; exact n _
    split; exacts [n _, trivial]

omit hn hp ha in
theorem take_within {len} (F : Facts v.toSeen len) {a log board setup U answers} (hw : IsWalk C a v W) (ok : W.Ok C v)
    (ok' : (take C v W log board setup U answers).2.Ok C v) : (take C v W log board setup U answers).1.Within v.P := by
  have hn := F.plan.2.2.1.1.2.2.1
  have hp := F.plan.2.2.1.2.2.2.1
  have ha : W.asked < 2 ^ v.P.terms.n.val := ok.ask.2.2 ▸ Nat.and_le_right.trans_lt hp
  refine Good.within ?_ ok' hp
  have w := ok.wait
  have iw := hw.2.2.2.2.2.2
  unfold take
  dsimp only at w ⊢
  split
  · exact good_order
  next k =>
  have lu : answers.length = (members U).card := by by_contra c; exact k (.inl c)
  have hU : U < 2 ^ v.P.terms.n.val := by by_contra c; exact k (.inr (not_lt.1 c))
  split
  · next e => rw [e] at w; exact good_point hn hU w.2
  split
  · exact good_order
  next eU =>
  split
  · exact names_lt hn hU _
  next nn =>
  have ly : answers.reduceOption.length = (members W.asked).card := by
    rw [List.reduceOption_length_eq_iff.2 fun x m => by cases x; exacts [absurd m nn, rfl], lu, not_not.1 eU]
  have all : W.asked = preparers v.P → ByRank v.P answers.reduceOption := fun e => by rw [ByRank, ← e]; exact ly
  split <;> rename_i e <;> (try rw [e] at w iw)
  · exact good_start hn hp ha (all w) _
  · exact good_levels hn hp ha (all w.1) ..
  · exact good_parts hn hp ha _ fun k3 k7 => all (w.resolve_right fun c => c.elim (k3 ·.1) (k7 ·.1)).2.1
  · exact good_row hn hp ha (all w.1) F.owners ..
  · exact good_row hn hp ha (all w.1) F.owners ..
  · exact good_pads hn ha ..
  · exact good_ties hn hp ..
  · refine good_sworn hn ha ⟨?_, w.2.1⟩ w.1 ..
    cases hs : a.wait <;> rw [hs] at iw <;> simp only [IsWait] at iw
    rw [← iw.1]; simp [spotBytes, siteIn, bytes, le_len]
  · exact good_order
omit hn hp ha in
theorem begin_within {len} (F : Facts v.toSeen len) : (begin C v).1.Within v.P :=
  ⟨F.plan.2.2.1.2.2.2.1, by simp [Ask.encode, le_len]⟩

end Refine.SeedEngineFirm.Dispute
