import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.Keeps
import RobustTables.Proof.Sworn.Follows
import RobustTables.Proof.Run.Points
import RobustTables.Proof.Run.Note

/-! # A move of the holders keeps the invariant beside the run -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Keeping
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {a : All X} {s s' : J.Inside C} {K : Records J}

/-- Names, made nonces, the known streams and the offers stay. -/
structure Grew (s s' : J.Inside C) : Prop where
  names : ∀ y m, s.1.1.1.names y = some m → s'.1.1.1.names y = some m
  nonces : ∀ n, .attempt n ∈ s.1.1.2.1.desk.book.made → s'.1.1.2.2.nonces n = s.1.1.2.2.nonces n
  known : s.1.2.1.known ≠ none → s'.1.2.1.known = s.1.2.1.known
  offers : ∀ b, s.1.2.1.offers b ≠ none → s'.1.2.1.offers b = s.1.2.1.offers b
theorem Grew.named (h : Grew s s') {y} (e : s.1.1.1.names y ≠ none) : s'.1.1.1.names y = s.1.1.1.names y := by
  obtain ⟨m, u⟩ := Option.ne_none_iff_exists'.1 e
  rw [h.names y m u, u]
theorem mem_ground {b G} : G ∈ groundOf key s b ↔ ∃ k o, s.1.2.1.known = some k ∧ s.1.2.1.offers b = some o ∧
    G = ⟨Course.trueUnder key s.1.1.2.2, k, o.1, o.2, fun n => s.1.1.1.at' (some (.attempt n))⟩ := by
  simp only [groundOf, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨k, e, o, u, v⟩ => ⟨k, o, e, u, v.symm⟩, fun ⟨k, o, e, u, v⟩ => ⟨k, e, o, u, v.symm⟩⟩
/-- The messages and entries of a batch that stands do not change. -/
theorem ground_stays (k : Kept U w key a s K) (h : Grew s s') {b G} (e : G ∈ groundOf key s b) : ∃ G' ∈ groundOf key s' b,
    ∀ j (u : J.R.Sight), u.sending C U.1 G' b j = u.sending C U.1 G b j ∧ u.entering C G' b j U = u.entering C G b j U := by
  obtain ⟨n, o, e₁, e₂, rfl⟩ := mem_ground.1 e
  have c₁ : s.1.2.1.known ≠ none := e₁.trans_ne nofun
  have c₂ : s.1.2.1.offers b ≠ none := e₂.trans_ne nofun
  refine ⟨_, mem_ground.2 ⟨n, o, (h.known c₁).trans e₁, (h.offers b c₂).trans e₂, rfl⟩, fun j u => ?_⟩
  have rd : Run.Reads J.R C U := by apply Run.reads
  refine rd _ _ b j u (fun i hi => ?_) rfl rfl rfl rfl
  have d := (k.offers b c₂).2 i hi
  have v := h.nonces i (k.run.named _ d)
  simp only [Course.trueUnder, v, Front.at', h.named d, and_self]
theorem entry_congr {G G' : J.R.Ground} {b j} {u : J.R.Sight} (e : u.entering C G' b j U = u.entering C G b j U) :
    entryOf U w G' b j u = entryOf U w G b j u := by rw [entryOf, entryOf, e]
/-- What the records say of messages and entries stays true. -/
theorem said_stays (k : Kept U w key a s K) (h : Grew s s') {j b} {r : J.Record} (e : ∃ G ∈ groundOf key s b,
    (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = entryOf U w G b j r.now ()) :
    ∃ G ∈ groundOf key s' b, (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = entryOf U w G b j r.now () := by
  obtain ⟨G, e, c, d⟩ := e
  obtain ⟨G', e', same⟩ := ground_stays k h e
  exact ⟨G', e', fun y hy => by rw [(same j y.1).1]; exact c y hy, fun x hx => by rw [entry_congr (same j r.now).2]; exact d x hx⟩
/-- The invariant after a change that leaves the runs and the seats. -/
theorem kept_of (k : Kept U w key a s K) (h : Grew s s') (old : Sworn.Kept C U.1 key a s'.1.1) (run : Run.Kept C key s'.1.1)
    (slots : ∀ n m, s'.1.1.1.names (some (.attempt n)) = some m → m.slot = J.R.slotOf n)
    (offers : ∀ b, s'.1.2.1.offers b ≠ none → s.1.2.1.offers b ≠ none ∨
      s'.1.2.1.known ≠ none ∧ ∀ n ∈ X.attempts b, s'.1.1.1.names (some (.attempt n)) ≠ none)
    (runs : s'.1.2.1.runs = s.1.2.1.runs) (seats : s'.2.1.seat = s.2.1.seat) : Kept U w key a s' K where
  old := old
  run := run
  slots := slots
  offers b e := (offers b e).elim (fun c => let ⟨d₁, d₂⟩ := k.offers b c
    ⟨(h.known d₁).trans_ne d₁, fun n hn => (h.named (d₂ n hn)).trans_ne (d₂ n hn)⟩) id
  seats j b u e := by
    rw [runs] at e
    obtain ⟨G, c, x, d₁, d₂⟩ := k.seats j b u e
    obtain ⟨G', c', same⟩ := ground_stays k h c
    exact ⟨G', c', x, by rw [seats]; exact d₁, d₂.trans (entry_congr (same j u).2).symm⟩
  records j b r e := by
    obtain ⟨c₁, c₂, c₃, c₄⟩ := k.records j b r e
    exact ⟨c₁, (h.named c₂).trans_ne c₂, by rw [runs]; exact c₃, said_stays k h c₄⟩
/-- Named sources and runs keep their wires. -/
theorem stays_of (h : Grew s s') (old : Sworn.Stays key a s.1.1 s'.1.1) : Stays w key a s s' := fun src runs ⟨n₁, n₂, n₃⟩ => by
  obtain ⟨c, d⟩ := old src n₁
  refine ⟨⟨c, (h.known n₂).trans_ne n₂, fun b hb => (h.offers b (n₃ b hb)).trans_ne (n₃ b hb)⟩, fun t side => ?_⟩
  have e : (fun b => if b ∈ runs then s'.1.2.1.offers b else none) = fun b => if b ∈ runs then s.1.2.1.offers b else none :=
    funext fun b => if_ctx_congr Iff.rfl (fun hb => h.offers b (n₃ b hb)) fun _ => rfl
  simp only [worldOf, d t side, h.known n₂, e]
/-- A new name of an attempt comes from the move that names it. -/
theorem named_by (x : X.Move) (z : X.State) {r} (hr : r ∈ (fixed a (Firm.move C U.1 Q key x z)).support) {y m} (e : r.2.1.names y = some m) :
    z.1.names y = some m ∨ ∃ n, x = .name y m n := by
  obtain ⟨F, W, V⟩ := z
  by_cases c : ∃ y m n, x = .name y m n
  · obtain ⟨y', m', n, rfl⟩ := c
    rw [Pairs.mem_pure.1 hr] at e
    simp only [Front.note] at e
    split_ifs at e
    · by_cases d : y = y'
      · subst d
        simp only [update_self, Option.some.injEq] at e
        exact .inr ⟨n, by rw [e]⟩
      · exact .inl ((update_of_ne d ..).symm.trans e)
    · exact .inl e
  · exact .inl ((congrFun (Sworn.Following.mem_fixed a (Sworn.Following.whole_move x (fun y m n u => c ⟨y, m, n, u⟩) F W V) r hr).1.1 y).symm.trans e)
end Keeping
open Keeping

theorem keepsCore : KeepsCore := fun p X J _ _ C U w Q ε key a fine => by
  obtain ⟨k₁, k₂⟩ := Sworn.keeps p X C U.1 Q ε key a fine
  obtain ⟨n₁, n₂⟩ := Run.noted X C Unit (byFun a) U.1 Q key
  refine ⟨⟨k₁, n₁, nofun, fun b e => (e rfl).elim, nofun, nofun⟩, fun x s K broken k hx r hr => ?_⟩
  obtain ⟨o₁, o₂⟩ := k₂ x s.1.1 k.old (fun y m n e => (hx y m n e).1) r hr
  obtain ⟨r₁, r₂, -⟩ := n₂ x s.1.1 () k.run (r, ()) (by rw [Sworn.law_byFun]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  have g : Grew s ((r.2, s.1.2.1, broken), s.2) := ⟨r₂.names, r₂.nonces, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨kept_of k g o₁ r₁ (fun n m e => ?_) (fun b e => .inl e) rfl rfl, stays_of g o₂⟩
  rcases named_by x s.1.1 hr e with c | ⟨i, c⟩
  exacts [k.slots n m c, (hx _ _ _ c).2 n rfl]

end RobustTables.Knitting
