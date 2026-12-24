import RobustTables.Proof.Batches.Over.Front.Audit

/-! # Moves ahead of the message: the taking of an item, and Commit -/
noncomputable section
namespace RobustTables.Batch.Over.Ahead
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {ε : ℝ}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}

/-- The desk of the holders changes, with more marks and the same key and lists. -/
theorem rel_desk (R : Rel X g key c υ ω (s, e) (k, G, W, V)) (D : Desk F.R) (nm : Option Item → Option (Named F.R))
    (hk : D.book.key = s.held.desk.book.key) (hd : D.book.keyed = s.held.desk.book.keyed) (made : D.book.made = Set.univ)
    (lists : D.book.lists = s.held.desk.book.lists) (more : ∀ j y, s.held.desk.book.mark j y ≠ none → D.book.mark j y ≠ none)
    (named : ∀ y n, nm y = some n → G.names y = some n)
    (marks : ∀ j y, D.book.mark j y ≠ none → (y ∈ s.has j ∧ nm none = G.names none ∧ nm (some y) = G.names (some y)) ∧
      ∀ a, y = .attempt a → s.front.stage j (Y.batch y) = .passed ∨ s.held.desk.book.mark j y ≠ none) :
    Rel X g key c υ ω ({ s with held := { s.held with desk := D } }, e)
      (k, G, { s.held with desk := { D with book := { D.book with made := W.desk.book.made }, named := nm } }, V) := by
  refine ⟨R.linked, R.sim, R.sound, R.twin, { R.copied with keyed := ?_, key := R.copied.key.trans hk.symm },
    { R.noted with runs := fun j m rid o h => ?_ }, { R.stocked with }, { R.fronts with dealer := ?_, has := fun j y h => ?_ },
    ⟨rfl, made, R.desks.shifts, named, fun j y h => (marks j y h).1, fun j n o h => ?_⟩⟩
  · exact hd ▸ R.copied.keyed
  · exact hk ▸ R.noted.runs j m rid o h
  · exact hk ▸ hd ▸ R.fronts.dealer
  · obtain ⟨a, b, c₁, c₂, n, hn, m, r⟩ := R.fronts.has j y h
    exact ⟨a, hk ▸ b, c₁, c₂, n, hn, m, fun u hu => ⟨fun h => (r u hu).1 (h.elim .inl fun h => (marks j y h).2 u hu), (r u hu).2⟩⟩
  · obtain ⟨a, b, c₁, d⟩ := R.desks.lists j n o (h.imp_left fun h => lists ▸ h)
    exact ⟨a, more _ _ b, fun y hy => more _ _ (c₁ y hy), d⟩

/-! ## The taking of an item -/
/-- The book after a party takes an item. -/
def taken (C : Finset p.Party) (B : Book p) (j : p.Party) (y : Item) : Book p := if j ∈ p.preparers \ C ∧ y ∈ B.made ∧ B.mark j y = none then
  B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) else B
theorem step_hold (o : Ora Y) (D : Finset p.Party) (j y named) (W : Y.firm.Held) (V) (h : W.desk.book.key ≠ none) :
    fixed o (lift (step C D N key (.call (.hold j y) named) (W, V))) =
      .pure (((), none), { W with desk := (W.desk.note named (taken C W.desk.book j y) (.hold j y) ()).1 }, V) := by
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h
  have b : booked C N key D (.hold j y) (W.desk, V) = pure (((), taken C W.desk.book j y), V) := by
    rw [booked]; unfold Book.step; rw [hk]; rfl
  rw [step, if_pos ⟨trivial, trivial⟩, b]
  refine congrArg (fun z => PMF.pure (((), none), z, V)) ?_
  simp [Core.note, Desk.note]
theorem taken_mark (B : Book p) (j y l z) : (taken C B j y).mark l z ≠ none ↔ B.mark l z ≠ none ∨ (l = j ∧ z = y ∧ j ∈ p.preparers \ C ∧ y ∈ B.made) := by
  unfold taken
  split_ifs with h
  · by_cases a : l = j
    · subst a
      by_cases b : z = y
      · subst b; simp [Book.setMarks, h]
      · simp [Book.setMarks, b]
    · simp [Book.setMarks, a]
  · refine ⟨.inl, fun u => u.elim id ?_⟩
    rintro ⟨rfl, rfl, a, b⟩ d
    exact h ⟨a, b, d⟩
theorem has_made (R : Rel X g key c υ ω (s, e) (k, G, W, V)) {j y} (h : y ∈ s.has j) : y ∈ W.desk.book.made := by
  obtain ⟨rid, o, r, a, ha, -⟩ := R.noted.has j y h
  exact (R.stocked.made y).2 ⟨rid, o.crew, a, R.stocked.recorded rid o r, ha⟩
theorem agree_hold (j y) : Agree X N g key c υ ω (.move (.hold j y)) := agree_pure trivial fun s e k G W V R => by
  rw [moved, Copy.moved, show k.home.has = s.has from R.copied.has]
  by_cases h : s.front.MayHold j y ∧ y ∈ s.has j
  · obtain ⟨hj, hk, -, -, n, hn, -⟩ := R.fronts.has j y h.2
    have hk : s.held.desk.book.key ≠ none := hk
    obtain ⟨n₀, hn₀, -⟩ := R.fronts.dealer.1 (by_contra fun u => hk (R.fronts.dealer.2.1 u).2)
    have hn : G.names (some y) = some n := hn
    have hn₀ : G.names none = some n₀ := hn₀
    have md := has_made R h.2
    have all : s.held.desk.book.made = Set.univ := R.desks.all
    let B := taken C s.held.desk.book j y
    let nm : Option Item → Option (Named F.R) := fun u =>
      if B.mark j y ≠ none ∧ (u = none ∨ u = some y) then some ((W.desk.named u).getD (G.at' u)) else W.desk.named u
    have hit (u) (m) (hu : G.names u = some m) : some ((W.desk.named u).getD (G.at' u)) = G.names u := by
      cases w : W.desk.named u with
      | none => rw [Option.getD_none, at_of hu, hu]
      | some z => exact (R.desks.named u z w).symm
    have eq (u) (hu : W.desk.named u = G.names u) : nm u = G.names u := by
      simp only [nm]
      split_ifs with d
      · rcases d.2 with rfl | rfl
        exacts [hit _ _ hn₀, hit _ _ hn]
      · exact hu
    refine ⟨some (), _, k, _, ?_, ?_, rel_desk R { s.held.desk with book := B, named := fun _ => none } nm ?_ ?_ ?_ ?_
      (fun l z u => (taken_mark ..).2 (.inl u)) (fun u m hu => ?_) fun l z u => ?_⟩
    · rw [if_pos h, runL_map, stepped, runL_map, runL_party, step_hold _ _ _ _ _ _ _ (by exact hk), PMF.pure_map, PMF.pure_map, PMF.pure_map]
      rfl
    · have W₀ : W = _ := R.desks.held
      have tk : taken C W.desk.book j y = { B with made := W.desk.book.made } := by
        have mk : W.desk.book.mark = s.held.desk.book.mark := by rw [W₀]
        simp only [B, taken, md, all, mk, Set.mem_univ]
        split_ifs
        · rw [W₀]; rfl
        · rw [W₀]
      rw [if_pos h.2, runR_map, runR_relay, Firm.move, if_pos ((mayHold_iff R j y).2 h.1), fixed_map, step_hold _ _ _ _ _ _ _ (by rw [W₀]; exact hk),
        PMF.pure_map, PMF.pure_map, tk]
      refine congrArg (fun z => PMF.pure ((some (), k), G, z, V)) ?_
      conv_lhs => rw [W₀]
      rfl
    · simp only [B, taken]; split_ifs <;> rfl
    · simp only [B, taken]; split_ifs <;> rfl
    · simp only [B, taken]; split_ifs <;> exact all
    · simp only [B, taken]; split_ifs <;> rfl
    · simp only [nm] at hu
      split_ifs at hu with d
      · rcases d.2 with rfl | rfl
        exacts [(hit _ _ hn₀).symm.trans hu, (hit _ _ hn).symm.trans hu]
      · exact R.desks.named u m hu
    · rcases (taken_mark ..).1 u with d | ⟨rfl, rfl, -⟩
      · obtain ⟨a, b, f⟩ := R.desks.marks l z d
        exact ⟨⟨a, eq _ b, eq _ f⟩, fun _ _ => .inr d⟩
      · refine ⟨⟨h.2, (if_pos ⟨u, .inl rfl⟩).trans (hit _ _ hn₀), (if_pos ⟨u, .inr rfl⟩).trans (hit _ _ hn)⟩, ?_⟩
        rintro a rfl
        exact .inl h.1.1
  · refine ⟨some (), s, k, (G, W, V), by rw [if_neg h]; rfl, ?_, R⟩
    split_ifs with d
    · rw [runR_map, runR_relay, Firm.move, if_neg fun u => h ⟨(mayHold_iff R j y).1 u, d⟩, fixed_pure, PMF.pure_map]
    · rfl

/-! ## Commit -/
/-- The book after a Commit. -/
def counted (B : Book p) (a : Name) : Book p := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
theorem booked_commit (o : Ora Y) (D : Finset p.Party) (a sp) (W : Desk F.R) (V) (h : W.book.key ≠ none) (md : .attempt a ∈ W.book.made) (sm : sp.Sums C a) :
    ∃ r, fixed o (lift (lift (booked C N key D (.commit a sp) (W, V)))) =
      .pure ((r, if a ∈ W.book.committed ∨ W.book.tries < N then counted W.book a else W.book), V) := by
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 h
  rw [booked]; unfold Book.step; rw [hk]
  simp only [Book.act, md, sm, true_and, and_true, counted]
  by_cases a₁ : a ∈ W.book.committed
  · simp only [a₁, not_true, false_and, if_false, true_or, if_true]; exact ⟨none, rfl⟩
  · by_cases a₂ : W.book.tries < N
    · simp only [a₁, a₂, not_false_eq_true, and_self, if_true, or_true, if_false]; exact ⟨some 0, rfl⟩
    · simp only [a₁, a₂, and_false, if_false, or_self]; exact ⟨none, rfl⟩
theorem agree_commit (J : Joined Y E X ε) (j a) : Agree X N g key c υ ω (.move (.commit j a)) := agree_pure trivial fun s e k G W V R => by
  have W₀ : W = _ := R.desks.held
  have wt : W.desk.Waits j a ↔ s.held.desk.Waits j a := by rw [W₀]; rfl
  have cm : W.desk.book.committed = s.held.desk.book.committed := by rw [W₀]
  have tr : W.desk.book.tries = s.held.desk.book.tries := by rw [W₀]
  rw [moved, Copy.moved, runR_map, runR_relay, Firm.move, runL_pure]
  by_cases h : s.front.MayHold j (.attempt a) ∧ s.held.desk.Waits j a
  swap
  · refine ⟨some none, s, k, (G, W, V), by rw [if_neg fun u => h ⟨u.1, u.2.1⟩], ?_, R⟩
    rw [if_neg fun u => h ⟨(mayHold_iff R j _).1 u.1, wt.1 u.2⟩, fixed_pure, PMF.pure_map]; rfl
  have hs : .attempt a ∈ s.has j := (R.desks.marks j _ (by rw [show s.held.desk.book.mark j _ = _ from h.2.1]; nofun)).1
  obtain ⟨-, hk, -, -, n, hn, -, r⟩ := R.fronts.has j _ hs
  have hk : s.held.desk.book.key ≠ none := hk
  obtain ⟨z, bk⟩ := booked_commit (C := C) (N := N) (key := key) g.right C'.1 a ((W.desk.at' (some (.attempt a))).split C'.1 a) W.desk V (by rw [W₀]; exact hk)
    (has_made R hs) (Run.Late.split_sums J.fine.ok.profile J.fine.ok.rings J.fine.sub J.fine.card _ a)
  rw [if_pos (show G.MayHold j (.attempt a) ∧ W.desk.Waits j a from ⟨(mayHold_iff R j _).2 h.1, wt.2 h.2⟩), fixed_bind, bk, PMF.pure_bind, cm, tr]
  by_cases d : a ∈ s.held.desk.book.committed ∨ s.held.desk.book.tries < N
  swap
  · refine ⟨some none, s, k, (G, W, V), by rw [if_neg fun u => d u.2.2], ?_, R⟩
    rw [if_neg d]
    dsimp only
    rw [if_neg (by rw [cm]; exact fun u => d (.inl u)), fixed_pure, PMF.pure_map]; rfl
  let B := counted s.held.desk.book a
  have mk : B.mark = s.held.desk.book.mark := by simp only [B, counted]; split_ifs <;> rfl
  have R' := rel_desk R { s.held.desk with book := B, committed := insert (j, a) s.held.desk.committed } W.desk.named
    (by simp only [B, counted]; split_ifs <;> rfl) (by simp only [B, counted]; split_ifs <;> rfl)
    (by simp only [B, counted]; split_ifs <;> exact R.desks.all) (by simp only [B, counted]; split_ifs <;> rfl)
    (fun l z u => mk ▸ u) R.desks.named fun l z u => ⟨R.desks.marks l z (mk ▸ u), fun _ _ => .inr (mk ▸ u)⟩
  have ct : counted W.desk.book a = { B with made := W.desk.book.made } := by
    simp only [B, counted, cm]
    split_ifs
    · rw [W₀]
    · rw [W₀]
  have inn : a ∈ (counted W.desk.book a).committed := by
    simp only [counted]; split_ifs with u
    exacts [u, Set.mem_insert ..]
  have desk : ({ W with desk := { W.desk with book := counted W.desk.book a, committed := insert (j, a) W.desk.committed } } : Y.firm.Held) =
      { s.held with desk := { ({ s.held.desk with book := B, committed := insert (j, a) s.held.desk.committed } : Desk F.R) with
        book := { B with made := W.desk.book.made }, named := W.desk.named } } := by
    rw [ct]
    conv_lhs => rw [W₀]
  rw [if_pos d, if_pos ⟨h.1, h.2, d⟩]
  dsimp only
  rw [if_pos inn, fixed_pure, PMF.pure_map, desk]
  by_cases m : j ∈ members a
  · have f₁ : s.front.formed j a = G.formed j a := ((r a rfl).2 m).1
    refine ⟨some (some (some (s.front.formed j a))), _, _, _, by rw [if_pos m]; rfl, by rw [if_pos m, ← f₁]; rfl, rel_opens R' j a⟩
  · exact ⟨some (some none), _, _, _, by rw [if_neg m]; rfl, by rw [if_neg m]; rfl, R'⟩

end RobustTables.Batch.Over.Ahead

namespace RobustTables.Batch.Over
open Ahead
theorem simFront : SimFront := fun _ _ _ _ _ _ _ _ _ J g key c υ ω x sh h => by
  cases x <;> try exact h.elim
  rename_i x
  cases x with
  | ask z => exact agree_ask sh z
  | keys a => exact agree_keys sh a
  | hold j y => exact agree_hold j y
  | commit j a => exact agree_commit J j a
  | audit j a => exact agree_audit J sh j a
  | sums j a t => exact agree_sums J sh j a t
  | single j a => exact agree_single sh j a
  | dismiss j b => exact agree_dismiss j b
  | pass => exact h.elim
  | late => exact h.elim
  | _ => exact agree_gone id
end RobustTables.Batch.Over
