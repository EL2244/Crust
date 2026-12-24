import Refine.Yedoma.Proof.Keygen.FollowPure
import Refine.SeedEngine.Proof.Roots.Digits
import Refine.Mldsa.Proof.Exact
/-! # The work of a holder in each round follows its steps -/
namespace Refine.Yedoma.Proof.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Keygen Deal
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64)
open Common (q Fq)
set_option linter.unusedSectionVars false
variable [X : Engine]

section Calls
variable {σ α β : Type} {s : σ}
theorem run_reads {f : σ → Result β} {g : β → Option α} {r : α × σ} :
    reads f g s = some r ↔ ∃ b, f s = ok b ∧ g b = some r.1 ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  simp [reads, Option.bind_eq_some_iff, returns_eq_some, eq_comm (a := s)]
theorem run_changes {p : Prop} {f : σ → Result σ} {r : Unit × σ} : changes p f s = some r ↔ p ∧ f s = ok r.2 := by
  unfold changes; split <;> simp [*, returns_eq_some, Prod.ext_iff]
theorem run_answers {p : Prop} {f : σ → Result (α × σ)} {r : α × σ} : answers p f s = some r ↔ p ∧ f s = ok r := by
  unfold answers; split <;> simp [*, returns_eq_some]
theorem run_lift {o : Option α} {r : α × σ} : (liftM o : Does σ α) s = some r ↔ o = some r.1 ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  cases o <;> simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, eq_comm (a := s)]
end Calls
/-- A step that leaves the state as it is. -/
def Still {σ α : Type} (x : Does σ α) : Prop := ∀ s a, x s = some a → a.2 = s
section Still
variable {σ α β γ : Type}
theorem Still.pure (a : α) : Still (pure a : Does σ α) := fun _ _ h => by cases h; rfl
theorem Still.bind {x : Does σ α} {f : α → Does σ β} (hx : Still x) (hf : ∀ a, Still (f a)) : Still (x >>= f) := fun s _ h => by
  obtain ⟨a, t, e, h⟩ := run_bind.1 h
  exact (hf a t _ h).trans (hx s _ e)
theorem Still.map {x : Does σ α} {f : α → β} (hx : Still x) : Still (f <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun _ => .pure _
theorem Still.need (p : Prop) : Still (need p : Does σ Unit) := fun _ _ h => by rw [(run_need.1 h).2]
theorem Still.entry (l : List α) (i : ℕ) : Still (entry l i : Does σ α) := fun _ _ h => by obtain ⟨_, e⟩ := run_entry.1 h; rw [e]
theorem Still.reads (f : σ → Result β) (g : β → Option α) : Still (reads f g) := fun _ _ h => by
  obtain ⟨_, _, _, e⟩ := run_reads.1 h; exact e
theorem Still.mapM {g : γ → Does σ β} (h : ∀ c, Still (g c)) : ∀ l : List γ, Still (l.mapM g)
  | [] => .pure _
  | c :: l => by rw [List.mapM_cons]; exact (h c).bind fun _ => (Still.mapM h l).bind fun _ => .pure _
end Still
theorem mixed_still (D : Dealing) (L : Lines) : Still (D.mixed L) := by
  refine .bind (.mapM (fun w => ?_) _) fun _ => .bind (.need _) fun _ => .pure _
  refine .bind (.entry _ _) fun _ => .bind (.need _) fun _ => .map (.mapM (fun x => ?_) _)
  refine .bind (.entry _ _) fun e => .bind ?_ fun _ => .bind (.need _) fun _ => .pure _
  cases e.source
  · exact .pure _
  · exact .reads _ _
theorem under_some {m l} {s : Slice U32} (h : someUnder m s = some l) :
    nats s.val = l ∧ s.val.length < lanes ∧ ∀ x ∈ s.val, x.val < m := by
  unfold someUnder at h; split at h <;> simp_all
theorem residues_run {m w l} {r r' : X.Run} (h : Play.residues m w r = some (l, r')) :
    r' = r ∧ ∃ s, yedoma.seed_engine.run.Run.residues r w = ok s ∧ nats s.val = l ∧ s.val.length < lanes ∧ ∀ x ∈ s.val, x.val < m := by
  obtain ⟨s, e, g, rfl⟩ := run_reads.1 h
  exact ⟨rfl, s, e, under_some g⟩
theorem shown_residues {m p l} {r : X.Run} (h : (replies r).residues m p = some l) :
    ∃ s, yedoma.seed_engine.run.Run.public_residues r p = ok s ∧ nats s.val = l ∧ s.val.length < lanes ∧ ∀ x ∈ s.val, x.val < m := by
  obtain ⟨s, e, g⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨s, returns_eq_some.1 e, under_some g⟩
theorem shown_bits {p l} {r : X.Run} (h : (replies r).bits p = some l) : ∃ s, yedoma.seed_engine.run.Run.public_bits r p = ok s ∧ s.val = l := by
  obtain ⟨s, e, g⟩ := Option.bind_eq_some_iff.1 h
  unfold someWords at g
  split at g <;> simp at g
  exact ⟨s, returns_eq_some.1 e, g⟩
theorem give_residues_run {w} {v : alloc.vec.Vec U32} {r r' : X.Run} (h : Play.giveResidues w (nats v.val) r = some ((), r')) :
    yedoma.seed_engine.run.Run.give_residues r w v = ok r' := by
  simpa [yedoma.seed_engine.run.Run.give_residues] using (run_changes.1 h).2
theorem give_picks_run {w} {v : alloc.vec.Vec U32} {r r' : X.Run} (h : Play.givePicks w (nats v.val) r = some ((), r')) :
    yedoma.seed_engine.run.Run.give_picks r w v = ok r' := by
  simpa [yedoma.seed_engine.run.Run.give_picks] using (run_changes.1 h).2
theorem run_shown {r : X.Run} {a} : Play.shown r = some a ↔ a = (replies r, r) := by simp [Play.shown, eq_comm]
theorem extend32 (v : alloc.vec.Vec U32) (s : Slice U32) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' _ (fun _ => rfl) v s h
theorem big : 2 ^ 31 ≤ Usize.max := by have := usize_big; omega

/-- The holder that the code's state reads as, with the layout L. -/
def holder (c : keygen.Keygen) (L : Layout) : Holder := ⟨.of c.profile, c.terms, bytes c.setup.val.val, c.me.val, L, c.waiting, c.run,
  secrets c.drawn.val, c.kept.val.map (nats ·.val), secret c.long, secret c.short⟩
/-- The claims of other parts that these proofs read. -/
structure BelowRun : Prop where
  (plays : DealPlays) (lanes : OnLanes) (pieces : Pieces.PiecesFollow) (codes : OnCodes) (short : OnShort) (groups : OnGroups)
  (shares : OnShares)

variable (W : Words64) (B : BelowRun) {c : keygen.Keygen} {L : Layout} (hl : IsLayout c.layout L) {r r' : X.Run}
include W B hl
omit W B in
theorem slots_eq : L.slots = c.layout.slots.val.map .of := by rw [hl.2.2.2.2.2]
omit hl in
theorem count_spec' (l : deal.Lines) (h : (Lines.of l).count < 2 ^ 31) : deal.Lines.count l ⦃ n => n.val = (Lines.of l).count ⦄ :=
  ((B.lanes W).1 l).1 (by have := big; omega)
omit hl in
theorem number_spec (d : Slice seed_engine.program.Public) (l : Usize) {x k n} (hd : d.val = x) (hn : l.val = n)
    (h : Pieces.number (replies r) x n = some k) :
    layout.number seed_engine.run.Run.Insts.YedomaSignShown r d l ⦃ a => a.val = k ∧ k < 2 ^ x.length ⦄ := by
  subst hd hn
  exact (B.pieces W).2.2.2 _ _ r d l k h

omit W B hl in
theorem option_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m → m.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, m, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, e, rfl⟩ := h
    simp [option_length e]
omit W B hl in
theorem trits_length {a b o n y} (h : SeedEngine.trits a b o n = .ok y) : y.length = n := by
  unfold SeedEngine.trits SeedEngine.digitPoints at h
  split at h
  · cases h
  split at h
  · cases h
  cases e : (List.range n).mapM (SeedEngine.pick o n) with
  | none => simp [e, SeedEngine.orElse] at h
  | some l =>
    simp only [e, SeedEngine.orElse, Option.map_some, Except.ok.injEq] at h
    rw [← h, List.length_map, ← List.length_range (n := n)]
    exact option_length e

theorem candidates_follows (h : Holder) (hL : h.layout = L) (s : Usize) {x} (hx : c.layout.slots.val[s.val]? = some x)
    (hd : c.drawn.val.length < lanes) {o} (run : h.candidates (.of x) r = some (o, r')) :
    keygen.Keygen.candidates_in c r s ⦃ res c' r2 => r2 = r' ∧ (o.toOption = none → c' = c) ∧
      Matches (fun _ all => ∃ v, c' = { c with drawn := v } ∧ secrets v.val = secrets c.drawn.val ++ [all]) res o ⦄ := by
  subst hL
  obtain ⟨hs, ex⟩ := List.getElem?_eq_some_iff.1 hx
  simp only [Holder.candidates, paired, run_bind, run_shown, run_lift, run_need] at run
  obtain ⟨a, r1, ea, b, r2, eb, _, _, e0, y, _, ⟨ey, e1⟩, _, _, ⟨⟨la, lb, ly⟩, e2⟩, run⟩ := run
  obtain ⟨e3, sa, fa, rfl, -, ra⟩ := residues_run ea
  obtain ⟨e4, sb, fb, rfl, -, rb⟩ := residues_run eb
  cases e0; cases e1; cases e2; subst r2 r1
  obtain ⟨sy, fy, rfl, hy, -⟩ := shown_residues ey
  simp only [nats_length, lanes] at la lb ly hy hd
  have := big
  unfold keygen.Keygen.candidates_in
  step as ⟨x', ex'⟩
  rw [ex] at ex'
  subst x'
  step as ⟨l1, e1⟩
  have e1' : Lines.of l1 = (Slot.of x).short := by rw [e1]; rfl
  step with count_spec' W B l1 (by rw [e1']; omega) as ⟨n, en⟩
  rw [e1'] at en
  obtain ⟨cnt, lns, ⟨ta, tb, tc⟩, opened, picks, digits, long, short⟩ := x
  replace ea : yedoma.seed_engine.run.Run.residues r ta = ok sa := fa
  replace eb : yedoma.seed_engine.run.Run.residues r tb = ok sb := fb
  replace ey : yedoma.seed_engine.run.Run.public_residues r tc = ok sy := fy
  simp only [uncurry_apply_pair, ea, eb, ey, bind_tc_ok]
  step as ⟨n2, e2⟩
  step with SeedEngine.Proof.Roots.trits_spec sa sb sy n2 (by omega) (by omega) la ra lb rb as ⟨t, ht⟩
  rw [e2, en] at ht
  generalize he : SeedEngine.trits _ _ _ _ = tr at run ht
  rcases tr with e | y
  · cases run
    cases t <;> simp only [Matches] at ht
    subst ht
    simp [Matches, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · cases t <;> simp only [Matches] at ht
    rename_i t
    simp only [run_bind, run_need, run_pure] at run
    obtain ⟨sums, r1, em, _, _, ⟨⟨h5, hq⟩, e3⟩, _, r2, eg, e4⟩ := run
    cases e3; cases e4
    have e5 : r1 = r := mixed_still _ _ _ _ em
    subst r1
    have ylen := trits_length he
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift]
    step with joined_spec (alloc.vec.Vec.deref t.val) n y (by simpa [SeedEngine.HoldQ] using ht) (by omega) as ⟨all, eall⟩
    rw [en] at eall
    step as ⟨l0, e0⟩
    step with (B.plays W _ _ hl.2.2.1 r l0 0#usize (Slice.new _)).2.1 _ (by rw [e0]; exact em) as ⟨form, ef⟩
    step with ((B.codes.2.2 _ _ hl.1 hl.2.1).2.2.2.2.2.2.2.1) as ⟨kc, ekc⟩
    step with Mldsa.sub_spec 279620#u32 kc (by decide) (by rw [ekc]; exact Nat.mod_lt _ (by decide)) as ⟨k2, k21, k22⟩
    have fq : ∀ a ∈ form.val.val, a.val < q := fun a m => hq _ (by rw [← ef]; exact List.mem_map_of_mem m)
    have aq : ∀ a ∈ all.val.val, a.val < q := fun a m => by
      have : a.val ∈ secret all := List.mem_map_of_mem m
      rw [eall] at this
      obtain ⟨_, _, e⟩ := List.mem_map.1 this
      exact e ▸ ZMod.val_lt _
    have la : all.val.val.length = 5 * form.val.val.length := by
      have := congrArg List.length eall
      have := congrArg List.length ef
      simp [secret] at *; omega
    step with spread_spec h.layout.code form.val.slice (alloc.vec.Vec.deref all.val) k2 k21 (by rw [k22, ekc]; rfl) fq
      (by simpa using aq) (by rw [deref_val]; exact la) as ⟨s7, e7⟩
    step with ((B.pieces W).2.2.1 r (alloc.vec.Vec.deref opened)).1 (alloc.vec.Vec.deref ⟨s7⟩) r' (by
      simp only [deref_val, vec_mk_val, e7]
      rw [← eall, ← ef] at eg
      exact eg) as ⟨r3, e8⟩
    step as ⟨v, ev⟩
    exact ⟨e8, nofun, v, rfl, by simp [ev, secrets, eall]⟩

end Refine.Yedoma.Proof.Keygen
