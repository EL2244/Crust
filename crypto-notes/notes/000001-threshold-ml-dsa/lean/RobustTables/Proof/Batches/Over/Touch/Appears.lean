import RobustTables.Proof.Batches.Over.Basic

/-! # A name appears with a set of preparers: the relation stays -/
noncomputable section
namespace RobustTables.Batch.Over.Touching
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'}
  {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}

/-- Two vaults hold the same under the name n. -/
def SameAt (V V' : Vault p) (n : Name) : Prop := V'.nonces n = V.nonces n ∧ V'.kits n = V.kits n ∧ V'.coins n = V.coins n
section
variable {V V' : Vault p} {rid : F.Dg} {S : Finset p.Party} {a : F.Index} {y : Item} (h : SameAt V V' (Y.name rid S a)) (hy : Y.At rid S a y)
include h hy
theorem matches_same {o : Ora Y} {j m n} (e : Matches C' o V j m n y) : Matches C' o V' j m n y := by
  rcases hy with rfl | rfl | rfl
  · simpa only [Matches, h.1] using e
  · simpa only [Matches, h.2.1] using e
  · simpa only [Matches, h.2.2] using e
theorem namedFor_same (k : F.Streams) (z r b) : namedFor (C := C) (C' := C') k z r V' b y = namedFor k z r V b y := by
  rcases hy with rfl | rfl | rfl
  · simp only [namedFor, h.1]
  · rfl
  · rfl
theorem nonce_same {n : Name} (e : y = .attempt n) : V'.nonces n = V.nonces n := by
  subst e
  rcases hy with e | e | e
  · cases e; exact h.1
  · cases e
  · cases e
end

theorem known_copy {f f' : (F.setting C C').Func} (t : Twin c f f') : f'.known = f.known := by rw [t.same]
theorem records_copy {f f' : (F.setting C C').Func} (t : Twin c f f') : f'.records = f.records := by rw [t.same]
theorem kits_even {s : Home Y} {f : (F.setting C C').Func} (n : Noted X υ s f) (hf : s.fixed.isSome) (P P' rid w) :
    kitsOf C' (knownAt f P rid) w = kitsOf C' (knownAt f P' rid) w := by
  obtain ⟨k, e⟩ := n.known (n.fixed.1 hf)
  rw [e, e]; rfl

variable {s : Home Y} {u : E.Mem × E.Sim} {f : (F.setting C C').Func} {r : Right Y E} (rid : F.Dg) (S : Finset p.Party)
theorem touched_func (w) : (touched key true w r rid S).1.func = r.1.func := by
  by_cases h : (r.1.rounds rid S).isSome
  · rw [touched, if_pos h]
  · rw [touched, if_neg h]; rfl
theorem touched_home (w) : (touched key true w r rid S).1.home = r.1.home := by
  by_cases h : (r.1.rounds rid S).isSome
  · rw [touched, if_pos h]
  · rw [touched, if_neg h]; rfl
theorem touched_some (w) : ((touched key true w r rid S).1.rounds rid S).isSome := by
  by_cases h : (r.1.rounds rid S).isSome
  · rwa [touched, if_pos h]
  · rw [touched, if_neg h]; simp
theorem rel_touched (ok : Y.Ok) (R : Rel X g key c υ ω (s, u, f) r) (hf : s.fixed.isSome) :
    Rel X g key c υ ω (s, u, f) (touched key true (ω.1 rid S) r rid S) := by
  obtain ⟨d, G, W, V⟩ := r
  by_cases old : (d.rounds rid S).isSome
  · rwa [touched, if_pos old]
  rw [touched, if_neg old]
  dsimp only
  rw [if_pos rfl]
  set k : F.Streams := if h : Nonempty (F.setting C C').Program then d.known rid h.some else fun _ => (default, 0) with hk
  have hκ (P) : kitsOf C' k (ω.1 rid S) = kitsOf C' (knownAt f P rid) (ω.1 rid S) := by
    rw [hk, dif_pos ⟨P⟩, Copy.known, known_copy R.twin]
    exact kits_even R.noted hf _ P rid _
  set V' : Vault p := { V with
    nonces := setAt (Y.name rid S) (noncesOf (Y := Y) C' key (d.home.fixed.getD 0).1 rid S (ω.1 rid S)) V.nonces
    kits := setAt (Y.name rid S) (kitsOf C' k (ω.1 rid S)) V.kits, coins := setAt (Y.name rid S) (ω.1 rid S).1.2.2 V.coins } with hV
  have apart {rid' S'} (h : (d.rounds rid' S').isSome) (a b) : Y.name rid' S' a ≠ Y.name rid S b := fun e => by
    obtain ⟨rfl, rfl, -⟩ := ok.names _ _ _ _ _ _ e
    exact old h
  have same {rid' S'} (h : (d.rounds rid' S').isSome) (a) : SameAt V V' (Y.name rid' S' a) :=
    ⟨setAt_off _ _ (apart h a), setAt_off _ _ (apart h a), setAt_off _ _ (apart h a)⟩
  have rounds (z rid' S') : update d.rounds rid (update (d.rounds rid) S z) rid' S' = if rid' = rid ∧ S' = S then z else d.rounds rid' S' := by
    by_cases e : rid' = rid
    · subst e; simp [update_apply]
    · simp [e]
  refine ⟨R.linked, R.sim, R.sound, R.twin, ⟨R.copied.fixed, R.copied.salts, R.copied.runs, R.copied.has, R.copied.takers, R.copied.under, R.copied.leaf,
    R.copied.set, R.copied.stage, R.copied.chosen, R.copied.keyed, R.copied.key, R.copied.leaves⟩, R.noted, ⟨fun y => ?_, fun rid' o h => ?_, fun rid' S' z e => ?_⟩,
    ⟨R.fronts.chosen, R.fronts.summed, R.fronts.spoiled, R.fronts.stage, R.fronts.audits, R.fronts.chose, R.fronts.dealer, fun y n e => ?_, fun j y hy => ?_⟩,
    ⟨?_, R.desks.all, R.desks.shifts, R.desks.named, R.desks.marks, R.desks.lists⟩⟩
  · show (∃ a, Y.At rid S a y) ∨ y ∈ W.desk.book.made ↔ _
    rw [R.stocked.made y]
    simp only [rounds]
    constructor
    · rintro (⟨a, h⟩ | ⟨rid', S', a, h, h'⟩)
      · exact ⟨rid, S, a, by simp, h⟩
      · exact ⟨rid', S', a, by split_ifs; exacts [rfl, h], h'⟩
    · rintro ⟨rid', S', a, h, h'⟩
      split_ifs at h with e
      · obtain ⟨rfl, rfl⟩ := e; exact .inl ⟨a, h'⟩
      · exact .inr ⟨rid', S', a, h, h'⟩
  · show (update d.rounds rid (update (d.rounds rid) S _) rid' o.crew).isSome
    rw [rounds]; split_ifs
    exacts [rfl, R.stocked.recorded rid' o h]
  · refine ⟨hf, fun P a => ?_⟩
    have e' : update d.rounds rid (update (d.rounds rid) S _) rid' S' = some z := e
    rw [rounds] at e'
    split_ifs at e' with q
    · obtain ⟨rfl, rfl⟩ := q
      have fx : d.home.fixed = s.fixed := R.copied.fixed
      have i := name_one ok rid' S'
      refine ⟨?_, ?_, ?_, setAt_at i .., ?_⟩
      · rw [← Option.some.inj e', hκ P, R.linked.rounds]
      · rw [← fx]; exact setAt_at i ..
      · rw [← hκ P]; exact setAt_at i ..
      · have q : V'.nonces (Y.name rid' S' a) = _ := setAt_at i ..
        dsimp only
        rw [q, setAt_at i]
    · have t : (d.rounds rid' S').isSome := by rw [e']; rfl
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := (R.stocked.values rid' S' z e').2 P a
      obtain ⟨b₁, b₂, b₃⟩ := same t a
      refine ⟨a₁, b₁.trans a₂, b₂.trans a₃, b₃.trans a₄, ?_⟩
      dsimp only
      rw [b₁, setAt_off _ _ (apart t a)]; exact a₅
  · obtain ⟨rid', o, a, B, dg, z, h₁, h₂, h₃, h₄, h₅, h₆⟩ := R.fronts.named y n e
    exact ⟨rid', o, a, B, dg, z, h₁, h₂, h₃, h₄, h₅.trans (namedFor_same (same (R.stocked.recorded _ _ h₁) a) h₄ ..).symm, h₆⟩
  · obtain ⟨h₁, h₂, h₃, h₄, n, h₅, h₆, h₇⟩ := R.fronts.has j y hy
    obtain ⟨rid', o, rc, a, at', -⟩ := R.noted.has j y hy
    have sm := same (R.stocked.recorded _ _ rc) a
    refine ⟨h₁, h₂, h₃, h₄, n, h₅, matches_same sm at' h₆, fun a' e => ?_⟩
    have q : V'.nonces a' = V.nonces a' := nonce_same sm at' e
    simpa only [Second, q] using h₇ a' e
  · have := R.desks.held
    dsimp only at this ⊢
    conv_lhs => rw [this]

end RobustTables.Batch.Over.Touching
