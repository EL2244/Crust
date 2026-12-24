import SeedEngine.Proof.Game.MidFollowCases
import SeedEngine.Proof.Game.MidUnfold
/-! A preparer takes a view: what the simulator and the helper do. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

section Shift
variable {V : Vault G} {rid : G.Dg} {B' : G.Record} {lg op}

theorem shift_self (hB : V.F.records rid = some B) : V.shift rid B (V.log rid) (V.opened rid) = V := by
  simp only [Vault.shift, Func.note, ← hB, update_eq_self]

theorem shift_records : (V.shift rid B lg op).F.records rid = some B := by simp [Vault.shift, Func.note]

theorem shift_note : (V.shift rid B lg op).setF ((V.shift rid B lg op).F.note rid B') = V.shift rid B' lg op := by
  simp only [Vault.shift, Func.note, Vault.setF, update_idem]

theorem shift_open (a : Option G.Stream) :
    { V.shift rid B lg op with opened := update (V.shift rid B lg op).opened rid a } = V.shift rid B lg a := by
  simp only [Vault.shift, update_idem]

theorem told_shift (hB : V.F.records rid = some B) (Tb : Tb G) {S : Finset G.Spot} (hS : ∀ b, .coin b ∉ S) (u : G.Seen) (z) :
    V.told Tb rid S u z ∅ = V.shift rid B
      (fun y => if y ∈ S then (V.log rid y).or (some (u, z, revealed V rid S u z y)) else V.log rid y) (V.opened rid) := by
  simp only [Vault.told, Vault.shown, Vault.shift, Func.note, ← hB, update_eq_self, notMem_empty, false_and, and_false, or_false,
    hS, exists_false]
end Shift

/-- The simulator names the round, if no preparer has reached it before. -/
def naming (P : G.Program) (v : G.View) (T T₁ : G.Track) : Plays G G.Track :=
  if T.stage < v.len ∧ v.len ≤ P.span then do
    let _ ← adv (.name v.rid (P.replies v.seen))
    pure { T₁ with
      stage := T.stage + 1
      named := fun p => if P.round p = T.stage + 1 ∧ P.target p = none then P.replies v.seen p else T.named p }
  else pure T₁

/-- The record after it is filled. -/
def filledRec (P : G.Program) (T : G.Track) (v : G.View) (a : G.Replies) (u : G.Msg) : (y : G.Spot) → Option (Spot.V G y)
  | .prog p => if newAt P T v p then some (if P.Asks False p then a p else u (.prog p)) else T.record (.prog p)
  | y => T.record y

theorem follows_fill {P : G.Program} {v : G.View}
    (q : (¬ T.doomed ∧ T.main = v.upto (v.len - 1) ∧ v.len = T.main.len + 1) ∧ ¬ P.Sealed) :
    follows₀ P v T = adv (.show v.rid {p | newAt P T v p ∧ P.Asks False p}) >>= fun a =>
      help (.reveal v.rid {y | ∃ p, y = .prog p ∧ newAt P T v p ∧ ¬ P.Asks False p} (v.upto (v.len - 1)).seen 0 ∅) >>= fun u =>
        naming P v T (retracked T v (∃ p, P.round p = v.len ∧ P.Formed p ∧ filledRec P T v a u (.prog p) ≠ some (P.replies v.seen p))
          T.stage T.named (filledRec P T v a u) T.spoil) := by
  unfold follows₀
  dsimp only
  rw [if_pos q]
  rfl

theorem follows_plain {P : G.Program} {v : G.View}
    (q : ¬ ((¬ T.doomed ∧ T.main = v.upto (v.len - 1) ∧ v.len = T.main.len + 1) ∧ ¬ P.Sealed)) :
    follows₀ P v T = naming P v T (if ¬ T.doomed ∧ T.main = v.upto (v.len - 1) ∧ v.len = T.main.len + 1 then
      retracked T v T.doomed T.stage T.named T.record T.spoil
      else retracked T T.main (T.doomed ∨ v ≠ T.main.upto v.len) T.stage T.named T.record T.spoil) := by
  unfold follows₀
  dsimp only
  rw [if_neg q]
  rfl

namespace Taking
variable {v : G.View} {y : G.Entry} (c : Taking X M m Γ i n h B T v)
include c

theorem naming_law (mv d rc lg) :
    lawWith (inner X M true) (naming B.req.prog v T (retracked T mv d T.stage T.named rc T.spoil))
      (m.2.1.shift h.rid B lg (m.2.1.opened h.rid), m.2.2) =
    .pure (retracked T mv d (nameK B.req.prog T v) (nameE B.req.prog T v) rc T.spoil,
      m.2.1.shift h.rid (renamed B (nameE B.req.prog T v) (nameK B.req.prog T v) B.spoiled) lg (m.2.1.opened h.rid), m.2.2) := by
  obtain ⟨s1, s2, -⟩ := c.name.stage
  unfold naming nameK nameE
  split_ifs with q
  · rw [seq_name, c.t.rid, nameF_eq shift_records c.joined (by omega), shift_note, lawWith_pure, s1, s2]
  · rw [lawWith_pure, s1, s2]

theorem follows_law (ok : G.Ok) (hX : X.Ok M) : ∃ mv d rc lg,
    Followed m Γ (Γ.set i n (h.took v y)) i n h.rid B T v mv d rc lg (nameE B.req.prog T v) (nameK B.req.prog T v) ∧
    lawWith (inner X M true) (follows₀ B.req.prog v T) m.2 =
      .pure (retracked T mv d (nameK B.req.prog T v) (nameE B.req.prog T v) rc T.spoil,
        m.2.1.shift h.rid (renamed B (nameE B.req.prog T v) (nameK B.req.prog T v) B.spoiled) lg (m.2.1.opened h.rid), m.2.2) := by
  have w := c.name
  have self : m.2 = (m.2.1.shift h.rid B (m.2.1.log h.rid) (m.2.1.opened h.rid), m.2.2) := by rw [shift_self c.hB]
  by_cases q : (¬ T.doomed ∧ T.main = v.upto (v.len - 1) ∧ v.len = T.main.len + 1) ∧ ¬ B.req.prog.Sealed
  · obtain ⟨hd, hm⟩ := c.ahead_iff.1 q.1
    have hS := q.2
    have good := c.hs.good hX c.hB
    have l := c.t.len
    have pre : v.upto (v.len - 1) = h.v := by rw [l]; exact c.t.pre
    have sp := w.spoil
    rw [w.no_spoil hd] at sp
    have st : ∀ p, newAt B.req.prog T v p → B.stage + 1 = B.req.prog.round p := fun p a => by
      have := (w.calm hd).1
      have := (good.shape.places p).2
      have := a.1
      rw [hm] at *
      omega
    have f1 : Fair M m.2.1 (.inl (.inr (.show h.rid {p | newAt B.req.prog T v p ∧ B.req.prog.Asks False p}))) := by
      intro B' e p hp
      obtain rfl := Option.some.inj (c.hB.symm.trans e)
      obtain ⟨a, b⟩ := (mem_filter.1 hp).2
      obtain ⟨how, z⟩ := opens_of_asks a.2.1 b
      cases how
      exacts [.inl z, absurd (good.unread.2 p z) hS, .inr z]
    have f2 : Fair M m.2.1 (.inr (.reveal h.rid {z | ∃ p, z = .prog p ∧ newAt B.req.prog T v p ∧ ¬ B.req.prog.Asks False p}
        h.v.seen 0 ∅)) := by
      refine .inr ⟨B, c.hB, c.joined, w.one, ?_, c.not_first, c.prog ▸ c.run.clear c.hp, fun z hz => ?_,
        fun p hp => absurd hp (notMem_empty p)⟩
      · rw [c.hs.base.known.2, Option.isSome_map]; exact c.run.honest.2.1
      · obtain ⟨p, rfl, a, b⟩ := (mem_filter.1 hz).2
        refine ⟨?_, matched_of_not_asks a.2.1 b, ?_, fun _ _ e => (nomatch e), fun _ _ e => ?_⟩
        · by_contra e
          obtain ⟨l', e⟩ := Option.ne_none_iff_exists'.1 e
          have := (w.logged _ _ e).2
          rw [a.2.2] at this; cases this
        · have := when_prog_le B.req.prog p
          have := a.1
          simp only [View.seen, View.len, List.length_map] at *
          omega
        · rw [sp.2.1] at e; cases e
    rw [follows_fill q, c.t.rid, pre, show m.2 = (m.2.1, m.2.2) from rfl, seq_show f1, seq_reveal f2,
      told_shift c.hB _ (fun b hb => by obtain ⟨p, e, -⟩ := (mem_filter.1 hb).2; cases e), c.naming_law]
    refine ⟨_, _, _, _, c.filled hX hd hm hS (fun p a x => ?_) (fun z a => ?_) (fun p b a na e => ?_) (fun z a => ?_), rfl⟩
    · simp only [filledRec, if_pos a]
      congr 1
      split_ifs with b
      · rw [showF_eq c.hB c.joined w.one (mem_filter.2 ⟨mem_univ _, a, b⟩) (st p a).ge (.inr (opens_of_asks a.2.1 b)),
          c.t.agree.truth (by have := a.1; omega), ← hm]
        refine (truth_before (before_congr fun p' hp' => ?_) _ _).trans (truth_privs ok good.shape c.joined a.2.1 _ _ x _)
        exact c.hs.run_main hX c.hB c.hT hd hS _ p' (by have := st p a; omega)
      · rw [revealed_eq c.hB w.one (mem_filter.2 ⟨mem_univ _, p, rfl, a, b⟩), actual_prog (.inr a.2.1),
          c.t.agree.truth (by have := a.1; omega)]
        exact truth_privs ok good.shape c.joined a.2.1 _ _ x _
    · cases z with
      | prog p => simp only [filledRec, if_neg (a p rfl)]
      | _ => rfl
    · have e0 : m.2.1.log h.rid (.prog p) = none := by
        by_contra e
        obtain ⟨l', e⟩ := Option.ne_none_iff_exists'.1 e
        have := (w.logged _ _ e).2
        rw [a.2.2] at this; cases this
      simp only [filledRec, if_pos a, if_neg na] at e
      rw [if_pos (mem_filter.2 ⟨mem_univ _, p, rfl, a, na⟩), e0, Option.none_or, Option.some.inj e]
    · rw [if_neg fun hz => by obtain ⟨p, e, a1, a2⟩ := (mem_filter.1 hz).2; exact a2 (a p e a1)]
  · rw [follows_plain q]
    split_ifs with a
    · obtain ⟨hd, hm⟩ := c.ahead_iff.1 a
      exact ⟨_, _, _, _, c.sealed hd hm (by_contra fun z => q ⟨a, z⟩), (congrArg _ self).trans (c.naming_law ..)⟩
    · exact ⟨_, _, _, _, c.behind fun z => a (c.ahead_iff.2 z), (congrArg _ self).trans (c.naming_law ..)⟩
end Taking

end SeedEngine.Proof.Game
