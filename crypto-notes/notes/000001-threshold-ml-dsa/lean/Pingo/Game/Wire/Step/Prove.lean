import Pingo.Game.Wire.Step.ProveVault
import Pingo.Game.Wire.Step.Block
import Pingo.Game.Wire.Tables.Calls
import Pingo.Game.Wire.Tables.Unmoved

/-! # Pingo: the step Prove keeps the likeness -/
noncomputable section
namespace Pingo.Game.Prove
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

theorem pub_tree (g : Table Γ) (pid b i leaf) (d p : ℕ) : ∃ a l, Pub g (tree (nodeOf pid b i) leaf d p) a l := by
  induction d generalizing p with
  | zero => exact ⟨_, _, .pure _⟩
  | succ d ih =>
    obtain ⟨_, _, x⟩ := ih (2 * p); obtain ⟨_, _, y⟩ := ih (2 * p + 1)
    exact ⟨_, _, x.bind (y.bind (.dig _))⟩
theorem pub_path (g : Table Γ) (pid b i leaf) (n d p : ℕ) : ∃ a l, Pub g (path (nodeOf pid b i) leaf n d p) a l := by
  induction n generalizing d p with
  | zero => exact ⟨_, _, .pure _⟩
  | succ n ih =>
    obtain ⟨_, _, x⟩ := pub_tree g pid b i leaf d (p ^^^ 1); obtain ⟨_, _, y⟩ := ih (d + 1) (p / 2)
    exact ⟨_, _, x.bind (y.bind (.pure _))⟩

variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr ct : Dig} {b : Serial} {s s' : Mir Γ} {L L' : Rec Γ} {v : Vault Γ}
theorem opened (M : Mid X h c n Y j x m tr b s L v) (pl : s.ledger.place ct = some (x.pid, b, Y)) : Proving X h ct j s L s L :=
  ⟨M.fine, M.tabs, M.names, M.shut, List.suffix_rfl, .refl .., rfl, fun y e => by cases pl.symm.trans e; simp [M.own.1]⟩
theorem closed (U : Unmoved) (M : Mid X h c n Y j x m tr b s L v) (pl : s.ledger.place ct = some (x.pid, b, Y))
    (D : Proving X h ct j s L s' L') : Mid X h c n Y j x m tr b s' L' v := by
  obtain ⟨-, -, u, -⟩ := U Γ X s L s L' h ⟨D.record, fun _ _ => id, rfl, ⟨[], rfl, nofun⟩, fun _ _ => .inl, rfl, rfl⟩
  have A := D.agree
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, B⟩ := u _ _ _ _ M.own
  have d : s'.book.desk = s.book.desk := by rw [D.shape]; rfl
  have e : s'.book.begun = s.book.begun := by rw [D.shape]; rfl
  refine ⟨D.fine, D.tabs, D.shut, D.names, d ▸ M.pool, fun i n' r p => ?_, by rw [d, e]; exact M.approved,
    ⟨a1, A.layout ▸ a2, a3, a4, ?_, a6, a7, fun b' hb => ?_⟩, D.shape ▸ A.same M.same⟩
  · rw [d] at p
    obtain ⟨a, b', c', d', k⟩ := M.runs i n' r p
    refine ⟨a, b', e ▸ c', d', fun q => D.shape ▸ A.stage (fun y hy z => ?_) (u _ _ _ _ (k q))⟩
    cases pl.symm.trans hy
    exact M.far p q _ z.1 (by rw [z.2])
  · simpa only [Kappas, A.got (.kappa ..) id] using a5
  · by_cases q : b' = b
    · subst q; simp only [update_self]; trivial
    · exact D.shape ▸ A.block (fun z => by cases pl.symm.trans z.1; exact q rfl) (B b' hb)

end Pingo.Game.Prove

namespace Pingo.Game
open Classical Common Prove
theorem keepsProve_of (K : Calls) (U : Unmoved) : KeepsProve := fun Γ X i n b k o => by
  refine Ctx.keeps_block (b := b) rfl (fun _ => rfl) fun h c Y j x m tr s L v ok msg M hb B => ?_
  generalize x.block b = u at B
  cases u
  case scored y ct r =>
    obtain ⟨⟨act, lv⟩, tw, bd, np, sc⟩ := B
    rw [blocking]
    rcases e : r k with _ | ⟨pk, own⟩
    · exact .pure ⟨rfl, M, trivial⟩
    obtain ⟨hk, hs, hc⟩ := sc k pk own e
    rw [Option.elim_some, proving]
    split
    swap; · exact .pure ⟨rfl, M, trivial⟩
    obtain ⟨w, hw, hw'⟩ := tw.2 k hk
    have D := opened M bd.1
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ((M.tabs.att ..).2 (lv k hk).1)
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (((M.own.2.2.2.2.2.1 j).1 _).1.2 ⟨turn_used hb j, turn_active act⟩)
    have si : Mute s j ct := fun vw z hz e => by
      have : ¬ s.ledger.Has (.respond vw j) := fun r => by
        obtain ⟨z', hz', _, _, _, _, o⟩ := M.names.respond vw j r
        cases hz.symm.trans hz'
        exact np _ ⟨_, e ▸ Ledger.proved_mem o.2.2.1⟩
      refine ⟨this, fun p r => ?_⟩
      obtain ⟨z', hz', _, t, ht, f⟩ := M.names.part vw j p r
      cases hz.symm.trans hz'; cases (e ▸ bd.1).symm.trans ht
      exact this (f act)
    have fin : ∀ {s' L'}, Proving X h ct j s L s' L' → ∀ π, Chained s' L' j ⟨x.pid, b, Y.S j, ct, k, pk.ct⟩ own π →
        BlockOk X.g s' L' Y j x.pid tr b (.proved ct k pk own π) := fun {s' L'} D π C => by
      have A := D.agree
      refine ⟨act, ⟨(A.has (.commit ..) id).2 tw.1, fun k hk => ?_⟩, D.shape ▸ A.bound bd, D.shape ▸ A.silent si, hk,
        A.scored ▸ hs, hc, C⟩
      obtain ⟨w, a, b⟩ := tw.2 k hk
      exact ⟨w, A.twist ▸ a, D.record.subset b⟩
    refine .bind (.hash K U ⟨M.fine, M.tabs, M.names⟩ (.inl M.shut) fun s1 L1 H q _ => ?_)
    have D1 := D.quiet U q H.fine H.tabs
    have A := D1.agree
    rw [← M.tabs.mints _ _ hw']
    refine (D1.prove K U (a := a) (A.place ▸ bd.1) (D1.att ▸ ha) ((M.vault.1 b k).trans ha) (A.twist ▸ hw) (A.scored ▸ hs)
      (by rw [M.shared, D1.tapes]) ⟨fun k' p => np k' (((quiet_folds q ct j).2.2.2 k').1 p), (A.has (.bind ..) id).2 bd.2, _, A.place ▸ bd.1,
        by rw [A.scored, hs]; simp, (A.has (.kappa ..) id).2 ⟨_, Ledger.got_mem (M.own.2.2.2.2.1 _ _ hκ)⟩⟩).seq ?_
    rintro (_ | π) _ _ s2 L2 ⟨rfl, rfl, D2, C⟩
    · exact .pure ⟨rfl, closed U M bd.1 D2, trivial⟩
    obtain ⟨p, l, P⟩ := pub_path X.g x.pid b (Y.S j) (placed Y y) Y.depth 0 (2 ^ Y.depth + k)
    refine .bind (.pub K U P ⟨D2.fine, D2.tabs, D2.names⟩ (.inl D2.shut) fun s3 L3 H q _ => ?_)
    have D3 := D2.quiet U q H.fine H.tabs
    exact .pure ⟨rfl, closed U M bd.1 D3, fin D3 _ ((C π rfl).quiet q)⟩
  all_goals exact .pure ⟨rfl, M, trivial⟩
theorem keepsProve : KeepsProve := keepsProve_of calls unmoved
end Pingo.Game
