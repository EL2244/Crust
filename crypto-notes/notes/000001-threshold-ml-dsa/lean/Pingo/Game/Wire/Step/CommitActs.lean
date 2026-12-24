import Pingo.Game.Wire.Step.CommitStates
import Pingo.Game.Wire.Step.Block
import Pingo.Game.Wire.Real
import Pingo.Game.Wire.Tables

/-! # Pingo: the calls of the vault in Commit and Score -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

namespace Mid
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s : Mir Γ} {L : Rec Γ} {v : Vault Γ} (M : Mid X h c n Y j x m tr b s L v)
  {y : Option (In Γ)} {u : Stage Γ} {msg : Bytes}
include M
theorem holds : X.Held h s L := ⟨M.fine, M.tabs, M.names⟩
theorem secret {k} (l : s.ledger.Has (.leaf x.pid b k j)) : ∃ a, s.truth.att x.pid b k j = some a ∧ v.att b k = some a :=
  let ⟨a, e⟩ := Option.ne_none_iff_exists'.1 ((M.tabs.att _ _ _ _).2 l); ⟨a, e, (M.vault.1 b k).trans e⟩
theorem act_cells (U : Unmoved) {k ω w} {Q : Pad 10 → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.cells x.pid b k j ω))
    (un : Unbound s Y j x.pid b) (l : s.ledger.Has (.leaf x.pid b k j))
    (H : ∀ o v' s' L', Adds X.C s s' (.cells x.pid b k j ω) o (x.pid, b, j) → L <:+ L' → Mid X h c n Y j x m tr b s' L' v' → Q o v' w s' L') :
    X.Runs Y j y u msg (act (.cells x.pid b k ω)) v w s L Q := by
  obtain ⟨a, e, e'⟩ := M.secret l
  refine .act ?_
  rw [X.real_padded Y j w _ _ v x.pid e' ω, Game.M.vault]
  refine .last (.inner ok ?_)
  rw [Game.M.truth]
  refine .get_seq ?_
  simp only [M.layout, e, Option.bind_some, Option.map_some, Option.elim_some]
  refine .draw fun y _ => .of_tri (.after (Game.M.run_mint _ _ M.fine _) (.alter_seq (.pure (.change_seq (.pure ?_)))))
  obtain ⟨A, M'⟩ := M.cells U (y := y.1) (hd := y.2) ok un e
  exact ⟨by rw [M.vault.2 b ok.2.1], H _ _ _ _ A (List.suffix_cons _ _) M'⟩
theorem act_score (U : Unmoved) {k ch} {Q : Score → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.score x.pid b k j ch))
    (st : Stands X.g X.p.key s L x.pid b k j ch) (l : s.ledger.Has (.leaf x.pid b k j))
    (H : ∀ o v' s', Adds X.C s s' (.score x.pid b k j ch) o (x.pid, b, j) → Mid X h c n Y j x m tr b s' L v' → Q o v' c.shared s' L) :
    X.Runs Y j y u msg (act (.score x.pid b k ch)) v c.shared s L Q := by
  obtain ⟨a, e, e'⟩ := M.secret l
  refine .act (.drawn (X.real_score Y j _ _ _ v x.pid e' ch) (φ := fun y =>
    let o : Score := Coin.shown y.1 (Coin.mask j (bitsAt s.truth.tapes Y x.pid b k j))
    ((o, s.marked x.pid b k j ch { a with held := y.2, score := y.1 } o), L)) ?_ fun y _ => ?_)
  · rw [Game.M.vault, Game.M.run_straight _ _ ok trivial, Game.truth]
    simp only [M.layout, e, Option.bind_some, Option.map_some, Option.elim_some]
    rw [hashed_seq, hashed_sample, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    simp only [comp, hashed_pure, PMF.pure_map]
    rfl
  · obtain ⟨A, M'⟩ := M.score U (nn := y.1) (hd := y.2) (o := Coin.shown y.1 (Coin.mask j (bitsAt s.truth.tapes Y x.pid b k j))) ok e st
    exact ⟨by rw [M.shared], H _ _ _ A M'⟩
theorem act_commit (U : Unmoved) {w} {Q : Dig → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.commit x.pid b j)) (un : Unbound s Y j x.pid b)
    (H : ∀ d v' s₀ s' L', Adds X.C s s₀ (.commit x.pid b j) () (x.pid, b, j) → Quiet X.C s₀ L' s' L' → s'.book.cm x.pid b j = d →
      Mid X h c n Y j x m tr b s' L' v' → Q d v' w s' L') :
    X.Runs Y j y u msg (act (.commit x.pid b)) v w s L Q := by
  refine .act ?_
  rw [X.real_commit Y j w, Game.M.vault]
  let t (sd : Sd) : Mir Γ := { s.pledged x.pid b j sd 0 [] with book := s.book }
  refine .shared (φ := fun sd => (((), t sd), L)) ?_ fun sd _ => .of_tri ?_
  · rw [Game.M.run_straight _ _ ok trivial, Game.truth, hashed_map, hashed_sample, PMF.map_comp, PMF.map_comp]; rfl
  refine .bind (.again (P := onSd x.pid b (Y.S j)) M.tabs.once fun s₂ R => .get_seq ?_)
    fun _ => .seq .get fun _ => .seq (.mint _) fun _ => inferInstance
  have q := R.quiet L
  have e : s₂.truth.sd x.pid b j = sd := by rw [q.sd]; exact if_pos rfl
  have fl : (t sd).Flags X.C (.digest (.commit x.pid b (Y.S j) sd)) := by
    refine ⟨Y, M.layout, j, rfl, ⟨_, List.mem_cons_self⟩, if_pos rfl, fun ⟨ct, Y', p, ⟨z, r⟩, _⟩ => ?_⟩
    cases M.layout.symm.trans (Ledger.place_layout (l := s.ledger) p)
    exact un ct p ((M.names.replied ct j).2 ((M.names.replied ct j).1.2 ⟨z, by simpa [t, Mir.pledged] using r⟩)).1
  obtain ⟨A, M'⟩ := M.pledge U (sd := sd) (calls := s.book.calls.filter fun z => !decide (onSd x.pid b (Y.S j) z)) ok un
    (fun y m => (Classical.em (onSd x.pid b (Y.S j) y)).symm.imp (fun n => List.mem_filter.2 ⟨m, by simpa using n⟩) fun o => by
      rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> cases o
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, rfl⟩])
    ⟨fun m => R.missed _ m rfl fl, fun k m => R.missed _ m rfl fl⟩
  rw [e]
  refine .after (Game.M.run_mint _ _ R.fine _) (.change_seq (.pure ⟨rfl, ?_⟩))
  have q' (L') : Quiet X.C (s.pledged x.pid b j sd (X.g (.other (.digest (.commit x.pid b (Y.S j) sd))))
      (s.book.calls.filter fun z => !decide (onSd x.pid b (Y.S j) z))) L' { s₂ with book := { s₂.book with cm := (fun p b' l =>
        if (p, b', l) = (x.pid, b, j) then X.g (.other (.digest (.commit x.pid b (Y.S j) sd))) else s₂.book.cm p b' l) } } L' :=
    ⟨List.suffix_rfl, by rw [R.book]; exact fun _ _ => id,
      by rw [R.book]; rfl, q.ledger, q.reads, q.foul, q.truth⟩
  exact H _ _ _ _ _ A (q' _) (if_pos rfl)
    (M'.quiet U (q' _) R.fine (M'.tabs.quiet (q' _) (by rw [R.book]; rfl) (by rw [R.book]; exact fun _ => .inl)))
end Mid
end Pingo.Game
