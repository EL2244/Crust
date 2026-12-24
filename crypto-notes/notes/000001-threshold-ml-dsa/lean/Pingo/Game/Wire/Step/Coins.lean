import Pingo.Game.Wire.Step.RootsAmid
import Pingo.Game.Wire.Tables.Clash

/-! # Pingo: the step Coins keeps the likeness -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}
open Ctx

theorem keepsCoins_of (hc : Calls) (hu : Unmoved) : KeepsCoins := fun Γ X i n list => keeps_message fun c s L r F hr => by
  obtain ⟨Y, j, u⟩ := r
  obtain ⟨rfl, h, M, S, V, W⟩ := Amid.start F hr
  have ends := Amid.close (u' := .ended) rfl M.desk nofun (W ▸ M.ends (.coins list) none ((c.state (Y.S j)).vault n))
  cases u
  case named x =>
    show X.Runs Y j _ _ _ (if list j = x then _ else _) _ _ s L _
    split
    swap; · exact Runs.pure ends
    next e =>
    subst e
    refine Runs.bind (Runs.dig hc hu ⟨M.fine, M.tabs, M.names⟩ (.inl M.shut) fun s' L' H q k => Runs.unbroken fun nb => ?_)
    have gave : L'.Gave (.pool Y list) _ := k.2
    generalize X.g (.other (.digest (.pool Y list))) = pid at gave ⊢
    have M' : Amid X h c n Y j (.named (list j)) s' L' := ⟨M.toApart.quiet hu q, H.fine, H.tabs⟩
    have S' := (hu Γ X s L s' L' h q).2.2.1 _ _ _ _ S
    have N := H.names
    have nc : ¬ L'.Clash := fun c => nb (.inl (.inl c))
    have free : h.owner pid j = none := by
      by_contra o
      obtain ⟨n', o⟩ := Option.ne_none_iff_exists'.1 o
      obtain ⟨Z, -, -, list', g', -, sp⟩ := N.owner _ _ _ o
      cases g'.inj gave H.tabs.once nc
      exact sp _ _ _ M'.pool rfl
    have last (l') (P : Laid pid Y s'.ledger l') : X.Fine (stepped c (Y.S j) n (.inr (.coins list)) (some .done)
        ((s.book.desk (Y.S j)).after n Y j (.started pid)) ((c.state (Y.S j)).vault n) (s'.begin l' pid Y (Y.S j)).ideal)
        (((s'.begin l' pid Y (Y.S j)).readied (.started pid)).stepped (Y.S j) n (.inr (.coins list))
          ((s.book.desk (Y.S j)).after n Y j (.started pid))) L' := by
      refine Amid.close (congrFun q.desk_eq _) M.desk nofun ?_
      have M1 := M'.restage (u' := .started pid) nofun (.coins list) (some .done) ((c.state (Y.S j)).vault n)
        (s'.begin l' pid Y (Y.S j)).ideal
      refine (M1.begin P gave S'.1 (fun i n' r e e' => ?_) free).good (stage_started M1.names P free) ?_ rfl
      · rw [Mir.restage_pool] at e; split_ifs at e with o
        · cases e; cases e'
        · obtain ⟨rfl, rfl⟩ := S'.2 i n' r e e'; exact o rfl
      · simp only [afterPool, stepped, update_self]
        rintro _ ⟨⟩
        refine ⟨fun b k => (V b k).trans (Eq.symm ?_), fun b e => ?_⟩
        · by_contra a
          obtain ⟨_, a⟩ := (H.tabs.att ..).1 a
          exact N.about _ a _ rfl free
        · obtain ⟨_, a⟩ : s'.ledger.Has (.commit pid b j) := by simpa [Mir.begin, Mir.restage, P.has] using e
          exact (N.about _ a _ rfl free).elim
    have real (l') : X.real (Y.S j) (((c.state (Y.S j)).vault n).answer X.p.key.1.2 (X.part (Y.S j)) Y j (.start pid)) c.shared =
        .pure (((), (c.state (Y.S j)).vault n), (s'.begin l' pid Y (Y.S j)).ideal) := by
      rw [W, ← q.ideal]
      refine congrArg (fun w => PMF.pure (((), _), w)) ?_
      simp only [Ideal.answer, Mir.ideal, Mir.begin, Ideal.mk.injEq, true_and, and_true]
      funext p Z i
      simp only [Option.mem_def, Option.some.injEq, eq_comm (b := i), eq_iff_iff]
      exact or_congr_right ⟨fun ⟨a, b, c, _⟩ => by rw [a, b, c], fun e => by cases e; exact ⟨rfl, rfl, rfl, M.honest⟩⟩
    by_cases e : ∃ Z i, s'.book.started pid Z i
    · refine Runs.bind (Runs.act_sure (real s'.ledger) (Tri.book_seq ?_))
      rw [if_neg (not_not.2 e)]
      obtain ⟨Z, i, e⟩ := e
      have l := (N.started _ _ _ e).1
      obtain ⟨-, ⟨list', g'⟩, -⟩ := N.layout _ _ l
      cases g'.inj gave H.tabs.once nc
      exact Tri.change ⟨rfl, Runs.pure (last _ (.same l))⟩
    · have l : s'.ledger.layout pid = none := by
        by_contra a
        obtain ⟨Z, a⟩ := Option.ne_none_iff_exists'.1 a
        exact e ⟨Z, (N.layout _ _ a).1⟩
      refine Runs.bind (Runs.act_sure (real (⟨.pool pid Y, ()⟩ :: s'.ledger)) (Tri.book_seq ?_))
      rw [if_pos e]
      exact Tri.bind (Tri.inner_sure l trivial rfl (Tri.change ⟨rfl, Runs.pure (last _ (.fresh l N.lawful))⟩))
  all_goals exact Runs.pure ends
end Pingo.Game
