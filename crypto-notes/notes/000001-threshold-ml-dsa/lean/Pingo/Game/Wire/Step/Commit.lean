import Pingo.Game.Wire.Step.CommitActs

/-! # Pingo: the step Commit keeps the likeness -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- What the loop of Commit keeps, after `t` attempts. -/
structure CommitLoop (s : Mir Γ) (L : Rec Γ) (Y : Layout Γ) (j : Place Γ) (pid tr : Dig) (b : Serial) (y : Serial → Dig) (cm : Dig) (t : ℕ) :
    Prop where
  leaves : Leaves s Y j pid b y
  has : s.ledger.Has (.commit pid b j)
  cm : cm = s.book.cm pid b j
  free : Unbound s Y j pid b
  done : ∀ k : Serial, k.val < t → ∃ w, s.ledger.twist pid b k j = some w ∧ L.Has (.other (.twist tr b k (Y.S j))) w
  rest : ∀ k : Serial, t ≤ k.val → s.ledger.twist pid b k j = none
theorem CommitLoop.quiet {C} {s s' : Mir Γ} {L L' Y j pid tr b y cm t} (H : CommitLoop s L Y j pid tr b y cm t) (q : Quiet C s L s' L') :
    CommitLoop s' L' Y j pid tr b y cm t := by
  have e1 : s'.book.leaf = s.book.leaf := by rw [q.book]
  have e2 : s'.book.cm = s.book.cm := by rw [q.book]
  refine ⟨?_, (q.has id).2 H.has, e2 ▸ H.cm, ?_, fun k hk => ?_, q.twist ▸ H.rest⟩
  · simpa only [Leaves, q.has' (.leaf ..) id, e1] using H.leaves
  · simpa only [Unbound, q.has' (.bind ..) id, q.place] using H.free
  · rw [q.twist]; exact (H.done k hk).imp fun _ e => ⟨e.1, e.2.mono q.record⟩
theorem CommitLoop.cells {C} {s s' : Mir Γ} {L L' Y j pid tr b y cm} {k : Serial} {ω o} (H : CommitLoop s L Y j pid tr b y cm k)
    (A : Adds C s s' (.cells pid b k j ω) o (pid, b, j)) (r : L <:+ L') (kn : L.Has (.other (.twist tr b k (Y.S j))) ω) :
    CommitLoop s' L' Y j pid tr b y cm (k + 1) := by
  refine ⟨A.leaves.2 H.leaves, A.ledger ▸ H.has.cons, H.cm.trans (A.cm _ _ _ nofun).1.symm, A.unbound.2 H.free, fun k' hk' => ?_,
    fun k' hk' => ?_⟩
  · rw [A.ledger, Ledger.twist_hit]; split_ifs with e
    · cases e; exact ⟨_, rfl, kn.mono r⟩
    · exact (H.done k' (by have : k ≠ k' := fun c => e (c ▸ rfl); have := Fin.val_ne_of_ne this; omega)).imp fun _ e => ⟨e.1, e.2.mono r⟩
  · rw [A.ledger, Ledger.twist_hit, if_neg (by rintro ⟨⟩; omega)]; exact H.rest k' (by omega)

theorem keepsCommit : KeepsCommit := fun Γ X i n b => by
  refine Ctx.keeps_block (b := b) rfl (fun _ => rfl) fun h c Y j x m tr s L v ok msg M hb B => ?_
  generalize x.block b = u at B
  cases u <;> try exact .pure ⟨rfl, M, trivial⟩
  rename_i y
  obtain ⟨lv, new, un⟩ := B
  have tw (k) : s.ledger.twist x.pid b k j = none := by_contra fun t => new (M.twist_commit t)
  refine .bind (M.act_commit unmoved ⟨new, Y, M.layout, M.honest, hb, lv.1, fun k hk => (lv.2 k hk).1⟩ un fun cm v s₀ s₁ L₁ A q e M₁ => ?_)
  refine .bind (.below (fun t _ v w s L => w = c.shared ∧ Mid X h c n Y j x m tr b s L v ∧ CommitLoop s L Y j x.pid tr b y cm t)
    ⟨rfl, M₁, ?_⟩ ?_ ?_)
  · have e2 : s₁.book.cm = s₀.book.cm := by rw [q.book]
    refine CommitLoop.quiet ⟨A.leaves.2 lv, A.ledger ▸ ⟨_, List.mem_cons_self⟩, e2 ▸ e.symm, A.unbound.2 un, nofun, fun k _ => ?_⟩ q
    rw [A.ledger]; exact tw k
  · rintro k hk _ v _ s L ⟨rfl, M, I⟩
    refine .bind (.hash calls unmoved M.holds (.inl M.shut) fun s' L' H q kn => ?_)
    have M' := M.quiet unmoved q H.fine H.tabs
    have I' := I.quiet q
    exact M'.act_cells unmoved ⟨I'.rest k le_rfl, I'.has, Y, M'.layout, M'.honest, hb, lv.1, hk⟩ I'.free (I'.leaves.2 k hk).1
      fun o v s'' L'' A r M'' => ⟨rfl, M'', I'.cells A r kn.2⟩
  · rintro a v _ s L ⟨rfl, M, I⟩
    exact .pure ⟨rfl, M, I.leaves, ⟨I.has, I.done⟩, I.cm, I.free⟩
end Pingo.Game
