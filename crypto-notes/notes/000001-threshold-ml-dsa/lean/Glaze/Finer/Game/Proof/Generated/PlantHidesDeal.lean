import Glaze.Finer.Game.Proof.Generated.PlantHidesTie
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesDeal` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: the call that deals seeds -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ}
namespace Dealing

/-- A loop whose steps write values into a table. -/
theorem each_write {Q Q' τ κ β : Type} [DecidableEq κ] {A : Q → Type} {A' : Q' → Type} {k : (x : Q) → τ → Prog Q' A' (A x × τ)} {put : (κ → β) → τ} {l : ℕ}
    {f : Fin l → Prog Q A Unit} {P : Fin l → Prop} [DecidablePred P] {key : Fin l → κ} {val : Fin l → β}
    (h : ∀ j t, (f j).serve k (put t) = pure ((), put (if P j then update t (key j) (val j) else t))) {t t' : κ → β}
    (a : ∀ j, P j → t' (key j) = val j) (b : ∀ c, (∀ j, P j → key j ≠ c) → t' c = t c) :
    (each l f).serve k (put t) = pure (fun _ => (), put t') := by
  induction l generalizing t with
  | zero => rw [show t' = t from funext fun c => b c fun j => j.elim0]; exact congrArg (fun a => Prog.ret (a, put t)) (Subsingleton.elim _ _)
  | succ l ih =>
    have := ih (t := if P 0 then update t (key 0) (val 0) else t) (fun j => h j.succ) (fun j => a j.succ) fun c o => by
      by_cases e : P 0 ∧ key 0 = c
      · rw [if_pos e.1, ← e.2, update_self, a 0 e.1]
      · rw [b c fun j p => by cases j using Fin.cases; exacts [fun x => e ⟨p, x⟩, o _ p]]
        split
        · next p => exact (update_of_ne (fun x => e ⟨p, x.symm⟩) ..).symm
        · rfl
    simp only [each_succ, serve_seq, h 0, pure_bind, this, serve_pure]

section Core
variable {C : Finset (Party ρ)} {R₀ run : ℕ} {c : Core ρ} {p : Side ρ} {ω : Names ρ} {v : Entries ρ} {i : Party ρ}
/-- The mail after party `i` has dealt the seeds `x` on the view `v`. -/
def mailed (M : Entries ρ × PieceSet ρ × Party ρ → Option B32) (i : Party ρ) (v : Entries ρ) (x : PieceSet ρ → B32) :
    Entries ρ × PieceSet ρ × Party ρ → Option B32 := fun y => if y.1 = v ∧ Deals i y.2.1 ∧ y.2.2 ∉ y.2.1.1 then some (x y.2.1) else M y
def after (c : Core ρ) (i : Party ρ) (run : ℕ) (v : Entries ρ) (x : PieceSet ρ → B32) : Core ρ :=
  { c with mail := mailed c.mail i v x, owner := update c.owner (v, i) (some run) }
/-- The hidden seeds that party `i` deals. -/
def slots (C : Finset (Party ρ)) (i : Party ρ) : Finset (Slot ρ) := (univ.filter fun U : PieceSet ρ => C ⊆ U.1 ∧ Deals i U).map .inl
theorem mem_slots {U : PieceSet ρ} : .inl U ∈ slots C i ↔ C ⊆ U.1 ∧ Deals i U := by simp [slots]
theorem of_mem_slots {s : Slot ρ} (h : s ∈ slots C i) : ∃ U, s = .inl U ∧ C ⊆ U.1 ∧ Deals i U := by
  obtain ⟨U, a, rfl⟩ := mem_map.1 h
  exact ⟨U, rfl, (mem_filter.1 a).2⟩
theorem card_slots : #(slots C i) ≤ 2 ^ ρ.N := by
  rw [slots, card_map]
  refine (card_le_univ _).trans ((Fintype.card_subtype_le _).trans_eq ?_)
  rw [Fintype.card_finset, Fintype.card_fin]
/-- Hidden seeds come from `b`, and the others from `a`. -/
def mix (C : Finset (Party ρ)) (a b : PieceSet ρ → B32) : PieceSet ρ → B32 := fun U => if C ⊆ U.1 then b U else a U
theorem unused (free : c.owner (v, i) = none) (s) (h : s ∈ slots C i) : (v, s) ∉ act C c := by
  obtain ⟨U, rfl, -, d⟩ := of_mem_slots h
  exact fun ⟨_, d', a, b⟩ => b (dealer_unique a d ▸ free)
theorem act_after (x) : act C (after c i run v x) = act C c ∪ {y | y.1 = v ∧ y.2 ∈ slots C i} := by
  ext ⟨w, s⟩
  rcases s with U | G
  · refine ⟨fun ⟨a, d, e, o⟩ => ?_, fun h => h.elim (fun ⟨a, d, e, o⟩ => ⟨a, d, e, ?_⟩) fun ⟨e, b⟩ => ?_⟩
    · by_cases k : (w, d) = (v, i)
      · cases k; exact .inr ⟨rfl, mem_slots.2 ⟨a, e⟩⟩
      · exact .inl ⟨a, d, e, fun n => o ((update_of_ne k ..).trans n)⟩
    · show update c.owner (v, i) (some run) (w, d) ≠ none
      rw [update_apply]; split
      exacts [nofun, o]
    · cases e; exact ⟨(mem_slots.1 b).1, i, (mem_slots.1 b).2, by simp [after]⟩
  · exact ⟨.inl, fun h => h.elim id fun ⟨_, h⟩ => by simp [slots] at h⟩
variable (g : Good C R₀ c) (hi : i ∉ C) (free : c.owner (v, i) = none)
include g hi free
theorem unread {w j s} (e : c.got (w, j) = some s) : w ≠ v := fun k => (g.got w j s e).2.2.1 i hi (k ▸ free)
theorem back {w j r s} (e : update c.owner (v, i) (some run) (w, j) = some r) (e' : c.got (w, j) = some s) : c.owner (w, j) = some r :=
  (update_of_ne (fun k => unread g hi free e' (Prod.mk.inj k).1) ..).symm.trans e
theorem good_after (sent : c.sent (i, run) ≠ none) (new : ∀ w, c.owner (w, i) ≠ some run) (x) : Good C R₀ (after c i run v x) := by
  have more {y} (h : y ∈ act C c) : y ∈ act C (after c i run v x) := act_after x ▸ .inl h
  have cases {w j r} (e : update c.owner (v, i) (some run) (w, j) = some r) : w = v ∧ j = i ∧ r = run ∨ c.owner (w, j) = some r := by
    rw [update_apply] at e; split at e
    · next k => cases k; cases e; exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr e
  refine ⟨g.tosses, fun w j r e => ?_, fun w j s e => ?_, fun w U l y a e => ?_, g.opened, g.numbered, fun w U h => more (g.hidden w U h),
    fun w U h => ⟨(g.pieces w U h).1, more (g.pieces w U h).2⟩, g.noises, g.pairs⟩
  · rcases cases e with ⟨rfl, rfl, rfl⟩ | e
    · exact ⟨sent, fun w e => (cases e).elim (·.1) fun e => (new w e).elim⟩
    · exact ⟨(g.owner w j r e).1, fun w' e' => (cases e').elim (fun ⟨_, a, b⟩ => (new w (a ▸ b ▸ e)).elim) ((g.owner w j r e).2 w')⟩
  · obtain ⟨a, b, d, f⟩ := g.got w j s e
    refine ⟨fun r o => a r (back g hi free o e), b, fun l hl => ?_, fun U y z => (f U y z).trans ?_⟩
    · show update c.owner (v, i) (some run) (w, l) ≠ none
      rw [update_apply]; split
      exacts [nofun, d l hl]
    · exact (if_neg fun k => unread g hi free e k.1).symm
  · change mailed c.mail i v x (w, U, l) = some y at e
    by_cases k : w = v ∧ Deals i U
    · obtain ⟨rfl, k⟩ := k
      have old (l y) : c.mail (w, U, l) ≠ some y := fun e => unused free _ (mem_slots.2 ⟨a, k⟩) (g.mail w U l y a e).2.1
      have val (l y) (e : mailed c.mail i w x (w, U, l) = some y) : l ∉ U.1 ∧ y = x U := by
        unfold mailed at e; split at e
        · next o => exact ⟨o.2.2, (Option.some.inj e).symm⟩
        · exact (old l y e).elim
      exact ⟨(val l y e).1, act_after x ▸ .inr ⟨rfl, mem_slots.2 ⟨a, k⟩⟩, fun l' y' e' => (val l' y' e').2.trans (val l y e).2.symm⟩
    · have same (l) : mailed c.mail i v x (w, U, l) = c.mail (w, U, l) := if_neg fun o => k ⟨o.1, o.2.1⟩
      obtain ⟨b, d, f⟩ := g.mail w U l y a (same l ▸ e)
      exact ⟨b, more d, fun l' y' e' => f l' y' ((same l').symm.trans e')⟩
theorem tie_after (sent : c.sent (i, run) ≠ none) (new : ∀ w, c.owner (w, i) ≠ some run) (tabs : Tabs C ω (act C c) c p.table)
    (holds : Holds C (front ω) c p) (a x : PieceSet ρ → B32) (ok : ¬ Meets (act C c) (asked C c) ω (slots C i) (Sum.elim x 0)) :
    Tie C R₀ (fresh ω v (slots C i) (Sum.elim x 0)) (act C c ∪ {y | y.1 = v ∧ y.2 ∈ slots C i}) (asked C c) (after c i run v a)
      { p with mail := mailed p.mail i v (mix C a x) } := by
  have h := holds.congr g (fresh_old (ω := ω) (x := Sum.elim x 0) (unused free))
  refine ⟨(tabs.fresh g (unused free) ok).frame rfl (fun w z b => by cases z <;> exact b) fun z y o => by cases z <;> exact o,
    ⟨fun w U l => ?_, h.got, h.opened, fun w j r s o e => h.seeds w j r s (back g hi free o e) e⟩, good_after g hi free sent new a,
    act_after a, le_rfl⟩
  show mailed p.mail i v (mix C a x) (w, U, l) = (mailed c.mail i v a (w, U, l)).map _
  unfold mailed; split
  · next o =>
    obtain ⟨rfl, d, -⟩ : w = v ∧ Deals i U ∧ l ∉ U.1 := o
    simp only [Option.map_some, mix]; split
    · next k => exact congrArg some (fresh_new (x := Sum.elim x 0) (mem_slots.2 ⟨k, d⟩)).symm
    · rfl
  · exact h.mail w U l
end Core

variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
/-- The state after the call. -/
def posted (m : Mach Γ R) (i : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) (x : PieceSet Γ.ρ → B32) : Mach Γ R :=
  { m with board := { m.board with mail := mailed m.board.mail i v x }, owner := update m.owner (v, i) (some run) }
theorem serve_sends (k i v w) (x : PieceSet Γ.ρ → B32) (m : Mach Γ R) :
    (across (M := Calls₅ Γ) fun y : PieceSet Γ.ρ × Party Γ.ρ => if Deals i y.1 ∧ y.2 ∉ y.1.1 then ask₅ (.send v y.1 y.2 (x y.1)) else pure ()).serve
      (low C k i w) m = pure (fun _ => (), { m with board := { m.board with mail := mailed m.board.mail i v x } }) := by
  let e := Fintype.equivFin (PieceSet Γ.ρ × Party Γ.ρ)
  have := each_write (k := low C k i w) (put := fun M => ({ m with board := { m.board with mail := M } } : Mach Γ R))
    (f := fun j => if Deals i (e.symm j).1 ∧ (e.symm j).2 ∉ (e.symm j).1.1 then ask₅ (.send v (e.symm j).1 (e.symm j).2 (x (e.symm j).1)) else pure ())
    (P := fun j => Deals i (e.symm j).1 ∧ (e.symm j).2 ∉ (e.symm j).1.1) (key := fun j => (v, e.symm j)) (val := fun j => some (x (e.symm j).1))
    (t := m.board.mail) (t' := mailed m.board.mail i v x) (fun j t => ?_) (fun j o => if_pos ⟨rfl, o⟩) fun c o => if_neg fun b =>
      o (e c.2) (by simpa using b.2) (by rw [Equiv.symm_apply_apply, ← b.1])
  · rw [across, serve_map]
    exact congrArg _ this
  · by_cases o : Deals i (e.symm j).1 ∧ (e.symm j).2 ∉ (e.symm j).1.1
    · simp only [if_pos o, ask₅, serve_call, low, Mach.ask, board, if_pos (⟨i, rfl, o.1⟩ : ∃ l ∈ some i, Deals l (e.symm j).1)]
      rfl
    · simp only [if_neg o]; rfl
theorem go_deal (k X i run v) (m : Mach Γ R) : go test C k X (.act i run (.deal v)) m =
    (fun x => ((), posted m i run v x)) <$> sample (Common.unif _) := by
  show _ <$> byCode test C k i run (fun _ => {}) (.deal v) m = _
  simp only [byCode, operate₅, serve_seq, serve_sample, _root_.bind_map_left, serve_sends, pure_bind, serve_pure, _root_.map_bind, map_pure,
    update_eq_self]
  rfl
end Dealing
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
open Dealing in
theorem step_deal (i run v) : Step test C n Qr R₀ (.act i run (.deal v)) := by
  intro R σ H X q F F' ahead _ u h ν ⟨hi, sent, new, free⟩ good flat
  have sent' : (core u).sent (i, run) ≠ none := fun e => by simp [show u.sent (i, run) = none from e] at sent
  have hard : ∀ s ∈ slots C i, ∀ b, mean (Common.unif (PieceSet Γ.ρ → B32)) (fun x => ind (Sum.elim x 0 s = b)) ≤ (2 ^ 256)⁻¹ := fun s hs b => by
    obtain ⟨U, rfl, -⟩ := of_mem_slots hs
    exact (Seeding.guess_at U b).le
  simp only [go_deal]
  refine step_le (Common.unif (PieceSet Γ.ρ → B32)) (fun ω x => fresh ω v (slots C i) (Sum.elim x 0))
    (fun ω x => Meets (act C (core u)) (asked C (core u)) ω (slots C i) (Sum.elim x 0)) _ (asked C (core u)) ahead
    (P := fun _ m => (fun x => ((), posted m i run v x)) <$> sample (Common.unif _))
    (fun _ x m => (fun a => ((), posted m i run v (mix C a x))) <$> sample (Common.unif _)) (fun ω m _ => le_of_eq ?_) (fun _ _ => rfl)
    (fun ω m x ⟨p, e, tabs, holds⟩ ok => .both _ fun a => ⟨⟨rfl, _, ?_, tie_after good hi free sent' new tabs holds a x ok⟩, trivial⟩)
    (flat_fresh flat hard) ((pay_fresh hard (unused free) (fun s _ => ?_) ν).trans (pot_mono (Nat.add_le_add_left card_slots q) le_rfl))
  · simp only [mean_lawWith_map, mean_lawWith_sample]
    exact (Seeding.mean_swap (m := mix C) (fun a b => funext fun U => by simp only [Dealing.mix]; split <;> rfl) _).trans (mean_comm ..)
  · subst e; rfl
  · exact act_after (run := run) 0 ▸ (good_after good hi free sent' new 0).views_le s

end Glaze.Game.Generated.Plant.Hiding
