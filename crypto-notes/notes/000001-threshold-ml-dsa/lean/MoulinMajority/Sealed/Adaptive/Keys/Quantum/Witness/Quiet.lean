import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Witness.Spec
import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Shape
import MoulinMajority.Adaptive.OnBytes.Quantum.Witness.Quiet
/-! # Adversaries that never query a secret of the KEM -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness
open Classical Common Common.Threshold Finset Moulin.Proof
open Quantum (Tree Regs)
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed (Book Spot box pairCells)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (Only TreeOnly FallRing only_after only_right only_mapM lift_inl lift_inr accepts_zero reads_zero advantage_le)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs} {ok : Q → Prop} {ok' : Q' → Prop} {W : Gear G}

/-- Each call meets ok, and the result meets P. -/
def Till (ok : Q → Prop) (P : β → Prop) : Prog Q R β → Prop
  | .ret a => P a | .draw _ k => ∀ b, Till ok P (k b) | .ask x k => ok x ∧ ∀ r, Till ok P (k r)
theorem Till.bind {P : β → Prop} {P' : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Till ok P p) (h' : ∀ b, P b → Till ok P' (f b)) : Till ok P' (p.bind f) := by
  induction p with
  | ret a => exact h' a h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Till.only {P : β → Prop} {p : Prog Q R β} (h : Till ok P p) : Only ok p := by
  induction p with
  | ret a => trivial
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem till_of {p : Prog Q R β} (h : Only ok p) : Till ok (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
theorem Till.serve (u : ∀ x s, ok x → Inv s → Till ok' (fun r => Inv r.2) (h x s)) {P : β → Prop} {p : Prog Q R β} (v : Till ok P p) {s : σ} (i : Inv s) :
    Till ok' (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact v
  | draw q c ih => exact fun b => ih b (v b) i
  | ask x c ih => exact (u x s v.1 i).bind fun r j => ih r.1 (v.2 _) j
theorem till_after {P : β → Prop} {p : Prog Q R β} {t : β → Tree S Q R γ} (u : Till ok P p) (u' : ∀ b, P b → TreeOnly ok (t b)) : TreeOnly ok (Quantum.after p t) := by
  induction p with
  | ret a => exact u' a u
  | draw q c ih => exact fun b => ih b (u b)
  | ask x c ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem tree_serve {fin : β → σ → Prog Q' R' γ} (u : ∀ x s, ok x → Inv s → Till ok' (fun r => Inv r.2) (h x s)) (w : ∀ a s, Only ok' (fin a s))
    {t : Tree S Q R β} (v : TreeOnly ok t) {s : σ} (i : Inv s) : TreeOnly ok' (t.serve h fin s) := by
  induction t generalizing s with
  | ret a => exact only_after (w a s) fun _ => trivial
  | draw q c ih => exact fun b => ih b (v b) i
  | ask x c ih => exact till_after (u x s v.1 i) fun r j => ih r.1 (v.2 _) j
  | act m op c ih => exact fun o => ih o (v o) i
  | layer l f c ih => exact ⟨fun x => (Till.serve u (till_of (v.1 x)) i).only.map _, ih v.2 i⟩

def CalmSvc : Svc G → Prop | .wish .. | .more (.half ..) => False | _ => True
theorem only_plain {p : Rings G β} {n} (u : Law.Plain Sum.isRight p n) : Only (Sum.elim FallRing fun _ => True) p := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact u.elim
  | ask y k ih => rcases y with y | z; exacts [absurd u.1 (by simp), ⟨trivial, fun r => ih r (u.2.2 r)⟩]
variable {fin : α → Seats W → X Bool}
theorem world_calm : OnBytes.Superposed.Witness.Tame (worldBy W fin) Calm CalmSvc := by
  refine ⟨fun _ => trivial, fun x s u => lift_inl ?_, fun a s => Only.via (fun _ _ => ?_) (OnBytes.Superposed.Witness.only_any _)⟩
  swap; · exact ⟨trivial, fun _ => trivial⟩
  rcases x with ((z | x) | x) | _ | i | ⟨c, j⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact u.elim
  · exact u.elim
  · simp only [moving']; split_ifs
    exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  · simp only [moving']; split_ifs
    exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem ringing_calm : OnBytes.Superposed.Witness.Tame (ringing W) CalmSvc FallRing := by
  refine ⟨fun _ _ => trivial, fun x s u => ?_, fun _ _ => trivial⟩
  rcases x with z | x | x | z | j | i | _
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (only_plain (single_ask s x)).map _
  · exact (only_plain (single_more s x fun k y e => by subst e; exact u)).map _
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · show Only _ (Rung.answer W (.fall i) s)
    simp only [Rung.answer]; split_ifs
    · trivial
    refine ⟨⟨_, rfl⟩, fun y => Only.bind (p := s.vault.fell Rung.rd i) (Only.bind (only_mapM (fun _ => ?_) _) fun _ => trivial) fun _ => trivial⟩
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  · exact u.elim
theorem player_idle (k : OnBytes.Kit G) (A : Foe W α) (n : ℕ) (calm : ∀ i, TreeOnly Calm (A.tree i)) (i) : TreeOnly OnBytes.Superposed.Witness.Idle ((player fin k A n).tree i) := by
  have t := (world_calm (fin := fin)).comp (ringing_calm (W := W))
  have inner (y) (s) (u : Sum.elim Calm (fun _ : Empty => True) y) (_ : True) : Till (Sum.elim FallRing fun _ => True) (fun _ => True)
      (((worldBy W fin).comp (ringing W)).inner Nothing y s) := by
    rcases y with x | z
    exacts [till_of (only_right (t.2.1 x s u)), z.elim]
  have r (j) : TreeOnly (Sum.elim FallRing fun _ => True) ((ringed fin A n).tree j) := by
    refine TreeOnly.cut _ _ (till_after (P := fun y : _ × (upper W fin).σ => y.2.1 = []) ?_ fun y e =>
      tree_serve (Inv := fun s : (upper W fin).σ => s.1 = []) (fun x s u e => ?_) (fun a s => only_right (t.2.2 ..)) (calm _) e) _
    · exact fun _ => rfl
    refine Till.bind (Till.serve inner (P := fun y : _ × (replayer W α).σ => y.2 = []) ?_ trivial) fun _ v => v
    obtain ⟨_, s⟩ := s
    obtain rfl : _ = [] := e
    rcases x with z | _ | i | _
    · exact ⟨u, fun _ => rfl⟩
    · exact u.elim
    · exact ⟨trivial, fun y => by cases y <;> exact rfl⟩
    · exact ⟨trivial, fun _ => rfl⟩
  refine TreeOnly.serve (h := Book.answer) (fin := fun a _ => pure a) (fun x b u => ?_) (fun _ _ => trivial) (r _) _
  rcases x with x | y
  · obtain ⟨j, rfl⟩ := u
    refine ⟨nofun, fun _ => Only.map _ (only_mapM (fun e => ?_) _)⟩
    split_ifs
    exacts [⟨nofun, fun _ => trivial⟩, trivial]
  · exact ⟨nofun, fun _ => trivial⟩
theorem walks : Walks := fun G α W fin k A q n J s s0 => by
  have card : (Fintype.card (pairCells k).Γ : ℝ) = #k.pairs := by simp
  constructor
  · have a (pt cl w) : ∑ g, (pairCells k).advantage pt (side fin) (player fin k A n) g cl w ≤ #k.pairs :=
      (sum_le_sum fun g _ => advantage_le _ _ _ g cl w).trans (by simp)
    have r (pt w) := card ▸ _root_.Adaptive.Tables.Witness.Named.reads_free (pairCells k) pt (side fin) (player fin k A n) q n w
    exact ⟨⟨s0, Nat.cast_nonneg _, Nat.cast_nonneg _⟩, ⟨fun _ _ => a .., a ..⟩, ⟨fun _ _ => a .., a ..⟩, a .., ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩, r ..⟩
  · intro one calm
    have : Subsingleton (box k).E := Fintype.card_le_one_iff_subsingleton.1 (by
      have : (Fintype.card (Spot k) : ℝ) = OnBytes.Superposed.places k := by simp [OnBytes.Superposed.places]
      exact_mod_cast this.trans_le one)
    have i := player_idle (fin := fin) k A n calm
    have a (pt cl w) : ∑ g, (pairCells k).advantage pt (side fin) (player fin k A n) g cl w ≤ 0 := by
      simp only [_root_.Adaptive.Tables.Box.Cells.advantage, accepts_zero _ _ _ i, sub_self, sum_const_zero, le_refl]
    have r (pt w) : (pairCells k).Reads pt (side fin) (player fin k A n) q n w 0 := by
      simp only [_root_.Adaptive.Tables.Box.Cells.Reads, reads_zero _ _ _ i, sub_self, abs_zero, sum_const_zero, le_refl, and_self]
    exact ⟨⟨s0, le_rfl, le_rfl⟩, ⟨fun _ _ => a .., a ..⟩, ⟨fun _ _ => a .., a ..⟩, a .., ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩, r ..⟩
end MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness
