import Rime.Estimates.Repair.Proof.MoveLidHost
import Rime.Estimates.Repair.Proof.MoveWrapQuiet
import Rime.Estimates.Repair.Proof.MoveWrapSmall
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks)
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL KL mix sdOf Calm val_bind val_pure val_map val_call val_below val_old val_new avg_slack unit)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}

def padded : Spot G → Bool | .pad _ => true | _ => false
def xorPad (y z : Fin G.width → Key) : Fin G.width → Key := fun k => xor (y k) (z k)
def maskOf (t : Still.State T) (o : Sent G) : Fin G.width → Key := fun k => ((common o.i o.q).map (sdOf t o.n)).getD k 0
def Live (y : Fin G.width → Key) (len : ℕ) : Prop := ∃ k : Fin G.width, k.val < len ∧ y k ≠ 0
structure Pads (t : Still.State T) (sent : List (Sent G)) (U U' : Tb G) : Prop where
  off : ∀ z, padded z = false → U z = U' z
  none : ∀ m, (∀ o ∈ sent, o.m ≠ m) → U (.pad m) = none ∧ U' (.pad m) = none
  some : ∀ o ∈ sent, ∃ y, U' (.pad o.m) = some y ∧ U (.pad o.m) = some (xorPad y (maskOf t o)) ∧
    Live (xorPad y (maskOf t o)) (common o.i o.q).length

def Follow (H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)) (I : α → Still.State T → Prop) :
    Mid T α → Still.State T → Prop
  | .ret a, t => I a t
  | .draw _ k, t => ∀ b, Follow H I (k b) t
  | .ask (.inl x) k, t => ∀ r ∈ (H x t).support, Follow H I (k r.1) r.2
  | .ask (.inr _) k, t => ∀ v, Follow H I (k v) t
section
variable {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)}
theorem follow_bind {I' : α → Still.State T → Prop} {I : β → Still.State T → Prop} {p : Mid T α} {f : α → Mid T β}
    {t : Still.State T} (h : Follow H I' p t) (h' : ∀ a t', I' a t' → Follow H I (f a) t') : Follow H I (p >>= f) t := by
  induction p generalizing t with
  | ret a => exact h' a t h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with x | z
    · exact fun r hr => ih r.1 (h r hr)
    · exact fun v => ih v (h v)
theorem follow_mono {I I' : α → Still.State T → Prop} {p : Mid T α} {t : Still.State T} (h : Follow H I p t)
    (m : ∀ a t', I a t' → I' a t') : Follow H I' p t := by
  induction p generalizing t with
  | ret a => exact m a t h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with x | z
    · exact fun r hr => ih r.1 (h r hr)
    · exact fun v => ih v (h v)
theorem follow_map {I : β → Still.State T → Prop} {p : Mid T α} {f : α → β} {t : Still.State T}
    (h : Follow H (fun a t' => I (f a) t') p t) : Follow H I (f <$> p) t := follow_bind h fun _ _ i => i
end

theorem follow_le {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)} {p : Mid T α} (h : Asks Quiet p)
    {I : α → Still.State T → Prop} {t : Still.State T} (f : Follow H I p t) {U U' : Tb G}
    (same : ∀ z, padded z = false → U z = U' z) {F F' : α → Wd T → ℝ≥0∞} {d : ℝ≥0∞}
    (le : ∀ a t' X X', I a t' → Calm padded U U' X X' → F a (t', X) ≤ F' a (t', X') + d) :
    Hop.val (mix H Spot.law) F p (t, U) ≤ Hop.val (mix H Spot.law) F' p (t, U') + d := by
  induction p generalizing t U U' with
  | ret a => rw [val_ret, val_ret]; exact le a t U U' f ⟨same, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw q k ih => rw [val_draw, val_draw]; exact avg_slack fun b _ => ih b (h b) (f b) same le
  | ask y k ih =>
    refine (val_bind _ F (call y) k (t, U)).le.trans (le_trans ?_ (add_le_add (val_bind _ F' (call y) k (t, U')).ge le_rfl))
    rcases y with x | z
    · rw [val_below, val_below]
      exact avg_slack fun r hr => ih r.1 (h.2 r.1) (f r hr) same le
    · have pz : padded z = false := by cases z <;> first | rfl | exact h.1.elim
      have e := same z pz
      rcases hz : U z with _ | v
      · rw [val_new hz, val_new (e ▸ hz)]
        refine avg_slack fun v _ => ih v (h.2 v) (f v) (fun y hy => ?_) fun a t' X X' i c => le a t' X X' i ⟨c.1, fun y hy => ?_⟩
        · by_cases n : y = z
          · subst n; simp only [update_self]
          · simp only [update_of_ne n, same y hy]
        · have n : y ≠ z := by rintro rfl; simp [pz] at hy
          simpa only [update_of_ne n] using c.2 y hy
      · rw [val_old hz, val_old (e ▸ hz)]; exact ih v (h.2 v) (f v) same le

variable [M : Caps]
structure Link (s : Over G) (t : Still.State T) : Prop where
  params : t.description = s.params
  vk : t.vk = s.vk
  away : ∀ p ∈ t.away, p ∈ s.away
  count : t.signers.length = s.count
  signers : ∀ e ∈ s.signers, ∃ a, t.signers[e.1]? = some a ∧ a.1.gid = e.2.2.1 ∧ a.2.i = e.2.2.2
  sent : ∀ o ∈ s.sent, Honest o.q ∧ (∃ a, t.signers[o.n]? = some a ∧ a.1.gid = o.gid ∧ a.2.i = o.i) ∧
    ∃ h ek, s.gifts[o.m]? = some (h, o.gid, o.i, o.q, ek)
  nodup : (s.sent.map (·.m)).Nodup
  small : Small s
def Tied (s : Over G) (t : Still.State T) (U U' : Tb G) : Prop := Link s t ∧ Pads t s.sent U U'
def rest (s : Over G) : ℝ≥0∞ := (M.messages - s.sent.length : ℕ) * unit
structure Next (F F' : α × Over G → Wd T → ℝ≥0∞) : Prop where
  (one : ∀ r u, F r u ≤ 1) (tied : ∀ r s t X X', Tied s t X X' → F (r, s) (t, X) ≤ F' (r, s) (t, X') + rest s)
def Step (x : Call T) : Prop := ∀ (g : Moves.Lidded.Fix T) s t U U' (F F' : x.Reply × Over G → Wd T → ℝ≥0∞), Next F F' → Tied s t U U' →
  Hop.val (KL g) F (act 4 x s) (t, U) ≤ Hop.val (KL g) F' (act 5 x s) (t, U') + rest s
end Rime.Estimates.Repair.Moves.Zeroed
