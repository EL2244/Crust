import Rime.Estimates.Repair.Proof.MoveWrapLevel
import Rime.Estimates.Repair.Proof.MoveZeroBase
open Common.Hop Rime.Estimates.Repair.Moves.Lidded
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via leaves_mono leaves_fmap)
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL KL mix sdOf Calm val_bind val_pure val_map leaves_fixed leaves_via)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}

def NoJoin : Still.Call T ⊕ Spot G → Prop
  | .inl (.recover ..) | .inl (.adopt ..) | .inl (.name _) | .inl (.away ..) => False
  | _ => True
def Keeps (t t' : Still.State T) : Prop := t'.signers = t.signers ∧ t'.description = t.description ∧ t'.vk = t.vk ∧ t'.away = t.away
theorem stays (g : Moves.Lidded.Fix T) (x : Still.Call T) (h : NoJoin (.inl x)) (t : Still.State T) :
    ∀ r ∈ (hostL g x t).support, Keeps t r.2 := by
  cases x with
  | spare n o q => intro r hr; rw [hostL, openHost_spare] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl, rfl, rfl⟩
  | recover => exact h.elim
  | adopt => exact h.elim
  | name => exact h.elim
  | away => exact h.elim
  | _ =>
    intro r hr
    rw [hostL, openHost_other (by intros; exact nofun)] at hr
    refine leaves_fixed (P := fun r : _ × Still.State T => Keeps t r.2) (leaves_via ?_ _) g r hr
    simp only [Still.answer]
    repeat' first
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
      | split
theorem Keeps.trans {t t' t'' : Still.State T} (h : Keeps t t') (h' : Keeps t' t'') : Keeps t t'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem follow_stays (g : Moves.Lidded.Fix T) {p : Mid T α} (h : Asks NoJoin p) (t₀ : Still.State T) :
    ∀ t : Still.State T, Keeps t₀ t → Follow (hostL g) (fun _ t' => Keeps t₀ t') p t := by
  induction p with
  | ret a => exact fun t e => e
  | draw q k ih => exact fun t e b => ih b (h b) t e
  | ask y k ih =>
    rcases y with x | z
    · exact fun t e r hr => ih r.1 (h.2 r.1) r.2 (e.trans (stays g x h.1 t r hr))
    · exact fun t e v => ih v (h.2 v) t e
theorem follow_and {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)} {I : α → Still.State T → Prop}
    {P : α → Prop} {p : Mid T α} {t : Still.State T} (f : Follow H I p t) (l : Leaves P p) :
    Follow H (fun a t' => I a t' ∧ P a) p t := by
  induction p generalizing t with
  | ret a => exact ⟨f, l⟩
  | draw q k ih => exact fun b => ih b (f b) (l b)
  | ask y k ih =>
    rcases y with x | z
    · exact fun r hr => ih r.1 (f r hr) (l r.1)
    · exact fun v => ih v (f v) (l v)

def Same (s s' : Over G) : Prop := s'.count = s.count ∧ s'.signers = s.signers ∧ s'.gifts = s.gifts ∧ s'.sent = s.sent ∧
  s'.params = s.params ∧ s'.vk = s.vk ∧ ∀ p ∈ s.away, p ∈ s'.away
variable {lv : ℕ} [M : Caps]
omit M in
theorem asks_text' {γ : Type} (h : Home G) (p : Y T γ) : Asks NoJoin (text h p) :=
  asks_via (fun z => by unfold route; split <;> exact ⟨trivial, fun _ => trivial⟩) _
def Plain : Call T → Prop | .recover .. | .reload .. | .take .. | .give .. | .name _ | .away .. => False | _ => True
theorem asks_nojoin (x : Call T) (hx : Plain x) (s : Over G) : Asks NoJoin (act lv x s) := by
  cases x
  case recover => exact hx.elim
  case reload => exact hx.elim
  case take => exact hx.elim
  case give => exact hx.elim
  case name => exact hx.elim
  case away => exact hx.elim
  all_goals
    unfold act; dsimp only
    try simp only [checked, give, streamOf, plain, labour, shut, unshut, Over.join, pairOf]
  all_goals repeat' first
    | exact trivial
    | exact asks_text' _ _
    | (refine asks_elim ?_ fun _ => ?_)
    | (refine asks_bind ?_ fun _ => ?_)
    | (refine ⟨trivial, fun _ => ?_⟩)
    | split
    | intro
theorem same_labour (s : Over G) (h : Home G) (gid : Dig) (x : Work G) :
    Leaves (fun y => Same s y.2) (labour lv s h gid x : Mid T _) := by
  cases x with
  | mend y => exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  | shut j secret =>
    exact leaves_fmap (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩)
  | unshut j b tail => exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
theorem same_act (x : Call T) (hx : Plain x) (s : Over G) : Leaves (fun a => Same s a.2) (act lv x s) := by
  cases x
  case recover => exact hx.elim
  case reload => exact hx.elim
  case take => exact hx.elim
  case give => exact hx.elim
  case name => exact hx.elim
  case away => exact hx.elim
  all_goals
    unfold act; dsimp only
    try simp only [checked, Over.join, pairOf]
  all_goals repeat' first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
    | exact leaves_mono (same_labour _ _ _ _) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        fun p hp => h.2.2.2.2.2.2 p (List.mem_append_right _ hp)⟩
    | (refine leaves_elim ?_ fun _ => ?_)
    | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
    | (refine leaves_map _ fun _ => ?_)
    | split
    | intro
theorem Tied.same' {s s' : Over G} {t t' : Still.State T} {U U' X X' : Tb G} (h : Link s t ∧ Pads t s.sent U U')
    (c : Calm padded U U' X X') (e : t'.signers = t.signers) (sm : Same s s') :
    Pads t' s'.sent X X' ∧ ∀ o, maskOf t' o = maskOf t o := by
  obtain ⟨-, ⟨off, no, so⟩⟩ := h
  obtain ⟨-, -, -, c4, -⟩ := sm
  have mk : ∀ o, maskOf t' o = maskOf t o := fun o => by unfold maskOf sdOf; rw [e]
  refine ⟨⟨c.1, fun m hm => ?_, fun o ho => ?_⟩, mk⟩
  · rw [c4] at hm; rw [(c.2 _ rfl).1, (c.2 _ rfl).2]; exact no m hm
  · rw [c4] at ho
    obtain ⟨y, h1, h2, h3⟩ := so o ho
    exact ⟨y, by rw [(c.2 _ rfl).2]; exact h1, by rw [(c.2 _ rfl).1, mk]; exact h2, by rw [mk]; exact h3⟩
theorem Tied.same {s s' : Over G} {t t' : Still.State T} {U U' X X' : Tb G} (h : Tied s t U U') (c : Calm padded U U' X X')
    (e : Keeps t t') (sm : Same s s') : Tied s' t' X X' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.1.small.of ⟨s3, s4⟩⟩, (Tied.same' h c e.1 ⟨s1, s2, s3, s4, s5, s6, s7⟩).1⟩
  · rw [e.2.1, s5, h.1.params]
  · rw [e.2.2.1, s6, h.1.vk]
  · rw [e.2.2.2]; exact fun p hp => s7 p (h.1.away p hp)
  · rw [e.1, h.1.count, s1]
  · rw [s2, e.1]; exact h.1.signers
  · rw [s4, s3, e.1]; exact h.1.sent
  · rw [s4]; exact h.1.nodup
theorem alike45 : Alike 4 5 := ⟨by decide, by decide, by decide, by decide⟩
theorem step_plain (x : Call T) (hx : Plain x) : Step x := fun g s t U U' F F' n h => by
  have hg : ∀ n q ek, x ≠ .give n q ek := by rintro _ _ _ rfl; exact hx
  have ht : ∀ k r q l, x ≠ .take k r q l := by rintro _ _ _ _ rfl; exact hx
  rw [act_alike alike45 x hg ht s]
  refine follow_le (asks_act x hg ht s) (follow_and (follow_stays g (asks_nojoin x hx s) t t ⟨rfl, rfl, rfl, rfl⟩)
    (same_act x hx s)) h.2.off fun a t' X X' ⟨e, sm⟩ c => ?_
  exact (n.tied a.1 a.2 t' X X' (h.same c e sm)).trans (by rw [rest, rest, sm.2.2.2.1])
end Rime.Estimates.Repair.Moves.Zeroed
