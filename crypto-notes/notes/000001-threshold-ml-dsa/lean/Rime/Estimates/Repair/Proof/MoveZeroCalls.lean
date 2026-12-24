import Rime.Estimates.Repair.Proof.MoveZeroJoin
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via)
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL hostR KL mix Calm val_bind val_pure val_map leaves_fixed leaves_via avg_slack seen adopt_eq adopted adds_adopted loads_adopted)
open Rime.Estimates.Repair.Still.Keygen (answer₁)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]

def Kept (s : Over G) (t : Still.State T) (a : α × Over G) (t' : Still.State T) : Prop :=
  Link a.2 t' ∧ a.2.sent = s.sent ∧ ∃ l, t'.signers = t.signers ++ l
theorem step_of_follow (x : Call T) (hg : ∀ n q ek, x ≠ .give n q ek) (ht : ∀ k r q l, x ≠ .take k r q l)
    (hf : ∀ (g : Lidded.Fix T) s t, Link s t → Follow (hostL g) (Kept s t) (act 5 x s) t) : Step x := fun g s t U U' F F' n h => by
  rw [act_alike alike45 x hg ht s]
  refine follow_le (asks_act x hg ht s) (hf g s t h.1) h.2.off fun a t' X X' ⟨lk, se, l⟩ c => ?_
  exact (n.tied a.1 a.2 t' X X' (h.move c lk l se)).trans (by rw [rest, rest, se])
theorem step_name (p : Description G) : Step (T := T) (.name p) := step_of_follow _ nofun nofun fun g s t hl => by
  unfold act; dsimp only
  split_ifs with c
  · refine follow_map ?_
    show ∀ y ∈ (hostL g (.name p) t).support, _
    intro y hy
    have cond : t.description = none ∧ p ∉ t.away ∧ Injective p.keys ∧ ∀ i, Honest i → t.vk i = some (p.keys i) :=
      ⟨hl.params.trans c.1, fun a => c.2.1 (hl.away _ a), c.2.2.1, hl.vk ▸ c.2.2.2⟩
    have e : hostL g (.name p) t = PMF.pure ((), { t with description := some p }) := by
      rw [hostL, openHost_other (x := .name p) nofun]
      change fixed g ((Still.answer (.name p) t).via _) = _
      simp only [Still.answer]
      rw [if_pos cond]
      rfl
    rw [e] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨⟨rfl, hl.vk, hl.away, hl.count, hl.signers, hl.sent, hl.nodup, hl.small.of ⟨rfl, rfl⟩⟩, rfl, [], by simp⟩
  · exact ⟨hl, rfl, [], by simp⟩
theorem step_away (i : Party G) (x : Away G) : Step (T := T) (.away i x) := step_of_follow _ nofun nofun fun g s t hl => by
  unfold act
  refine follow_map ?_
  show ∀ y ∈ (hostL g (.away i x) t).support, _
  intro y hy
  rw [hostL, openHost_other (x := .away i x) nofun] at hy
  have ey := leaves_fixed (leaves_via (Lidded.away_state (t := t) i x) _) g y hy
  rw [hl.params] at ey
  show Link _ _ ∧ _ ∧ _
  rw [ey]
  split_ifs with c
  · refine ⟨⟨rfl, hl.vk, fun p hp => ?_, hl.count, hl.signers, hl.sent, hl.nodup, hl.small.of ⟨rfl, rfl⟩⟩, rfl, [], by simp⟩
    exact List.mem_append.2 ((List.mem_append.1 hp).imp_right (hl.away p))
  · exact ⟨hl, rfl, [], by simp⟩

omit M in
theorem asks_unshut (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    Asks NoJoin (unshut lv s k gid j b tail : Mid T _) := by
  unfold unshut
  repeat' first | exact trivial | (refine asks_bind ?_ fun _ => ?_) | (refine ⟨trivial, fun _ => ?_⟩) | split
theorem Link.keeps {s : Over G} {t t' : Still.State T} (h : Link s t) (e : Keeps t t') : Link s t' :=
  h.grew ⟨by rw [e.1, List.append_nil], e.2.1, e.2.2.1, e.2.2.2⟩
theorem step_reload (k : ℕ) (r : RecoveryData G) (q : Party G) (b : Box) : Step (T := T) (.reload k r q b) :=
  step_of_follow _ nofun nofun fun g s t hl => by
  unfold act; dsimp only
  by_cases hq : k < M.devices ∧ Honest q
  swap; · rw [if_neg hq]; exact ⟨hl, rfl, [], by simp⟩
  rw [if_pos hq]
  unfold checked
  refine follow_bind (follow_check g s r t) fun o t' ⟨e, eo⟩ => ?_
  subst t'
  rcases o with _ | c
  · exact ⟨hl, rfl, [], by simp⟩
  obtain ⟨p, hp, hc⟩ := eo c rfl
  dsimp only
  by_cases lost : 1 ≤ 5 ∧ (c.gid ∈ s.far ∨ ∃ y ∈ s.near, y.1 = c.gid ∧ y.2 ≠ r.publicValues)
  · rw [if_pos lost]; exact ⟨hl.lose, by first | rfl | trivial, [], by simp⟩
  rw [if_neg lost]
  have hl' := hl.near c.gid r.publicValues
  by_cases len : b.1.length ≠ 32 * secretLength q
  · rw [if_pos len]; exact ⟨hl', by first | rfl | trivial, [], by simp⟩
  rw [if_neg len, if_neg (by norm_num : ¬ 7 ≤ 5)]
  refine follow_bind (follow_stays g (asks_unshut ..) t t ⟨rfl, rfl, rfl, rfl⟩) fun u t' kt => ?_
  rcases u with _ | x
  · exact ⟨hl'.keeps kt, by first | rfl | trivial, [], by rw [kt.1]; simp⟩
  refine follow_map ?_
  show ∀ y ∈ (hostL g (.adopt r q ((held q).zip ((keys x).map .inl))) t').support, _
  intro y hy
  have hp' : t'.description = some p := kt.2.1.trans (hl.params.trans hp)
  rw [hostL, openHost_other (x := .adopt ..) nofun] at hy
  change y ∈ (hostR g (.adopt r q _) t').support at hy
  rw [adopt_eq hp' hq.2 hc] at hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  have ad := adds_adopted (g := g) (t := t') c r q ((held q).zip ((keys x).map .inl))
  have ld := loads_adopted (g := g) (t := t') (c := c) (r := r) (q := q) (l := (held q).zip ((keys x).map .inl))
  generalize adopted g t' c r q ((held q).zip ((keys x).map .inl)) = z at ad ld ⊢
  obtain ⟨⟨ok, w⟩, t''⟩ := z
  obtain ⟨a1, a2, a3, l, e1, e2⟩ := ad
  have gr (a : List (Group G × Held G)) (hl : l = a) : Grew t t'' a :=
    ⟨by rw [e1, kt.1, hl], a1.trans kt.2.1, a2.trans kt.2.2.1, a3.trans kt.2.2.2⟩
  show Link _ _ ∧ _ ∧ _
  cases ok
  · have : l = [] := List.length_eq_zero_iff.1 e2
    simp only [Over.join, Bool.false_eq_true, if_false]
    exact ⟨hl'.grew (gr [] this), by first | rfl | trivial, [], by rw [e1, kt.1, this]⟩
  · obtain ⟨a, ha, ag, ai, -⟩ := ld rfl
    obtain ⟨a0, rfl⟩ := List.length_eq_one_iff.1 e2
    rw [e1, List.getElem?_concat_length] at ha
    have ea : a0 = a := Option.some.inj ha
    subst ea
    have := hl'.grewJoin (gr [a0] rfl) (.inr k)
    rw [ag, ai] at this
    exact ⟨this, by first | rfl | trivial, [a0], by rw [e1, kt.1]⟩
end Rime.Estimates.Repair.Moves.Zeroed
