import Graupel.Proof.TwoUpHeldJoin
import Graupel.Turns.Whole.Proof.HeldMask
/-! The copied records on a sharing of 0 are those of the layer toHeldWith, for sums with tokens. -/
open Common.Hop
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Up.Held (val_le_dead)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {α β δ : Type} {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (κ : Keys E)
  (h : Cell 128 → S.Share × Values) (look : Look S α β) (v : Ends E β)

abbrev Masks (S : Setup E) := Copy S × (Rid 128 → Option Values) × Disks S
abbrev Relays (S : Setup E) := Bare S × Keys E × State S (Vec 5 Fq)
theorem mask_le (p : Prog (Ask S) Ask.Reply α) (c y d s) (t : Tied R κ c y d s) :
    Hop.val (masked R C H g κ h look v).host (masked R C H g κ h look v).fin p (c, y, d) ≤
      Hop.val (relayedAt R C H g h look v).host (relayedAt R C H g h look v).fin p (⟨added κ.table c.s.e, d, y⟩, κ, s) := by
  refine val_le_dead (σ := Masks S) (τ := Relays S) (fun a b => ∃ s, b = (⟨added κ.table a.1.s.e, a.2.2, a.2.1⟩, κ, s) ∧
    Tied R κ a.1 a.2.1 a.2.2 s) (fun u => H < u.1.s.lists) (fun x u l r m => ?_) (fun a u l => ?_) ?_ ?_ p (c, y, d) _ ⟨s, rfl, t⟩
  · obtain ⟨r, m', e⟩ := (PMF.mem_support_map_iff ..).1 m
    subst e
    exact l.trans_le (kept_law (P := fun _ => True) (fun _ _ _ _ _ => trivial) (copying_lists R C g κ x u.1) _ trivial r m').2
  · refine (masked_fin R C H g κ h look v a u.1 u.2).trans ?_
    rw [verdict, fixed_map]; simp [l.not_ge]
  swap
  · rintro a ⟨c, y, d⟩ _ ⟨s, rfl, t⟩
    replace t : Tied R κ c y d s := t
    refine (masked_fin ..).trans_le (le_of_le_of_eq ?_ ((val_pure ..).trans ((fin_on ..).trans (congrArg (· true) (fixed_map ..)))).symm)
    have e : (fun r n i => (c.mine r n i).map (· - R.targets.ell r i • S.whole κ)) = d.disk := by
      rw [t.mine]; funext r n i; cases e : d.disk r n i <;> simp [e]
    rw [verdict, e, fixed_map, t.like.mus, t.like.e, PMF.map_apply, PMF.map_apply]
    exact ENNReal.tsum_le_tsum fun b => by split_ifs <;> first | exact le_rfl | exact zero_le | simp_all
  rintro x ⟨c, y, d⟩ _ F F' ⟨s, rfl, t⟩ le zero
  refine (masked_host ..).trans_le (le_of_le_of_eq ?_ (show _ = Hop.val (K₄ R C H g h v) (fun r u => F' (r.1, r.2, u))
    (relaying R x ⟨added κ.table c.s.e, d, y⟩) (κ, s) from avg_under ..).symm)
  replace t : Tied R κ c y d s := t
  have same (r) := le r (c, y, d) _ ⟨s, rfl, t⟩
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;> simp only [relaying, copying]
  · refine le_of_le_of_eq ?_ ((val_map ..).trans ((val_held R C H g κ h v (.add e) _ s).trans (avg_pure ..))).symm
    rw [val_pure, State.add, State.add, ← t.like.fixed]
    by_cases n : ¬ c.s.fixed ∧ R.spare e
    · rw [if_pos n, if_pos n]
      refine le _ (_, y, d) _ ⟨{ s with e := e, fixed := true }, ?_, ⟨⟨rfl, rfl, t.like.lists, t.like.blocks, t.like.used, t.like.mus,
        t.like.stage, t.like.rest⟩, nofun, t.seen, t.who, t.mine⟩⟩
      simp [added, t.zero (by simpa using n.1)]
    · rw [if_neg n, if_neg n]; exact same _
  · have eq (j) : (c.disks.disk r (name j) j).isSome = (d.disk r (name j) j).isSome := by simp [Copy.disks, t.mine]
    rcases guarded_cases (R := R) d r name x with ⟨y, rfl, n⟩ | ⟨n, u⟩
    · rw [guarded, guarded, if_neg (by simpa only [eq] using n), if_neg n, val_pure, val_pure]; exact same _
    · obtain ⟨_, rfl, n'⟩ | ⟨-, u'⟩ := guarded_cases (R := R) c.disks r name x
      · exact (n' (by simpa only [eq] using n _ rfl)).elim
      rw [u, u', val_map, val_map, val_plugged]
      refine le_of_le_of_eq ?_ (val_held R C H g κ h v (.sum ..) _ s).symm
      rw [serve, ← t.like.e]
      refine sum_le g t.like x r _ _ (fun z e j m => ?_) _ _ fun z u u' l e1 _ e3 => le z ({ c with s := u }, y, d) _
        ⟨u', by rw [e1], l, fun f => e1.trans (t.zero (by rw [e3] at f; exact (Bool.or_eq_false_iff.1 f).1)), t.seen, t.who, t.mine⟩
      obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (n z e j m)
      simp [stored, Copy.disks, t.mine, e, Up.Held.Rosters.share, add_comm]
  · split_ifs with n
    · rw [val_pure, val_pure]; exact same _
    rw [val_bind, val_shift, val_map, val_bare,
      show R.targets.adds (S.whole κ) (covered (S.whole κ)) q y = .ask q fun b => .ret (b, y) by cases q <;> first | rfl | exact (n rfl).elim]
    refine (val_ask ..).trans_le ?_
    by_cases w : ∃ p name, q = .write p name
    · obtain ⟨p, name, rfl⟩ := w
      obtain ⟨⟨b, d'⟩, u, -, h2, h3⟩ := ans_write (R := R) (h := h) (φ := thin R) t.who p name
      rw [u, avg_pure, avg_pure]
      refine (val_ret ..).trans_le ((val_map ..).trans_le ?_)
      cases b
      · exact (val_pure (K₃ R h (S.whole κ)) _ c (y, d')).trans_le (le _ (c, y, d') _
          ⟨s, rfl, t.like, t.zero, t.seen, h2, t.mine.trans (by rw [show d'.disk = d.disk from h3])⟩)
      · refine (val_yields ((yields_shifted R h _ _ _ _ _ _ _).map _)).trans_le (le _ (_, y, d') _
          ⟨s, rfl, t.like, t.zero, t.seen, h2, funext fun r => funext fun a => funext fun k => ?_⟩)
        have := congrFun (congrFun (congrFun (h3.trans (if_pos rfl)) r) a) k
        simp only [Copy.wrote, t.mine] at this ⊢
        split_ifs at this ⊢ with o
        · rw [o.1, o.2.1, o.2.2]
        · rw [this]
    · refine avg_le_avg fun z u => ?_
      obtain ⟨h1, -, h3⟩ := ans_quiet (by simpa using n) (fun p name t => w ⟨p, name, t⟩) t.who z u
      refine (val_ret ..).trans_le ((val_map ..).trans_le ?_)
      rw [show after q z.1 c = pure c by cases q <;> first | rfl | exact (w ⟨_, _, rfl⟩).elim, val_pure]
      exact le _ (c, y, z.2) _ ⟨s, rfl, t.like, t.zero, t.seen, h3, t.mine.trans (by rw [h1])⟩
  · split_ifs with n
    swap; · rw [val_pure, val_pure]; exact same _
    refine ((val_map ..).trans ((val_shift R h _ (.list p _) _ y d).trans (val_ask ..))).trans_le
      (le_of_le_of_eq ?_ ((val_bind ..).trans (val_bare ..)).symm)
    obtain ⟨⟨z, d'⟩, u, h1, h2⟩ := ans_list (R := R) (h := h) (φ := thin R) t.who p (R.weights (added κ.table c.s.e) ρ)
    rw [u, avg_pure, avg_pure]
    rcases h2 with h2 | ⟨⟨k, i, x⟩, rfl, -, h2⟩
    · cases h2
      refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_pure ..).symm)
      exact same none
    have mine : c.mine = fun r n i => (d'.disk r n i).map (· + R.targets.ell r i • S.whole κ) := t.mine.trans (by rw [show d'.disk = _ from h1])
    have seen (z) (k') : update c.seen k true k' = (update y k (some z) k').isSome := by
      by_cases o : k' = k <;> simp [o, t.seen]
    refine (val_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
    rcases o : y k with _ | z <;> simp only [Option.elim]
    · have new : c.seen k = false := by rw [t.seen, o]; rfl
      rw [val_sample, val_list, ← t.like.e]
      split_ifs with room
      · refine avg_le_avg fun z _ => ?_
        exact le _ (_, _, d') _ ⟨_, rfl, ⟨rfl, by simp [Copy.listed, new], by simp [Copy.listed, new, t.like.lists], t.like.blocks,
          t.like.used, t.like.mus, t.like.stage, t.like.rest⟩, by simp [Copy.listed, new], seen _, h2, mine⟩
      · have : H < c.s.lists + 1 := by have := t.like.lists; simp only [n, true_and, not_lt] at room; omega
        exact (avg_le_avg fun z _ => (zero _ (_, _, d') (by simpa [Copy.listed, new] using this)).le).trans
          ((avg_const ..).trans_le zero_le)
    · have old : c.seen k = true := by rw [t.seen, o]; rfl
      rw [val_pure, val_pure]
      exact le _ (_, _, d') _ ⟨s, rfl, ⟨t.like.e, by simp [Copy.listed, old, t.like.fixed], by simp [Copy.listed, old, t.like.lists],
        t.like.blocks, t.like.used, t.like.mus, t.like.stage, t.like.rest⟩, by simpa [Copy.listed, old] using t.zero, seen z, h2, mine⟩
  · rw [val_map, val_map, val_sample, val_sample]; exact avg_le_avg fun y _ => same y
end Graupel.Proof.Two.Up.Tokens.Held
