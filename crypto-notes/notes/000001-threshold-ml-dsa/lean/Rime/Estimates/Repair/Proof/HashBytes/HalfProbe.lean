import Rime.Estimates.Repair.Proof.HashBytes.HalfForge
import Rime.Estimates.Repair.Proof.HashBytes.HalfOpen
import Rime.Estimates.Repair.Proof.HashBytes.HalfRec
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvLeft
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Told
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Whole (Half)
open Rime.Estimates.Repair.Whole.Halving (checked seen)
open Rime.Estimates.Repair.Moves (openHost openHost_other seedFirst)
open Rime.Estimates.Repair.Moves.Seed.AnyEnd (openedBy)
open scoped ENNReal
variable {G : Setting} {T : Signer G}
def Seals (P : Public G) (q : Past G) : Prop := ∃ a r V b x gid, (a, r, .certification V P (b, x), gid) ∈ q.steps
def tossed (q : Past G) : Dig × (Party G → Key) := match (q.steps[1]? : Option (Repair.Run G × Reply G × Message G × Dig)) with
  | some (.two _ _ V _ _, .two e, _, _) => (V, fun j => (e j).1.coin) | _ => (0, 0)
def toss (f : Forgery G) (s : Now T) : Dig × (Party G → Key) := ((s.2.past.find? (Seals f.recoveryData.publicValues ·)).map tossed).getD (0, 0)
abbrev Shut := Bool × Bool × Key × Dig
def closing (f : Forgery G) (s : Now T) : Low T Shut :=
  found f s >>= fun x => (checked f s.1.description).via base >>= fun c =>
    (x.isSome, c.isSome, ·) <$> base (.h (.rho (toss f s).1 (toss f s).2))
def probe (E : Forgery G → Shut → Prop) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (law T) (opening T) (fun x s => (told x s).via signer) fun f s => (fun y => decide (E f y)) <$> closing f s
theorem still_checked (f : Forgery G) (o : Option (Description G)) : NoDraw (checked (T := T) f o) := by
  cases o
  · trivial
  · exact plain_noDraw (pl_check ..)
theorem still_found (f : Forgery G) (s : Now T) : NoDraw (found f s) := by
  unfold found; cases s.2.forged
  · exact noDraw_map _ (noDraw_via (plain_noDraw (pl_elim (pl_pure _) fun _ => pl_seals ..)) noDraw_base)
  · trivial
theorem still_closing (f : Forgery G) (s : Now T) : NoDraw (closing f s) :=
  noDraw_bind (still_found ..) fun _ => noDraw_bind (noDraw_via (still_checked ..) noDraw_base) fun _ => noDraw_map _ (noDraw_base _)
variable (g : (z : Ora T ⊕ Cell G) → Below T z)
theorem eval_closing (f : Forgery G) (s : Now T) : Hop.eval g (closing f s) = ((Hop.eval g (found f s)).isSome,
    (Hop.eval (plainly g) (checked f s.1.description)).isSome, at' g (.rho (toss f s).1 (toss f s).2)) := by
  simp only [closing, eval_bind, eval_map, eval_plainly]; rfl
theorem fixed_closing (φ : Shut → Bool) (f : Forgery G) (s : Now T) :
    fixed g (φ <$> closing f s) = .pure (φ (Hop.eval g (closing f s))) := by
  rw [fixed_map, fixed_eval g (still_closing f s), PMF.pure_map]
omit g
theorem opened_le (hc : ∀ x, Countable (T.A x)) (A : Attacker T) :
    (openedBy seen).chance A ≤ (probe fun f y => (y.2.1 ∧ Half f.recoveryData.publicValues.rho) ∨ y.1).chance A := by
  have := countable_below hc
  have first : seedFirst T .weak = _ := raise_lower _
  rw [openedBy, first, probe, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le' _ _ _ fun g => ?_)
  rw [(fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g, (fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g]
  have nd (i : Party G) {γ} (f : Key → γ) (d : γ) : NoDraw (if Honest i then f <$> cell (T := T) (.seed i .host) else pure d) := by
    split_ifs
    · exact fun _ => trivial
    · trivial
  rw [fixed_eval g (noDraw_bind (noDraw_each fun i => nd i _ _) fun _ => ?_), opening,
    fixed_eval g (noDraw_map _ (noDraw_each fun i => by simpa using nd i id 0)), avg_pure, avg_pure]
  swap
  · trivial
  have e : (fun i => (Hop.eval g (if Honest i then some <$> cell (T := T) (.seed i .host) else pure none)).map fun x => (G.W.identity.gen x).1) =
      fun i => if h : Honest i then some (G.W.identity.gen (Hop.eval g (if Honest i then cell (T := T) (.seed i .host) else pure 0))).1 else none := by
    funext i; split_ifs <;> rfl
  simp only [eval_bind, eval_map, eval_each, eval_pure, begin, e]
  refine val_le_top (Same g) (·.2.forged.isSome) (fun _ _ => PMF.coe_le_one ..) (fun a t h => ?_) (fun x t h r hr => ?_)
    (fun a s t h => ?_) (fun x s t F F' h one top rel => ?_) _ _ _ ⟨rfl, rfl, rfl, by simp, fun i h => by simp only [h, dif_pos, if_pos]; rfl⟩
  · obtain ⟨y, e, hy⟩ := fixed_found g a t
    have : Hop.eval g (found a t) = y := (PMF.mem_support_pure_iff ..).1
      (((fixed_eval g (still_found a t)).symm.trans e) ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    rw [fixed_closing, PMF.pure_apply, if_pos (by simp [eval_closing, this, hy h])]
  · obtain ⟨n, o, q, rfl⟩ | ⟨u, -⟩ := told_cases x
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
    obtain ⟨y, e, -⟩ := refused_fixed g x
    rw [u, serve, if_pos (.inr h), Hop.via_map, fixed_map, e, PMF.pure_map] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  · obtain rfl := h.1
    rw [fixed_closing, seen, Hop.via_map, fixed_map, fixed_eval g (noDraw_via (still_checked a _) noDraw_base), PMF.pure_map, eval_plainly,
      PMF.pure_apply, PMF.pure_apply]
    split_ifs with u v
    · exact le_rfl
    · exact (v (by simpa [eval_closing] using .inl (by simpa using u))).elim
    · exact zero_le
    · exact le_rfl
  · obtain rfl := h.1
    obtain ⟨n, o, q, rfl⟩ | ⟨u, u'⟩ := told_cases x
    · rw [told_spare, Moves.openHost_spare, Hop.via_pure, fixed_pure, fixed_pure, avg_pure, avg_pure]; exact rel _ _ _ h
    rw [u, openHost_other u']
    obtain ⟨y, e, e'⟩ := refused_fixed g x
    by_cases o : x.isOra
    · rw [serve, if_pos (.inl o), Hop.via_map, fixed_map, e, e' _ o, PMF.pure_map, avg_pure, avg_pure]; exact rel _ _ _ h
    obtain ⟨l, el⟩ := fixed_brought g t.1 x
    rw [serve, if_neg (by simp [o, h.2.1]), Hop.via_bind, fixed_bind, el, PMF.pure_bind]
    split
    · rw [Hop.via_map, fixed_map, e, PMF.pure_map, avg_pure, top _ _ rfl, ← avg_const (fixed g _) 1]; exact avg_le_avg fun _ _ => one _
    · obtain ⟨q, e₁, e₂, nf⟩ := work_law g x t h o
      have st := leaves_fixed g (leaves_via (if x.isOra then base else priv (partyOf t.1 x)) (answer_steady x t.1))
      rw [e₁, e₂, avg_map]
      refine avg_le_avg fun r hr => rel _ _ _ ?_
      have := st (r.1, r.2.1) (by rw [← answer₁, e₂]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
      exact ⟨rfl, nf r hr, this.1.trans h.2.2.1, this.2.2 h.2.2.2.1, fun i hi => (congrFun this.2.1 i).trans (h.2.2.2.2 i hi)⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.Told
