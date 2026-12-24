import Ml87.Glaze.Centred.Game.Proof.Honest.Correct
import Ml87.Glaze.Groups.Proof.Honest.Block
import Ml87.Glaze.Groups.Proof.Honest.Relay
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Correct` for keys on small groups.
/-! # The honest run of the joined form: the verifier accepts what Combine returns -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
variable {Γ : Setting} {σ α β : Type}

theorem combine_accepts {H R} {k : Public} {msg x p u z s} (hp : pickAt H R k (muAt H k.pk msg) x = some p) (hs : combine k u p z = some s) :
    accAt H k.pk msg s := by
  have ct (o : Out) : Common.take 64 o = List.ofFn (seedOf o) := List.ext_getElem
    (by rw [Common.take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => by
      simp only [Common.take, List.getElem_take, List.getElem_ofFn, seedOf]; rfl
  have c := (fit_of_pick hp).2
  have e : List.ofFn p.seed = Common.take 64 (H (muAt H k.pk msg ++ w1Encode p.high)) := by
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact (ct _).symm
  unfold combine at hs
  obtain ⟨ok, e'⟩ := Option.ite_none_right_eq_some.1 hs
  cases e'
  dsimp only [accAt, Public.pk, PK.of] at ok e ⊢
  rw [← c, funext ok.2.1]
  exact ⟨⟨ok.1, e⟩, ok.2.2⟩

variable {g : Table Γ} {J : Job Γ} {pub : Public × Pair}
/-- Each result is a valid signature or none. -/
def Valid (g : Table Γ) (J : Job Γ) (pub : Public × Pair) (p : PMF (Option Sig × σ)) : Prop :=
  Cpl (fun r _ => ∀ s ∈ r.1, accAt g.H pub.1.pk J.M s) p (.pure ())
/-- Any first part, and the rest. -/
theorem valid_act {O RO} {𝒮 : Scheme (types Γ) O RO} {h : (x : Act 𝒮) → σ → PMF (x.Ans × σ)} {m : Lead 𝒮 α} {f : α → Lead 𝒮 Sig} {s}
    (rest : ∀ v s, Valid g J pub (lawWith h (f v).run s)) : Valid g J pub (lawWith h (m >>= f).run s) := by
  rw [run_bind, lawWith_seq]
  refine Cpl.skip (any _) ?_
  rintro ⟨_ | _, u⟩ -
  exacts [Coupled.pure nofun, rest _ u]
variable {h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (g y, s))
include oracle
theorem valid_block (b s) : Valid g J pub (lawWith h (J.block pub b).run s) := by
  rw [Job.block]
  dsimp only
  refine valid_act fun cm s => ?_
  have o y := oracle y s
  refine cpl_eq (run_read (read_leaves o)) (cpl_eq (run_read (read_tree o)) (cpl_eq (run_read (read_ora o _)) (cpl_eq (run_read (read_ora o _)) (valid_act fun seeds s => ?_))))
  have o y := oracle y s
  refine cpl_eq (run_read (read_mu o _)) (cpl_eq (run_read (read_picks o)) (valid_act fun os s => ?_))
  split
  · rename_i n p hf
    obtain ⟨m, _, hm⟩ := of_called hf
    split_ifs at hm
    obtain ⟨p', hp, eq⟩ := Option.map_eq_some_iff.1 hm
    cases eq
    refine valid_act fun _ s => valid_act fun z s => ?_
    cases hc : combine pub.1 pub.2 p (∑ i ∈ J.S, z i) with
    | none => exact Coupled.pure fun _ e => by cases e
    | some x => exact Coupled.pure fun _ e => by cases e; exact combine_accepts hp hc
  · exact Coupled.pure fun _ e => by cases e
theorem valid_blocks (l : List ℕ) (s) : Valid g J pub (lawWith h (l.firstM (J.block pub)).run s) := by
  induction l generalizing s with
  | nil => exact Coupled.pure fun _ e => by cases e
  | cons b l ih =>
    change Cpl _ (lawWith h ((J.block _ b).run >>= _) s) _
    rw [lawWith_seq]
    refine Cpl.skip (valid_block oracle b s) ?_
    rintro ⟨_ | x, s⟩ e
    · exact ih s
    · exact Coupled.pure e
omit oracle

section Game
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (G : (x : O) → RO x) (M : Model 𝒮)
theorem carried_oracle (code S y u) : under (game G M) (carry code S) (.oracle y) u = .pure (G y, u) := by
  simp only [under, carry, lawWith_map, game, Model.answer, fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]
theorem game_pub (x) (c : Config 𝒮) : ∀ r ∈ (game G M x c).support, r.2.log.pub = c.log.pub := by
  cases x <;> simp only [game, Model.answer] <;> (try split_ifs) <;>
    simp only [fixed_map, fixed_bind, Pg.pure_eq, fixed_ret, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] <;>
    first | (rintro _ rfl; rfl) | (rintro _ ⟨_, -, rfl⟩; rfl) | (rintro _ ⟨_, -, _, -, rfl⟩; rfl)
/-- No valid run, no chance of a signature that the verifier refuses. -/
theorem never_refused (C S code) (K : Public × Pair → Prog (Act 𝒮) Act.Ans (Option Sig))
    (verify : ∀ pub s, fixed G (𝒮.verify pub pub.1.pk J.M s) = .pure (accAt g.H pub.1.pk J.M s))
    (valid : ∀ pub u, Valid g J pub (lawWith (under (game G M) (carry code S)) (K pub) u)) :
    fixed G (M.game C (returns J.M fun ok _ => ¬ ok) (carrying S K code)) True = 0 := by
  rw [PMF.apply_eq_zero_iff, Model.game, mem_support_fixed_bind]
  rintro ⟨⟨o, c⟩, hr, win⟩
  rw [Model.play, mem_support_fixed_bind] at hr
  obtain ⟨⟨pub, st, sh⟩, -, hr⟩ := hr
  simp only [fixed_serve] at hr
  obtain rfl : c.log.pub = pub := lawWith_inv (h := game G M) (Inv := fun c => c.log.pub = pub) (fun x c e r m => (game_pub G M x c r m).trans e) _ rfl _ hr
  change _ ∈ (lawWith (game G M) _ _).support at hr
  rw [carrying, lawWith_map, lawWith_serve', PMF.map_comp] at hr
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨_, ok⟩ := (valid _ _).support hr
  cases o with
  | none => simp [returns] at win
  | some s =>
    simp only [returns, Option.elim_some, fixed_map, verify, PMF.pure_map, PMF.mem_support_pure_iff, eq_iff_iff, true_iff] at win
    exact win (ok s (congrArg Prod.fst e))
end Game
theorem correct : Correct := fun Γ Qa Qs C J => zero_of_fixed _ _ fun g => never_refused (g := g) g _ C _ _ _
  (fun _ _ => (reads_fixed g).accepts (fun _ => rfl) ..) fun _ _ => valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ _ =>
    valid_act fun _ _ => valid_blocks (carried_oracle g _ _ _) _ _

/-- The part of a table of the pool's world that the blocks read. -/
def lower (G : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y) : Table Γ | .inl x => G (.inl x) | .inr z => G (.inr (.inl z))
theorem valid_lead₂ {τ step} {G} {h : (x : Act (stepped τ step)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (last s) :
    Valid (lower G) J pub (lawWith h (J.lead₂ pub last).run s) := by
  refine valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ _ => valid_act fun _ u => ?_
  change Cpl _ (lawWith h (Prog.via _ _) u) _
  rw [lawWith_via]
  refine valid_blocks (fun y s => ?_) _ _
  rcases y with y | y <;> exact (lawWith_call ..).trans (oracle ..)
theorem correct₂ : Correct₂ := fun Γ τ Qa Qs C J last => zero_of_fixed _ _ fun G => never_refused (g := lower G) G _ C _ _ _
  (fun _ _ => (reads_fixed G).accepts (fun _ => rfl) ..) fun _ u => valid_lead₂ (step := step₂ false) (carried_oracle G _ _ _) last u

end Glaze.Game.Joined.Run
