import Moulin.Proof.Chain.WitPath
import Moulin.Proof.Gauss.Top.Wit
open Common.Hop
noncomputable section
namespace Moulin.Proof.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Box
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy Goes Play script onGame fixed_lower)
open Common.Hop (eval eval_bind eval_pure eval_call chance_on leaves_map)
open Shared.Gauss.Top (layered layered_shadow wins_by script_calls after_caps mass_one map_map)
attribute [local irreducible] least sampleInBall first points logRatio Coin.gn each pickOffset
theorem can_matrix (rho l) : Can (.lift (call (Call.ora (.a rho)))) l 0 l :=
  mem_bind (p := call (Ora.a rho)) (mem_pure table (0 : Mat)) (mem_pure _ _)
theorem can_digest (pk m l) : Can (.lift (digest (fun y => call (Call.ora (.h y))) pk m)) l mu0 l := by
  rw [digest_up]; exact Can.lift (mem_eval (noDraw_mu _ _)) l
theorem can_steer (r l) : Can (.mk (pickOffset r (fun y => call (Call.ora (.h y))) 0 mu0 (digits 0 0 0))) l (pick0 r) l := by
  have m := mem_eval (noDraw_steer r 0 mu0 0)
  rw [eval_steer] at m
  rw [digits_zero, steer_up]; exact Can.ora m l
theorem can_last {k z k'} (h : Does few (.use (.release 0 0)) k (some z) k') :
    Can (.mk (Option.join <$> (OptionT.mk (call (Call.under 0 (.use (.release 0 0))))).run)) [k] z [k'] :=
  mem_bind (answer_does h) (mem_pure _ _)
def pk0 : PK := ⟨rhoOf 0, 0, high 0⟩
theorem Can.then {α β : Type} {p : O α} {f : α → O β} {l a l'} {P : β → List KeyState → Prop} (h : Can p l a l')
    (h' : ∃ b l'', Can (f a) l' b l'' ∧ P b l'') : ∃ b l'', Can (p >>= f) l b l'' ∧ P b l'' :=
  let ⟨b, l'', u, v⟩ := h'; ⟨b, l'', h.bind u, v⟩
theorem honest_can (cls m) : ∃ f l, Can (honest cls offset m) [] f l ∧
    f = (m, ⟨take 48 full, 0 + shiftOf (pick0 cls.row).k, fun _ => false⟩) ∧ ∃ k, l = [k] ∧ k.live = some (pk0, 0) := by
  unfold honest
  refine Can.then (.discard (mem_bind (answer_key cls) (mem_pure _ _))) ?_
  refine Can.then (.discard (.step (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩))) ?_
  refine Can.then (.step (does_omega rfl)) ?_
  refine Can.then (.discard (.step (does_move2 rfl))) ?_
  refine Can.then (.step (does_opens rfl rfl rfl)) ?_
  refine Can.then (.discard (.step (does_move1 ⟨rfl, le_rfl, .inr rfl⟩))) ?_
  refine Can.then (.discard (.step (does_omega rfl))) ?_
  refine Can.then (.discard (.step (does_move2 rfl))) ?_
  refine Can.then (.discard (.step (does_use rfl (mem_block Nat.one_pos)))) ?_
  refine Can.then (.step (does_use rfl (mem_next1 rfl rfl (tries0_y _) Nat.one_pos))) ?_
  refine Can.then (can_matrix _ _) (Can.then (can_digest _ _ _) (Can.then (can_steer _ _) ?_))
  refine Can.then (.discard (.step (does_use rfl (mem_next2 rfl rfl rfl rfl)))) ?_
  exact Can.then (can_last (does_use rfl (mem_next3 rfl rfl rfl (tries0_y _)))) ⟨_, _, .pure _ _, rfl, _, rfl, rfl⟩
theorem small_shift (k) : size (centred (0 + shiftOf k)) ≤ 1 := by
  have one (x : Fq) (h : x = 0 ∨ x = 1 ∨ x = -1) : x.valMinAbs.natAbs ≤ 1 := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  refine Finset.sup_le fun p _ => one _ ?_
  simp only [zero_add, shiftOf]; split_ifs <;> simp
theorem forges_true {m z} (h : size (centred z) ≤ 1) : Hop.eval table (forges H pk0 [] m ⟨take 48 full, z, fun _ => false⟩) = true := by
  have ok : Hop.eval table (verify H pk0 m ⟨take 48 full, z, fun _ => false⟩) := by
    simp only [verify, recompute, digest, eval_bind, eval_pure, eval_call, table_h]
    exact ⟨h.trans_lt (by norm_num), trivial⟩
  rw [forges, eval_bind, eval_bind, eval_pure]; exact decide_eq_true ⟨ok, List.not_mem_nil⟩
theorem verdict_true {k : KeyState} {m z} (e : k.live = some (pk0, 0)) (t : k.tries.mus = []) (h : size (centred z) ≤ 1) :
    true ∈ (fixed table (verdict ⟨some (0, m, ⟨take 48 full, z, fun _ => false⟩), []⟩ [k])).support := by
  obtain ⟨cls, s, runs, shown, live, blocks, mus⟩ := k
  dsimp only at e t; subst e t
  have m := mem_eval (noDraw_forges m pk0 [] ⟨take 48 full, z, fun _ => false⟩)
  rw [forges_true h] at m
  exact mem_bind m (mem_pure _ _)
theorem answers : Answers := fun cls m => by
  refine ⟨offset, ?_, shut ..⟩
  obtain ⟨_, _, h, rfl, k, rfl, e⟩ := honest_can cls m
  rw [loose, chance_on]
  refine ENNReal.toReal_pos (mem_lazy _ table table_mem _ _ ?_) (PMF.apply_ne_top _ _)
  refine mem_bind (mem_pure _ _) (mem_bind (a := (_, [k])) ?_ (verdict_true (k := { k with tries := ⟨[], []⟩ }) (m := m) e rfl
    (small_shift (pick0 cls.row).k)))
  rw [handed, serve_map']; exact Shared.Gauss.Live.mem_map _ h

def opening : Play Call.Reply := [⟨.key .c32, some 0⟩, ⟨.under 0 (.mask 0 0), some (0 - wide _)⟩,
  ⟨.under 0 (.seed 0), some 0⟩, ⟨.under 0 .publish, some ((true, true), 0)⟩]
theorem goes_opening : ∃ k, Goes (onGame table) (signs few).host [] opening [k] ∧ k.live = some (pk0, 0) ∧ k.tries.mus = [] := by
  have low {x l r} (h : r ∈ (fixed table (answer few (step few) x l)).support) :
    r ∈ (fixed (onGame table) ((signs few).host x l)).support := fixed_lower table _ ▸ h
  exact ⟨_, .cons (low (answer_key _)) (.cons (low (answer_does (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩)))
    (.cons (low (answer_does (does_omega rfl))) (.cons (low (answer_does (does_opens rfl rfl rfl))) (.nil _)))), rfl, rfl⟩
theorem wins : Wins := fun forgery => by
  obtain ⟨k, go, e, t⟩ := goes_opening
  let o : Output := if forgery then ⟨some (0, [], ⟨take 48 full, 0, fun _ => false⟩), []⟩ else ⟨none, [(0, 0)]⟩
  have last : true ∈ (fixed (onGame table) ((signs few).last o [k])).support := by
    refine fixed_lower table _ ▸ ?_
    cases forgery
    · have : ∃ g ∈ [((0 : ℕ), (0 : Pair))], ∃ k' ∈ [k][g.1]?, ∃ x ∈ k'.live, Finds x.1.A x.2 g.2 :=
        ⟨_, List.mem_singleton_self _, k, rfl, _, e, ⟨by simp [size], by simp [size]⟩, image_zero⟩
      exact (PMF.mem_support_pure_iff ..).2 ((Bool.false_or _).trans (decide_eq_true this)).symm
    · exact verdict_true e t (by simp [size, centred])
  let p : Prog Call Call.Reply Output := (fun _ => o) <$> script opening
  have s (i) : (layered (.ora (.h [])) p : Quantum.Attacker Unit Call Call.Reply Output).shadow i =
      (fun _ => o) <$> script (⟨.ora (.h []), full⟩ :: opening) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (Shared.Gauss.Top.map_map _ (fun _ => o) _).symm))
  refine ⟨layered (.ora (.h [])) p, opening.length, opening.length + 1,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ o _)⟩⟩,
    fun i => s i ▸ script_calls _ o _, fun i => s i ▸ script_calls _ o _, fun i => s i ▸ leaves_map _ fun _ => ?_, ?_⟩
  · cases forgery <;> rfl
  rw [show (layered (.ora (.h [])) p : Quantum.Attacker Unit Call Call.Reply Output).shadow = _ from funext s]
  have go' : Goes (onGame table) (signs few).host ([] : List KeyState) (⟨.ora (.h []), full⟩ :: opening) [k] :=
    Goes.cons (x := Call.ora (.h [])) (s' := ([] : List KeyState)) (mem_pure (onGame table) (full, ([] : List KeyState))) go
  exact wins_by (signs few) table table_mem o (y := ((), ([] : List KeyState))) (mem_pure _ _) go' last
theorem witnesses : Witnesses := ⟨answers, wins⟩
end Moulin.Proof.Chain
