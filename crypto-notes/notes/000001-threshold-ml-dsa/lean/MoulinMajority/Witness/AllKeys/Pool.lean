import Moulin.Proof.Chain.WitAll
import MoulinMajority.Witness.AllKeys.Base
import MoulinMajority.Witness.AllKeys.Claims
open Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full pk0 offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges forges_true mem_eval ring_left)
open Shared.Gauss.Live (Goes Play script onGame fixed_lower)
open Shared.Gauss.Top (wins_by)
variable {σ α β : Type}

def Can (h : (x : IdealSigner.Call) → σ → X (x.Reply × σ)) (p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α) (s : σ) (a : α) (s' : σ) : Prop :=
  (some a, s') ∈ (fixed table (p.run.serve h s)).support
variable {h : (x : IdealSigner.Call) → σ → X (x.Reply × σ)}
theorem Can.bind {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α} {f : α → OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) β} {s a s' b s''}
    (u : Can h p s a s') (v : Can h (f a) s' b s'') : Can h (p >>= f) s b s'' := by
  show _ ∈ (fixed table ((p.run.bind fun | some a => (f a).run | none => Pure.pure none).serve h s)).support
  rw [Law.serve_bind]; exact mem_bind u v
theorem Can.pure (a : α) (s : σ) : Can h (Pure.pure a) s a s := mem_pure _ _
theorem Can.discard {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α} {s a s'} (u : Can h p s a s') : Can h (Functor.discard p) s () s' :=
  Can.bind u (.pure _ _)
theorem Can.then {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α} {f : α → OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) β} {s a s'} {P : β → σ → Prop}
    (u : Can h p s a s') (v : ∃ b s'', Can h (f a) s' b s'' ∧ P b s'') : ∃ b s'', Can h (p >>= f) s b s'' ∧ P b s'' :=
  let ⟨b, s'', w, x⟩ := v; ⟨b, s'', u.bind w, x⟩
theorem Can.at {κ x v s s'} (m : (some v, s') ∈ (fixed table (h (.under κ x) s)).support) : Can h (stepAt κ x) s v s' :=
  mem_bind m (mem_pure _ _)
theorem Can.key {cls n s s'} (m : (some n, s') ∈ (fixed table (h (.key cls) s)).support) :
    Can h (.mk (call (IdealSigner.Call.key cls))) s n s' := mem_bind m (mem_pure _ _)
theorem pos_on {h : (x : IdealSigner.Call) → List KeyState → X (x.Reply × List KeyState)} {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output} {o l}
    (c : Can h p [] o l) (v : true ∈ (fixed table (verdict o l)).support) :
    0 < (Game.on Ora.law (pure ((), [])) h verdict).chance (fun _ => (·.getD ⟨none, []⟩) <$> p.run) := by
  rw [Hop.chance_on]
  refine ENNReal.toReal_pos (mem_lazy _ table table_mem _ _ ?_) (PMF.apply_ne_top _ _)
  refine mem_bind (mem_pure _ _) (mem_bind (a := (o, l)) ?_ v)
  rw [serve_map']; exact Shared.Gauss.Live.mem_map _ c

theorem guess_true {l : List KeyState} {k : KeyState} (e : l[1]? = some k) (hk : k.live = some (pk0, 0)) :
    true ∈ (fixed table (verdict ⟨none, [(1, 0)]⟩ l)).support := by
  have : ∃ g ∈ [((1 : ℕ), (0 : Pair))], ∃ k' ∈ l[g.1]?, ∃ x ∈ k'.live, Finds x.1.A x.2 g.2 :=
    ⟨_, List.mem_singleton_self _, k, e, _, hk, ⟨by simp [size], by simp [size]⟩, Chain.image_zero⟩
  exact (PMF.mem_support_pure_iff ..).2 ((Bool.false_or _).trans (decide_eq_true this)).symm
theorem forge_true {l : List KeyState} {k : KeyState} (e : l[1]? = some k) (hk : k.live = some (pk0, 0)) (t : k.tries.mus = []) :
    true ∈ (fixed table (verdict ⟨some (1, [], ⟨take 48 full, 0, fun _ => false⟩), []⟩ l)).support := by
  obtain ⟨cls, s, runs, shown, live, ⟨blocks, mus⟩⟩ := k
  dsimp only at hk t; subst hk t
  have m := mem_eval (noDraw_forges [] pk0 [] ⟨take 48 full, 0, fun _ => false⟩)
  rw [forges_true (by simp [size, centred])] at m
  simp only [verdict, e]
  exact mem_bind m (mem_pure _ _)
theorem does_dead {C : Caps} {k : KeyState} {rid D ω Xi} (h : k.runs.lookup 0 = some ⟨rid, D, some ω, Xi⟩)
    (h' : k.shown = none) (s : k.s = keyOf signsD) : Does C .publish k (bits k.cls.row k.s, opened 0 k.s 0)
      { k with shown := some (0, opened 0 k.s 0), live := none } := by
  simp only [Does, IdealSigner.step, h, h']
  refine mem_bind (mem_pure table (0 : Mat)) (mem_bind (any_mem 0) ?_)
  rw [if_neg (by rw [s]; exact dies_at _)]; exact mem_pure _ _

def Fits : IdealSigner.Step → KeyState → Prop
  | .use (.block ..), k => k.tries.blocks = []
  | .use (.commit ..), k => k.tries.mus = []
  | _, _ => True
theorem agree_pool {C : Caps} {l : List KeyState} (rb : (l.map (·.tries.blocks.length)).sum < C.blocks)
    (ro : (l.map (·.tries.mus.length)).sum < C.opens) (x : IdealSigner.Step) (k : KeyState) (f : Fits x k) :
    hostP C (.under l.length x) (l ++ [k]) = box C (.under l.length x) (l ++ [k]) := by
  rcases x with _ | _ | _ | _ | ⟨_ | _ | _ | _⟩ <;> try rfl
  · simp only [hostP]; rw [if_pos]; simp only [Fits] at f; simp [Room, f]; simpa [Function.comp_def] using rb
  · simp only [hostP]; rw [if_pos]; simp only [Fits] at f; simp [Room, f]; simpa [Function.comp_def] using ro
  · simp only [hostP]; exact if_pos trivial
  · simp only [hostP]; exact if_pos trivial
theorem one_try {C : Caps} {hh : (x : IdealSigner.Call) → List KeyState → X (x.Reply × List KeyState)} (cls : Moulin.Proof.Class) (l : List KeyState)
    (hk : ∀ cls, hh (.key cls) l = box C (.key cls) l)
    (agree : ∀ x k, Fits x k → hh (.under l.length x) (l ++ [k]) = box C (.under l.length x) (l ++ [k]))
    (hl : l.length < C.keys) (hb : 0 < C.blocks) (ho : 0 < C.opens) : ∃ u s', Can hh (oneAttempt cls l.length offset) l u s' ∧
      ∃ k, s' = l ++ [k] ∧ k.live = some (pk0, 0) ∧ k.tries.blocks.length = 1 ∧ k.tries.mus.length = 1 := by
  unfold oneAttempt
  refine Can.then (.discard (Can.key (by rw [hk]; exact ans_key cls hl zero_key))) ?_
  refine Can.then (.discard (Can.at (by rw [agree (.mask 0 0)]; exacts [ans_last (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩), trivial]))) ?_
  refine Can.then (.discard (Can.at (by rw [agree (.seed 0)]; exacts [ans_last (does_omega rfl), trivial]))) ?_
  refine Can.then (.discard (Can.at (by rw [agree .publish]; exacts [ans_last (does_opens rfl rfl rfl), trivial]))) ?_
  refine Can.then (.discard (Can.at (by rw [agree (.use (.block 0 fun _ => offset))]; exacts [ans_last (does_use rfl (mem_block hb)), rfl]))) ?_
  refine Can.then (.discard (Can.at (by
    rw [agree (.use (.commit 0 0 [] 0))]; exacts [ans_last (does_use rfl (mem_next1 rfl rfl (tries0_y _) ho)), rfl]))) ?_
  refine Can.then (.discard (Can.at (by
    rw [agree (.use (.test 0 0 0))]; exacts [ans_last (does_use rfl (mem_next2 rfl rfl rfl rfl)), trivial]))) ?_
  exact ⟨_, _, .discard (Can.at (by
    rw [agree (.use (.release 0 0))]; exacts [ans_last (does_use rfl (mem_next3 rfl rfl rfl (tries0_y _))), trivial])),
    _, rfl, rfl, rfl, rfl⟩

theorem tries_on {C : Caps} {hh : (x : IdealSigner.Call) → List KeyState → X (x.Reply × List KeyState)}
    (hk : ∀ cls l, hh (.key cls) l = box C (.key cls) l)
    (a0 : ∀ x k, Fits x k → hh (.under 0 x) ([] ++ [k]) = box C (.under 0 x) ([] ++ [k]))
    (a1 : ∀ k0 : KeyState, k0.tries.blocks.length = 1 → k0.tries.mus.length = 1 → ∀ x k, Fits x k →
      hh (.under 1 x) ([k0] ++ [k]) = box C (.under 1 x) ([k0] ++ [k]))
    (hc : C.keys = 2) (hb : 0 < C.blocks) (ho : 0 < C.opens) :
    0 < (Game.on Ora.law (pure ((), [])) hh verdict).chance (twoAttempts offset) := by
  obtain ⟨_, _, c0, k0, rfl, -, b0, m0⟩ := one_try (hh := hh) .c32 [] (fun cls => hk cls _) a0 (by simp [hc]) hb ho
  obtain ⟨_, _, c1, k1, rfl, l1, -, -⟩ := one_try (hh := hh) .c128 [k0] (fun cls => hk cls _) (a1 k0 b0 m0) (by simp [hc]) hb ho
  exact pos_on (c0.bind (c1.bind (.pure _ _))) (guess_true rfl l1)
theorem tries_pool : 0 < (pooled (pair 2 2)).chance (twoAttempts offset) := by
  rw [pooled_on]
  exact tries_on (fun _ _ => rfl) (agree_pool (l := []) (by simp [pair]) (by simp [pair]))
    (fun k0 b0 m0 => agree_pool (l := [k0]) (by simp [pair, b0]) (by simp [pair, m0])) rfl (by decide) (by decide)
theorem tries_signs (b n : ℕ) (hb : 0 < b) (hn : 0 < n) : 0 < (idealGame (pair b n)).chance (twoAttempts offset) := by
  rw [signs_on]
  exact tries_on (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) rfl hb hn
theorem ans_len {C : Caps} {l : List KeyState} {κ : ℕ} {k : KeyState} {x : IdealSigner.Step} {v k'} (e : l.length = κ)
    (h : Does C x k v k') : (some v, l ++ [k']) ∈ (fixed table (box C (.under κ x) (l ++ [k]))).support :=
  e ▸ ans_last h
theorem pos_of {h : (x : IdealSigner.Call) → List KeyState → X (x.Reply × List KeyState)} {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output}
    (c : ∃ o l, Can h p [] o l ∧ true ∈ (fixed table (verdict o l)).support) :
    0 < (Game.on Ora.law (pure ((), [])) h verdict).chance (fun _ => (·.getD ⟨none, []⟩) <$> p.run) :=
  let ⟨_, _, c, v⟩ := c; pos_on c v
theorem after_dead_pool {k : KeyState} (hk : k.tries = ⟨[], []⟩) : ∃ b s'', Can (hostP (pair 1 1))
    (oneAttempt .c32 1 offset >>= fun _ => pure (⟨none, [(1, 0)]⟩ : Box.Output)) [k] b s'' ∧
      true ∈ (fixed table (verdict b s'')).support := by
  obtain ⟨_, _, c1, k1, rfl, l1, -, -⟩ := one_try (hh := hostP (pair 1 1)) .c32 [k] (fun _ => rfl)
    (agree_pool (by simp [pair, hk]) (by simp [pair, hk])) (by simp [pair]) (by decide) (by decide)
  exact ⟨_, _, c1.bind (.pure _ _), guess_true rfl l1⟩
theorem dies_pool : 0 < (pooled (pair 1 1)).chance (dies offset) := by
  rw [pooled_on]; unfold dies; refine pos_of ?_
  refine Can.then (.discard (Can.key (ans_key (C := pair 1 1) (l := []) .c32 (by decide) keyD_mem))) ?_
  refine Can.then (.discard (Can.at (ans_last (C := pair 1 1) (l := []) (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩)))) ?_
  refine Can.then (.discard (Can.at (ans_last (C := pair 1 1) (l := []) (does_omega rfl)))) ?_
  refine Can.then (Can.at (ans_last (C := pair 1 1) (l := []) (does_dead rfl rfl rfl))) ?_
  split
  · exact absurd ‹_› (dies_at _)
  exact after_dead_pool rfl

def opening2 : Play IdealSigner.Call.Reply := [⟨.key .c32, some 0⟩, ⟨.key .c32, some 1⟩,
  ⟨.under 1 (.mask 0 0), some (0 - Chain.wide _)⟩, ⟨.under 1 (.seed 0), some 0⟩, ⟨.under 1 .publish, some ((true, true), 0)⟩]
def winOut (forgery : Bool) : Box.Output :=
  if forgery then ⟨some (1, [], ⟨take 48 full, 0, fun _ => false⟩), []⟩ else ⟨none, [(1, 0)]⟩
theorem win_true (forgery : Bool) {l : List KeyState} {k : KeyState} (e : l[1]? = some k) (hk : k.live = some (pk0, 0))
    (t : k.tries.mus = []) : true ∈ (fixed table (verdict (winOut forgery) l)).support := by
  cases forgery; exacts [guess_true e hk, forge_true e hk t]
def first0 : KeyState := ⟨.c32, 0, [], none, none, ⟨[], []⟩⟩
theorem goes_pool : ∃ k, Goes (onGame table) (pooled (pair 1 1)).host [] (⟨.ora (.h []), full⟩ :: opening2) [first0, k] ∧
    k.live = some (pk0, 0) ∧ k.tries.mus = [] := by
  have low {x l r} (h : r ∈ (fixed table (hostP (pair 1 1) x l)).support) :
      r ∈ (fixed (onGame table) ((pooled (pair 1 1)).host x l)).support := fixed_lower table _ ▸ h
  exact ⟨_, .cons (low (mem_pure table (full, []))) (.cons (low (ans_key (C := pair 1 1) (l := []) .c32 (by decide) zero_key))
    (.cons (low (ans_key (C := pair 1 1) (l := [first0]) .c32 (by decide) zero_key))
    (.cons (low (ans_len (C := pair 1 1) (l := [first0]) rfl (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩)))
    (.cons (low (ans_len (C := pair 1 1) (l := [first0]) rfl (does_omega rfl)))
    (.cons (low (ans_len (C := pair 1 1) (l := [first0]) rfl (does_opens rfl rfl rfl))) (.nil _)))))), rfl, rfl⟩
theorem wins_pool (forgery : Bool) :
    0 < (pooled (pair 1 1)).chance fun _ => (fun _ => winOut forgery) <$> script (⟨.ora (.h []), full⟩ :: opening2) := by
  obtain ⟨k, go, e, t⟩ := goes_pool
  exact wins_by (pooled (pair 1 1)) table table_mem (winOut forgery) (y := ((), [])) (mem_pure _ _) go
    (fixed_lower table _ ▸ win_true forgery (l := [first0, k]) rfl e t)
end MoulinMajority.AllKeys.Witness
