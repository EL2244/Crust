import MoulinMajority.Strong.Proof.WrapIdeal
import Common.Ladder.Main
/-! # The wrapper above the layer that answers key generation with no key -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.OneKey (omega0 fixed_play lazy_le_cover avg_le_maps Upper fixed_below_ask fixed_second')
open MoulinMajority.OnBytes (Cells coreHost laid moves_serve fixed_moves moves_kept cellLaw)
open Shared.Gauss.Core (support_fixed)
open Common.Hop (leaves_map leaves_bind second play)
attribute [local irreducible] pickOffset least Moulin.Proof.moved first
variable (C : Caps) (G : (z : Ora ⊕ Bytes) → Cells z)

abbrev Code := Row → PK → Vec 6 Fq → (u : IdealSigner.Use) → Attempts × Cover → P (Option (u.Value × Attempts × Cover))
def atop {τ : Type} (hc : (x : Reduction.Ask) → τ → P (x.Reply × τ)) (x : Call) (t : Upper × τ) : PMF (x.Reply × Upper × τ) :=
  fixed G (Law.nest (coreHost C) (Hop.under Ora.Ans hc) x t)
section
variable {τ : Type} (hc : (x : Reduction.Ask) → τ → P (x.Reply × τ))
theorem over_hash (y u t) : atop C G hc (.ora (.h y)) (u, t) = (fixed (fun y => G (.inr y)) (hc (.hashCall y) t)).map fun r => (r.1, u, r.2) := by
  rw [atop, Law.nest, fixed_map, show coreHost C (.ora (.h y)) u = .ask (.inl (.hashCall y)) fun o => .ret (o, u) from rfl, fixed_below_ask,
    PMF.map_comp]; rfl
theorem over_use (v u t) : atop C G hc (.under 0 (.use v)) (u, t) = (fixed (fun y => G (.inr y)) (hc (.use v) t)).map fun r => (r.1, u, r.2) := by
  rw [atop, Law.nest, fixed_map, show coreHost C (.under 0 (.use v)) u = .ask (.inl (.use v)) fun o => .ret (o, u) from rfl, fixed_below_ask,
    PMF.map_comp]; rfl
theorem over_a (rho A ω k t) : atop C G hc (.ora (.a rho)) ((A, ω, k), t) = .pure (laid G ω A (.a rho), (A, ω, k), t) := by
  have e : coreHost C (.ora (.a rho)) (A, ω, k) = if rho = rhoOf ω then .ret (A, A, ω, k) else
    .ask (.inr (.a rho)) fun o => .ret (o, A, ω, k) := rfl
  rw [atop, Law.nest, e, laid]
  split_ifs <;> rfl
theorem over_move {x : IdealSigner.Step} (h : x ≠ .publish) (h' : ∀ u, x ≠ .use u) (A ω k t) :
    atop C G hc (.under 0 x) ((A, ω, some k), t) = (fixed G (keygenFree C (some ω) x k)).map
      fun | some r => (some r.1, (A, ω, some r.2), t) | none => (none, (A, ω, some k), t) := by
  have e : coreHost C (.under 0 x) (A, ω, some k) =
      (fun | some r => (some r.1, A, ω, some r.2) | none => (none, A, ω, some k)) <$> keygenFree C (some ω) x k := by
    cases x with
    | publish => exact (h rfl).elim
    | use u => exact (h' u rfl).elim
    | _ => rfl
  rw [atop, Law.nest, e, serve_map, moves_serve, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext r; cases r <;> rfl
theorem over_publish (A ω k t) : atop C G hc (.under 0 .publish) ((A, ω, some k), t) =
    if omega0 k ≠ none ∧ k.shown = none then (fixed (fun y => G (.inr y)) (hc (.publish k.cls (rhoOf ω)) t)).bind fun r => match r.1 with
      | some T => (unif Moulin.Proof.Quotient).map fun U => (some ((true, true), Chain.raised T U), (A, ω,
          some { k with shown := some (U, Chain.raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) }), r.2)
      | none => .pure (none, (A, ω, some k), r.2)
    else .pure (none, (A, ω, some k), t) := by
  have e : coreHost C (.under 0 .publish) (A, ω, some k) = match k.runs.lookup 0, k.shown with
    | some { ω := some _, .. }, none => .ask (.inl (.publish k.cls (rhoOf ω))) fun
      | some T => .draw (unif Moulin.Proof.Quotient) fun U => .ret (some ((true, true), Chain.raised T U), A, ω,
          some { k with shown := some (U, Chain.raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) })
      | none => .ret (none, A, ω, some k)
    | _, _ => pure (none, A, ω, some k) := rfl
  rw [atop, Law.nest, e, omega0]
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  dsimp only
  rcases List.lookup 0 runs with _ | ⟨rid, D, _ | ω', Xi⟩
  · rw [if_neg (by simp)]; rfl
  · rw [if_neg (by simp)]; rfl
  rcases shown with _ | shown
  swap; · rw [if_neg (by simp)]; rfl
  rw [if_pos (by simp), fixed_map, ← fixed_second' G]
  refine (congrArg _ (fixed_bind ..)).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun ⟨r, t⟩ => ?_)))
  cases r
  · exact PMF.pure_map ..
  · exact (PMF.map_bind ..).trans (congrArg _ (funext fun U => PMF.pure_map ..))
end

/-! ## A state kept beside that of the core game -/
structure Along {τ : Type} (code : τ → Code) (hc : (x : Reduction.Ask) → τ → P (x.Reply × τ)) (st : τ → Chain.State)
    (mk : τ → (x : Reduction.Ask) → x.Reply × Chain.State → τ) (keep : τ → Chain.State → τ) : Prop where
  host : ∀ x t, hc x t = (fun y => (y.1, mk t x y)) <$> reply (code t) x (st t)
  hash : ∀ t y r, mk t (.hashCall y) r = keep t r.2
  publish : ∀ t c k r, mk t (.publish c k) r = keep t r.2
  same : ∀ t, keep t (st t) = t
def lifted {τ : Type} (mk : τ → (x : Reduction.Ask) → x.Reply × Chain.State → τ) (keep : τ → Chain.State → τ) (t : τ) :
    (x : Call) → x.Reply → Chain.State → τ
  | .under 0 (.use u), v, s => mk t (.use u) (v, s)
  | _, _, s => keep t s
theorem over_beside {τ : Type} {code hc st mk keep} (b : Along (τ := τ) code hc st mk keep) (x u t) : atop C G hc x (u, t) =
    (atop C G (reply (code t)) x (u, st t)).map fun r => (r.1, r.2.1, lifted mk keep t x r.1 r.2.2) := by
  obtain ⟨A, ω, k⟩ := u
  have same (x : Call) (v : x.Reply) (u : Upper) (e : lifted mk keep t x v (st t) = keep t (st t)) : PMF.pure (v, u, t) =
      (PMF.pure (v, u, st t)).map fun r : x.Reply × Upper × Chain.State => (r.1, r.2.1, lifted mk keep t x r.1 r.2.2) := by
    rw [PMF.pure_map]; dsimp only; rw [e, b.same]
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | j, y⟩
  · simp only [over_hash, b.host, fixed_map, PMF.map_comp, comp_def, b.hash]; rfl
  · rw [over_a, over_a]; exact same (.ora (.a rho)) _ _ rfl
  · exact same (.ora (.tie rid w)) _ _ rfl
  · cases k <;> exact same (.key cls) _ _ rfl
  swap; · refine Eq.trans ?_ ((same (.under (j + 1) y) none (A, ω, k) rfl).trans (congrArg _ ?_)) <;> cases k <;> cases y <;> rfl
  by_cases h : ∃ v, y = .use v
  · obtain ⟨v, rfl⟩ := h
    simp only [over_use, b.host, fixed_map, PMF.map_comp, comp_def]; rfl
  rcases k with _ | k
  · refine Eq.trans ?_ ((same (.under 0 y) none (A, ω, none) ?_).trans (congrArg _ ?_)) <;> cases y <;>
      first | rfl | exact (h ⟨_, rfl⟩).elim
  by_cases h1 : y = .publish
  · subst h1
    simp only [over_publish, b.host, fixed_map, PMF.bind_map, comp_def, b.publish]
    split_ifs
    · refine Eq.trans (congrArg _ (funext fun ⟨r, s⟩ => ?_)) (PMF.map_bind ..).symm
      cases r
      · dsimp only; rw [PMF.pure_map]; rfl
      · dsimp only; rw [PMF.map_comp]; rfl
    · exact same (.under 0 .publish) none _ rfl
  · rw [over_move C G _ h1 (not_exists.1 h), over_move C G _ h1 (not_exists.1 h), PMF.map_comp]
    congr 1; funext r
    have e (v) : lifted mk keep t (.under 0 y) v (st t) = t := by
      cases y <;> first | exact b.same t | exact (h ⟨_, rfl⟩).elim
    cases r <;> simp only [comp, e]
theorem fits_beside {τ : Type} {code hc st mk keep} (b : Along (τ := τ) code hc st mk keep) :
    Fits (atop C G hc) (fun t => rd (fun y => G (.inr y)) (st t.2).set) fun t rho => laid G t.1.2.1 t.1.1 (.a rho) := by
  refine ⟨fun y ⟨u, t⟩ => ?_, fun r ⟨⟨A, ω, k⟩, t⟩ => over_a ..⟩
  simp only [over_hash, b.host, reply, fixed_map, Chain.Dither.fixed_read, PMF.pure_map, b.hash, b.same]

/-! ## The wrapper's notes follow the state -/
def Tracks (w : Held) (u : Upper) (s : Chain.State) : Prop := u.1 = s.A ∧
  (u.2.2 = none ∧ w = ⟨none, none, none⟩ ∧ s.named = none ∨ ∃ k, u.2.2 = some k ∧ w = ⟨some k.cls, omega0 k, k.live⟩ ∧
    (∀ ω ∈ omega0 k, ω = u.2.1) ∧ s.named = k.shown.map (fun _ => (k.cls, rhoOf u.2.1)) ∧
      k.live = k.shown.map fun _ => (s.pk (rhoOf u.2.1), s.T))
theorem Tracks.key {w u s} (h : Tracks w u s) : w.key = s.named.map (fun n => (s.pk n.2, s.T)) ∧ ∀ n ∈ s.named, w.cls = some n.1 := by
  rcases h.2 with ⟨-, rfl, e⟩ | ⟨k, -, rfl, -, e, e'⟩ <;> rw [e]
  · exact ⟨rfl, nofun⟩
  · rw [e']; cases k.shown; exacts [⟨rfl, nofun⟩, ⟨rfl, by rintro _ ⟨⟩; rfl⟩]
theorem raised_val (T U c) : (Chain.raised T U c).val = (T c).val + q * (U c).val ∧ (T c).val + q * (U c).val < 2 ^ 20 * q := by
  have a := (T c).val_lt; have b := (U c).2
  have : (T c).val + q * (U c).val < 2 ^ 20 * q := by unfold q at *; omega
  exact ⟨ZMod.val_natCast_of_lt (this.trans (by decide)), this⟩
theorem keyFrom_raised (rho T U A) : keyFrom rho ((true, true), Chain.raised T U) A = some (⟨rho, A, high T⟩, T) := by
  have : reduced (Chain.raised T U) = T := funext fun c => by
    rw [reduced, (raised_val T U c).1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  rw [keyFrom, if_pos ⟨rfl, fun c => (raised_val T U c).1 ▸ (raised_val T U c).2⟩, this]
theorem reply_use (code : Code) (u s) :
    Leaves (fun r => r.2.A = s.A ∧ r.2.T = s.T ∧ r.2.named = s.named) (reply code (.use u) s) := by
  simp only [reply]; split
  · exact leaves_map _ fun | some _ => ⟨rfl, rfl, rfl⟩ | none => ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem tracks (code : Code) (x : Call) {w u s} (h : Tracks w u s) : ∀ r ∈ (atop C G (reply code) x (u, s)).support,
    Tracks (learnAt (fun rho => laid G r.2.1.2.1 r.2.1.1 (.a rho)) w x r.1) r.2.1 r.2.2 ∧ r.2.2.A = s.A := by
  obtain ⟨A, ω, k⟩ := u
  have same {x : Call} {v : x.Reply} (e : ∀ X, learnAt X w x v = w) : ∀ r ∈ (PMF.pure (v, (A, ω, k), s)).support,
      Tracks (learnAt (fun rho => laid G r.2.1.2.1 r.2.1.1 (.a rho)) w x r.1) r.2.1 r.2.2 ∧ r.2.2.A = s.A := fun r hr => by
    cases (PMF.mem_support_pure_iff ..).1 hr; rw [e]; exact ⟨h, rfl⟩
  rcases x with (y | rho | ⟨rid, v⟩) | cls | ⟨_ | j, y⟩
  · simp only [over_hash, reply, fixed_map, Chain.Dither.fixed_read, PMF.pure_map]; exact same fun _ => rfl
  · rw [over_a]; exact same fun _ => rfl
  · exact same fun _ => rfl
  · rcases h.2 with ⟨⟨⟩, rfl, e⟩ | ⟨k, ⟨⟩, -⟩
    · intro r hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨⟨h.1, .inr ⟨_, rfl, rfl, nofun, e, rfl⟩⟩, rfl⟩
    · exact same fun _ => rfl
  swap; · cases k <;> cases y <;> exact same fun _ => learn_none ..
  by_cases c : ∃ v, y = .use v
  · obtain ⟨v, rfl⟩ := c
    rw [over_use]
    intro r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, b, c⟩ := support_fixed _ (reply_use code v s) y hy
    refine ⟨?_, a⟩
    show Tracks w _ y.2
    unfold Tracks Chain.State.pk; rw [a, b, c]; exact h
  rcases h.2 with ⟨⟨⟩, -⟩ | ⟨k, ⟨⟩, rfl, hω, hn, hl⟩
  · cases y <;> first | exact same fun _ => learn_none .. | exact (c ⟨_, rfl⟩).elim
  by_cases h1 : y = .publish
  · subst h1
    rw [over_publish]
    split_ifs with d
    swap; · exact same fun _ => rfl
    have n : s.named = none := by rw [hn, d.2]; rfl
    simp only [reply, n, if_true, fixed_pure, PMF.pure_bind]
    intro r hr
    obtain ⟨U, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨ω', e⟩ := Option.ne_none_iff_exists'.1 d.1
    obtain rfl : ω' = ω := hω _ e
    obtain rfl : A = s.A := h.1
    refine ⟨⟨rfl, .inr ⟨_, rfl, ?_, hω, rfl, rfl⟩⟩, rfl⟩
    show Held.mk _ _ (keyFrom (rhoOf ((omega0 k).getD 0)) _ (laid G ω' s.A (.a (rhoOf ((omega0 k).getD 0))))) = _
    rw [keyFrom_raised, e, Option.getD_some, laid, if_pos rfl]
    exact congrArg (Held.mk _ · _) e.symm
  · rw [over_move C G _ h1 (not_exists.1 c)]
    intro r hr
    obtain ⟨_ | v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · rw [learn_none]; exact ⟨h, rfl⟩
    obtain ⟨e, e'⟩ := support_fixed G (free_seen C _ y k) _ hv v rfl
    have kp := moves_kept C G _ y k _ hv v rfl
    refine ⟨⟨h.1, .inr ⟨v.2, rfl, ?_, fun ω' h' => ?_, by rw [e]; exact hn, by rw [e]; exact hl⟩⟩, rfl⟩
    · dsimp only; rw [e', show v.2.cls = k.cls by rw [e], show v.2.live = k.live by rw [e]]
    · by_cases z : y = .seed 0
      · obtain ⟨-, w, e1, e2⟩ := kp.2 z
        exact (Option.some.inj (h'.symm.trans e1)).trans (e2 ω rfl).symm
      · exact hω ω' ((kp.1 z).symm.trans h')
end MoulinMajority.Strong
