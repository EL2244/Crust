import Rime.Turns.Proof.Late.Base
/-! # Rime in turns: the layers over Rime's game, at fixed tables -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
open Rime.Share (Le peek muIn)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α β : Type}
abbrev DS (ρ : Row) (W : World ρ.n) := Dealt.State (Masked.signer ρ W)
abbrev Log (ρ : Row) (W : World ρ.n) := List (Fin ρ.n × Note (setting ρ W))
def sideAt (ts : Si ρ W T) : (z : Side ρ W T) → Sh ρ W T → PMF (z.Ans × Sh ρ W T)
  | .shade x, S => peek (unif Seed) (S x) S fun v => update S x (some v)
  | .ap gid mu, S => .pure (ts (.ap gid mu), S) | .gate x, S => .pure (ts (.gate x), S) | .key p i ap, S => .pure (ts (.key p i ap), S)
def roomAt (log : Log ρ W) (gid : Dig) (free : Bool) : Room :=
  { room (G := setting ρ W) (log.map (gid, ·)) gid with offer := free && (room (G := setting ρ W) (log.map (gid, ·)) gid).offer }
variable (C' : PieceSet (setting ρ W)) (t : Lo ρ W) (ts : Si ρ W T)
def semR : (y : Dealt.Call (Masked.signer ρ W) ⊕ Side ρ W T) → DS ρ W × Sh ρ W T → PMF (Two Dealt.Call.Reply Side.Ans y × (DS ρ W × Sh ρ W T))
  | .inl x, u => (fixed t (Dealt.answer C' x u.1)).map fun r => (r.1, r.2, u.2)
  | .inr z, u => (sideAt ts z u.2).map fun r => (r.1, u.1, r.2)
variable {C' t ts} {u : DS ρ W × Sh ρ W T}
theorem run_below (x) : lawWith (semR C' t ts) (below x) u = (fixed t (Dealt.answer C' x u.1)).map fun r => (r.1, r.2, u.2) := lawWith_call ..
theorem run_s (x) : lawWith (semR C' t ts) (below (.s x)) u = .pure (t (.s x), u) := (run_below _).trans (PMF.pure_map ..)
theorem run_hash (y) : lawWith (semR C' t ts) (hash y) u = .pure (t.f y, u) := (run_below _).trans (PMF.pure_map ..)
theorem run_ap (gid mu) : lawWith (semR C' t ts) (side (.ap gid mu)) u = .pure (ts (.ap gid mu), u) := (lawWith_call ..).trans (PMF.pure_map ..)
theorem run_gate (x) : lawWith (semR C' t ts) (side (.gate x)) u = .pure (ts (.gate x), u) := (lawWith_call ..).trans (PMF.pure_map ..)
theorem run_key (p i ap) : lawWith (semR C' t ts) (side (.key p i ap)) u = .pure (ts (.key p i ap), u) := (lawWith_call ..).trans (PMF.pure_map ..)
theorem run_shade (x) : lawWith (semR C' t ts) (side (.shade x)) u = peek (unif Seed) (u.2 x) u fun v => (u.1, update u.2 x (some v)) :=
  (lawWith_call ..).trans (Share.peek_map _ _ _ _ fun S => (u.1, S))
def DS.after (d : DS ρ W) (p : Place ρ) (l : Masked.Link ρ W) (ns : List (Note (setting ρ W))) : DS ρ W :=
  { d with links := update d.links p l, log := ns.map (p.1, ·) ++ d.log }
theorem run_request {g i E k} (hg : u.1.group = some g) (hs : u.1.shares i = some (E, k)) (l free x) :
    lawWith (semR C' t ts) (below (.request i l free x)) u = (rimeAt t g ⟨i, u.1.ks i, E⟩ k (roomAt u.1.log g.gid free) x (u.1.links (i, l))).map
      fun r => ((r.1, r.2.2), u.1.after (i, l) r.2.1 r.2.2, u.2) := by
  rw [run_below, Dealt.answer, hg, hs]
  dsimp only
  rw [fixed_map, PMF.map_comp]
  exact congrArg₂ PMF.map (by funext r; simp only [comp, DS.after, hg]) (fixed_rime t g ⟨i, u.1.ks i, E⟩ k ..)
variable (t ts) (g : Group (setting ρ W)) (i : Fin ρ.n) (l : ℕ × ℕ) (k : Fin ρ.n → Key)
def apAt (msg : Bytes) : Dig := ts (.ap g.gid (muAt t g msg))
def keysAt (Wk : Workers ρ W) (ap : Dig) (j : Fin ρ.n) : Key :=
  if j ∈ Wk.1 then (if j ∈ W.C then known W k j i ap else ts (.key i j ap)) else 0
def heldAt (u : Dig) (S : Signers ρ T) (Wk : Workers ρ W) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx M : Bytes) : Held ρ W T :=
  ⟨u, cms, sum, ctx, M, apAt t ts g (format ctx M), g.gid, muAt t g (format ctx M),
    t (.s (.session g.gid (muAt t g (format ctx M)) Wk (cms ·) sum)), i, S, Wk,
    fun p => if p.1 ∈ W.C then known W k p p (apAt t ts g (format ctx M)) else 0⟩
def fullAt (b : Held ρ W T) : Gate ρ W T := b.x.fill fun p => if p ∈ b.x.needs then ts (.key p b.x.i b.ap) else 0
variable {t ts}
theorem run_approval (Wk ctx M) : lawWith (semR C' t ts) (approval g i k Wk ctx M) u =
    .pure ((apAt t ts g (format ctx M), keysAt ts i k Wk (apAt t ts g (format ctx M))), u) :=
  (law_then (law_digest (f := t.f) run_hash ..) _).trans ((law_then (run_ap ..) _).trans (law_then_map (law_each fun j => by
    unfold keysAt; split_ifs; exacts [rfl, run_key .., rfl]) _))
theorem run_binding (s : Above ρ W T) (u' S Wk cms sum ctx M) : lawWith (semR C' t ts) (binding g i l k s u' S Wk cms sum ctx M) u =
    .pure ((s.slots (i, l)).made.bind fun y => if Wk.1 ⊆ S.1 ∧ y.1 = u' ∧ i ∈ Wk.1 ∧ ctx.length < 256 then
      some (let b := heldAt t ts g i k u' S Wk cms sum ctx M
        if cms i = y.2 ∧ (roomAt s.log g.gid true).bind b.x.ssid then some b else none) else none, u) := by
  unfold binding
  rcases (s.slots (i, l)).made with _ | ⟨u₀, cm⟩
  · rfl
  simp only [Option.bind_some]
  split_ifs with h h₁ h₂ h₂ <;> try rfl
  all_goals try exact (h₁ h₂.1).elim
  all_goals refine (law_then (law_digest (f := t.f) run_hash ..) _).trans ((law_then (run_s _) _).trans ?_)
  · rw [if_pos (by exact h₂.2)]
    exact (law_then (run_ap ..) _).trans rfl
  · rw [if_neg (by exact fun q => h₂ ⟨h₁, q⟩)]; rfl
theorem run_filled (b : Held ρ W T) : lawWith (semR C' t ts) (filled b) u = .pure (fullAt ts b, u) :=
  law_then_map (law_each (v := fun p => if p ∈ b.x.needs then ts (.key p b.x.i b.ap) else 0) fun j => by
    split_ifs; exacts [run_key .., rfl]) _
end Rime.Turns
