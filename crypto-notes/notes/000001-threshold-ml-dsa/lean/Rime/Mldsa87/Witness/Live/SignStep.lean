import Rime.Mldsa87.Witness.Live.SignRuns
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
open Rime.Mldsa87.Stamped Rime.Mldsa87.Ctl
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow
variable {ρ : Row} {W : World ρ.n} (v : Handler (signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (w : Switch)
theorem offer_mem (f : Seed) : v (.h (.handle f)) ∈ (fixed v (offer (ρ := ρ) (W := W))).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif f) (mem_ev rfl)
theorem offers (r : Room) (hr : r.offer) (o o' f) : (some (v (.h (.handle f))), ⟨some (v (.h (.handle f))), o⟩, [.offer]) ∈
    (fixed v (stepWith g a w r .offer ⟨o', o⟩)).support := by
  simp only [stepWith, hr, if_true]; exact mem_bind (offer_mem v f) (mem_ev rfl)
def tauOf (u : Dig) (salt : Key) (S : SignerSet (setting ρ W)) : Dig := v (.h (.token g.gid a.i u salt S))
def tokenOf (u : Dig) (salt : Key) (S : SignerSet (setting ρ W)) (b : Body ρ) : Token ρ W :=
  let tau := tauOf v g a u salt S; let sd : Seed := v (.own (.seed tau)); ⟨u, S, tau, sd, (v (.h (.commit g.gid a.i sd))).1, b⟩
theorem commits (r : Room) (hr : r.offer ∧ r.commit) (u salt S o f b) (hi : w.member → a.i ∈ S.1)
    (hn : Body.of (fun j => ρ.draw j (v (.own (.nonce (v (.h (.nonce (tauOf v g a u salt S) j))))))) = some b) :
    (some ((tokenOf v g a u salt S b).cm, shown g.A b, v (.h (.handle f))),
      ⟨if w.offer then some (v (.h (.handle f))) else some u, some (tokenOf v g a u salt S b, none)⟩, [.offer, .commit]) ∈
    (fixed v (stepWith g a w r (.commit u salt S) ⟨some u, o⟩)).support := by
  simp only [stepWith]
  rw [if_pos ⟨trivial, hi, hr⟩]
  refine mem_bind (mem_ev (x := tauOf v g a u salt S) rfl) (mem_bind (mem_ev (x := fun j : Fin ρ.slots =>
    ρ.draw j (v (.own (.nonce (v (.h (.nonce (tauOf v g a u salt S) j))))))) (by rw [ev_each]; rfl)) ?_)
  rw [hn]
  exact mem_bind (mem_ev rfl) (mem_bind (mem_ev rfl) (mem_bind (offer_mem v f) (mem_ev rfl)))
theorem binds (r : Room) (u cms total o) (b : Token ρ W) (c) (h₁ : w.once → c = none) (h₂ : w.handle → b.u = u)
    (h₃ : w.listed → cms a.i = b.cm) : (some b.sd, ⟨o, some (b, some ⟨cms, total⟩)⟩, []) ∈
      (fixed v (stepWith g a w r (.bind u cms total) ⟨o, some (b, c)⟩)).support := by
  refine mem_ev ?_
  simp only [stepWith, ev_pure]
  rw [if_pos ⟨h₁, h₂⟩, if_pos h₃]
variable (b : Token ρ W) (c : Batch ρ) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes)
def pads (j : Fin ρ.n) : Dig × Dig := if j ∈ b.S.1 then v (.h (.commit g.gid j (sd j))) else (c.cms j, 0)
theorem ev_pads : ev v (each ρ.n fun j =>
    if j ∈ b.S.1 then Stamped.H (.commit g.gid j (sd j)) else pure (c.cms j, 0)) = pads v g b c sd := by
  rw [ev_each]; funext j; simp only [pads]; split <;> rfl
def stampOf : Dig := v (.h (.stamp g.gid b.S (c.cms ·) c.total fun j => (pads v g b c sd j).2))
def msgAt : Bytes := format ((stampOf v g b c sd).bytes ++ ctr.bytes ++ ctx) M
def muAt : Dig := ev v (muOf fips g.pk (msgAt v g b c sd ctr ctx M))
def ctAt : Dig := v (.h (.session (stampOf v g b c sd) (muAt v g b c sd ctr ctx M)))
def digitsAt (k : Fin ρ.K) : Digits ρ := v (.h (.digits (stampOf v g b c sd) (muAt v g b c sd ctr ctx M) k))
def outAt : (Fin ρ.K → Option Pick) × (Fin ρ.K → Option (Vec 7 Fq)) := ev v (answers g a b c.total (stampOf v g b c sd)
  (muAt v g b c sd ctr ctx M) (ctAt v g b c sd ctr ctx M) (digitsAt v g b c sd ctr ctx M))
def pointsAt : List (ℕ × Bytes) := let y := outAt v g a b c sd ctr ctx M
  (List.finRange ρ.K).filterMap fun k => (y.2 k).bind fun _ => (y.1 k).map (k, ·.point)
structure Passes (r : Room) (u : Dig) : Prop where
  (handle : w.handle → b.u = u) (short : w.short → ctx.length ≤ 189) (most : M.length ≤ ρ.most)
  (seeds : w.seeds → ∀ j, (pads v g b c sd j).1 = c.cms j) (work : w.work → low ρ.wb (ctAt v g b c sd ctr ctx M))
  (narrow : w.narrow → narrow (digitsAt v g b c sd ctr ctx M)) (cap : w.cap → r.bind (ctAt v g b c sd ctr ctx M))
theorem ev_sign {r u} (h : Passes v g w b c sd ctr ctx M r u) (o) :
    ev v (stepWith g a w r (.sign u sd ctr ctx M) ⟨o, some (b, some c)⟩) =
      let s : Link ρ W := ⟨o, if w.spent then none else some (b, some c)⟩
      if low ρ.eb (v (.own (.abort b.tau))) then (some fun _ => none, s, []) else
        (some (outAt v g a b c sd ctr ctx M).2, s, [.bind b.S (ctAt v g b c sd ctr ctx M) (msgAt v g b c sd ctr ctx M),
          .answer (ctAt v g b c sd ctr ctx M) (pointsAt v g a b c sd ctr ctx M)]) := by
  simp only [stepWith]
  rw [if_pos ⟨h.handle, h.short, h.most⟩, ev_bind]
  erw [ev_pads v g b c sd]
  rw [if_pos h.seeds, ev_bind, ev_bind, ev_bind]
  erw [if_pos h.work]
  rw [ev_bind, ev_each]
  erw [if_pos ⟨h.narrow, h.cap⟩]
  rw [ev_bind, ev_ite, ev_bind]
  rfl
def Single (pts : List (ℕ × Bytes)) : Prop := ∀ k x x', (k, x) ∈ pts → (k, x') ∈ pts → x = x'
theorem points_single : Single (pointsAt v g a b c sd ctr ctx M) := by
  intro k x x' h h'
  obtain ⟨m, -, e⟩ := List.mem_filterMap.1 h; obtain ⟨m', -, e'⟩ := List.mem_filterMap.1 h'
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, -, e'⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.1 e'
  simp only [Prod.mk.injEq] at e e'
  obtain rfl := Fin.ext (e.1.trans e'.1.symm)
  rw [← e.2, ← e'.2, Option.some.inj (hy.symm.trans hy')]
theorem point_mem {m x} (h₁ : (outAt v g a b c sd ctr ctx M).1 m = some x) (h₂ : ((outAt v g a b c sd ctr ctx M).2 m).isSome) :
    (m.val, x.point) ∈ pointsAt v g a b c sd ctr ctx M := by
  refine List.mem_filterMap.2 ⟨m, List.mem_finRange _, ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h₂
  rw [hy, h₁]; rfl

abbrev Refuses (r : Room) (x : Req ρ W) (s s' : Link ρ W) : Prop :=
  ∀ o ∈ (fixed v (step g a r x s)).support, o = (none, s', [])
theorem no_commit (r u u' salt S o) (h : u' ≠ u ∨ a.i ∉ S.1) : Refuses v g a r (.commit u salt S) ⟨some u', o⟩ ⟨some u', o⟩ := by
  simp only [Refuses, step]
  rw [if_neg fun t => h.elim (· (Option.some.inj t.1)) (· t.2.1)]; exact all_pure v rfl
theorem no_bind (r u cms total o s) (h : ∀ k, s ≠ some (k, none)) : Refuses v g a r (.bind u cms total) ⟨o, s⟩ ⟨o, s⟩ := by
  rcases s with _ | ⟨k, _ | c⟩
  · exact all_pure v rfl
  · exact (h k rfl).elim
  · exact all_pure v rfl
theorem no_listed (r cms total o) (h : cms a.i ≠ b.cm) : Refuses v g a r (.bind b.u cms total) ⟨o, some (b, none)⟩ ⟨o, none⟩ := by
  simp only [Refuses, step, if_true, if_neg h]; exact all_pure v rfl
theorem no_state (r u o) : Refuses v g a r (.sign u sd ctr ctx M) ⟨o, none⟩ ⟨o, none⟩ := all_pure v rfl
theorem no_first (r u o) (h : b.u ≠ u ∨ 189 < ctx.length) :
    Refuses v g a r (.sign u sd ctr ctx M) ⟨o, some (b, some c)⟩ ⟨o, some (b, some c)⟩ := by
  simp only [Refuses, step]
  rw [if_neg fun t => h.elim (· t.1) (absurd t.2.1 <| not_le.2 ·)]; exact all_pure v rfl
theorem no_sign (r : Room) (o) (h₀ : ctx.length ≤ 189 ∧ M.length ≤ ρ.most) (h : (¬ ∀ j, (pads v g b c sd j).1 = c.cms j) ∨
    ¬ low ρ.wb (ctAt v g b c sd ctr ctx M) ∨ ¬ (narrow (digitsAt v g b c sd ctr ctx M) ∧ r.bind (ctAt v g b c sd ctr ctx M))) :
    Refuses v g a r (.sign b.u sd ctr ctx M) ⟨o, some (b, some c)⟩ ⟨o, none⟩ := by
  simp only [Refuses, step]
  rw [if_pos ⟨trivial, h₀⟩]
  refine all_bind v (nd_each _ _ fun _ => nd_ite _ (nd_call _) trivial) ?_
  erw [ev_pads v g b c sd]
  split
  · rename_i e
    refine all_bind v (nd_call _) (all_bind v (nd_bind (nd_call _) fun _ => nd_bind (nd_call _) fun _ => trivial)
      (all_bind v (nd_call _) ?_))
    split
    · rename_i e'
      refine all_bind v (nd_each _ _ fun _ => nd_call _) ?_
      rw [ev_each]
      erw [if_neg ((h.resolve_left (not_not.2 e)).resolve_left (not_not.2 e'))]
      exact all_pure v rfl
    · exact all_pure v rfl
  · exact all_pure v rfl
end Rime.Mldsa87.Live.Sign
