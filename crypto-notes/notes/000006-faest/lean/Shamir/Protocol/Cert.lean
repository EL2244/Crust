import Shamir.Protocol.CertLink
import Shamir.Protocol.CertPoly
import Shamir.Protocol.Paths
import Shamir.Protocol.Shift
/-! A certification with a sharing that is not consistent rarely passes. -/
namespace Faest.Shamir.Cert
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three.Chk (coinAt prod_congr)
open List (finRange range)
variable {n : Nat} {b s : Nat} {q : Tag} {mo : Weights} {fresh : Items}

section
variable {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem shape (g : F.Good C P D) {r} (e : F.op r = .certify q s mo fresh) : ∃ b, r = b + 3 ∧ At F.path b q s mo fresh := by
  obtain ⟨a, i, c, m, extra, br, ce, rfl, rfl, rfl, rfl, rfl⟩ := g.place e
  have x := g.certAt br ce
  have ex : ∀ e ∈ extra, NotGamma e.1 := fun e he _ _ h => by
    obtain ⟨_, -, rfl⟩ := ce.stock he
    cases h
  refine ⟨_, rfl, ⟨extra, _, ex, x.draw⟩, x.compare, x.gamma, x.certify, fun e he => ?_⟩
  rcases List.mem_append.1 he with h | h
  · unfold Paths.freshAt at h
    split at h
    rotate_left
    · cases h
    obtain ⟨w, y, -⟩ := fresh_field h
    exact fun _ _ z => by rw [z] at y; cases y
  · exact ex e h

theorem update_compare (m : Me G) (x) : (m.update .compare x).share = m.share := rfl
theorem update_gamma (m : Me G) (q s x) : (m.update (.gamma q s) x).share = m.share := rfl
theorem step (F : Full G) (r i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl
theorem share2 (a : At F.path b q s mo fresh) (i) : (F.state (b + 2) i).share = (F.state (b + 1) i).share := by
  rw [step F (b + 1), show F.op (b + 1) = _ from a.cmp, update_compare, Full.me]
theorem share3 (a : At F.path b q s mo fresh) (i) : (F.state (b + 3) i).share = (F.state (b + 1) i).share := by
  rw [← share2 a, step F (b + 2), show F.op (b + 2) = _ from a.gam, update_gamma, Full.me]

def Dirty (F : Full G) (b : Nat) : Prop := ∃ q s mo fresh, At F.path b q s mo fresh ∧ ∃ e ∈ fresh, ¬ F.Consistent (F.sharing (b + 1) e.1)

def Key (F : Full G) (k : Output × Nat) : Prop :=
  F.out = k.1 ∧ Dirty F k.2 ∧ (∀ b, b < k.2 → ¬ Dirty F b) ∧ ∃ i, F.reach F.sent (k.2 + 2) i

theorem dirty_of_uncert (g : F.Good C P D) {a} (h : F.Uncert a) : ∃ b i, Dirty F b ∧ F.reach a (b + 4) i := by
  obtain ⟨r, q, s, mo, fresh, i, e, re, x, hx, no⟩ := h
  obtain ⟨b, rfl, t⟩ := shape g e
  exact ⟨b, i, ⟨q, s, mo, fresh, t, x, hx, fun c => no (c.congr fun j _ => by simp only [Full.sharing, share3 t])⟩, re⟩

theorem key_of_uncert (ho : OrderStep) (g : F.Good C P D) (h : F.Uncert F.sent) : ∃ k, Key F k := by
  obtain ⟨b, i, d, re⟩ := dirty_of_uncert g h
  induction b using Nat.strongRecOn with | _ b ih => ?_
  by_cases x : ∃ b', b' < b ∧ Dirty F b'
  · obtain ⟨b', l, d'⟩ := x
    exact ih b' l d' ((ho n G F C P D _ g).mono _ _ _ (by omega) re)
  · exact ⟨(F.out, b), rfl, d, fun b' l d' => x ⟨b', l, d'⟩, i, (ho n G F C P D _ g).mono _ _ _ (by omega) re⟩

def gam (F : Full G) (b : Nat) (q : Tag) (s k : Nat) : Sharing n G.ν := fun j => if k < s then (F.state (b + 1) j).share (.gamma q k) else fun _ => 0

theorem passed (ho : OrderStep) (g : F.Good C P D) (t : At F.path b q s mo fresh) {a i} (re : F.reach a (b + 4) i) : ∃ γ : Nat → K,
    (∀ k, k < s → ∃ M, G.scheme.lowDegree M = true ∧ (∀ j, F.Honest j → M j = G.scheme.packed (fun k' => gam F b q s (k / G.ν * G.ν + k')) j) ∧
      γ k = (G.scheme.unpack ⟨k % G.ν, Nat.mod_lt _ g.laws.planes⟩).eval M) ∧
    F.Consistent fun j p => (F.state (b + 1) j).share (.pad q) p + combination s mo γ fresh ((F.state (b + 1) j).share · p) := by
  have o := ho n G F C P D a g
  have hi : F.Honest i := o.mono _ 0 _ (by omega) re
  have ce : F.op (b + 3) = _ := t.cert
  have ga : F.op (b + 2) = _ := t.gam
  obtain ⟨r3, -, ok, all⟩ := re
  have key (j p) : Key.plane 0 p ∈ G.keys (F.op (b + 3)) j i := by rw [ce]; exact List.mem_map_of_mem (List.mem_finRange p)
  have pass (j) (hj : F.Honest j) : F.passes (b + 2) j = true := by
    by_cases e : j = i
    · exact e ▸ r3.2.2.1
    · have := all j (by
        have := List.ne_nil_of_mem (key j ⟨0, g.laws.planes⟩)
        simp [Committee.link, e, this])
      rw [show F.corrupt j = false from hj] at this
      exact this.2.2.1
  have gv (j) (hj : F.Honest j) : (F.state (b + 3) j).gamma q = ((G.values i (F.op (b + 2)) (F.inbox (b + 2) i)).getD · 0) := by
    rw [g.sameValues (b + 2) i j hi hj (by rw [ga]; exact fun _ _ => nofun) (by rw [ga]; exact fun _ => nofun) (pass i hi) (pass j hj), Full.state_succ hj, ga]
    simp [Me.update, Full.source]
  refine ⟨((G.values i (F.op (b + 2)) (F.inbox (b + 2) i)).getD · 0), fun k hk => ?_, ?_⟩
  · have sh : k < G.shows i (F.op (b + 2)) := by rw [ga]; exact hk
    have np : (F.op (b + 2)).parts = false := by rw [ga]; rfl
    have ns : (F.op (b + 2)).isSpread = false := by rw [ga]; rfl
    have hg := G.lt_groups g.laws np ns sh
    refine ⟨_, Me.lowDegree_of_accepts (Full.accepts_of_passes (pass i hi)) np hg, fun j hj => ?_, G.getD_values g.laws _ np ns _ sh⟩
    rw [Full.group_honest (by rw [ga]; rfl) np ns i hj hg]
    refine Scheme.packed_congr fun k' => ?_
    rw [Full.shown_unforced (Full.forces_of_not_opening (by rw [ga]; rfl) _)]
    simp only [Full.secret, ga, Me.secrets, gam, ← share2 t]
    split
    · next h => simp [List.getD, h]
    · next h => simp [List.getD, h]
  · refine ⟨(F.inbox (b + 3) i).group 0, ?_, fun j hj => funext fun p => ?_⟩
    · simp only [Full.passes, Me.accepts, ce, Bool.and_eq_true] at ok
      exact ok.2.2
    · rw [Inbox.group, Full.inbox_honest hj (Full.forces_of_not_opening (by rw [ce]; rfl) _), ite_eq_left (key j p), ce, ← gv j hj]
      simp only [← share3 t]
      rfl

theorem combination_congr {γ γ' : Nat → K} (h : ∀ k, k < s → γ k = γ' k) (x) : combination s mo γ fresh x = combination s mo γ' fresh x :=
  total_congr fun j _ => congrArg (· * _) (prod_congr fun k hk => by rw [h k (List.mem_range.1 hk)])

theorem combination_reads {γ} {x y : Item → K} (h : ∀ e ∈ fresh, x e.1 = y e.1) : combination s mo γ fresh x = combination s mo γ fresh y := by
  have : (fresh.flatMap fun e => e.2.encode (x e.1)) = fresh.flatMap fun e => e.2.encode (y e.1) := by
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun e he => by rw [h e he]]
  simp only [combination, this]

/-- The two runs agree before γ is revealed, but for γ. -/
structure Meet (F F' : Full G) (b : Nat) (q : Tag) (s : Nat) (v : Nat → K) : Prop where
  corrupt : F'.corrupt = F.corrupt
  path : F'.path = F.path
  out : F'.out = F.out
  reach : ∃ i, F'.reach F'.sent (b + 2) i
  other : ∀ t j it, t ≤ b + 1 → F.Honest j → NotGamma it → (F'.state t j).share it = (F.state t j).share it
  gamma : ∀ j k p, F.Honest j → k < s →
    (F'.state (b + 1) j).share (.gamma q k) p = (F.state (b + 1) j).share (.gamma q k) p + (G.scheme.one F.H).scale (v k) j p

theorem Meet.dirty {F' : Full G} {v} (m : Meet F F' b q s v) {b'} (l : b' ≤ b) : Dirty F' b' ↔ Dirty F b' := by
  unfold Dirty
  rw [m.path]
  refine exists_congr fun q => exists_congr fun s => exists_congr fun mo => exists_congr fun fr => and_congr_right fun t =>
    exists_congr fun e => and_congr_right fun he => not_congr ?_
  unfold Full.Consistent Full.Honest
  rw [m.corrupt]
  exact exists_congr fun y => and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
    simp only [Full.sharing, m.other (b' + 1) j _ (by omega) hj (t.fresh e he)]

theorem Meet.key {F' : Full G} {v o} (m : Meet F F' b q s v) (k : Key F (o, b)) : Key F' (o, b) :=
  ⟨m.out.trans k.1, (m.dirty (Nat.le_refl _)).2 k.2.1, fun b' l d => k.2.2.1 b' l ((m.dirty (Nat.le_of_lt l)).1 d), m.reach⟩

end

structure Link {G : Committee n} (F E : Full G) (b : Nat) (q : Tag) (s : Nat) (v : Nat → K) : Prop where
  reach : ∀ a r i, r ≤ b + 2 → (F.reach a r i ↔ E.reach a r i)
  seen : ∀ a r i, r < b + 2 → F.seen a i r = E.seen a i r
  other : ∀ t j it, t ≤ b + 1 → E.Honest j → NotGamma it → (F.state t j).share it = (E.state t j).share it
  gamma : ∀ j k p, E.Honest j → k < s →
    (F.state (b + 1) j).share (.gamma q k) p = (E.state (b + 1) j).share (.gamma q k) p + (G.scheme.one E.H).scale (v k) j p

theorem link (ht : TwinStep) (hr : ReachStep) (ho : OrderStep) {G : Committee n} {F E : Full G} {C P D lead v} (g : E.Good C P D)
    (t : At E.path b q s mo fresh) (sh : Shifted F E (theta E.path b lead v)) : Link F E b q s v := by
  have qc := quiet_calm ht g g.layer_nodup t sh
  have li (a) := hr n _ F E _ _ _ _ a g sh (b + 2) (fun s l => (qc s (by omega)).1)
    fun s j l re => (qc s (by omega)).2 j ((ho n _ E _ _ _ a g).mono _ 0 _ (by omega) re)
  have tw (r) (l : r ≤ b + 1) := ht n _ F E _ _ _ _ g sh r fun s x => (qc s (by omega)).1
  refine ⟨fun a => (li a).1, fun a => (li a).2, fun r j it l hj ng => funext fun p => ?_, fun j k p hj hk => ?_⟩
  · have : (theta E.path b lead v).hid E.path r it = 0 := by
      rcases Nat.lt_or_ge b r with x | x
      · obtain rfl : r = b + 1 := by omega
        exact (hid_after t it).1 ng
      · exact (hid_early r x it).1
    rw [(tw r l j hj).share, this, Table.scale_zero, Rep3.K.add_zero]
  · rw [(tw _ (Nat.le_refl _) j hj).share, (hid_after t (.pad q)).2 k hk]

theorem seen_none {G : Committee n} {F : Full G} {a r i} (h : ¬ F.reach a r i) : F.seen a i r = none := ite_eq_right h
theorem reach_of_seen {G : Committee n} {F F' : Full G} {a r i} (e : F'.seen a = F.seen a) (h : F.reach a r i) : F'.reach a r i :=
  Classical.byContradiction fun no => by
    have := seen_none no
    rw [e, Full.seen, ite_eq_left h] at this
    cases this

variable {I : Inst n} {box : Input → Output} {final : I.Ω → Sent n}

theorem meet' (hc : CausalStep) (ho : OrderStep) (hx : ExtractStep) (ad : I.Adaptive box final) {σ σ' v i₀}
    (r₀ : (I.sim box σ (final σ)).reach (final σ) (b + 2) i₀) (t : (I.sim box σ (final σ)).op (b + 1) = .compare)
    (li : Link (I.sim box σ' (final σ)) (I.sim box σ (final σ)) b q s v) :
    Meet (I.sim box σ (final σ)) (I.sim box σ' (final σ')) b q s v := by
  have ord (τ c a) : OrderFacts (I.sim box τ c) I.P a := ho n _ _ _ _ _ a (I.good ..)
  have refl (a : Sent n) : Sub a a := fun _ _ => List.prefix_refl _
  have causal (τ) {a c c'} (x : Sub a c) (y : Sub a c') : (I.sim box τ c').seen a = (I.sim box τ c).seen a ∧
      ∀ r i, (I.sim box τ c).reach a r i → (I.sim box τ c').state r i = (I.sim box τ c).state r i :=
    (hc n I τ (fun _ _ => []) a c c' (box (I.extract c)) (box (I.extract c')) x y
      fun sp => by rw [(hx n I).2 a c x sp, (hx n I).2 a c' y sp]).imp id fun h r i x => (h r i x).1
  obtain ⟨a, s1, s2, i, ha⟩ : ∃ a, Sub a (final σ) ∧ Sub a (final σ') ∧ ∃ i, (I.sim box σ (final σ)).reach a (b + 2) i := by
    rcases ad σ σ' with e | ⟨a, s1, s2, ne⟩
    · exact ⟨final σ, refl _, by rw [e]; exact refl _, i₀, r₀⟩
    refine ⟨a, s1, s2, Classical.byContradiction fun no => ne ?_⟩
    rw [(causal σ' s1 (refl a)).1, (causal σ s1 (refl a)).1]
    funext j r
    by_cases l : r < b + 2
    · exact li.seen a r j l
    · rw [seen_none fun h => no ⟨j, (li.reach a _ j (Nat.le_refl _)).1 ((ord ..).mono _ _ _ (by omega) h)⟩,
        seen_none fun h => no ⟨j, (ord ..).mono _ _ _ (by omega) h⟩]
  have oE := ord σ (final σ) a
  have sp : I.supplied a := oE.afterCompare (b + 1) i t ha
  have eo : box (I.extract (final σ')) = box (I.extract (final σ)) := by rw [(hx n I).2 a _ s1 sp, (hx n I).2 a _ s2 sp]
  have ca := causal σ' s1 s2
  have st (r j) (l : r ≤ b + 1) (hj) := ca.2 r j ((li.reach a r j (by omega)).2 (oE.mono _ _ _ l (oE.barrier (b + 1) i j t ha hj)))
  refine ⟨rfl, congrArg I.path eo, eo, ⟨i, (ord σ' (final σ') a).sub _ _ _ s2 (reach_of_seen ca.1 ((li.reach a _ i (Nat.le_refl _)).2 ha))⟩,
    fun r j it l hj ng => ?_, fun j k p hj hk => ?_⟩
  · rw [st r j l hj, li.other r j it l hj ng]
  · rw [st _ j (Nat.le_refl _) hj, li.gamma j k p hj hk]

theorem meet (ht : TwinStep) (hr : ReachStep) (hc : CausalStep) (ho : OrderStep) (hx : ExtractStep) (ad : I.Adaptive box final)
    {shift} (hs : I.Shifts shift) {lead} (hl : firstHonest I.corrupt (n - I.G.scheme.d) lead = true) {σ o} (v)
    (k : Key (I.sim box σ (final σ)) (o, b)) (t : At (I.sim box σ (final σ)).path b q s mo fresh) :
    Meet (I.sim box σ (final σ)) (I.sim box (σ ^^^ shift (I.path o) (theta (I.path o) b lead v))
      (final (σ ^^^ shift (I.path o) (theta (I.path o) b lead v)))) b q s v := by
  obtain ⟨eo, -, -, i₀, r₀⟩ := k
  obtain rfl : box (I.extract (final σ)) = o := eo
  exact meet' hc ho hx ad r₀ t.cmp (link ht hr ho (I.good ..) t (hs σ _ _ _ _ _ (fits t hl) fun _ _ _ => (Bool.xor_false _).symm))

end Faest.Shamir.Cert

namespace Faest.Shamir
open Cert Rep3
open Rep3.Three.Chk (coinAt)

theorem certStep (hf : OffsetStep) (ht : TwinStep) (hr : ReachStep) (hc : CausalStep) (ho : OrderStep) (hx : ExtractStep) : CertStep := by
  intro n I box final ad
  obtain ⟨shift, hs⟩ := hf n I
  obtain ⟨lead, hl⟩ := (I.good 0 (fun _ _ => []) (fun _ _ => []) ⟨[], fun _ => []⟩).exists_H
  let F σ := I.sim box σ (final σ)
  have g (σ) : (F σ).Good I.C I.P I.D := I.good ..
  refine shift_le (V := Fin 32 → K) (fun σ k => Cert.Key (F σ) k) (fun (k : Output × Nat) v => shift (I.path k.1) (theta (I.path k.1) k.2 lead (coinAt v))) _
    (by decide +kernel) (fun σ k k' x y => ?_) (fun σ ⟨o, b⟩ v x => ?_) (fun σ x => key_of_uncert ho (g σ) x) fun σ ⟨o, b⟩ x => ?_
  · refine Prod.ext (x.1.symm.trans y.1) ?_
    rcases Nat.lt_trichotomy k.2 k'.2 with l | l | l
    · exact absurd x.2.1 (y.2.2.1 _ l)
    · exact l
    · exact absurd y.2.1 (x.2.2.1 _ l)
  · obtain ⟨q, s, mo, fresh, t, -⟩ := x.2.1
    exact (meet ht hr hc ho hx ad hs hl _ x t).key x
  obtain ⟨q, s, mo, fresh, t, e, he, no⟩ : Dirty (F σ) b := x.2.1
  let τ (v : Fin 32 → K) := σ ^^^ shift (I.path o) (theta (I.path o) b lead (coinAt v))
  have m (v) : Meet (F σ) (F (τ v)) b q s (coinAt v) := meet ht hr hc ho hx ad hs hl _ x t
  have fit := (I.valid.fits _ (g σ).isBranch).monomials q s mo fresh (by
    rw [← (g σ).path_eq, ← t.cert]; exact Paths.opAt_mem (Paths.lt_of_opAt t.cert))
  have last (v) (h : (F (τ v)).Uncert (final (τ v))) : ∃ i, (F (τ v)).reach (final (τ v)) (b + 4) i := by
    obtain ⟨b', i, d, re⟩ := dirty_of_uncert (g _) h
    have l : b ≤ b' := Nat.le_of_not_lt fun l => ((m v).key x).2.2.1 b' l d
    exact ⟨i, (ho n _ _ _ _ _ _ (g _)).mono _ (b + 4) _ (by omega) re⟩
  have t' (v) : At (F (τ v)).path b q s mo fresh := by rw [(m v).path]; exact t
  have pass (v) (h : (F (τ v)).Uncert (final (τ v))) := passed ho (g _) (t' v) (last v h).choose_spec
  show avg (fun v => ind ((F (τ v)).Uncert (final (τ v)))) ≤ _
  by_cases ex : ∃ v₀, (F (τ v₀)).Uncert (final (τ v₀))
  · obtain ⟨v₀, h₀⟩ := ex
    obtain ⟨γ₀, a₀, -⟩ := pass v₀ h₀
    refine Rat.le_trans (avg_mono fun v => ind_mono fun h => ?_)
      (cert_rare I.G.scheme (g σ).lawsH (honest := (F σ).Honest) (fun _ => Full.H_honest) fit.1 fit.2 ((F σ).sharing (b + 1)) (.pad q) he
        (fun i _ => (g σ).certified_field t.cert he _ i) no fun k => γ₀ k + coinAt v₀ k)
    obtain ⟨γ, a, y, vy, ey⟩ := pass v h
    refine ⟨y, vy, fun j hj => Eq.trans (funext fun p => ?_) (ey j hj)⟩
    dsimp only
    rw [(m v).other _ j (.pad q) (Nat.le_refl _) hj (fun _ _ => nofun), combination_reads (γ := γ) (y := ((F σ).sharing (b + 1) · j p))
      fun e he => congrFun ((m v).other _ j _ (Nat.le_refl _) hj (t.fresh e he)) p]
    refine congrArg (_ + ·) (combination_congr (fun k hk => ?_) _)
    obtain ⟨M, lo, eM, e₁⟩ := a k hk
    obtain ⟨M₀, lo₀, eM₀, e₀⟩ := a₀ k hk
    let w (k' : Fin I.G.ν) : K := if k / I.G.ν * I.G.ν + k' < s then coinAt v (k / I.G.ν * I.G.ν + k') + coinAt v₀ (k / I.G.ν * I.G.ν + k') else 0
    have po := I.laws.packed_one (g σ).lawsH w
    have eq := (g σ).lawsH.lowDegree_ext lo (Scheme.lowDegree_add lo₀ po.1) fun j hj => by
      have hj := Full.H_honest hj
      rw [eM j hj, eM₀ j hj]
      refine Eq.trans (Scheme.packed_congr fun k' => ?_) (congrFun (Scheme.packed_add _ _) j)
      funext p
      simp only [gam, w]
      split
      · next l => rw [(m v).gamma j _ p hj l, (m v₀).gamma j _ p hj l, Table.scale_add]; grind
      · simp
    rw [e₁, ((g σ).group_shift (h := w) fun j p => congrFun (congrFun eq j) p).2, e₀]
    simp only [w, Nat.div_add_mod', hk, ite_true]
    grind
  · exact avg_le fun v => by rw [ind_false fun h => ex ⟨v, h⟩]; decide +kernel

end Faest.Shamir
