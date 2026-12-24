import LedgerRules.LivePack
/-! Statelessness of the prover, and the life of a version. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {a a' : Arch W (Hs.S W)}
  {p : Plan W} {nk all f x1 rg sig} {fee n : Nat}
/-- what a disk or a server may hold: paths, rows, a spent test; any functions -/
structure Advice (W : Type) where
  find : W → Option (Path W Bool)
  hist : Ps W → Option (Rows W)
  live : W → Bool
variable (o P Hs) in
/-- the prover on advice; none is the visible failure -/
def proveOn (c : Advice W) (a : Arch W (Hs.S W)) (nk : Nat → W) (p : Plan W) (sig : Rows W) (fee n : Nat) :=
  a.ancs[n]?.bind fun an => proveWith o P Hs an c.find c.hist c.live nk p sig fee
variable (o P Hs) in
/-- advice first, public data on a failure -/
def proveC (c : Advice W) (a : Arch W (Hs.S W)) (nk : Nat → W) (p : Plan W) (sig : Rows W) (fee n : Nat) :=
  (proveOn o P Hs c a nk p sig fee n).or (prove o P Hs a nk p sig fee n)
variable (o P Hs Au) in
/-- every step proves a true fact, on the signatures ss -/
def AllTrue (ss : List (W × W)) (st : List (Stp W)) : Prop := ∀ s ∈ st, ∃ g x r, s = .own g x ∧ R o P Hs Au g x = some r ∧ r ⊆ ss
/-- Hostile advice gives a visible failure, or the pack and the facts that public data give, proved. -/
theorem PlanOk.advice (hP : P.Ok) (h : PlanOk o P p nk all f x1 rg) {k st ss} (e : prove o P Hs a nk p sig fee n = some (k, st))
    (t : AllTrue o P Hs Au ss st) (c : Advice W) : proveOn o P Hs c a nk p sig fee n = none ∨
    ∃ st', proveOn o P Hs c a nk p sig fee n = some (k, st') ∧ st'.filterMap Stp.fact = st.filterMap Stp.fact ∧
      AllTrue o P Hs Au ss st' := by
  obtain ⟨an, ha, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [proveOn, ha, Option.bind_some]
  cases q : proveWith o P Hs an c.find c.hist c.live nk p sig fee with
  | none => exact .inl rfl
  | some y =>
    obtain ⟨k', st'⟩ := y
    obtain ⟨rfl, f1, f2⟩ := h.advice_free hP fee e q
    refine .inr ⟨st', rfl, f2.trans f1.symm, ?_⟩
    rw [proveWith_eq] at e q
    obtain ⟨ws, hw, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨ws', hw', q⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨hw', ok⟩ := Option.filter_eq_some_iff.1 hw'
    have hw := (Option.filter_eq_some_iff.1 hw).1
    rw [← (Prod.mk.inj q).2]; rw [← (Prod.mk.inj e).2, h.body_free hP hw _ fee hw'] at t
    intro s m
    obtain ⟨y, my, rfl⟩ := mem_map.1 m
    obtain ⟨j, u', mu', rfl | rfl⟩ := (mem_tabOf o P).1 my
    · exact ⟨_, _, [], rfl, (vOk_iff o P Hs Au).1 (Bool.and_eq_true_iff.1 ok).2 j u' mu', nil_subset _⟩
    · obtain ⟨l, i⟩ := h.wits_inv hw; obtain ⟨l', i'⟩ := h.wits_inv hw'
      have mu := getElem?_eq_getElem (show j < ws.length by rw [l, ← l']; exact (List.getElem?_eq_some_iff.1 mu').1)
      obtain ⟨_, _, _, _, c1, _, _, _, _, _, w1⟩ := i j _ mu
      obtain ⟨_, _, _, _, c2, _, _, _, _, _, w2⟩ := i' j _ mu'
      cases c1.symm.trans c2
      have : u'.2 = _ := (congrArg Prod.snd w2).trans (congrArg Prod.snd w1).symm
      exact this ▸ t _ (mem_map_of_mem ((mem_tabOf o P).2 ⟨j, _, mu, .inr rfl⟩))
/-- with public data used on a failure, the output does not depend on the disk -/
theorem PlanOk.cached (hP : P.Ok) (h : PlanOk o P p nk all f x1 rg) {k st ss} (e : prove o P Hs a nk p sig fee n = some (k, st))
    (t : AllTrue o P Hs Au ss st) (c : Advice W) : ∃ st', proveC o P Hs c a nk p sig fee n = some (k, st') ∧
      st'.filterMap Stp.fact = st.filterMap Stp.fact ∧ AllTrue o P Hs Au ss st' := by
  obtain q | ⟨st', q, r⟩ := h.advice hP e t c
  · exact ⟨st, by rw [proveC, q]; exact e, rfl, t⟩
  · exact ⟨st', by rw [proveC, q]; rfl, r⟩

variable {N : Slot o P Hs} {D : List (Call W)} {spent : Note W → Prop} {used : Nat → Prop}
/-- SURVIVAL. A version on anchor n, valid on a, is accepted on every extension a' in which its inputs and coin are free, in
    any of the next E - cut - lag blocks, up to the first block of the epoch after its index, and up to exp. -/
theorem ArchOk.life (hP : P.Ok) (law : Law o P Hs) (c : ArchOk o P Hs a') (H : Guard Au N D a'.leaves a'.views spent used)
    (l : a.leaves <+: a'.leaves) (v : a.views <+: a'.views) (s : a.ancs <+: a'.ancs) (len : a.leaves.length = a.views.length)
    {z : WB W} {w t} (b : BOk Au N (fun _ => True) D z) (an : Anch o P Hs a.leaves a.views z) (nv : Real o P z)
    (ok : BodyOk o P Hs a.ancs t (z.b, n, w)) (ix : z.b.x.toNat = P.x n)
    (life : a'.views.length + law.cut + P.lag < n + P.E ∨ a'.views.length ≤ (P.x n + 1) * P.E ∨ a'.views.length ≤ Hs.exp (P.x n))
    (till : z.b.till = 0 ∨ a'.views.length ≤ z.b.till.toNat) (room : a'.views.length + 1 < 2 ^ P.dH)
    (free : ∀ m ∈ (z.mv o P).ins, ¬ spent m) (coin : z.b.coin = 0 ∨ ¬ used z.b.coin) :
    ∃ s', apply o P Hs a'.st [[(z.b, n, w)]] = .ok s' := by
  obtain ⟨l, el⟩ := l; obtain ⟨v, ev⟩ := v; obtain ⟨s, es⟩ := s
  obtain ⟨y, kn, _⟩ := ok.known
  have := law.toSound.life n
  refine c.survives hP law H (z := { z with t := a'.views.length }) rfl { b with } (fun k q => ?_) nv
    (ok.later (by rw [← es, getElem?_append_left (List.getElem?_eq_some_iff.1 kn).1]) till (by show _ ≤ Hs.exp z.b.x.toNat; rw [ix]; omega))
    room free coin
  obtain ⟨m, _, le, r⟩ := an k q
  have : m ≤ a'.views.length := by rw [← ev, length_append]; omega
  refine ⟨m, this, this, ?_⟩
  rw [← el, ← ev, take_append_of_le_length le, take_append_of_le_length (len ▸ le)]; exact r
end LedgerRules.ChainCircuits
