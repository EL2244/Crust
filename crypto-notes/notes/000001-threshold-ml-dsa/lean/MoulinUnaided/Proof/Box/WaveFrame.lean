import MoulinUnaided.Proof.Box.WaveMean
open Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
variable {G : Setup} {O : Table}

def bare (τ : Moulin.Proof.Box.Attempt) : Pair × ℕ × Moulin.Fp × Pair := (τ.x, τ.gn, τ.gr, τ.y)
structure Agree (K K' : Known) (n n' : Noise) (i : Tn) : Prop where
  row : K'.row = K.row
  s : K'.s = K.s
  d : K'.t.d = K.t.d
  τ : bare (K'.τ i) = bare (K.τ i)
  mw : (K'.note i).mw = (K.note i).mw
  tie : (K'.note i).tie = (K.note i).tie
  sm : (K'.note i).sm = (K.note i).sm
  loc : n'.try i = n.try i
namespace Agree
variable {K K' : Known} {n n' : Noise} {i : Tn} (h : Agree K K' n n' i)
include h
theorem x : (K'.τ i).x = (K.τ i).x := congrArg (·.1) h.τ
theorem gn : (K'.τ i).gn = (K.τ i).gn := congrArg (·.2.1) h.τ
theorem gr : (K'.τ i).gr = (K.τ i).gr := congrArg (·.2.2.1) h.τ
theorem y : (K'.τ i).y = (K.τ i).y := congrArg (·.2.2.2) h.τ
theorem packed (A : Mat) : K'.packed A i = K.packed A i := by simp only [Known.packed, h.y]
theorem gvOn (a : Request G) : K'.gvOn i a = K.gvOn i a := by simp only [Known.gvOn, Known.gv, h.row, h.s, h.x, h.gn, h.gr]
theorem trueW (a : Request G) : K'.TrueW i a = K.TrueW i a := by simp only [Known.TrueW, h.mw, h.packed]
theorem clean (a : Request G) : K'.Clean i a = K.Clean i a := by simp only [Known.Clean, h.trueW, h.gvOn, h.row, h.gr]
theorem ready (A : Mat) : K'.ready n' A i = K.ready n A i := funext fun t => by
  have e : K'.masks.v = K.masks.v := show plain _ _ - _ = plain _ _ - _ by rw [h.row, h.s, h.d]
  simp only [Known.ready, e, h.row, h.x, h.gn, h.gr, h.y, h.packed, h.mw, h.loc]
theorem gated (a : Request G) : K'.gated n' i a = K.gated n i a := funext fun t => by
  simp only [Known.gated, h.trueW, h.gvOn, h.gr, h.y, h.loc]
theorem covered (a : Request G) : K'.covered n' i a = K.covered n i a := funext fun t => by
  simp only [Known.covered, h.clean, h.sm, h.y, h.loc]
end Agree
theorem map_congr {α β : Type} {x : Option α} {f g : α → β} (h : x.isSome → f = g) : x.map f = x.map g := by
  cases x with
  | none => rfl
  | some a => rw [h rfl]
theorem wave_ext {a b : Request G}
    (h : { a with picks := b.picks, ks := b.ks, attempts := b.attempts, out2 := b.out2, out3 := b.out3, out4 := b.out4 } = b)
    (hp : a.picks = b.picks) (hk : a.ks = b.ks) (ht : a.attempts = b.attempts) (h2 : a.out2 = b.out2) (h3 : a.out3 = b.out3)
    (h4 : a.out4 = b.out4) : a = b := by rw [← h, ← hp, ← hk, ← ht, ← h2, ← h3, ← h4]
def Holds (a : Request G) (i : Tn) : Prop := (∃ x, a.attempts = .two x ∧ (x i).isSome) ∨ a.attempts.Late i ∨
  (∃ v ∈ a.out2, (v i).isSome) ∨ (∃ v ∈ a.out3, (v.2 i).isSome) ∨ ∃ v ∈ a.out4, (v.2 i).isSome
theorem wave_agree {K K' : Known} {n n' : Noise} {a : Request G} (hs : K'.s = K.s) (h : ∀ i, Holds a i → Agree K K' n n' i) :
    K'.wave n' a = K.wave n a := by
  refine wave_ext rfl rfl (congrArg (fun s : Pair => a.ks + modq s.1) hs) ?_ ?_ ?_ ?_
  · unfold Known.wave
    dsimp only
    split
    · next x e => exact congrArg _ (funext fun i => map_congr fun hi => (h i (.inl ⟨x, e, hi⟩)).ready _)
    · next x e => exact congrArg _ (funext fun i => map_congr fun hi => (h i (.inr (.inl (e ▸ hi)))).gated _)
    · next x e => exact congrArg _ (funext fun i => map_congr fun hi => (h i (.inr (.inl (e ▸ hi)))).covered _)
    · rfl
  · refine Option.map_congr fun v e => funext fun i => map_congr fun hi => ?_
    rw [(h i (.inr (.inr (.inl ⟨v, e, hi⟩)))).packed]
  · refine Option.map_congr fun v e => congrArg _ (funext fun i => map_congr fun hi => ?_)
    have g := h i (.inr (.inr (.inr (.inl ⟨v, e, hi⟩))))
    rw [g.gvOn, g.tie, g.row]
  · refine Option.map_congr fun v e => congrArg _ (funext fun i => map_congr fun hi => ?_)
    have g := h i (.inr (.inr (.inr (.inr ⟨v, e, hi⟩))))
    rw [g.clean, g.loc]
theorem took_of_holds {D : Duo G} {a : Request G} {key : StoredShare} {K : Known} (w : D.Waved O a key K) {i : Tn} :
    Holds a i → i ∈ a.took := by
  rintro (⟨x, e, h⟩ | h | ⟨v, e, h⟩ | ⟨v, e, h⟩ | ⟨v, e, h⟩)
  exacts [((w.two x e).2.2 i).1.1 h, (w.late i h).1, (w.out2 v e i).1.1 h, ((w.out3 v e i).1 h).1, (w.out4 v e i).1 h]
theorem member_agree {K : Known} {n : Noise} {τ : Tn → Moulin.Proof.Box.Attempt} {note : Tn → Note} {ω : Tn → Local} {u : Run G}
    {b : PartyRun G} {t g} (hb : b.Shaped t g u)
    (h : ∀ p ∈ b.stage.pool, ∀ i, (p.attempts i).isSome → Agree K { K with τ := τ, note := note } n (n.setTry ω) i) :
    Known.member { K with τ := τ, note := note } (n.setTry ω) u b = K.member n u b := by
  have pool (p) (e : p ∈ b.stage.pool) : Known.pool { K with τ := τ, note := note } (n.setTry ω) p = K.pool n p :=
    congrArg (Pool.mk _ _) (funext fun i => map_congr fun hi => (h p e i hi).ready _)
  obtain ⟨L, st⟩ := b
  refine congrArg (PartyRun.mk L) ?_
  cases st with
  | entered key p => exact congrArg (Stage.entered _) (pool p rfl)
  | serving d dw p => exact congrArg (Stage.serving d dw) (pool p rfl)
  | sums ls σ k => cases k with
    | serve d dw p => exact absurd hb.1 (by simp [Then.Fits])
    | _ => rfl
  | coms y σ k => cases k with
    | serve d dw p => exact congrArg (fun p => Stage.coms y _ (.serve d dw p)) (pool p rfl)
    | _ => rfl
  | opens y l k => cases k with
    | serve d dw p => exact congrArg (fun p => Stage.opens y l (.serve d dw p)) (pool p rfl)
    | _ => rfl
  | _ => rfl

def Alike (D D' : Duo G) : Prop := ∀ of, (D'.holder of).s = (D.holder of).s ∧ (D'.holder of).shown = (D.holder of).shown ∧
  ∀ r i, bare (D'.try of r i) = bare (D.try of r i)
structure Led (D : Duo G) (c : ℕ) (a : Request G) (P : Finset (Party G)) (key : StoredShare) : Prop where
  wave : D.1.s.requests[c]? = some a
  run : D.1.s.runs[a.run]? = some (.batch P key)
  lead : lead P = some a.party
abbrev reset (s : State G) (c : ℕ) (b : Request G) (tg : List (Tag G)) : State G := { s.request c b with tags := tg }
variable {D D' : Duo G} {c : ℕ} {a b : Request G} {P : Finset (Party G)} {key : StoredShare} {tg : List (Tag G)}
theorem Led.mem (h : Led D c a P key) : a ∈ D.1.s.requests := List.mem_of_getElem? h.wave
theorem Led.waved (h : Led D c a P key) (f : D.Facts O) (n : Noises G) :
    D.Waved O a key (D.known O n a.run (.batch P key)) :=
  let w := f.waved a h.mem P key h.run h.lead
  ⟨w.start, w.A, w.d, w.mu, w.boxed, w.out2, w.out3, w.out4, w.two, w.three, w.four, w.late, w.shown⟩
theorem Led.apart (h : Led D c a P key) (f : D.Facts O) {k : ℕ} {a' : Request G} (hk : k ≠ c) (ha : D.1.s.requests[k]? = some a')
    (hr : a'.run = a.run) (hl : D.1.s.Leads a'.run a'.party) : Disjoint a'.took a.took := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 h.wave
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 ha
  have hp := List.pairwise_iff_getElem.1 f.apart
  rcases Nat.lt_or_gt_of_ne hk with e | e
  · exact hp k c hk' hc e hr hl ⟨_, h.run, h.lead⟩
  · exact (hp c k hc hk' e hr.symm ⟨_, h.run, h.lead⟩ hl).symm
theorem known_put (n : Noises G) (r : ℕ) (ω : Tn → Local) (r' : ℕ) (u : Run G) :
    D.known O (put n r ω) r' u = D.known O n r' u := D.known_set O n (v := (nth n r).setTry ω) rfl r' u
theorem plus_frame (f : D.Facts O) (h : Led D c a P key) (hs : D'.1.s = reset D.1.s c b tg) (ht : D'.1.told = D.1.told)
    (hn : ∀ r i, r ≠ a.run ∨ i ∉ a.took → D'.1.notes r i = D.1.notes r i) (hb : Alike D D') (hr : b.run = a.run)
    (hj : b.party = a.party) (n : Noises G) {ω : Tn → Local} (hω : ∀ i ∉ a.took, ω i = (nth n a.run).try i) :
    D'.plus O (put n a.run ω) =
      reset (D.plus O n) c ((D'.known O n a.run (.batch P key)).wave ((nth n a.run).setTry ω) b) tg := by
  have lt := f.run_lt h.run
  have runs : D'.1.s.runs = D.1.s.runs := by rw [hs]; rfl
  have known (r u) : D'.known O (put n a.run ω) r u =
      { D.known O n r u with τ := D'.try u.of r, note := D'.1.notes r } := by
    rw [known_put]
    simp only [Duo.known]
    rw [(hb u.of).1, (hb u.of).2.1, ht]
  have noise (r) : nth (put n a.run ω) r = (nth n r).setTry (nth (put n a.run ω) r).try := by
    by_cases e : r = a.run
    · rw [e, nth_put lt]; rfl
    · rw [put, n.nth_set_ne _ e]; rfl
  have agree (r u i) (hi : r ≠ a.run ∨ i ∉ a.took) : Agree (D.known O n r u)
      { D.known O n r u with τ := D'.try u.of r, note := D'.1.notes r } (nth n r) (nth (put n a.run ω) r) i := by
    refine ⟨rfl, rfl, rfl, (hb u.of).2.2 r i, congrArg _ (hn r i hi), congrArg _ (hn r i hi), congrArg _ (hn r i hi), ?_⟩
    by_cases e : r = a.run
    · rw [e, nth_put lt]; exact hω i (hi.resolve_left (not_not.2 e))
    · rw [put, n.nth_set_ne _ e]
  have e1 : (D'.plus O (put n a.run ω)).place = (D.plus O n).place := funext₂ fun r j => by
    rw [Duo.plus_member, Duo.plus_member, show D'.1.s.place r j = D.1.s.place r j by rw [hs]; rfl]
    by_cases hl : D.1.s.Leads r j
    · obtain ⟨u, hu, hl⟩ := hl
      rw [Duo.onMember_lead O _ (runs ▸ hu) hl, Duo.onMember_lead O _ hu hl, known, noise]
      refine member_agree (f.shaped r u hu j) fun p hp i hi => noise r ▸ agree r u i ?_
      refine or_not_of_imp fun hi' e => ?_
      subst e
      obtain rfl : Run.batch P key = u := Option.some.inj (h.run.symm.trans hu)
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hi
      obtain rfl : a.party = j := Option.some.inj (h.lead.symm.trans hl)
      exact ((f.pooled _ P key _ hu hl p hp).tries i t ht).2.2.2 a h.mem rfl ⟨_, hu, hl⟩ hi'
    · rw [Duo.onMember_other O _ hl, Duo.onMember_other O _ fun ⟨u, hu, e⟩ => hl ⟨u, runs ▸ hu, e⟩]
  have e2 : (D'.plus O (put n a.run ω)).requests = (D.plus O n).requests.set c
      ((D'.known O n a.run (.batch P key)).wave ((nth n a.run).setTry ω) b) := by
    rw [Duo.plus_waves, Duo.plus_waves, show D'.1.s.requests = D.1.s.requests.set c b by rw [hs]; rfl, List.map_set,
      Duo.onWave_lead O _ (u := .batch P key) (hr ▸ runs ▸ h.run) (hj ▸ h.lead), hr, nth_put lt, known_put]
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k = c
    · simp only [hk, List.getElem?_set_self', List.getElem?_map, h.wave, Option.map_some, Functor.map, const_apply]
    · rw [List.getElem?_set_ne (Ne.symm hk), List.getElem?_set_ne (Ne.symm hk), List.getElem?_map, List.getElem?_map]
      refine Option.map_congr fun a' ha => ?_
      by_cases hl : D.1.s.Leads a'.run a'.party
      · obtain ⟨P', key', hu⟩ := f.started a' (List.mem_of_getElem? ha)
        have hl' := (State.leads_iff hu).1 hl
        have w := f.waved a' (List.mem_of_getElem? ha) P' key' hu hl'
        rw [Duo.onWave_lead O _ (runs ▸ hu) hl', Duo.onWave_lead O _ hu hl', known]
        exact wave_agree rfl fun i hi => agree _ _ i (or_not_of_imp fun hi' e =>
          disjoint_left.1 (h.apart f hk ha e hl) (took_of_holds w hi) hi')
      · rw [Duo.onWave_other O _ hl, Duo.onWave_other O _ fun ⟨u, hu, e⟩ => hl ⟨u, runs ▸ hu, e⟩]
  have e3 : (D'.plus O (put n a.run ω)).held = (D.plus O n).held := funext₂ fun r j => by
    have e : D'.1.s.held r j = D.1.s.held r j := by rw [hs]; rfl
    cases hu : D.1.s.runs[r]? with
    | none => rw [Duo.plus_held_none O _ hu, Duo.plus_held_none O _ (runs ▸ hu), e]
    | some u => rw [Duo.plus_held O _ hu, Duo.plus_held O _ (runs ▸ hu), e, known, noise]; rfl
  have e (x : Noises G) : D'.plus O x =
      { D'.1.s with place := (D'.plus O x).place, requests := (D'.plus O x).requests, held := (D'.plus O x).held } := rfl
  rw [e, e1, e2, e3, hs]; rfl
end MoulinUnaided.Box.Waves
