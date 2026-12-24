-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapRuleOk`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapRuleFlight
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Trail stage back)
variable {G : Setup} {g : Oracles} {s s' s'' : State G} {cs : List (Crowd G)} {C C' : Crowd G} {key key' : KeyInfo} {z : Bool} {l : Trail G}
  {F : Flying G} {x y : Brief.Call G} {n : ℕ}

structure Trailed (g : Oracles) (z : Bool) (s : State G) (cs : List (Crowd G)) (n : ℕ) (l : Trail G) : Prop where
  opens : ∀ no, (∃ b, (.inl no, b) ∈ l) ↔ no < n
  sends : ∀ x b, (.inr x, b) ∈ l → (stage x.step < 3 → b = true) ∧ ∃ C ∈ cs[x.no]?, ∃ key, Canon g z C key x ∧
    ∃ a ∈ s.runs, a.party = x.seat ∧ a.own.1 = C.no ∧ x.dg.Pre a.transcript
  marks : ∀ j d, s.Marked j d → ∃ x b, (.inr x, b) ∈ l ∧ x.seat = j ∧ x.dg = d
  extra : s.fast.extra = 0
  bare : z → ∀ C ∈ cs, C.t matches .batch .. → C.tot .macKeys = 0
def Later (s s' : State G) : Prop := (∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ b.transcript.Pre b'.transcript) ∧
  s'.fast.marks = s.fast.marks ∧ s'.fast.extra = s.fast.extra
theorem Later.refl (s : State G) : Later s s := ⟨fun b hb => ⟨b, hb, rfl, rfl, .refl _⟩, rfl, rfl⟩
theorem Later.trans (h : Later s s') (h' : Later s' s'') : Later s s'' := ⟨fun b hb =>
  let ⟨b', m, e1, e2, p⟩ := h.1 b hb; let ⟨b'', m', e3, e4, p'⟩ := h'.1 b' m
  ⟨b'', m', e3.trans e1, e4.trans e2, p.trans p'⟩, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Trailed.later (h : Trailed g z s cs n l) (r : Later s s') : Trailed g z s' cs n l where
  opens := h.opens
  sends x b m := let ⟨h1, C, hC, key, cn, a, ha, e1, e2, p⟩ := h.sends x b m; let ⟨a', ha', e3, e4, p'⟩ := r.1 a ha
    ⟨h1, C, hC, key, cn, a', ha', e3.trans e1, e4.trans e2, p.trans p'⟩
  marks j d m := h.marks j d (by unfold State.Marked at m ⊢; rwa [r.2.1] at m)
  extra := r.2.2.trans h.extra
  bare := h.bare

theorem Canon.follows (h : Canon g z C key x) (h' : Canon g z C key y) (seat : y.seat = x.seat) {r : Broadcast G}
    (e : x.dg = ⟨y.dg.task, r :: y.dg.past⟩) : x.Follows y := by
  have p : y.dg.Pre x.dg := e ▸ y.dg.pre_cons r
  have a : C.at x.dg = C.at y.dg + 1 := e ▸ h'.under.1.at_cons r
  have h3 := h'.three
  have h6 := h.short.2
  have sx := h.stage_eq
  have sy := h'.stage_eq
  refine ⟨seat, h'.no.trans h.no.symm, by rw [e]; rfl, by omega, fun h2 => ?_, fun gv hs => ?_⟩
  · rw [h.live_eq (by omega), h'.live_eq (by omega), (Crowd.c'_pre p (by omega)).2]
  · rw [hs] at sx
    have a5 : C.at y.dg = 5 := by change 3 = _ at sx; omega
    rw [h.sent.2.2] at hs; rw [h'.sent.2.2]
    have c := Crowd.c'_pre (C := C) (g := g) (key := key) p (by omega)
    rcases sent_cases g C x.seat x.dg key h.three h6 with ⟨n, -⟩ | ⟨n, -⟩ | ⟨n, -⟩ | ⟨n, e1⟩ <;> try omega
    rcases sent_cases g C y.seat y.dg key h3 h'.short.2 with ⟨n, -⟩ | ⟨n, -⟩ | ⟨n, e2⟩ | ⟨n, -⟩ <;> try omega
    rw [e1] at hs; rw [e2]
    obtain rfl := Step.release.inj hs
    rw [← c.2, ← Crowd.rep_pre p a5.ge (by decide)]; rfl
theorem rep_first (h : Canon g z C key x) : C.rep x.first 3 = C.rep x.dg 3 := by
  rw [h.first_eq]; exact Crowd.rep_pre (x.dg.pre_upto _) (Crowd.at_upto h.three).ge (by decide)

variable (hG : G.Ok) (T : s.Tidy g cs) (hC : cs[C.no]? = some C) (L : Flies g s C key F) (R : Trailed g z s cs n l)
include T hC
theorem told_lt32 {τ : ℕ} (hb : ∃ S K, C.t = .batch S key K) (h : C.told τ ≠ none) : τ < 32 := by
  obtain ⟨-, ok, -, -, lt⟩ := T.crowds.2 _ C hC
  have := lt τ (Option.isSome_iff_ne_none.2 h)
  obtain ⟨S, ⟨K, k, w, U⟩, e⟩ := hb
  rw [e] at this ok
  exact this.trans_le ok.2.2.2.2.1
include R
theorem Trailed.same {b} (m : (.inr y, b) ∈ l) (hb : ∃ S K, C.t = .batch S key K) (h : y.no = C.no ∨ C.Under y.dg) :
    Canon g z C key y ∧ ∃ a ∈ s.runs, a.party = y.seat ∧ a.own.1 = C.no ∧ y.dg.Pre a.transcript := by
  obtain ⟨-, C', hC', key', cn, rest⟩ := R.sends y b m
  obtain rfl : C' = C := h.elim (fun e => Option.some.inj ((e ▸ hC').symm.trans hC)) fun u => (T.crowd_eq hC' hC cn.under.1 u).2
  obtain ⟨_, _, e⟩ := hb; obtain ⟨_, _, e'⟩ := cn.batch
  obtain rfl := (Task.batch.inj (e'.symm.trans e)).2.1
  exact ⟨cn, rest⟩
include L
theorem Flies.beside {b} (m : (.inr y, b) ∈ l) : (F.call z).Beside y := by
  have cx : Canon g z C key (F.call z) := L.canon T hC R.extra
  refine ⟨fun e => ?_, fun e => ?_, fun e seat => ?_⟩
  · obtain ⟨cy, -⟩ := R.same T hC m L.batch (.inr (e ▸ cx.under.1))
    exact ⟨cy.no.trans cx.no.symm, by rw [cy.sent.2.2, cx.sent.2.2, e]; exact (body_seat ..).2⟩
  · obtain ⟨cy, -⟩ := R.same T hC m L.batch (.inl (e.trans cx.no))
    exact ⟨cy.under.1.t.trans cx.under.1.t.symm, cy.hot.trans cx.hot.symm⟩
  obtain ⟨cy, a, ha, sa, na, p⟩ := R.same T hC m L.batch (.inl (e.trans cx.no))
  have wa : C.Wave a.transcript := cy.short.1.1.of_pre p
  have ta : C.ts y.dg = C.ts a.transcript := Crowd.ts_pre p cy.three
  have meet (h : y.first = (F.call z).first) : C.ts y.dg = C.ts F.a.transcript :=
    Crowd.ts_congr ((rep_first cy).symm.trans (h ▸ rep_first cx))
  obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil _ cy.tries.1
  rw [cy.ts_eq, cx.ts_eq, cy.stage_eq, cx.stage_eq]
  rcases L.before with ⟨-, dis⟩ | ⟨b, r, hb, eb, sh, -⟩
  · have := dis a ha (sa.trans seat) na wa
    rw [← ta] at this
    rw [if_neg fun h => this hτ₀ (meet h ▸ hτ₀)]; exact this
  · have hb' := List.mem_of_getElem? hb
    have db : (F.call z).dg = ⟨b.transcript.task, r :: b.transcript.past⟩ := congrArg (·.transcript) eb
    have pb : b.transcript.Pre (F.call z).dg := db ▸ b.transcript.pre_cons r
    have nb : b.own.1 = C.no := (congrArg (·.own.1) eb).symm.trans L.no
    have sb : a.party = b.party := (sa.trans seat).trans (congrArg (·.party) eb)
    have tb : C.ts b.transcript = C.ts (F.call z).dg := Crowd.ts_pre pb sh.1.2
    have one {τ} (h : τ ∈ C.ts y.dg) (h' : τ ∈ C.ts (F.call z).dg) : y.dg.Pre b.transcript :=
      T.run_eq hC ha hb' sb na nb (.inr ⟨wa, sh.1, τ, ta ▸ h, tb ▸ h'⟩) ▸ p
    split_ifs with h
    · have := Crowd.at_mono (C := C) (one hτ₀ (by rw [show C.ts (F.call z).dg = _ from (meet h).symm]; exact hτ₀))
      have a1 : C.at (F.call z).dg = C.at b.transcript + 1 := db ▸ (T.fine hC hb' nb).under.1.at_cons r
      have := cy.three
      omega
    · refine fun τ h1 h2 => h ?_
      have q := (one h1 h2).trans pb
      rw [cy.first_eq, cx.first_eq, q.upto (by have := cy.under.1.length; have := cy.three; omega)]
include hG
theorem Flies.ok (lt : C.no < n) : Brief.Ok l (.inr (F.call z)) ∧ Brief.Sums l (.inr (F.call z)) := by
  have cx : Canon g z C key (F.call z) := L.canon T hC R.extra
  have ok := T.ok hC
  have l32 (τ) := told_lt32 T hC (τ := τ) L.batch
  refine ⟨⟨cx.formed hG ok l32 fun e => R.bare e C (List.mem_of_getElem? hC) cx.is_batch, (R.opens _).2 (cx.no ▸ lt),
    fun y b m => L.beside T hC R m, fun h0 => ?_⟩, cx.fits hG ok l32, fun v hv => ?_⟩
  · have st := cx.stage_eq
    rcases L.before with ⟨a3, -⟩ | ⟨b, r, hb, eb, sh, mk⟩
    · change C.at (F.call z).dg = 3 at a3; omega
    obtain ⟨y, b', m, sy, dy⟩ := R.marks _ _ mk
    have nb : b.own.1 = C.no := (congrArg (·.own.1) eb).symm.trans L.no
    have ub := (T.fine hC (List.mem_of_getElem? hb) nb).under.1
    obtain ⟨cy, -⟩ := R.same T hC m L.batch (.inr (dy ▸ ub))
    have fo := cx.follows cy (sy.trans (congrArg (·.party) eb).symm) (r := r) (dy ▸ congrArg (·.transcript) eb)
    have := cx.short.2
    obtain rfl := (R.sends y b' m).1 (by have := fo.2.2.2.1; omega)
    exact ⟨y, m, fo⟩
  · have H : Brief.honest (F.call z).dg = C.t.signers \ G.corrupt := by rw [Brief.honest, cx.under.1.t]
    rw [H] at hv ⊢
    have each (j) (hj : j ∈ (C.t.signers \ G.corrupt).erase (F.call z).seat) : Armed s C.no j ∧
        (v j).own = ((C.briefSent g F.a.party F.a.transcript key).body (additiveShares C.t j (Gap.armed g C j))).sum := by
      obtain ⟨m, sj, dj⟩ := hv j hj
      obtain ⟨cy, a, ha, sa, na, p⟩ := R.same T hC m L.batch (.inr (dj ▸ cx.under.1))
      refine ⟨(sa.trans sj) ▸ T.ready_of hC ha na (.inl (cy.short.1.1.of_pre p)), ?_⟩
      rw [cy.own, sj, dj, (body_seat j F.a.party).1]; rfl
    rw [L.all T hC R.extra fun j hj => by
      by_cases e : j = F.a.party
      exacts [e ▸ L.armed, (each j (mem_erase.2 ⟨e, hj⟩)).1], ← add_sum_erase _ _ cx.under.2.2, cx.own]
    exact congrArg _ (sum_congr rfl fun j hj => (each j hj).2.symm)
omit hG
theorem Flies.trailed {r : Option MoulinMajority.Vals} (fits : Brief.Fits (.inr (F.call z)) r) :
    Trailed g z (F.heard r).2 cs n ((.inr (F.call z), r.isSome) :: l) := by
  have cx : Canon g z C key (F.call z) := L.canon T hC R.extra
  have runs : (marked F.a F.f r F.s).runs = F.s.runs := by unfold marked; split_ifs <;> rfl
  have extra : (marked F.a F.f r F.s).fast.extra = F.s.fast.extra := by unfold marked; split_ifs <;> rfl
  have marks (j d) (h : (marked F.a F.f r F.s).Marked j d) : (j = F.a.party ∧ d = F.a.transcript) ∨ s.Marked j d := by
    unfold marked State.Marked at h; unfold State.Marked; rw [← L.side.1]
    split_ifs at h
    exacts [(List.mem_cons.1 h).imp_left Prod.mk.inj, .inr h]
  have new : ∃ a ∈ (F.heard r).2.runs, a.party = F.a.party ∧ a.own = F.a.own ∧ a.transcript = F.a.transcript :=
    ⟨_, set_has (runs ▸ L.run) _, rfl, rfl, rfl⟩
  refine ⟨fun no => .trans (by simp) (R.opens no), fun y b m => ?_, fun j d h => ?_, extra.trans (L.side.2.trans R.extra), R.bare⟩
  · rcases List.mem_cons.1 m with e | m
    · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      obtain rfl := Sum.inr.inj e1
      obtain ⟨a, ha, e1, e2, e3⟩ := new
      exact ⟨fits, C, cx.no ▸ hC, key, cx, a, ha, e1, e2 ▸ L.no, e3 ▸ .refl _⟩
    · obtain ⟨h1, C', hC', key', cn, a, ha, e1, e2, p⟩ := R.sends y b m
      obtain ⟨a', ha', e3, e4, p', -⟩ := L.later a ha
      refine ⟨h1, C', hC', key', cn, ?_⟩
      rcases mem_set_or (runs ▸ L.run) (runs ▸ ha') { F.a with log := (F.f, { sum := r.getD 0 }) :: F.a.log } with rfl | ha'
      · obtain ⟨a, ha, e5, e6, e7⟩ := new
        exact ⟨a, ha, e5.trans (e3.trans e1), e6 ▸ e4 ▸ e2, e7 ▸ p.trans p'⟩
      · exact ⟨a', ha', e3.trans e1, e4 ▸ e2, p.trans p'⟩
  · rcases marks j d h with ⟨rfl, rfl⟩ | h
    · exact ⟨_, _, List.mem_cons_self .., rfl, rfl⟩
    · obtain ⟨y, b, m, e⟩ := R.marks j d h
      exact ⟨y, b, List.mem_cons_of_mem _ m, e⟩
end MoulinHelped.Adaptive.Gap
