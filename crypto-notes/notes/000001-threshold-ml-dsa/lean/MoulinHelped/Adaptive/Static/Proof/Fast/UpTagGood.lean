-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpTagGood`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagDraw
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagSays
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpTag
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p q p₀ : Passed' G} {γ : Gap G} {l : List Box.KeyState}
  {C C₂ : Crowd G} {j : Party G} {d : Transcript G} {a : OnlineRun G} {k of : ℕ} {v v' β : Vals} {E : Party G → OutputShares}

def raised (C : Crowd G) (E : Party G → OutputShares) : Crowd G := { C with E := E }
def Lifts (C : Crowd G) (v : Vals) (E : Party G → OutputShares) : Prop := ∀ j ∈ C.t.parties ∪ C.t.receivers,
  E j = if j ∈ C.t.testers then C.E j + Pi.single .tagTest (vanishing (G.committee j) j • v) else C.E j
def regap (γ : Gap G) (C : Crowd G) (k of : ℕ) (β δ v' : Vals) : Gap G := { γ with
  pts := update γ.pts C.no fun j => if j ∈ C.t.testers then γ C.no j + Pi.single .tagTest (vanishing (G.committee j) j • δ) else γ C.no j
  drawn := ((C.no, k), v') :: (if k < 5 then [] else [((of, 0), β)]) ++ γ.drawn }
theorem raised_tot (L : Lifts C v E) {x : Output} (h : x ≠ .tagTest) : (raised C E).tot x = C.tot x := total_congr fun j hj => by
  show E j x = _
  rw [L j (mem_union_left _ (mem_sdiff.1 hj).1)]
  split_ifs
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  · rfl
theorem regap_other (δ : Vals) (no : ℕ) (j : Party G) {x : Output} (h : x ≠ .tagTest) : regap γ C k of β δ v' no j x = γ no j x := by
  show update γ.pts C.no _ no j x = _
  by_cases e : no = C.no
  · subst e; rw [update_self]; split_ifs
    · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    · rfl
  · rw [update_of_ne e]
theorem reads_other {x y : OutputShares} (h : ∀ n, n ≠ .tagTest → x n = y n) : (∀ W, keyMore W x = keyMore W y) ∧ ∀ A, publicVectorShares A x = publicVectorShares A y :=
  ⟨fun W => by unfold keyMore movedValues; rw [h .testBits nofun, h .key nofun, h .tieMask nofun],
    fun A => by unfold publicVectorShares; rw [h .key nofun, h .quotient nofun]⟩
theorem raised_made (L : Lifts C v E) {key : KeyInfo} (h : (raised C E).Made g key) : C.Made g key := by
  have ω : (raised C E).ω = C.ω := funext fun _ => congrArg (fun y : Vals => (y _).1) (raised_tot L nofun)
  obtain ⟨m, z⟩ := reads_other fun n (hn : n ≠ .tagTest) => raised_tot L hn
  have T : (raised C E).Tz g = C.Tz g := by rw [Crowd.Tz, Crowd.A, ω, z]; rfl
  have W : (raised C E).W g = C.W g := by rw [Crowd.W, ω]; rfl
  exact ⟨h.make, h.of, by have := h.lives; unfold Crowd.Lives at this ⊢; rwa [W, m, T] at this, ω ▸ h.rho, T ▸ h.T, h.cls⟩

theorem drawn_bumped {no n : ℕ} (hn : n ≠ 0) : (bumped s a k of β v).Drawn no n ↔ (no, n) = (a.own.1, k) ∨ s.Drawn no n := by
  have e : ((no, n) == (of, 0)) = false := beq_eq_false_iff_ne.2 fun e => hn (congrArg Prod.snd e)
  unfold State.Drawn bumped
  by_cases c : (no, n) = (a.own.1, k)
  · simp [c]
  · have e' := beq_eq_false_iff_ne.2 c
    split_ifs <;> simp only [List.cons_append, List.nil_append, List.lookup_cons, e, e', c, false_or]
theorem run_bumped {b : OnlineRun G} (h : b ∈ s.runs) : ∃ b' ∈ (bumped s a k of β v).runs, b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ b'.result = b.result :=
  ⟨_, List.mem_map_of_mem h, (lifted_seat v).1, (lifted_seat v).2.1, (lifted_seat v).2.2.2.2.2⟩
theorem reached_same (e : s'.tags = s.tags) (h : s.Reached C j d) : s'.Reached C j d :=
  ⟨h.under, h.seat, h.tries, fun n hn i hi => by have := h.vouched n hn i hi; unfold State.Tagged at this ⊢; rwa [e], h.rows, h.long⟩
theorem hides_other {γ : Party G → OutputShares} {x : OutputShares} (ne : C₂.no ≠ a.own.1) (h : Hides g w s C₂ γ x l) :
    Hides g { w with committed := p₀ } (bumped s a k of β v) C₂ γ x l := by
  have dr {n} (hn : n ≠ 0) : (bumped s a k of β v).Drawn C₂.no n ↔ s.Drawn C₂.no n :=
    (drawn_bumped hn).trans (or_iff_right fun e => ne (congrArg Prod.fst e))
  have re {j d} (h : s.Reached C₂ j d) : (bumped s a k of β v).Reached C₂ j d := reached_same (s := s) rfl h
  have came {τ n P} (h : s.Came C₂ τ n P) : (bumped s a k of β v).Came C₂ τ n P := let ⟨j, d, h1, h2⟩ := h; ⟨j, d, re h1, h2⟩
  have test {K σ} (H : HidesTest s C₂ γ K σ) : HidesTest (bumped s a k of β v) C₂ γ K σ :=
    ⟨H.test, H.calm, fun h => H.early (mt (dr (by decide)).2 h), fun h => let ⟨⟨j, d, h1, h2⟩, h3, h4⟩ := H.key ((dr (by decide)).1 h)
      ⟨⟨j, d, re h1, h2⟩, h3, fun h => h4 (mt (dr (by decide)).2 h)⟩,
      fun h => let ⟨j, d, h1, h2⟩ := H.gap ((dr (by decide)).1 h); ⟨j, d, re h1, h2⟩,
      fun j d t u n hn e => (dr (by have := mem_Icc.1 hn; omega)).2 (H.sent j d t u n hn e)⟩
  unfold Hides at h ⊢
  rcases ht : C₂.t with _ | ⟨S, key, K⟩ | _ <;> rw [ht] at h
  · exact ⟨fun n => h.sums (mt (dr (by decide)).2 n), h.om, h.tz, h.more, h.store, h.lt, h.tot, h.has, h.guard, h.test.imp fun _ => test⟩
  · obtain ⟨σ, π, e, H⟩ := h
    refine ⟨σ, π, e, H.load, H.whole, fun τ hτ => ?_, H.bare, fun j hj => (H.terms j hj).imp_left fun ⟨b, hb, h1, h2, h3⟩ => ?_, H.calm⟩
    · obtain ⟨k', hk, T, hT, H⟩ := H.tries τ hτ
      exact ⟨k', hk, T, hT, H.gvTrue, H.hotTrue, H.low, H.image, H.gv, fun _ _ _ e => (H.opened _ _ _ e).imp_left came,
        fun _ _ _ _ _ e => let ⟨h1, h2, h3⟩ := H.gated _ _ _ _ _ e; ⟨h1, h2, h3.imp_left came⟩, fun e => (H.done e).imp_left came, H.sent⟩
    · obtain ⟨b', hb', e1, e2, e3⟩ := run_bumped (a := a) (k := k) (of := of) (β := β) (v := v) hb
      exact ⟨b', hb', e1.trans h1, e2.trans h2, e3 ▸ h3⟩
  · exact ⟨h.test.imp fun _ => test, h.pads, h.rest⟩
theorem less_bumped (ok : C.t.Ok) (hb : ¬ C.t matches .batch ..) (na : a.own.1 = C.no) (ta : a.transcript.task = C.t) (ha : a.party ∈ C.t.testers) (β' : Vals) :
    bumped (s.less γ l) (a.less γ) k of β' v' = (bumped s a k of β v).less (regap γ C k of β' (v - v') v') l := by
  simp only [bumped, State.less, List.map_map, show (a.less γ).own.1 = C.no from na, State.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun b _ => ?_, rfl⟩
  simp only [comp, lifted, OnlineRun.less, na, ta]
  split_ifs with c
  · refine congrArg (fun o => { b with own := (C.no, o) }) ?_
    show _ = _ - update γ.pts C.no _ C.no b.party
    rw [update_self, if_pos c.2, home_of ok hb ha, home_of ok hb c.2, c.1, smul_sub]
    funext x
    by_cases e : x = .tagTest
    · simp only [e, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; abel
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne e]; abel
  · refine congrArg (fun o => { b with own := (b.own.1, b.own.2 - o) }) ?_
    show _ = update γ.pts C.no _ b.own.1 b.party
    by_cases e : b.own.1 = C.no
    · rw [e, update_self, if_neg fun h => c ⟨e, h⟩]
    · rw [update_of_ne e]

theorem paired_bumped (P : Paired g w s ds q p γ l) (hC : (w.crowds ds)[C.no]? = some C) (hb : ¬ C.t matches .batch ..)
    (na : a.own.1 = C.no) (hk : k ∈ Icc 3 5) (all : ∀ j ∈ C.t.testers \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no)
    (lt : of < l.length) (L : Lifts C v E) (W : Well { w with committed := p₀ } g (bumped s a k of β v) ds) (rids : p₀.map (·.1) = w.committed.map (·.1))
    (cs : World.crowds { w with committed := p₀ } ds = (w.crowds ds).set C.no (raised C E)) {δ : Vals}
    (three : (bumped s a k of β v).Drawn C.no 3) (H : ∃ σ, HidesTest (bumped s a k of β v) (raised C E)
      (regap γ C k of (β - boxKey l of) δ v' C.no) (boxKey l C.keyNo) σ) :
    Paired g { w with committed := p₀ } (bumped s a k of β v) ds q p (regap γ C k of (β - boxKey l of) δ v') l := by
  have J := P.joined
  have hlt := (List.getElem?_eq_some_iff.1 hC).1
  have len : p₀.length = w.committed.length := by simpa using congrArg List.length rids
  have cnt (f : SessionId G → Bool) (n : ℕ) : (p₀.take n).countP (fun y => f y.1) = (w.committed.take n).countP fun y => f y.1 := by
    simpa only [← List.map_take, List.countP_map, comp_def] using congrArg (fun x => (x.take n).countP f) rids
  have get {no C'} (h : (World.crowds { w with committed := p₀ } ds)[no]? = some C') :
      no = C.no ∧ C' = raised C E ∨ no ≠ C.no ∧ (w.crowds ds)[no]? = some C' := by
    rw [cs] at h
    by_cases e : no = C.no
    · rw [e, List.getElem?_set_self hlt] at h; exact .inl ⟨e, (Option.some.inj h).symm⟩
    · exact .inr ⟨e, (List.getElem?_set_ne (Ne.symm e)).symm.trans h⟩
  have keep {no C'} (h : (w.crowds ds)[no]? = some C') (e : no ≠ C.no) : (World.crowds { w with committed := p₀ } ds)[no]? = some C' := by
    rw [cs, List.getElem?_set_ne (Ne.symm e), h]
  have fresh {no j} (h : ∀ b ∈ (bumped s a k of β v).runs, b.party = j → b.own.1 ≠ no) : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no :=
    fun b hb e => let ⟨b', hb', e1, e2, _⟩ := run_bumped hb; e2 ▸ h b' hb' (e1.trans e)
  have out {j} (hj : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) (h : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ C.no) : j ∉ C.t.testers := fun t =>
    let ⟨b, hb, e1, e2⟩ := all j (mem_sdiff.2 ⟨t, (mem_sdiff.1 hj).2⟩); h b hb e1 e2
  have batch {C'} (h : C' ∈ World.crowds { w with committed := p₀ } ds) (b : C'.t matches .batch ..) : C' ∈ w.crowds ds := by
    rcases get (crowd_at h) with ⟨-, rfl⟩ | ⟨-, h⟩
    exacts [absurd b hb, List.mem_of_getElem? h]
  refine ⟨W, ⟨J.rids.trans rids.symm, fun no D C' y hD h hy j hj fr => ?_, fun C' h => ?_, ?_, fun of' k' hk' => ?_⟩,
    ⟨?_, fun C' h S key K ht d u => ?_, fun d hd => ?_, ⟨?_, fun x hx ne => ?_⟩, fun of' y hy => ?_⟩,
    P.mirrors.rids.trans rids.symm, fun no D C' y hD h hy j hj fr => ?_⟩
  · rcases get h with ⟨rfl, rfl⟩ | ⟨e, h⟩
    · have o := out hj (fresh fr)
      refine (J.due _ D C y hD hC hy j hj (fresh fr)).trans (congrArg₂ _ ((L j (mem_sdiff.1 hj).1).trans (if_neg o)).symm ?_)
      show _ = update γ.pts C.no _ C.no j
      rw [update_self, if_neg o]
    · refine (J.due no D C' y hD h hy j hj (fresh fr)).trans (congrArg _ ?_)
      show _ = update γ.pts C.no _ no j
      rw [update_of_ne e]
  · rcases get (crowd_at h) with ⟨-, rfl⟩ | ⟨e, h⟩
    · have m {x : Output} (hx : x ≠ .tagTest) (j) := regap_other (γ := γ) (C := C) (k := k) (of := of) (β := β - boxKey l of) (v' := v') δ C.no j hx
      unfold Hides Crowd.keyNo at *
      show match C.t with | .keygen _ => _ | .batch _ key _ => _ | .reshare _ key ρ => _
      rcases ht : C.t with ρ | _ | ⟨S, key, ρ⟩ <;> rw [ht] at H
      · have K := J.make hC ht
        have ω : (raised C E).ω = C.ω := funext fun _ => congrArg (fun y : Vals => (y _).1) (raised_tot L nofun)
        have A : (raised C E).A g = C.A g := by rw [Crowd.A, ω]; rfl
        have W' : (raised C E).W g = C.W g := by rw [Crowd.W, ω]; rfl
        refine ⟨fun n => absurd three n, fun j => (m (x := .seedCoin) nofun j).trans (K.om j), fun j => ?_, fun j => ?_, fun j => ?_, K.lt,
          by rw [raised_tot L (x := .key) nofun]; exact K.tot, fun key h => K.has key (raised_made L h), fun j => (m (x := .macKeys) nofun j).trans (K.guard j), H⟩
        · rw [A, ← K.tz j]; exact congrArg _ ((reads_other fun _ hn => m hn j).2 _)
        · rw [W', ← K.more j]; exact (reads_other fun _ hn => m hn j).1 _
        · have := K.store j
          rw [← m (x := .key) nofun, ← m (x := .tieMask) nofun] at this; exact this
      · exact absurd (by rw [ht]) hb
      · have K := J.hand hC ht
        refine ⟨H, fun j hj => (K.pads j hj).imp_right (m (x := .pad) nofun j).trans, ?_⟩
        have := K.rest
        simp only [← m (x := .key) nofun, ← m (x := .pad) nofun, ← m (x := .keyMask) nofun] at this
        exact this
    · have := hides_other (a := a) (k := k) (of := of) (β := β) (v := v) (p₀ := p₀) (na ▸ e) (J.hides C' (List.mem_of_getElem? h))
      show Hides _ _ _ _ (update γ.pts C.no _ C'.no) _ _
      rwa [update_of_ne e]
  · rw [J.keys, World.of, World.of, len]; exact (cnt (·.1 matches .keygen _) _).symm
  · obtain ⟨⟨b1, b2⟩, sg, O, o1, o2⟩ := J.counted of' k' hk'
    refine ⟨⟨len ▸ b1, ?_⟩, sg, O, o1, fun x hx => ?_⟩
    · have := cnt (·.1.cap.1 = 1) w.committed.length
      rw [List.take_length, ← len, List.take_length] at this
      exact this ▸ b2
    · obtain ⟨h1, C', h2, h3, h4⟩ := o2 x hx
      refine ⟨h1, C', keep h2 fun e => hb ?_, h3, h4.imp_left fun ⟨j, d, h5, h6⟩ => ⟨j, d, reached_same (s := s) rfl h5, h6⟩⟩
      rw [e, hC] at h2; exact Option.some.inj h2 ▸ h3
  · rw [cs, List.length_set]; exact P.sided.extra
  · have N := P.sided.noted C' (batch h (by rw [ht])) S key K ht d u
    exact ⟨N.same, N.true, N.done⟩
  · obtain ⟨C', h, u⟩ := P.sided.known d hd
    by_cases e : C'.no = C.no
    · obtain rfl : C' = C := Option.some.inj ((e ▸ crowd_at h).symm.trans hC)
      exact ⟨raised C' E, cs ▸ List.mem_of_getElem? (List.getElem?_set_self hlt), u⟩
    · exact ⟨C', List.mem_of_getElem? (keep (crowd_at h) e), u⟩
  · simp only [regap, bumped, List.map_append, List.map_cons, P.sided.drawn.1, na]
    split_ifs <;> rfl
  · rw [cs, List.length_set]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact na ▸ hlt
      · split_ifs at hx
        · cases hx
        · exact absurd (List.mem_singleton.1 hx ▸ rfl) ne
    · exact P.sided.drawn.2 x hx ne
  · have e (no) : ((of', 0) == (no, k)) = false := beq_eq_false_iff_ne.2 fun e => by
      have := congrArg Prod.snd e; have := mem_Icc.1 hk; omega
    simp only [regap, bumped, Option.mem_def, List.cons_append, List.lookup_cons, e] at hy ⊢
    split_ifs at hy ⊢
    · exact P.sided.base of' y hy
    · by_cases c : of' = of
      · subst c
        simp only [List.cons_append, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy ⊢
        exact ⟨lt, by rw [hy]⟩
      · have e' : ((of', 0) == (of, 0)) = false := beq_eq_false_iff_ne.2 fun e => c (congrArg Prod.fst e)
        simp only [List.cons_append, List.nil_append, List.lookup_cons, e'] at hy ⊢
        exact P.sided.base of' y hy
  · rcases get h with ⟨rfl, rfl⟩ | ⟨e, h⟩
    · exact (P.mirrors.due _ D C y hD hC hy j hj (fresh fr)).trans ((L j (mem_sdiff.1 hj).1).trans (if_neg (out hj (fresh fr)))).symm
    · exact P.mirrors.due no D C' y hD h hy j hj (fresh fr)
end MoulinHelped.Adaptive.UpTag
