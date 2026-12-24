-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkSettle`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkBase
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i j : Party G} {d : Transcript G} {a : OnlineRun G} {c : ℕ}

theorem less_runs : (s.less γ l).runs = s.runs.map (·.less γ) := rfl
theorem less_get (h : s.runs[c]? = some a) : (s.less γ l).runs[c]? = some (a.less γ) := by
  rw [less_runs, List.getElem?_map, h]; rfl
theorem less_foldl : ∀ (x : List Ask) (s : State G), (∀ key share, .store key share ∈ x →
      share (a.less γ).own.2 = share a.own.2 - vanishing key.committee a.party • boxKey l key.keyNo) →
    x.foldl (State.did g (a.less γ)) (s.less γ l) = (x.foldl (State.did g a) s).less γ l
  | [], _, _ => rfl
  | x :: y, s, h => by
    rw [List.foldl_cons, List.foldl_cons, ← less_foldl y _ fun key share m => h key share (List.mem_cons_of_mem _ m)]
    congr 1
    cases x with
    | store key share => simp only [State.did, h key share (List.mem_cons_self ..)]; rfl
    | _ => rfl
theorem less_sends {f k} (h : f.body (a.less γ).own.2 = f.body a.own.2) :
    (s.less γ l).sends c (a.less γ) f k = ((s.sends c a f k).1, (s.sends c a f k).2.less γ l) := by
  simp only [State.sends, Run.send, h, State.less, List.map_set]; rfl
theorem less_modify {b : Option ReadyBatch} (h : s.runs[c]? = some a) (e : (a.less γ).ready b = (a.ready b).less γ) :
    (s.less γ l).runs.modify c (·.ready b) = (s.runs.modify c (·.ready b)).map (·.less γ) := by
  refine List.ext_getElem? fun n => ?_
  simp only [less_runs, List.getElem?_modify, List.getElem?_map]
  by_cases hn : c = n
  · subst hn; simp only [h, Option.map_some, Option.map_eq_map, if_true, e]
  · cases s.runs[n]? <;> simp only [Option.map_some, Option.map_none, Option.map_eq_map, hn, if_false]

theorem State.Tagged.more (h : s.Tagged j d) (m : s.tags ⊆ s'.tags) : s'.Tagged j d := let ⟨τ, h1, h2⟩ := h; ⟨τ, m h1, h2⟩
theorem State.Reached.more (h : s.Reached C j d) (m : s.tags ⊆ s'.tags) : s'.Reached C j d :=
  ⟨h.under, h.seat, h.tries, fun n hn j hj => (h.vouched n hn j hj).more m, h.rows, h.long⟩
theorem State.Came.more {τ n P} (h : s.Came C τ n P) (m : s.tags ⊆ s'.tags) : s'.Came C τ n P :=
  let ⟨j, d, h1, h2⟩ := h; ⟨j, d, h1.more m, h2⟩
structure State.Later (s s' : State G) : Prop where
  runs : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ ((∃ p, b.result = some (some p)) → ∃ p, b'.result = some (some p))
  tags : s.tags ⊆ s'.tags
  waves : s.sessions ⊆ s'.sessions
  marks : ∀ j d, s.Marked j d → s'.Marked j d
  drawn : s'.fast.drawn = s.fast.drawn
theorem State.Later.trans {s'' : State G} (h : s.Later s') (h' : s'.Later s'') : s.Later s'' :=
  ⟨fun b hb => let ⟨b', h1, e1, e2, e3⟩ := h.runs b hb; let ⟨b'', h2, f1, f2, f3⟩ := h'.runs b' h1
    ⟨b'', h2, f1.trans e1, f2.trans e2, f3 ∘ e3⟩, List.Subset.trans h.tags h'.tags, List.Subset.trans h.waves h'.waves,
    fun j d m => h'.marks j d (h.marks j d m), h'.drawn.trans h.drawn⟩
theorem State.Shut.more {τ n P} (h : s.Shut C τ n P) (m : s.Later s') : s'.Shut C τ n P :=
  let ⟨d, h1, h2, h3⟩ := h; ⟨d, h1, fun j hj => m.marks j d (h2 j hj), h3⟩
theorem State.Signed.more (h : s.Signed d) (m : s.Later s') : s'.Signed d := fun j hj =>
  (h j hj).imp (State.Tagged.more · m.tags) (m.marks j d)
theorem HidesTest.more {γ : Party G → OutputShares} {K σ} (h : HidesTest s C γ K σ) (m : s.Later s') (nb : ¬ C.t matches .batch ..)
    (new : ∀ j d, s'.Tagged j d → C.Under d → s.Tagged j d ∨ Timed s C j d) : HidesTest s' C γ K σ := by
  have e (k) : s'.Drawn C.no k ↔ s.Drawn C.no k := by unfold State.Drawn; rw [m.drawn]
  refine ⟨h.test, h.calm, fun n => h.early (mt (e 3).2 n), fun y => ?_, fun y => ?_,
    fun j d tg u k hk a => (e k).2 ((new j d tg u).elim (fun x => h.sent j d x u k hk a) fun x => (x nb).2.2 k hk a)⟩
  · obtain ⟨⟨j, d, h1, h2⟩, h3, h4⟩ := h.key ((e 3).1 y)
    exact ⟨⟨j, d, h1.more m.tags, h2⟩, h3, fun n => h4 (mt (e 4).2 n)⟩
  · obtain ⟨j, d, h1, h2⟩ := h.gap ((e 4).1 y)
    exact ⟨j, d, h1.more m.tags, h2⟩
theorem Joined.grow (J : Joined g w s ds p γ l) (m : s.Later s')
    (new : ∀ C ∈ w.crowds ds, ∀ j d, s'.Tagged j d → C.Under d → s.Tagged j d ∨ Taken g C l d ∧ Timed s C j d) :
    Joined g w s' ds p γ l where
  rids := J.rids
  due no D C y hD hC hy j hj h := J.due no D C y hD hC hy j hj fun b hb e =>
    let ⟨b', hb', e1, e2, _⟩ := m.runs b hb; e2 ▸ h b' hb' (e1.trans e)
  hides C hC := by
    have h := J.hides C hC
    have tags := m.tags
    have new' (j d a b) := (new C hC j d a b).imp_right And.right
    unfold Hides at h ⊢
    rcases ht : C.t with _ | ⟨S, key, K⟩ | _ <;> rw [ht] at h
    · exact ⟨fun n => h.sums fun y => n (by unfold State.Drawn at y ⊢; rwa [m.drawn]), h.om, h.tz, h.more, h.store, h.lt, h.tot,
        h.has, h.guard, h.test.imp fun _ x => x.more m (by simp [ht]) new'⟩
    · obtain ⟨σ, π, e, H⟩ := h
      refine ⟨σ, π, e, H.load, H.whole, fun τ hτ => ?_, H.bare, fun j hj => (H.terms j hj).imp_left fun ⟨b, hb, e1, e2, r⟩ =>
        let ⟨b', hb', f1, f2, f3⟩ := m.runs b hb; ⟨b', hb', f1.trans e1, f2.trans e2, f3 r⟩,
        fun y hy => let ⟨τ, h1, h2⟩ := H.calm y hy; ⟨τ, h1, h2.more m⟩⟩
      obtain ⟨k, hk, T, hT, H⟩ := H.tries τ hτ
      refine ⟨k, hk, T, hT, H.gvTrue, H.hotTrue, H.low, H.image, H.gv,
        fun _ _ _ e => (H.opened _ _ _ e).imp (·.more tags) (·.more m),
        fun _ _ _ _ _ e => let ⟨h1, h2, h3⟩ := H.gated _ _ _ _ _ e; ⟨h1, h2, h3.imp (·.more tags) (·.more m)⟩,
        fun e => (H.done e).imp (·.more tags) (·.more m), fun j d hj u => (new C hC j d hj u).elim (fun h => H.sent j d h u) fun h => ?_⟩
      obtain ⟨h1, h2⟩ := h.1 S key K ht τ k hk T hT
      exact ⟨fun e m => (h1 e m).1, h2⟩
    · exact ⟨h.test.imp fun _ x => x.more m (by simp [ht]) new', h.pads, h.rest⟩
  keys := J.keys
  counted of k hk := let ⟨h1, h2, O, h3, h4⟩ := J.counted of k hk
    ⟨h1, fun mu x => let ⟨y, hy, e, hs, e'⟩ := h2 mu x; ⟨y, m.waves hy, e, hs.more m, e'⟩,
      O, h3, fun x hx => let ⟨h5, C, hC, h6, h7⟩ := h4 x hx; ⟨h5, C, hC, h6, h7.imp (·.more m.tags) (·.more m)⟩⟩
theorem Sided.rise {cs : List (Crowd G)} {l' : List KeyState} {γ' : Gap G} (Y : Sided g s cs γ l) (e : s'.fast = s.fast)
    (r : Rises (G := G) l l') (e' : γ'.extra = γ.extra ∧ γ'.notes = γ.notes ∧ γ'.drawn = γ.drawn) : Sided g s' cs γ' l' := by
  obtain ⟨e1, e2, e3⟩ := e'
  refine ⟨by rw [e, e1]; exact Y.extra, fun C hC S key K ht d u => ?_, by rw [e, e2]; exact Y.known, by rw [e, e3]; exact Y.drawn,
    by rw [e, e3, r.1]; exact fun of v hv => r.2.1 of ▸ Y.base of v hv⟩
  have N := Y.noted C hC S key K ht d u
  refine ⟨by rw [e, e2]; exact N.same, by rw [e]; exact N.true, fun dn => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := N.done fun j hj => by have := dn j hj; unfold State.Marked at this ⊢; rwa [e] at this
  exact ⟨e ▸ h0, fun a τ b => r.2.2 _ _ _ _ (h1 a τ b), fun a τ b => r.2.2 _ _ _ _ (h2 a τ b), fun a τ b c => r.2.2 _ _ _ _ (h3 a τ b c)⟩
theorem Rises.refl : Rises (G := G) l l := ⟨rfl, fun _ => rfl, fun _ _ _ _ => id⟩

theorem foldl_did_tags : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).tags = s.tags ∧ s.sessions ⊆ (x.foldl (State.did g a) s).sessions
  | [], _ => ⟨rfl, fun _ h => h⟩
  | x :: y, s => ⟨(foldl_did_tags y _).1.trans (by cases x <;> rfl), List.Subset.trans
      (by cases x <;> first | exact fun _ h => h | exact List.subset_cons_self _ _) (foldl_did_tags y _).2⟩
theorem foldl_did_side : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).fast = s.fast
  | [], _ => rfl
  | x :: y, s => (foldl_did_side y _).trans (by cases x <;> rfl)
theorem grows_called {β : Type} (P : PostCommit G β) : s.Later (s.called g a P) :=
  ⟨fun b hb => ⟨b, (called_runs g s a P).symm ▸ hb, rfl, rfl, id⟩, (foldl_did_tags _ _).1.symm ▸ fun _ m => m, (foldl_did_tags _ _).2,
    fun j d m => by unfold State.Marked State.called at *; rwa [foldl_did_side], congrArg FastState.drawn (foldl_did_side _ _)⟩
theorem keeps_set (h : s.runs[c]? = some a) {a' : OnlineRun G} (e : a'.party = a.party) (e' : a'.own.1 = a.own.1)
    (r : (∃ p, a.result = some (some p)) → ∃ p, a'.result = some (some p)) : ∀ b ∈ s.runs, ∃ b' ∈ s.runs.set c a',
    b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ ((∃ p, b.result = some (some p)) → ∃ p, b'.result = some (some p)) := fun b hb => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  by_cases e : c = n
  · subst e; obtain rfl := Option.some.inj (h.symm.trans hn)
    exact ⟨a', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1), ‹_›, e', r⟩
  · exact ⟨b, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn), rfl, rfl, id⟩
def State.Undrawn (g : Oracles) (s : State G) (no : ℕ) (P : PostCommit G (Option ReadyBatch)) : Prop :=
  ∀ f k, P.head g = .send f k → ∀ n of x y, f.step = .tag n of x y → n = 2 ∨ s.Drawn no n
theorem Sided.drawn_iff {cs} (Y : Sided g s cs γ l) (no k : ℕ) : (s.less γ l).Drawn no k ↔ s.Drawn no k := by
  have h (x : List ((ℕ × ℕ) × Vals)) : (x.lookup (no, k)).isSome ↔ (no, k) ∈ x.map (·.1) := by
    simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := (no, k))]
  exact (h _).trans (Y.drawn.1 ▸ (h _).symm)
theorem retag_calm {k of x y} (h : k = 2 ∨ s.Drawn a.own.1 k) : s.retag a k of x y = pure s := if_pos h
theorem before_other (h : ¬ a.transcript.task matches .batch ..) (x : Step)
    (calm : ∀ n of y z, x = .tag n of y z → n = 2 ∨ s.Drawn a.own.1 n) : Sim.before a x s = pure s := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  cases x
  case tag n of y z => cases t <;> exact (congrArg viaIdeal (retag_calm (calm _ _ _ _ rfl))).trans rfl
  all_goals cases t; exacts [rfl, absurd rfl h, rfl]

theorem tag_step {f k n of x y} (h : (C.flow g i d).head g = .send f k) (e : f.step = .tag n of x y) :
    ¬ C.t matches .batch .. ∧ n ∈ Icc 2 5 ∧ C.at d = C.lag n ∧ f = C.tagSent i d n := by
  have D := C.does g i d
  rw [h] at D
  generalize (C.flow g i d).asks g = z at D
  cases D with
  | tag h1 h2 h3 => cases e; exact ⟨h1, h2, h3, rfl⟩
  | _ => cases e
theorem calm_of_timed (h : Timed s C i d) : s.Undrawn g C.no (C.flow g i d) := fun f k hf n _ _ _ e => by
  obtain ⟨h1, h2, h3, -⟩ := tag_step hf e
  by_cases c : n = 2
  exacts [.inl c, .inr ((h h1).2.2 n (by simp only [mem_Icc] at h2 ⊢; omega) h3)]
theorem done_cases {b} (h : (C.flow g i d).head g = .done b) :
    b = none ∧ ¬ C.t matches .batch .. ∨ ∃ S key K, C.t = .batch S key K ∧ C.at d = 2 ∧ b = some (C.pool g key) := by
  have D := C.does g i d
  rw [h] at D
  generalize (C.flow g i d).asks g = z at D
  cases D with
  | report h1 => exact .inl ⟨rfl, h1⟩
  | load2 h1 h2 => exact .inr ⟨_, _, _, h1, h2, rfl⟩
theorem ready_less (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) (hn : a.own.1 = C.no)
    (re : s.Reached C a.party a.transcript) {b} (h : (C.flow g a.party a.transcript).head g = .done b)
    (own : C.at a.transcript < 3 → ¬ s.Termed C.no a.party ∧ ∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u) :
    (a.less γ).ready b = (a.ready b).less γ ∧ (a.less γ).deposit b = a.deposit b := by
  rcases done_cases h with ⟨rfl, -⟩ | ⟨S, key, K, ht, h2, rfl⟩
  · exact ⟨rfl, rfl⟩
  obtain ⟨σ, π, e, H⟩ := J.batch hC ht
  obtain ⟨no, u, hu⟩ := own (by omega)
  have tm := (H.terms a.party (old_of_reached re (by rw [ht]; rfl))).resolve_left no
  have wide (o : OutputShares) : depositShare C.t a.party (C.pool g key) (o + Pi.single .wideMask u) = depositShare C.t a.party (C.pool g key) o := by
    have n (x : Output) (h : x ≠ .wideMask) : (o + Pi.single .wideMask u : OutputShares) x = o x := by rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    rw [depositShare, depositShare, n .pad nofun, deposited_congr _ ⟨n _ nofun, n _ nofun, fun _ => ⟨n _ nofun, n _ nofun, n _ nofun⟩⟩]
  have same : depositShare a.transcript.task a.party (C.pool g key) (a.own.2 - γ a.own.1 a.party) = depositShare a.transcript.task a.party (C.pool g key) a.own.2 := by
    rw [re.under.t, hu, hn, e, add_sub_right_comm, wide, wide, tm]
  have part : γ a.own.1 a.party .part = 0 := by
    rw [hn, e]; show vanishing key.committee a.party • σ .part + Pi.single (M := fun _ => Vals) Output.pad _ Output.part = 0
    rw [H.bare.2, smul_zero, Pi.single_eq_of_ne (show Output.part ≠ .pad from nofun), add_zero]
  have r : (a.less γ).ready (some (C.pool g key)) = (a.ready (some (C.pool g key))).less γ := by
    simp only [OnlineRun.ready, OnlineRun.less, Option.elim, same]
    congr 2
    funext x
    by_cases c : x = .part
    · subst c; rw [update_self, Pi.sub_apply, update_self, part, sub_zero]
    · rw [update_of_ne c, Pi.sub_apply, Pi.sub_apply, update_of_ne c]
  refine ⟨r, ?_⟩
  unfold OnlineRun.deposit
  rw [r]
  exact if_congr Iff.rfl (congrArg (fun v => Response.sent { sum := v }) ((congrArg (_ - ·) part).trans (sub_zero _))) rfl

theorem settle_link (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l)
    (Y : Sided g s (w.crowds ds) γ l) (hC : (w.crowds ds)[C.no]? = some C) {s₀ : State G} (ha : s₀.runs[c]? = some a)
    (hn : a.own.1 = C.no) (re : s.Reached C a.party a.transcript) (en : C.t.receivers ≠ ∅ → w.Entered C.base a.party) (tags : s₀.tags = s.tags)
    (side : s₀.fast = s.fast) (gr : s.Later s₀)
    (owns : s₀.runs.map (fun b => (b.party, b.own)) = s.runs.map (fun b => (b.party, b.own)) ∨ C.at a.transcript < 4)
    (last : 4 ≤ C.at a.transcript → ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = C.no ∧ ∃ r, a.transcript = ⟨b.transcript.task, r :: b.transcript.past⟩)
    (timed : ∀ f k, (C.flow g a.party a.transcript).head g = .send f k → Timed s C a.party a.transcript)
    (kept : ¬ ∃ p, a.result = some (some p)) (own : C.at a.transcript < 3 → ¬ s.Termed C.no a.party ∧ ∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u) :
    let y := s₀.ends g c a (C.flow g a.party a.transcript)
    ∃ γ' l', onBox G g (State.settle Sim.hooks c (C.flow g a.party a.transcript) (s₀.less γ l)) l = PMF.pure ((y.1, y.2.less γ' l'), l') ∧
      Joined g w y.2 ds p γ' l' ∧ Sided g y.2 (w.crowds ds) γ' l' := by
  intro y
  set P := C.flow g a.party a.transcript with hP
  have called : (s₀.less γ l).called g (a.less γ) P = (s₀.called g a P).less γ l :=
    less_foldl _ _ fun key share m => by
      have := stores G g w s ds p γ l C a.party a.transcript hG W J hC re en key share a.own.2 m
      rwa [← hn] at this
  have t1 : (s₀.called g a P).tags = s.tags := (foldl_did_tags _ _).1.trans tags
  have s1 : (s₀.called g a P).fast = s.fast := (foldl_did_side _ _).trans side
  have g1 : s.Later (s₀.called g a P) := gr.trans (grows_called P)
  have r1 : (s₀.called g a P).runs = s₀.runs := called_runs ..
  rw [onBox_settle g l P _ (less_get ha)]
  cases hh : P.head g with
  | send f k =>
    have tm := timed f k hh
    obtain ⟨γ', l', hb, J', tk, ri, e'⟩ : ∃ γ' l', onBox G g (Sim.before (a.less γ) f.step ((s₀.called g a P).less γ l)) l =
        PMF.pure ((s₀.called g a P).less γ' l', l') ∧ Joined g w s ds p γ' l' ∧ Taken g C l' a.transcript ∧ Rises (G := G) l l' ∧
        γ'.extra = γ.extra ∧ γ'.notes = γ.notes ∧ γ'.drawn = γ.drawn := by
      by_cases hb : C.t matches .batch ..
      · obtain ⟨f', l', h1, h2, h3, h4⟩ := befores G g w s ds p γ l C a.party a.transcript hG W J hC re en (s₀.called g a P) (a.less γ) f k hb
          hh rfl hn (by rwa [r1]) last
        exact ⟨_, l', h1, h2, h3, h4, rfl, rfl, rfl⟩
      · refine ⟨γ, l, ?_, J, fun S key K ht => absurd (by rw [ht]) hb, .refl, rfl, rfl, rfl⟩
        rw [before_other (a := a.less γ) (by rwa [show (a.less γ).transcript.task = C.t from re.under.t]) _ fun n of x z e =>
          (calm_of_timed tm f k hh n of x z e).imp_right fun h => hn ▸ (Y.drawn_iff _ _).2 h]
        rfl
    have body := quiet G g w s ds p γ' l' C a.party a.transcript hG W J' hC re en trivial tk tm f k a.own.2
      (fun h0 => (own (by omega)).2) hh
    have hy : y = (s₀.called g a P).sends c a f k := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ', l', ?_, ?_, hy ▸ Y.rise s1 ri e'⟩
    · dsimp only
      rw [called, hb, PMF.pure_map, less_get (r1 ▸ ha), Option.getD_some, less_sends (by rw [← hn] at body; exact body), hy]
    · rw [hy]
      refine J'.grow (g1.trans ⟨keeps_set (s := s₀.called g a P) (c := c) (a := a) (r1 ▸ ha) rfl rfl id, fun τ m => ?_, fun _ m => m,
        fun _ _ m => m, rfl⟩) fun C' hC' j d hj u => ?_
      · show τ ∈ if _ then _ else _
        split_ifs
        exacts [List.mem_cons_of_mem _ m, m]
      · obtain ⟨τ, m, rfl, rfl⟩ := hj
        change τ ∈ if _ then _ else _ at m
        rw [t1] at m
        split_ifs at m
        · rcases List.mem_cons.1 m with rfl | m
          · obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_at hC') hC u re.under
            exact .inr ⟨tk, tm⟩
          · exact .inl ⟨τ, m, rfl, rfl⟩
        · exact .inl ⟨τ, m, rfl, rfl⟩
  | done b =>
    have hy : y = (a.deposit b, { s₀.called g a P with runs := (s₀.called g a P).runs.modify c (·.ready b) }) := by
      simp only [y, State.ends, ← hP, hh]
    have ready : (a.less γ).ready b = (a.ready b).less γ ∧ (a.less γ).deposit b = a.deposit b := ready_less J hC hn re hh own
    refine ⟨γ, l, ?_, ?_, hy ▸ Y.rise s1 .refl ⟨rfl, rfl, rfl⟩⟩
    · simp only [State.ends, hh, called, hy, less_modify (r1 ▸ ha) ready.1, ready.2]; rfl
    · rw [hy]
      refine J.grow (g1.trans ⟨fun b' hb => ?_, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩)
        fun _ _ j d hj _ => .inl (State.Tagged.more hj (t1 ▸ fun _ m => m))
      obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hb
      refine ⟨if c = n then b'.ready b else b', List.mem_of_getElem? (i := n) ?_, ?_⟩
      · show ((s₀.called g a P).runs.modify _ _)[n]? = _
        rw [List.getElem?_modify, hn']; rfl
      · split_ifs with e
        · subst e
          obtain rfl : a = b' := Option.some.inj ((r1 ▸ ha : (s₀.called g a P).runs[c]? = some a).symm.trans hn')
          exact ⟨rfl, rfl, fun h => absurd h kept⟩
        · exact ⟨rfl, rfl, id⟩
  | _ =>
    have hy : y = (.quiet, s₀.called g a P) := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, l, by simp only [State.ends, hh, called, hy], ?_, hy ▸ Y.rise s1 .refl ⟨rfl, rfl, rfl⟩⟩
    rw [hy]
    exact J.grow g1 fun _ _ j d hj _ => .inl (State.Tagged.more hj (t1 ▸ fun _ m => m))
end MoulinHelped.Adaptive
