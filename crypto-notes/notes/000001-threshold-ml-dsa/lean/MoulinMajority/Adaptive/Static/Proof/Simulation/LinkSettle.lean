-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.LinkSettle`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkBase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List Box.KeyState}
  {C : Crowd G} {i j : Party G} {d : Transcript G} {a : OnlineRun G} {c : ℕ}

def OnlineRun.less (a : OnlineRun G) (γ : Gap G) : OnlineRun G := { a with own := (a.own.1, a.own.2 - γ a.own.1 a.party) }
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
theorem less_modify (b : Option ReadyBatch) : (s.less γ l).runs.modify c ({ · with result := b }) =
    (s.runs.modify c ({ · with result := b })).map (·.less γ) := by
  refine List.ext_getElem? fun n => ?_
  simp only [less_runs, List.getElem?_modify, List.getElem?_map]
  cases s.runs[n]? with
  | none => rfl
  | some a => simp only [Option.map_some, Option.map_eq_map]; split_ifs <;> rfl

theorem State.Tagged.more (h : s.Tagged j d) (m : s.tags ⊆ s'.tags) : s'.Tagged j d := let ⟨τ, h1, h2⟩ := h; ⟨τ, m h1, h2⟩
theorem State.Reached.more (h : s.Reached C j d) (m : s.tags ⊆ s'.tags) : s'.Reached C j d :=
  ⟨h.under, h.seat, h.tries, fun n hn j hj => (h.vouched n hn j hj).more m, h.rows⟩
theorem State.Came.more {τ n P} (h : s.Came C τ n P) (m : s.tags ⊆ s'.tags) : s'.Came C τ n P :=
  let ⟨j, d, h1, h2⟩ := h; ⟨j, d, h1.more m, h2⟩
theorem Joined.grow (J : Joined g w s ds p γ l) (runs : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.own.1 = b.own.1)
    (tags : s.tags ⊆ s'.tags) (waves : s.sessions ⊆ s'.sessions)
    (new : ∀ C ∈ w.crowds ds, ∀ j d, s'.Tagged j d → C.Under d → s.Tagged j d ∨ Taken g C l d) : Joined g w s' ds p γ l where
  rids := J.rids
  due no D C y hD hC hy j hj h := J.due no D C y hD hC hy j hj fun b hb e =>
    let ⟨b', hb', e1, e2⟩ := runs b hb; e2 ▸ h b' hb' (e1.trans e)
  hides C hC := by
    have h := J.hides C hC
    unfold Hides at h ⊢
    rcases ht : C.t with _ | ⟨S, key, K⟩ | _ <;> rw [ht] at h
    · exact h
    · obtain ⟨σ, e, H⟩ := h
      refine ⟨σ, e, H.load, H.whole, fun τ hτ => ?_⟩
      obtain ⟨k, hk, T, hT, H⟩ := H.tries τ hτ
      refine ⟨k, hk, T, hT, H.gvTrue, H.hotTrue, H.low, H.image, H.gv, fun _ _ _ e => (H.opened _ _ _ e).more tags,
        fun _ _ _ _ _ e => let ⟨h1, h2, h3⟩ := H.gated _ _ _ _ _ e; ⟨h1, h2, h3.more tags⟩, fun e => (H.done e).more tags,
        fun j d hj u => (new C hC j d hj u).elim (fun h => H.sent j d h u) fun h => ?_⟩
      obtain ⟨h1, h2⟩ := h S key K ht τ k hk T hT
      exact ⟨fun e m => (h1 e m).1, h2⟩
    · exact h
  keys := J.keys
  counted of k hk := let ⟨h1, h2, O, h3, h4⟩ := J.counted of k hk
    ⟨h1, fun mu m => let ⟨y, hy, e, hs, e'⟩ := h2 mu m; ⟨y, waves hy, e, fun j hj => State.Tagged.more (hs j hj) tags, e'⟩,
      O, h3, fun x hx => let ⟨h5, C, hC, h6, h7⟩ := h4 x hx; ⟨h5, C, hC, h6, h7.more tags⟩⟩

theorem foldl_did_tags : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).tags = s.tags ∧ s.sessions ⊆ (x.foldl (State.did g a) s).sessions
  | [], _ => ⟨rfl, fun _ h => h⟩
  | x :: y, s => ⟨(foldl_did_tags y _).1.trans (by cases x <;> rfl), List.Subset.trans
      (by cases x <;> first | exact fun _ h => h | exact List.subset_cons_self _ _) (foldl_did_tags y _).2⟩
theorem keeps_set (h : s.runs[c]? = some a) {a' : OnlineRun G} (e : a'.party = a.party) (e' : a'.own.1 = a.own.1) :
    ∀ b ∈ s.runs, ∃ b' ∈ s.runs.set c a', b'.party = b.party ∧ b'.own.1 = b.own.1 := fun b hb => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  by_cases e : c = n
  · subst e; obtain rfl := Option.some.inj (h.symm.trans hn)
    exact ⟨a', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1), ‹_›, e'⟩
  · exact ⟨b, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn), rfl, rfl⟩

theorem settle_link (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l)
    (hC : (w.crowds ds)[C.no]? = some C) {s₀ : State G} (ha : s₀.runs[c]? = some a) (hn : a.own.1 = C.no)
    (re : s.Reached C a.party a.transcript) (en : C.t.receivers ≠ ∅ → w.Entered C.base a.party) (tags : s₀.tags = s.tags) (waves : s₀.sessions = s.sessions)
    (runs : ∀ b ∈ s.runs, ∃ b' ∈ s₀.runs, b'.party = b.party ∧ b'.own.1 = b.own.1)
    (owns : s₀.runs.map (fun b => (b.party, b.own)) = s.runs.map (fun b => (b.party, b.own)) ∨ C.at a.transcript < 4)
    (last : 4 ≤ C.at a.transcript → ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = C.no ∧ ∃ r, a.transcript = ⟨b.transcript.task, r :: b.transcript.past⟩) :
    let y := s₀.ends g c a (C.flow g a.party a.transcript)
    ∃ γ' l', onBox G g (State.settle Sim.hooks c (C.flow g a.party a.transcript) (s₀.less γ l)) l = PMF.pure ((y.1, y.2.less γ' l'), l') ∧
      Joined g w y.2 ds p γ' l' := by
  intro y
  set P := C.flow g a.party a.transcript with hP
  have called : (s₀.less γ l).called g (a.less γ) P = (s₀.called g a P).less γ l :=
    less_foldl _ _ fun key share m => by
      have := stores G g w s ds p γ l C a.party a.transcript hG W J hC re en key share a.own.2 m
      rwa [← hn] at this
  have t1 : (s₀.called g a P).tags = s.tags := (foldl_did_tags _ _).1.trans tags
  have w1 : s.sessions ⊆ (s₀.called g a P).sessions := waves ▸ (foldl_did_tags _ _).2
  have r1 : (s₀.called g a P).runs = s₀.runs := called_runs ..
  rw [onBox_settle g l P _ (less_get ha)]
  cases hh : P.head g with
  | send f k =>
    obtain ⟨γ', l', hb, J', tk⟩ := befores G g w s ds p γ l C a.party a.transcript hG W J hC re en (s₀.called g a P) (a.less γ) f k hh rfl hn
      (by rwa [r1]) last
    have body := quiet G g w s ds p γ' l' C a.party a.transcript hG W J' hC re en tk f k a.own.2 hh
    have hy : y = (s₀.called g a P).sends c a f k := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ', l', ?_, ?_⟩
    · dsimp only
      rw [called, hb, PMF.pure_map, less_get (r1 ▸ ha), Option.getD_some, less_sends (by rw [← hn] at body; exact body), hy]
    · rw [hy]
      refine J'.grow (fun b hb => ?_) (fun τ m => ?_) w1 fun C' hC' j d hj u => ?_
      · obtain ⟨b', hb', e1, e2⟩ := runs b hb
        obtain ⟨b'', hb'', e3, e4⟩ := keeps_set (s := s₀.called g a P) (c := c) (a := a) (r1 ▸ ha) (a' := (a.send f (f.body a.own.2) k
          (s₀.called g a P).tags).1) rfl rfl b' (r1 ▸ hb')
        exact ⟨b'', hb'', e3.trans e1, e4.trans e2⟩
      · show τ ∈ if _ then _ else _
        rw [t1]; split_ifs
        exacts [List.mem_cons_of_mem _ m, m]
      · obtain ⟨τ, m, rfl, rfl⟩ := hj
        change τ ∈ if _ then _ else _ at m
        rw [t1] at m
        split_ifs at m
        · rcases List.mem_cons.1 m with rfl | m
          · obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_at hC') hC u re.under
            exact .inr tk
          · exact .inl ⟨τ, m, rfl, rfl⟩
        · exact .inl ⟨τ, m, rfl, rfl⟩
  | done b =>
    have hy : y = (.quiet, { s₀.called g a P with runs := (s₀.called g a P).runs.modify c ({ · with result := b }) }) := by
      simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, l, ?_, ?_⟩
    · simp only [State.ends, hh, called, hy, less_modify]; rfl
    · rw [hy]
      refine J.grow (fun b' hb => ?_) (t1 ▸ fun _ m => m) w1 fun _ _ j d hj _ => .inl (State.Tagged.more hj (t1 ▸ fun _ m => m))
      obtain ⟨b'', hb'', e1, e2⟩ := runs b' hb
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb''
      refine ⟨if c = n then { b'' with result := b } else b'', List.mem_of_getElem? (i := n) ?_, ?_, ?_⟩
      · show ((s₀.called g a P).runs.modify _ _)[n]? = _
        rw [List.getElem?_modify, r1, hn]; rfl
      · split_ifs <;> exact e1
      · split_ifs <;> exact e2
  | _ =>
    have hy : y = (.quiet, s₀.called g a P) := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, l, by simp only [State.ends, hh, called, hy], ?_⟩
    rw [hy]
    exact J.grow (fun b hb => r1 ▸ runs b hb) (t1 ▸ fun _ m => m) w1 fun _ _ j d hj _ =>
      .inl (State.Tagged.more hj (t1 ▸ fun _ m => m))
end MoulinMajority.Adaptive
