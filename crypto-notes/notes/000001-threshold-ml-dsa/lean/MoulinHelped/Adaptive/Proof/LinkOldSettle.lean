import MoulinHelped.Adaptive.Proof.LinkOldBase
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin.Proof.Box MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i j : Party G} {d : Transcript G} {a : OnlineRun G} {c : ℕ}
theorem less_runs : (s.down γ l).runs = s.runs.map (·.less γ) := rfl
theorem less_get (h : s.runs[c]? = some a) : (s.down γ l).runs[c]? = some (a.less γ) := by
  rw [less_runs, List.getElem?_map, h]; rfl
theorem less_foldl : ∀ (x : List Ask) (s : State G), (∀ key share, .store key share ∈ x →
      share (a.less γ).own.2 = share a.own.2 - vanishing key.committee a.party • fullKey l key.keyNo) →
    x.foldl (State.did g (a.less γ)) (s.down γ l) = (x.foldl (State.did g a) s).down γ l
  | [], _, _ => rfl
  | x :: y, s, h => by
    rw [List.foldl_cons, List.foldl_cons, ← less_foldl y _ fun key share m => h key share (List.mem_cons_of_mem _ m)]
    congr 1
    cases x with
    | store key share => simp only [State.did, h key share (List.mem_cons_self ..)]; rfl
    | _ => rfl
theorem less_sends {f k} (h : f.body (a.less γ).own.2 = f.body a.own.2) :
    (s.down γ l).sends c (a.less γ) f k = ((s.sends c a f k).1, (s.sends c a f k).2.down γ l) := by
  simp only [State.sends, Run.send, h, State.down, List.map_set]; rfl
theorem less_modify {b : Option ReadyBatch} (h : s.runs[c]? = some a) (e : (a.less γ).ready b = (a.ready b).less γ) :
    (s.down γ l).runs.modify c (·.ready b) = (s.runs.modify c (·.ready b)).map (·.less γ) := by
  refine List.ext_getElem? fun n => ?_
  simp only [less_runs, List.getElem?_modify, List.getElem?_map]
  by_cases hn : c = n
  · subst hn; simp only [h, Option.map_some, Option.map_eq_map, if_true, e]
  · cases s.runs[n]? <;> simp only [Option.map_some, Option.map_none, Option.map_eq_map, hn, if_false]
theorem Joined.grow (J : Joined g w s ds p γ l) (m : s.Later s')
    (new : ∀ C ∈ w.crowds ds, ∀ j d, s'.Tagged j d → C.Under d → s.Tagged j d ∨ Taken g C l d ∧ Timed C d) :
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
    · exact h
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
    · refine ⟨h.olds, h.news, h.test.imp fun σ x => ⟨x.1, x.2.1, x.2.2.imp_right fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, ?_⟩⟩⟩
      have z := y.2.2.2.2
      rcases e : Side.pin C.no with _ | δ <;> rw [e] at z
      · obtain ⟨j, d, re, z⟩ := z
        exact ⟨j, d, re.more tags, z⟩
      · refine ⟨fun j d tg u => (new' j d tg u).elim (z.early j d · u) fun tm => not_le.1 fun c => ?_, z.pinned, z.prod⟩
        rw [tm (by rw [ht]) c] at e; cases e
  keys := J.keys
  counted of k hk := let ⟨h1, h2, O, h3, h4⟩ := J.counted of k hk
    ⟨h1, fun mu x => let ⟨y, hy, e, hs, e'⟩ := h2 mu x; ⟨y, m.waves hy, e, hs.more m, e'⟩,
      O, h3, fun x hx => let ⟨h5, C, hC, h6, h7⟩ := h4 x hx; ⟨h5, C, hC, h6, h7.imp (·.more m.tags) (·.more m)⟩⟩
omit [Side] in
theorem Sided.rise {cs : List (Crowd G)} {l' : List KeyState} {γ' : Gap G} (Y : Sided g s cs γ l) (e : s'.fast = s.fast)
    (r : Rises (G := G) l l') (e' : γ'.extra = γ.extra ∧ γ'.notes = γ.notes) : Sided g s' cs γ' l' := by
  obtain ⟨e1, e2⟩ := e'
  refine ⟨by rw [e, e1]; exact Y.extra, fun C hC S key K ht d u => ?_, by rw [e, e2]; exact Y.known⟩
  have N := Y.noted C hC S key K ht d u
  refine ⟨by rw [e, e2]; exact N.same, by rw [e]; exact N.true, fun dn => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := N.done fun j hj => by have := dn j hj; unfold State.Marked at this ⊢; rwa [e] at this
  exact ⟨e ▸ h0, fun a τ b => r.2.2 _ _ _ _ (h1 a τ b), fun a τ b => r.2.2 _ _ _ _ (h2 a τ b), fun a τ b c => r.2.2 _ _ _ _ (h3 a τ b c)⟩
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
end MoulinHelped.Adaptive.Link
