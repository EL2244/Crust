import ExactSeeds.Robust.Proof.ReduceLinkOpen
/-! # The game of the parties is a reader of the ledger -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Reduce
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn Sim simValues)
open ExactSeeds.Proof.Reduce
open Requests (reach_wide reply_sent reveal_lt)
variable {X : Ctx} {ad : Bytes → Prop} {C : Finset (Fin (prof X ad).N)} {cap : ℕ} {Q τ κ : Type} {R : Q → Type}
  {val : Values Q R X.Γ.N X.ρ τ} {g : (y : Q) → κ → PMF (R y × κ)} {Ag : Ledger X → τ × κ → Prop}

theorem topsIn_snoc {st : State (prof X ad) (Ledger X)} {r : Request (prof X ad)} {v : List Reply} {y : Reply} {a : ℕ}
    (l : LowRows C topOf st r (v ++ [y]) a) : topsIn v a = topsIn (v ++ [y]) a ∧ ∃ x, r.attempts[a]? = some x := by
  obtain ⟨w, s, φ, s', φ', rest, x, e, -, q, -⟩ := l
  refine ⟨?_, x, q⟩
  cases v with
  | nil => cases e
  | cons b v => cases b <;> rfl

variable (rules : Rules) (grows : Grows) (S : Stable val g Ag) (hv : (prof X ad).Valid) (hC : #C ≤ X.Γ.f)
  (up : (y : Empty) → Prog Q R Unit)
  {st : State (prof X ad) (Ledger X)} (re : Reach C cap (hints X ad) topOf st) (h : Link C st) (W : st.values.Wf) {t : τ × κ}
  (A : Ag st.values t)
include S W A h in
theorem top_eq {a : Name} (n : st.settled a ≠ none) : val.top a t.1 = topOf a st.values := by
  rcases q : st.values.settled a with _ | ⟨m, w⟩
  · exact absurd (by rw [← h.settled, q]; rfl) n
  · rw [S.top _ t a m w W A q, topOf, q]; rfl
include rules S hv hC re h W A
theorem tracks_look (r v a named) : Tracks C val g (freeHost C cap (.inr (.look r v a named)) st)
    (host (prof X ad) X.ρ C cap up (fun x => pure (X.H x)) X.pk val (.inr (.look r v a named)) (withValues st t.1)) st.values t := by
  have F := rules _ _ _ _ _ _ _ hv hC re
  simp only [freeHost, host, challenges_eq X.pk fun _ => rfl, pure_bind]
  refine tracks_ite Iff.rfl (fun l => ?_) fun _ => tracks_pure rfl h
  have e := name_at l.2.2.1
  have c := chalOf_eq l.2.2.1
  split
  · simp only [List.head?_cons, c]
    exact tracks_shift F h S W A l e rfl nofun named
  · simp only [List.head?_cons, c]
    exact tracks_ite Iff.rfl (fun m => tracks_mark (side := false) F h S W A l e ⟨_, _, rfl, rfl⟩ m) fun _ => tracks_pure rfl h
  · simp only [List.head?_cons, c]
    exact tracks_ite Iff.rfl (fun m => tracks_shift F h S W A l e rfl (fun _ => m.2.imp fun _ m => ⟨m, rfl⟩) named)
      fun _ => tracks_pure rfl h
  · simp only [List.head?_cons, c]
    exact tracks_ite Iff.rfl (fun _ => tracks_ite Iff.rfl (fun m => tracks_mark (side := true) F h S W A l e
      ⟨_, _, _, _, rfl, rfl⟩ m) fun _ => tracks_pure rfl h) fun _ => tracks_pure rfl h
  · exact tracks_pure rfl h
include grows
theorem tracks_reply (i n y) : Tracks C val g (freeHost C cap (.inr (.reply i n y)) st)
    (host (prof X ad) X.ρ C cap up (fun x => pure (X.H x)) X.pk val (.inr (.reply i n y)) (withValues st t.1)) st.values t := by
  simp only [freeHost, host, challenges_eq X.pk fun _ => rfl, pure_bind]
  rw [show (withValues st t.1).party = st.party from rfl]
  split
  case h_2 => exact tracks_pure rfl h
  rename_i r v hr
  refine tracks_ite Iff.rfl (fun _ => tracks_pure rfl h) fun hi => tracks_ite ?_ (fun ha => ?_) fun _ => tracks_pure rfl h
  · split
    · rename_i k a _ e
      refine imp_congr_right fun _ => and_congr_right fun se => ?_
      have se : Sent C st r v := se
      rw [show val.top (r.name a) (withValues st t.1).values = _ from top_eq S h W A (Option.ne_none_iff_exists'.2
        ⟨_, (rules _ _ _ _ _ _ _ hv hC re).settled r v (reach_wide re i _ (List.mem_of_getElem? hr)) se _
          (List.mem_of_getElem? (name_at (reveal_lt e)))⟩)]
      exact Iff.rfl
    · exact Iff.rfl
  have ha : Allowed C (hints X ad) topOf st r v y := fun k a g e => by
    rw [← step_snoc _ r v y] at e
    have e' : r.step (fun a => scale (chalOf X.H X.pk r (v ++ [y]).head? a).2 (low X.pk.2)) v = _ := e
    rwa [e'] at ha
  have nx : Next C cap (hints X ad) topOf st (afterReply st i n r v y) :=
    Next.reply i n r v y [] st.given st.values hr hi ha (.inl rfl)
  have F := rules _ _ _ _ _ _ _ hv hC (re.step nx fun _ _ => rfl)
  have h' : Link C (afterReply st i n r v y) := h.put (grows _ _ _ _ _ _ _ _ nx)
  have o : Holds C (afterReply st i n r v y) r (v ++ [y]) := ⟨i, hi, reply_sent hr _ y⟩
  split
  · rename_i a k e
    obtain ⟨l, z, q, -⟩ := F.low r _ a k o e
    obtain ⟨e1, x, e2⟩ := topsIn_snoc l
    rw [e1, (h'.lowRows F W l e2).2.2.2, name_of e2, getD_of q]
    exact tracks_low F h' W S A o e e2 q rfl
  · rename_i a k D e
    obtain ⟨e1, x, e2⟩ := topsIn_snoc (F.band r _ a k D o e).1
    obtain ⟨V, m, u, b⟩ := band_eq F h' W S A o e e2
    have b' : (freeValues (X := X) univ).band x default D st.values = m := by
      show (st.values.whole x).elim 0 Prod.snd = m
      rw [show st.values.whole x = _ from u]; rfl
    rw [name_of e2, show val.band x _ D (withValues st t.1).values = m from b]
    exact b' ▸ tracks_pure rfl (h'.band_new e e2 (b' ▸ u))
  · rename_i a e
    have l := (F.release r _ a o e).1
    obtain ⟨e1, x, e2⟩ := topsIn_snoc l
    rw [e1, (h'.lowRows F W l e2).2.2.2, name_of e2]
    exact tracks_release F h' W S A o e e2
  · exact tracks_pure rfl h'
/-- Each ask gets the same answer from the values and from the ledger. -/
theorem tracks_host (x : Empty ⊕ Ask (prof X ad) X.ρ) : Tracks C val g (freeHost C cap x st)
    (host (prof X ad) X.ρ C cap up (fun x => pure (X.H x)) X.pk val x (withValues st t.1)) st.values t := by
  have F := rules _ _ _ _ _ _ _ hv hC re
  have put' {i p} (n : Next C cap (hints X ad) topOf st (put st i p)) : Link C (put st i p) := h.put (grows _ _ _ _ _ _ _ _ n)
  have no : Tracks C val g (pure (Answer.refused (ρ := X.ρ), st)) (pure (.refused, withValues st t.1)) st.values t :=
    tracks_pure rfl h
  rcases x with y | ask
  · exact y.elim
  cases ask with
  | approve i msg => exact tracks_pure rfl (put' (.approve i msg))
  | name r => exact tracks_pure rfl (h.name r)
  | join i b =>
    simp only [freeHost, host, show (withValues st t.1).batches = st.batches from rfl]
    split
    · exact tracks_ite Iff.rfl (fun c => tracks_pure rfl (put' (.join i b _ ‹_› c.1 c.2))) fun _ => no
    · exact no
  | go b z named =>
    simp only [freeHost, host, show (withValues st t.1).batches = st.batches from rfl]
    split
    · refine tracks_ite Iff.rfl (fun c => ?_) fun _ => no
      have m : MayGo C cap st b _ := ⟨‹_›, c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
      exact tracks_call _ (h.allowed_go F m c.2.2.2.2) _ _ rfl fun _ _ => tracks_pure rfl (h.go F m)
    · exact no
  | spoil b =>
    simp only [freeHost, host, show (withValues st t.1).batches = st.batches from rfl]
    split
    · rename_i r hb
      simp only [freeValues, bind_map_left]
      refine tracks_call _ (h.allowed_spoil hb) _ id (id_map _).symm fun y _ => ?_
      have ey : ((st.values.record (.spoil b r) y.1.1).spoils b).join = y.1.1 := by simp [Ledger.record]
      simp only [id_eq, ey]
      exact tracks_pure rfl (h.spoil hb)
    · exact no
  | verdict i b pass =>
    simp only [freeHost, host, show (withValues st t.1).batches = st.batches from rfl]
    split
    · exact tracks_ite Iff.rfl (fun c => tracks_pure rfl (h.verdict ‹_›
        fun j r v m => by
          exact grows _ _ cap _ (hints X ad) topOf _ _ (Next.verdict i b _ pass ‹_› c.1 c.2.1 c.2.2) j r v m)) fun _ => no
    · exact no
  | start i r =>
    simp only [freeHost, host]
    refine tracks_ite Iff.rfl (fun c => ?_) fun _ => no
    have l : Link C (put st i (startAt (st.party i) r)) := h.put fun j r' v ⟨x, m, e⟩ => ⟨x, by
      by_cases q : j = i
      · subst q; simp only [put, update_self, startAt]; exact List.mem_append_left _ m
      · simpa only [put, update_of_ne q] using m, e⟩
    exact tracks_ite Iff.rfl (fun _ => tracks_settle r l t F.passed (F.settle i r c.1 c.2)) fun _ => tracks_pure rfl l
  | top a =>
    simp only [freeHost, host]
    refine tracks_ite Iff.rfl (fun c => ?_) fun _ => no
    rw [show val.top a (withValues st t.1).values = _ from top_eq S h W A c]
    exact tracks_pure rfl h
  | look r v a named => exact tracks_look rules S hv hC up re h W A r v a named
  | reply i n y => exact tracks_reply rules grows S hv hC up re h W A i n y
  | audit i l => exact tracks_ite Iff.rfl (fun c => tracks_pure rfl (put' (.audit i l c.1 c.2))) fun _ => no
  | audited O l =>
    simp only [freeHost, host]
    refine tracks_ite Iff.rfl (fun c => ?_) fun _ => no
    obtain ⟨j, hj, jc⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := O) (by have := c.1; omega)
    have e : (∀ y ∈ l, y.Sound (withValues st t.1) (val.top y.name (withValues st t.1).values)) =
        ∀ y ∈ l, y.Sound st (topOf y.name st.values) := propext (forall₂_congr fun y hy => by
      have o := c.2.1 y hy
      have se : Sent C st y.req y.view := fun j hj jc => (F.audit j l (c.2.2 j (o ▸ hj) jc) y hy).1
      rw [show val.top y.name (withValues st t.1).values = _ from top_eq S h W A (Option.ne_none_iff_exists'.2
        ⟨_, F.settled _ _ (o ▸ c.1) se _ (List.mem_of_getElem? (name_at (F.audit j l (c.2.2 j hj jc) y hy).2))⟩)]
      exact Iff.rfl)
    rw [e]
    exact tracks_pure rfl h
  | closeRun i n =>
    simp only [freeHost, host, show (withValues st t.1).party = st.party from rfl]
    split
    · exact tracks_ite Iff.rfl (fun c => tracks_pure rfl (put' (.closeRun i n _ ‹_› c))) fun _ => no
    · exact no
  | closeAttempt i a => exact tracks_ite Iff.rfl (fun c => tracks_pure rfl (put' (.closeAttempt i a c))) fun _ => no
  | drop i k x => exact tracks_ite Iff.rfl (fun c => tracks_pure rfl (put' (.drop i k x c))) fun _ => no
  | restart i => exact tracks_pure rfl (put' (.restart i))
end ExactSeeds.Robust.Proof.Reduce
