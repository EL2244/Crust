import MoulinHelped.Adaptive.Proof.LinkDefs
/-! # Shadows follow the steps of their batch -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s s' : State G} {cs cs' : List (Crowd G)} {C : Crowd G} {i : Party G} {d : Transcript G}
  {a a' : OnlineRun G} {l : Party G → Vals}

theorem Shade.mono (h : Shade g s C a) (m : s.tags ⊆ s'.tags) : Shade g s' C a :=
  ⟨h.seat, fun k hk => let ⟨⟨i, re⟩, x⟩ := h.wait k hk; ⟨⟨i, re.more m⟩, x⟩, fun b hb => let ⟨⟨i, re⟩, x⟩ := h.kept b hb; ⟨⟨i, re.more m⟩, x⟩⟩
theorem Ghost.mono (h : Ghost g s cs a) (m : s.tags ⊆ s'.tags) : Ghost g s' (cs ++ cs') a := by
  obtain ⟨C, hC, u, sh⟩ := h
  exact ⟨C, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC, u, fun b => (sh b).mono m⟩
theorem Ghost.more (h : Ghost g s cs a) (m : s.tags ⊆ s'.tags) : Ghost g s' cs a := List.append_nil cs ▸ h.mono (cs' := []) m

variable {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {as : List Ask}
/-- In a batch the step after true entries is the next step of the flow, at each party of the batch. -/
theorem next_batch (hG : G.Ok) (ok : C.t.Ok) (u : C.Under d) (hb : C.t matches .batch ..) (hi : i ∈ C.t.parties)
    (D : C.Does g i d (.send f k) as) (tr : C.True g i d f l) (r : Broadcast G) : k r l = .fail ∨ k r l = C.flow g i ⟨d.task, r :: d.past⟩ := by
  have nx := u.at_cons r
  have r3 : 3 ≤ C.at d → C.rep ⟨d.task, r :: d.past⟩ 3 = C.rep d 3 := fun h => (Crowd.rep_pre (d.pre_cons r) h (by omega)).symm
  generalize (⟨d.task, r :: d.past⟩ : Transcript G) = d' at nx r3
  cases D with
  | key0 h | key1 h | key2 h | key3 h | hand0 h => rw [h] at hb; cases hb
  | tag h | store h => exact absurd hb h
  | load0 h hn =>
    refine fitThen_or (P := fun p => p = _) fun c hc => .inr ?_
    rw [Crowd.flow_batch h, nx, hn, fit_total hG ok (by rw [h]; rfl) hc ((((Lin.name .key).sub (.name .keyMask)).cut _).symbols _ _) (tr.spread
      hi fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | load1 h hn =>
    refine fitThen_or (P := fun p => p = _) fun c hc => .inr ?_
    rw [Crowd.flow_batch h, nx, hn, fit_rest (E := C.E) hG ok (by rw [h]; rfl) hc .zero _ C.diff fun j hj => tr.list
      (x := fun j o => cat (blocks C.t (2816, 0)) (codeword C.t.f C.diff (G.point j)) ((0 : OutputShares → Vals) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (2816, 0) C.diff = C.diff from cut_cut_self ..]; rfl
  | wave3 h hn =>
    exact .inr (by rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr (r3 hn.ge), Crowd.mu_congr g _ (r3 hn.ge)]; rfl)
  | wave4 h hn =>
    refine fitThen_or (P := fun p => p = _) fun c hc => .inr ?_
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr e, Crowd.mu_congr g _ e, Crowd.w_congr g _ e,
      fit_total hG ok (by rw [h]; rfl) hc (((lin_signW _ _).cut _).symbols _ _) (tr.spread
      hi fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl)]; rfl
  | @wave5 _ key _ h hn =>
    refine fitThen_or (P := fun p => p = _) fun c hc => .inr ?_
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.ts_congr e, Crowd.mu_congr g _ e, Crowd.w_congr g _ e,
      fit_rest (E := C.E) hG ok (by rw [h]; rfl) hc .zero _ (C.w g d key) fun j hj => tr.list (x := fun j o =>
        cat (blocks C.t (0, 1536 * (C.ts d).length)) (codeword C.t.f (C.w g d key) (G.point j)) ((0 : OutputShares → Vals) o))
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1,
      show cut (0, 1536 * (C.ts d).length) (C.w g d key) = C.w g d key from cut_cut_self ..]; rfl
  | wave6 h hn =>
    refine fitThen_or (P := fun p => p = _) fun c hc => .inr ?_
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.c_congr g _ e, Crowd.live_congr g _ e, Crowd.gv_congr g _ e,
      fit_total hG ok (by rw [h]; rfl) hc (lin_gvPoints ..) fun j hj => tr.list (x := fun _ => gvPoints _ _ _ _)
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | wave7 h hn =>
    refine fitThen_or (P := fun p => p = _) fun c hc => .inr ?_
    have e := r3 (by omega)
    rw [Crowd.flow_batch h, nx, hn, Crowd.c_congr g _ e, Crowd.live_congr g _ e, Crowd.acc_congr g _ e,
      fit_total hG ok (by rw [h]; rfl) hc (lin_accPoints ..) fun j hj => tr.list (x := fun _ => accPoints _ _ _)
      (fun j => by unfold Crowd.sent; rw [hn]; generalize C.t = t at h; subst h; rfl) j hj (mem_sdiff.1 hj).1]; rfl
  | wave8 => exact .inl rfl
theorem no_rows (hb : C.t matches .batch ..) : C.Row i d := fun _ _ nb _ => absurd hb nb

variable (hG : G.Ok) (T : s.Tidy g cs) (hC : cs[C.no]? = some C) (hb : C.t matches .batch ..) (H : Shade g s C a)
include hG T hC hb H
/-- A shadow that takes a reply fails or goes on as the flow does, at a transcript where an honest party could be. -/
theorem Shade.next {r p P} (h : a.take s.tags (fun _ => False) r p = some (.inr P)) :
    let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
    P = .fail ∨ P = C.flow g a.party d ∧ ∃ i, s.Reached C i d := by
  obtain ⟨k, hk, f, b, hl, rfl, -, t4⟩ := take_goes h
  obtain ⟨⟨i, re⟩, f', hd, hl'⟩ := H.wait k hk
  obtain rfl : f = f' := by rw [hl] at hl'; exact Option.some.inj hl'
  have ne {j} (hj : j ∈ f.echo \ G.corrupt) : j ≠ a.party := fun e => (mem_sdiff.1 hj).2 (e ▸ (mem_inter.1 H.seat.1).2)
  have tr : C.True g a.party a.transcript f (upEntries f r p) := fun j hj _ => by
    obtain ⟨τ, hτ, rfl, e2, e3⟩ := t4 j hj (ne hj)
    obtain ⟨-, -, -, -, -, -, ⟨f', k', h1, -, h2⟩, -⟩ := T.tag hC hτ (e2 ▸ re.under)
    rw [← e3, h2, Crowd.sent_of_head h1, e2]
  refine (next_batch hG (T.ok hC) re.under hb (mem_inter.1 H.seat.1).1 (Crowd.does_fly hd) tr r).imp_right fun e =>
    ⟨e, i, re.cons r (fun j hj => ?_) (re.tries.cons re.under (Crowd.not_two hd) r) (no_rows hb)
      (Crowd.long_cons re.long re.under (Crowd.not_two hd) r)⟩
  rw [← Crowd.echo_of_head hd] at hj
  obtain ⟨τ, hτ, e1, e2, -⟩ := t4 j hj (ne hj); exact ⟨τ, hτ, e1, e2⟩
omit hG T hC hb in
/-- A shadow that opens a signing session goes on as the flow does. -/
theorem Shade.wave {pool ts msg} (hk : a.result = some (some pool)) (ne : ts ≠ []) (up : ts.Pairwise (· < ·)) (im : ∀ τ ∈ ts, pool.image τ ≠ none) :
    let d : Transcript G := ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩
    (fun _ => none) <$> signing a.transcript.task a.party pool ts msg = C.flow g a.party d ∧ ∃ i, s.Reached C i d := by
  obtain ⟨⟨i, re⟩, h2, -, S, key, K, ht, e1, e2, e3, e4⟩ := H.kept pool hk
  intro d
  have h3 : C.at d = 3 := by rw [re.under.at_cons, h2]
  have rp : C.rep d 3 = { request := (ts, msg) } := by have := re.under.rep_cons { request := (ts, msg) }; rwa [h2] at this
  have hts : C.ts d = ts := by rw [Crowd.ts, rp]
  have hm : C.msg d = msg := by rw [Crowd.msg, rp]
  have same : ∀ τ ∈ ts, pool.image τ = (C.pool g key).image τ := fun τ h => (e4 τ).resolve_left (im τ h)
  refine ⟨?_, i, re.cons _ (fun j hj => ?_) (fun _ => ?_) (Crowd.row_batch ht)
    fun w => Bool.false_ne_true ((congrArg (·.fast) rp).symm.trans w.2)⟩
  · rw [Crowd.flow_batch ht, h3, hts, hm, re.under.t, signing_congr (p' := C.pool g key) e1 e2 e3 (funext fun τ => by
      unfold ReadyBatch.on; split_ifs with h
      exacts [by rw [same τ h], rfl])]
    rfl
  · simp [Crowd.echo, ht, h2] at hj
  · rw [hts]
    refine ⟨ne, up, fun τ h e => im τ h ?_⟩
    rw [same τ h, Crowd.pool]; simp only [e, Option.map_none]
end MoulinHelped.Adaptive.Link
