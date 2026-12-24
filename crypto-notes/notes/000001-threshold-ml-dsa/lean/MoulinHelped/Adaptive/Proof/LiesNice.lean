import MoulinHelped.Adaptive.Proof.LiesPlan
/-! # What the static proof gives of a state, in the terms of the state alone -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Gap
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {C : Crowd G} {d d' : Transcript G} {j : Party G}
  {a : OnlineRun G} {key : KeyInfo} {n : ℕ}

omit [Bad] in
theorem back_leads (d : Transcript G) (n : ℕ) : (back d n).Pre d := by
  refine ⟨by simp [back], ?_⟩
  simp only [back, Transcript.upto, List.length_drop]
  rcases le_total n d.past.length with h | h
  · rw [show d.past.length - (d.past.length - n) = n by omega]
  · rw [List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
theorem stage_sent (h3 : 3 ≤ C.at d) (h6 : C.at d ≤ 6) : stage (C.briefSent g j d key).step = C.at d - 3 := by
  rcases sent_cases g C j d key h3 h6 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ <;> rw [e, n] <;> rfl
theorem no_send {S K} (ht : C.t = .batch S key K) (h2 : C.at d = 2) {f k} : (C.flow g j d).head g ≠ .send f k := by
  unfold Crowd.flow
  dsimp only
  rw [ht, h2]
  exact fun h => nomatch (show PartySteps.done _ = _ from h)
omit [Bad] in
theorem batch_of (h : C.t matches .batch ..) : ∃ S key K, C.t = .batch S key K := by rcases e : C.t with _ | _ | _ <;> simp_all

variable (W : Well w g s ds)
include W
theorem run_crowd (ha : a ∈ s.runs) : ∃ C : Crowd G, (w.crowds ds)[C.no]? = some C ∧ a.own.1 = C.no ∧ s.Fine g C a := by
  obtain ⟨C, hC, F⟩ := W.tidy.runs a ha
  exact ⟨C, W.tidy.at_no hC, (W.tidy.no_eq hC).symm, F⟩
variable (hC : (w.crowds ds)[C.no]? = some C)
include hC
/-- A formed message on a transcript that leads to one of the session lies in a session of four rounds there. -/
theorem mark_short (m : s.Marked j d) (p : d.Pre d') (u : C.Under d') : C.Under d ∧ C.Short d := by
  obtain ⟨a, ha, C', hC', -, had, k, f⟩ := W.shorts.marks j d m
  obtain ⟨C₁, h₁, F⟩ := W.tidy.runs a ha
  obtain rfl : C' = C₁ := Option.some.inj (hC'.symm.trans h₁)
  have u' : C'.Under d := F.under.1.pre_of had.pre (by have := f.1.1.2; unfold Crowd.at at this; omega)
  obtain ⟨-, rfl⟩ := W.tidy.crowd_eq hC' hC (u'.of_pre p) u
  exact ⟨u', f.1⟩
theorem marked_back (m : s.Marked j d) (u : C.Under d) (n : ℕ) : s.Marked j (back d n) ↔ n + 3 ≤ C.at d := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (mark_short W hC h (back_leads d n) u).2.1.2
    simp only [Crowd.at, back, List.length_drop] at this ⊢; omega
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact m
    · rw [back_eq u (by omega)]; exact W.tidy.mark_before hC W.shorts m u (by omega) (by omega)
/-- Another run of the party that goes past d lies in the same session. -/
theorem same_no {b : OnlineRun G} (hb : b ∈ s.runs) (u : C.Under d) (p : d.Pre b.transcript) : b.own.1 = C.no := by
  obtain ⟨C', hC', nb, F⟩ := run_crowd W hb
  exact nb.trans (W.tidy.crowd_eq hC' hC F.under.1 (u.of_pre p)).1
theorem points_fit (hG : G.Ok) (torn : ¬ s.Torn) {S K} (ht : C.t = .batch S key K) : C.t.holders = C.t.parties ∧
    ∃ c : ℕ → OutputShares, ∀ i ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → C.E i x = curve C.t.f (c · x) (G.point i) := by
  have ok := W.tidy.ok hC
  obtain ⟨c, fit⟩ := W.fits C (List.mem_of_getElem? hC) (by rw [ht])
  have at' := hC
  rw [crowds_at] at at'
  obtain ⟨D, hD, e⟩ := Option.map_eq_some_iff.1 at'
  have ct : C.t = D.base.afterCommit.task := by rw [← e]; rfl
  have stored (i) (hi : i ∈ C.t.parties \ G.corrupt) : (i, key, D.key i) ∈ s.stored :=
    Up.share_mem (.inl ⟨K, ht⟩) (mem_sdiff.1 hi).1 (ct ▸ (W.keys _ D hD).1 i (ct ▸ hi))
  have E (i) : C.E i .key = cut (2944, 1280) (D.key i) := by
    have : C.E i = fill C.t i (D.key i) (D.raw i + w.committed[C.no]?.elim 0 (·.2 i)) := by rw [ct]; exact congrArg (·.E i) e.symm
    rw [this, ht]; exact update_self Output.key _ _
  refine ⟨Task.holders_plain (by rw [ct, Transcript.after_t, Task.after_k]), ?_⟩
  obtain ⟨i, hi⟩ := honest_nonempty hG ok
  obtain ⟨_, -, agree⟩ := not_not.1 fun h => torn ⟨key.keyNo, h⟩
  obtain ⟨ck, -, hck⟩ := agree _ (stored i hi) rfl
  have home : C.t.committee = key.committee := by rw [ht]; rfl
  refine ⟨fun k => update (c k) .key (ck k), fun i hi x h1 h2 => ?_⟩
  by_cases e : x = .key
  · subst e
    simp only [update_self]
    rw [E, Task.f, home]
    exact hck i (mem_sdiff.2 ⟨home ▸ ok.1 (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩) _ (stored i hi)
  · simp only [update_of_ne e]; exact fit i hi x h1 h2 e
omit hC

theorem nice_fit (hG : G.Ok) (torn : ¬ s.Torn) (ha : a ∈ s.runs) (p : d.Pre a.transcript) (m : s.Marked a.party d) :
    d.task.Ok ∧ d.task.receivers = ∅ ∧ d.task.holders = d.task.parties ∧
    (∀ i ∈ d.task.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = a.own.1) ∧
    ∃ c : ℕ → OutputShares, ∀ i ∈ d.task.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → x ≠ .part →
      s.sharesOf a.own.1 i x = curve d.task.f (c · x) (G.point i) := by
  obtain ⟨C, hC, na, F⟩ := run_crowd W ha
  obtain ⟨u, sh⟩ := mark_short W hC m p F.under.1
  obtain ⟨S, key, K, ht⟩ := batch_of sh.1.1
  obtain ⟨h, c, fit⟩ := points_fit W hC hG torn ht
  have past : C.Past a := .inl (sh.1.of_pre p)
  rw [u.t, na]
  exact ⟨W.tidy.ok hC, by rw [ht]; rfl, h, W.tidy.all_entered hC sh.1.1 ha na past, c, fun i hi x h1 h2 h3 =>
    (held_points W.tidy hC (W.tidy.ready_of hC ha na past) i hi x h2 h3).trans (fit i hi x h1 h2)⟩
theorem nice_idle (ha : a ∈ s.runs) (wt : a.wait.isSome) (r : Broadcast G) (p : d.Pre (a.on r).transcript) : ¬ s.Marked a.party d := fun m => by
  obtain ⟨C, hC, na, F⟩ := run_crowd W ha
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 wt
  obtain ⟨re, f, hd, -⟩ := F.wait k hk
  have sh : C.Short (a.on r).transcript := (mark_short W hC m p (F.under.1.cons r)).2.of_pre p
  have nx : C.at (a.on r).transcript = C.at a.transcript + 1 := F.under.1.at_cons r
  have h3 := sh.1.2
  rcases Nat.lt_or_ge (C.at a.transcript) 3 with h | h
  · obtain ⟨S, key, K, ht⟩ := batch_of sh.1.1
    exact no_send ht (by omega) hd
  · exact re.long (sh.pre_of (a.transcript.pre_cons r) ⟨sh.1.1, h⟩)
theorem nice_opens (ha : a ∈ s.runs) {pool} (hk : a.result = some (some pool)) {ts : List ℕ} (msg) (ne : ts ≠ []) (im : ∀ τ ∈ ts, pool.image τ ≠ none)
    {b : OnlineRun G} (hb : b ∈ s.runs) (e : b.party = a.party) : ¬ (a.short ts msg).transcript.Pre b.transcript := fun p => by
  obtain ⟨C, hC, na, F⟩ := run_crowd W ha
  obtain ⟨-, h2, -, S, key, K, ht, -, -, -, -, new⟩ := F.kept pool hk
  have u := F.under.1
  have a3 : C.at (a.short ts msg).transcript = 3 := (u.at_cons _).trans (by rw [h2])
  have r3 : C.rep (a.short ts msg).transcript 3 = { request := (ts, msg), fast := true } := by
    have := u.rep_cons { request := (ts, msg), fast := true }; rwa [h2] at this
  have tb : C.ts b.transcript = ts := by rw [← Crowd.ts_pre p a3.ge, Crowd.ts, r3]
  obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ ne
  exact im τ hτ (new b hb e ((same_no W hC hb (u.cons _) p).trans na.symm) (Crowd.Wave.of_pre ⟨by rw [ht], a3.ge⟩ p) τ (tb ▸ hτ))
theorem nice_goes (L : Logs g s (w.crowds ds)) {c k} (r : Broadcast G) (hc : s.runs[c]? = some a) (hk : s.fast.waits.lookup c = some k) :
    (∀ b ∈ s.runs, b.party = a.party → ¬ (a.on r).transcript.Pre b.transcript) ∧ ¬ s.Marked a.party (a.on r).transcript ∧
    ∀ f k', (k r 0).head g = .send f k' → a.log.length = stage f.step ∧
      ∀ n, s.Marked a.party (back (a.on r).transcript n) ↔ 1 ≤ n ∧ n ≤ stage f.step := by
  have ha := List.mem_of_getElem? hc
  obtain ⟨a', ha', C, hC', ⟨sh, S, key, K, ht, hd⟩, mk⟩ := W.shorts.waits c k (mem_of_lookup hk)
  obtain rfl := Option.some.inj (hc.symm.trans ha')
  have na := (W.tidy.no_eq hC').symm
  have hC := W.tidy.at_no hC'
  have F := W.tidy.fine hC ha na
  have u := F.under.1
  have fresh (b) (hb : b ∈ s.runs) (e : b.party = a.party) (p : (a.on r).transcript.Pre b.transcript) : False := by
    have q := (a.transcript.pre_cons r).trans p
    obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ (F.under.2.2 sh.1).1
    obtain rfl := W.tidy.run_eq hC hb ha e (same_no W hC hb u q) na (.inr ⟨sh.1.of_pre q, sh.1, τ, Crowd.ts_pre q sh.1.2 ▸ hτ, hτ⟩)
    exact Nat.not_succ_le_self _ p.1
  have new : ¬ s.Marked a.party (a.on r).transcript := fun m => by
    obtain ⟨b, hb, e, -, had, -⟩ := W.tidy.mark_run hC W.shorts m (u.cons r)
    exact fresh b hb e had.pre
  refine ⟨fresh, new, fun f k' e => ?_⟩
  rw [Crowd.brief_next u hd] at e
  obtain ⟨rfl, h3, h6, -⟩ := Crowd.brief_fly e
  have nx := u.at_cons r
  have len := L.waits c k (mem_of_lookup hk) a hc C hC'
  have := sh.1.2
  rw [stage_sent h3 h6]
  refine ⟨by omega, fun n => ?_⟩
  rcases n with _ | n
  · exact iff_of_false new (by omega)
  · exact (marked_back W hC (mk (by omega)) u n).trans (by omega)

omit W [Bad] in
theorem split_at {β : Type} {l : List β} {y : β} (h : l.reverse[n]? = some y) : ∃ post, l = post ++ y :: (l.reverse.take n).reverse ∧
    (l.reverse.take n).reverse.length = n ∧ ∀ k x, k < n → l.reverse[k]? = some x → x ∈ (l.reverse.take n).reverse := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨(l.reverse.drop (n + 1)).reverse, ?_, by rw [List.length_reverse, List.length_take]; omega, fun k x hk hx => ?_⟩
  · rw [← List.reverse_inj]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.append_assoc, List.singleton_append]
    rw [← e, List.getElem_cons_drop, List.take_append_drop]
  · exact List.mem_reverse.2 (List.mem_of_getElem? ((List.getElem?_take_of_lt hk).trans hx))
theorem nice_norm (L : Logs g s (w.crowds ds)) (h : s.Lied g) : Told g s := by
  obtain ⟨a, ha, hc, S, key, K, ht, r, hr, d, dt, sfx, chain, last, y, hy, τ, hτ, ev⟩ := h
  have p : d.Pre a.transcript := ⟨sfx.length_le, by
    obtain ⟨t, past⟩ := d
    exact congrArg₂ Transcript.mk dt (List.suffix_iff_eq_drop.1 sfx)⟩
  have m : s.Marked a.party d := chain 0 (Nat.zero_le _)
  obtain ⟨C, hC, na, F⟩ := run_crowd W ha
  obtain ⟨u, sh⟩ := mark_short W hC m p F.under.1
  have hb : C.t = .batch S key K := F.under.1.t.symm.trans ht
  have order {x} (hx : x ∈ a.log) : ∃ n, a.log.reverse[n]? = some x ∧ stage x.1.step = n := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hx)
    obtain ⟨h1, h2, e⟩ := L.steps a ha C (na ▸ hC) (sh.of_pre p) S key K hb n x hn
    have := Crowd.at_upto h1
    exact ⟨n, hn, by rw [e, stage_sent (by omega) (by omega)]; omega⟩
  obtain ⟨n, hn, st⟩ := order hy
  obtain rfl : r = n := by
    rw [← st]; revert ev
    generalize y.1.step = x
    cases x <;> first | exact fun e => e.1 | exact False.elim
  obtain ⟨post, e, len, mem⟩ := split_at hn
  have two := (mem_Icc.1 hr).1
  have one : ∃ x ∈ (a.log.reverse.take r).reverse, ∃ c, x.1.step = .testValue c := by
    have lt : 1 < a.log.reverse.length := by have := (List.getElem?_eq_some_iff.1 hn).1; omega
    have h1 := List.getElem?_eq_getElem lt
    obtain ⟨h4, -, e⟩ := L.steps a ha C (na ▸ hC) (sh.of_pre p) S key K hb 1 _ h1
    have a4 := Crowd.at_upto h4
    refine ⟨_, mem 1 _ (by omega) h1, ?_⟩
    rw [e]
    rcases sent_cases g C a.party _ key (a4.ge.trans' (by decide)) (a4.le.trans (by decide)) with ⟨n, -⟩ | ⟨-, e⟩ | ⟨n, -⟩ | ⟨n, -⟩
    exacts [by omega, ⟨_, congrArg (·.step) e⟩, by omega, by omega]
  refine ⟨a, ha, hc, post, y, _, d, e, p, len.trans st.symm, m, len.symm ▸ chain r le_rfl, len.symm ▸ last, S, key, K, dt.trans ht, ?_⟩
  rw [st]
  revert ev
  generalize y.1.step = x
  intro ev
  cases x with
  | accept v => obtain ⟨x, hx, c, e⟩ := one; exact ⟨x, hx, c, e, τ, hτ, ev⟩
  | release v =>
    rcases ev.2.2 with lie | ⟨gap, x, hx, c, e, b, hb', nb, q, hq, bad⟩
    · obtain ⟨x, hx, c, e⟩ := one; exact ⟨x, hx, c, e, τ, hτ, ev.1, ev.2.1, .inl lie⟩
    obtain ⟨k, hk, sk⟩ := order hx
    have tot (x : Output) (h1 : x ≠ .wideMask) (h2 : x ≠ .part) : total s d.task a.own.1 x = C.tot x := by
      rw [total, u.t, na]
      exact total_congr fun j hj => held_points W.tidy hC (W.tidy.ready_of hC ha na (.inl (sh.1.of_pre p))) j hj x h1 h2
    have mk : q.maskedKey = maskedOf (total s d.task a.own.1) := by
      obtain ⟨-, -, -, S', key', K', -, -, -, mk, -⟩ := (W.tidy.fine hC hb' (nb.trans na)).kept q (Option.join_eq_some_iff.1 hq)
      rw [mk]; funext k; rw [maskedOf, tot .key nofun nofun, tot .keyMask nofun nofun]; rfl
    exact ⟨x, mem k x (by rw [e] at sk; change 1 = k at sk; omega) hk, c, e, τ, hτ, ev.1, ev.2.1, .inr ⟨gap, mk ▸ bad⟩⟩
  | _ => exact ev.elim
omit W

theorem nices : Nices := fun _ _ _ _ _ hG W _ L torn =>
  ⟨nice_norm W L, fun _ ha _ _ => nice_fit W hG torn ha, fun _ ha _ wt r _ => nice_idle W ha wt r,
    fun _ ha _ _ hk _ msg ne im _ => nice_opens W ha hk msg ne im, fun _ _ _ r hc _ => nice_goes W L r hc⟩
end MoulinHelped.Adaptive.Liar
