-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.TidyMoves`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Simulation.TidyBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.Truth
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s : State G} {cs : List (Crowd G)} {C : Crowd G} {a a' : OnlineRun G} {c : ℕ}

theorem later_put (h : s.runs[c]? = some a) (l : RunAfter cs a a') : ∀ b ∈ s.runs, ∃ b' ∈ (s.put c a').runs, RunAfter cs b b' :=
  fun b hb => by
    have f2 := State.Tidy.later_set h l
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
    exact ⟨_, List.getElem_mem (f2.length_eq ▸ hn), f2.get hn _⟩
theorem State.Fine.put (F : s.Fine g C a) (h : s.runs[c]? = some a) (l : RunAfter cs a a') (hC : cs[a.own.1]? = some C)
    (own : ∃ u, a'.own.2 = C.owns g a' + Pi.single .wideMask u) (tries : C.Tries a'.transcript) (wait : ∀ k ∈ a'.wait, s.Reached C a'.party a'.transcript ∧ ∃ f, (C.flow g a'.party a'.transcript).head g = .send f k ∧
      a'.log.head? = some (f, f.body a'.own.2) ∧ (a'.party ∈ f.echo → s.Tagged a'.party a'.transcript))
    (kept : ∀ p, a'.result = some (some p) → s.Reached C a'.party a'.transcript ∧ C.at a'.transcript = 2 ∧ a'.wait = none ∧ ∃ S key K,
      C.t = .batch S key K ∧ p.key = key ∧ p.A = (C.pool g key).A ∧ p.maskedKey = (C.pool g key).maskedKey ∧
      (∀ τ, p.image τ = none ∨ p.image τ = (C.pool g key).image τ) ∧
      ∀ b ∈ s.runs, b.party = a.party → b.own.1 = a.own.1 → C.Wave b.transcript → ∀ τ ∈ C.ts b.transcript, p.image τ = none) :
    (s.put c a').Fine g C a' where
  under := ⟨F.under.1.of_pre l.pre, l.seat ▸ F.under.2.1, tries⟩
  own := own
  wait k hk := let ⟨re, x⟩ := wait k hk; ⟨re.mono fun _ => id, x⟩
  kept p hp := by
    obtain ⟨re, h1, h2, S, key, K, h3, h4, h5, h6, h7, h8⟩ := kept p hp
    refine ⟨re.mono fun _ => id, h1, h2, S, key, K, h3, h4, h5, h6, h7, fun b hb e e' w => ?_⟩
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact h8 b hb (e.trans l.seat) (l.own ▸ e') w
    · have := w.2; omega
  spent S key K h w := by
    have w' := l.wave C hC w
    have r := Crowd.rep_pre l.pre w'.2 (by omega)
    rw [← l.pre.upto (by have := F.under.1.length; have := w'.2; omega), ← Crowd.msg_congr r, ← Crowd.mu_congr g key r]
    exact F.spent S key K h w'
  born w := let ⟨b, hb, e, e', r⟩ := F.born (l.wave C hC w); let ⟨b', hb', l'⟩ := later_put h l b hb
    ⟨b', hb', l'.seat.trans (e.trans l.seat.symm), l'.own ▸ l.own ▸ e', l'.ready r⟩
theorem State.Fine.owns (F : s.Fine g C a) (seat : a'.party = a.party) (own : a'.own = a.own) (p : C.Past a' ↔ C.Past a) :
    ∃ u, a'.own.2 = C.owns g a' + Pi.single .wideMask u := by
  unfold Crowd.owns; rw [own, seat, if_congr p rfl rfl]; exact F.own
theorem term_wide (t : Task G) (i : Party G) (p : ReadyBatch) (o : OutputShares) (u : Vals) : depositShare t i p (o + Pi.single .wideMask u) = depositShare t i p o := by
  have e (x : Output) (h : x ≠ .wideMask) : (o + Pi.single .wideMask u : OutputShares) x = o x := by simp [h]
  unfold depositShare
  rw [e .pad nofun, deposited_congr p ⟨e _ nofun, e _ nofun, fun τ => ⟨e _ nofun, e _ nofun, e _ nofun⟩⟩]
theorem did_keeps_tags (s : State G) (x : Ask) : (s.did g a x).tags = s.tags := by cases x <;> rfl
theorem dids_keep_tags : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).tags = s.tags
  | [], _ => rfl
  | x :: l, s => (dids_keep_tags l _).trans (did_keeps_tags s x)
theorem take_wait {tags r p y} (h : a.take tags (fun _ => False) r p = some y) : ∃ k, k ∈ a.wait := by
  unfold Run.take at h
  cases hw : a.wait with
  | none => simp [hw] at h
  | some k => exact ⟨k, rfl⟩

namespace State.Tidy
theorem foldl_did (hC : cs[a.own.1]? = some C) : ∀ (l : List Ask) (s : State G), l ⊆ (C.flow g a.party a.transcript).asks g →
    s.Tidy g cs → a ∈ s.runs → s.Reached C a.party a.transcript → (l.foldl (State.did g a) s).Tidy g cs
  | [], _, _, T, _, _ => T
  | x :: l, s, h, T, ha, re => foldl_did hC l _ (fun _ hy => h (List.mem_cons_of_mem _ hy))
    (T.did ha hC re (h List.mem_cons_self)) (by rw [did_runs]; exact ha) (re.mono (by rw [did_keeps_tags]))
theorem ends (T : (s.called g a (C.flow g a.party a.transcript)).Tidy g cs) (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C)
    (re : s.Reached C a.party a.transcript) (hw : a.wait = none) (hk : ∀ p, a.result ≠ some (some p)) :
    (s.ends g c a (C.flow g a.party a.transcript)).2.Tidy g cs := by
  have st : ∀ key share, .store key share ∈ (C.flow g a.party a.transcript).asks g →
      (a.party, key, share a.own.2) ∈ (s.called g a (C.flow g a.party a.transcript)).stored := fun key share hx => by
    rw [State.called, (Crowd.store_head hx).1]; exact List.mem_cons_self
  have re := re.mono (s' := s.called g a (C.flow g a.party a.transcript)) (by rw [State.called, dids_keep_tags])
  rw [← called_runs g s a (C.flow g a.party a.transcript)] at h
  unfold State.ends
  generalize s.called g a (C.flow g a.party a.transcript) = s at T h re st
  have ha := List.mem_of_getElem? h
  have F := T.fine (T.at_no hC) ha (T.no_eq hC).symm
  dsimp only
  split
  · rename_i f k hd
    have l : RunAfter cs a { a with wait := some k, log := (f, f.body a.own.2) :: a.log } := ⟨rfl, rfl, .refl _, fun _ _ => id, id⟩
    have go {s' : State G} (T' : s'.Tidy g cs) (h' : s'.runs[c]? = some a) (re' : s'.Reached C a.party a.transcript)
        (t : a.party ∈ f.echo → s'.Tagged a.party a.transcript) := T'.put h' l hC ((T'.fine (T'.at_no hC) (List.mem_of_getElem? h')
          (T'.no_eq hC).symm).put h' l hC F.own F.under.2.2 (by rintro _ ⟨⟩; exact ⟨re', f, hd, rfl, t⟩) fun p e => absurd e (hk p))
    by_cases he : a.party ∈ f.echo
    · have := go (T.tagged ha hC re hd he fun key share hx => by
        have := st key share hx; rwa [Crowd.store_congr hx F.alike] at this) h (re.mono (List.subset_cons_self ..))
        fun _ => ⟨_, List.mem_cons_self, rfl, rfl⟩
      simp only [State.sends, Run.send, if_pos he]; exact this
    · simp only [State.sends, Run.send, if_neg he]; exact go T h re (absurd · he)
  · rename_i b hd
    have l : RunAfter cs a (a.ready b) := ⟨rfl, rfl, .refl _, fun _ _ => id, fun ⟨p, e⟩ => absurd e (hk p)⟩
    have e : s.runs.modify c (·.ready b) = s.runs.set c (a.ready b) := by rw [List.modify_eq_set_getElem?, h]; rfl
    show State.Tidy g { s with runs := s.runs.modify c (·.ready b) } cs
    rw [e]
    refine T.put h l hC (F.put h l hC ?_ F.under.2.2 (fun k hk => by simp [OnlineRun.ready, hw] at hk) fun p e => ?_)
    · cases b with
      | none => exact F.owns rfl rfl (or_congr_right ⟨nofun, fun ⟨p, e⟩ => absurd e (hk p)⟩)
      | some p =>
        obtain ⟨S, key, K, ht, h2, rfl⟩ := Crowd.done_pool hd p rfl
        obtain ⟨u, hu⟩ := F.own
        rw [Crowd.owns, if_neg (show ¬ C.Past a from fun w => w.elim (fun w => by have := w.2; omega) fun ⟨p, e⟩ => hk p e)] at hu
        refine ⟨u, ?_⟩
        rw [Crowd.owns, if_pos (.inr ⟨_, rfl⟩)]
        show update a.own.2 .part (depositShare a.transcript.task a.party _ a.own.2) = update (C.E a.party) .part (C.term g a.party) + _
        rw [hu, term_wide, F.under.1.t, Crowd.term]
        funext x
        by_cases x = .part <;> simp_all
    obtain ⟨S, key, K, ht, h2, rfl⟩ := Crowd.done_pool hd p (by cases b <;> simp_all [OnlineRun.ready])
    refine ⟨re, h2, hw, S, key, K, ht, rfl, rfl, rfl, fun _ => .inr rfl, fun x hx e1 e2 w => ?_⟩
    obtain ⟨y, hy, e3, e4, p, e5⟩ := (T.fine (T.at_no hC) hx (e2.trans (T.no_eq hC).symm)).born w
    have n4 := e4.trans (e2.trans (T.no_eq hC).symm)
    have := ((T.fine (T.at_no hC) hy n4).kept p e5).2.1
    obtain rfl := T.run_eq (T.at_no hC) hy ha (e3.trans e1) n4 (T.no_eq hC).symm
      (.inl ⟨fun w => by have := w.2; omega, fun w => by have := w.2; omega⟩)
    exact absurd e5 (hk p)
  · exact T
variable (T : s.Tidy g cs)
include T
theorem took (h : s.runs[c]? = some a) {k} (hk : k ∈ a.wait) (r : Broadcast G) :
    (s.put c (OnlineRun.took a r)).Tidy g cs ∧ ∀ p, a.result ≠ some (some p) := by
  obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? h)
  obtain ⟨re, f, hd, -⟩ := F.wait k hk
  have nk : ∀ p, a.result ≠ some (some p) := fun p e => by have := (F.kept p e).2.2.1; simp [this] at hk
  have l : RunAfter cs a (OnlineRun.took a r) := ⟨rfl, rfl, a.transcript.pre_cons r, fun C' hC' w => by
    obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
    have : 3 ≤ C.at ⟨a.transcript.task, r :: a.transcript.past⟩ := w.2
    have := Crowd.not_two hd w.1; have := re.under.at_cons r
    exact ⟨w.1, by omega⟩, id⟩
  exact ⟨T.put h l hC (F.put h l hC (F.owns rfl rfl (or_congr_left ⟨l.wave C hC, (·.of_pre l.pre)⟩)) (re.tries.cons re.under (Crowd.not_two hd) r) nofun fun p e => absurd e (nk p)), nk⟩
theorem next (hG : G.Ok) (h : s.runs[c]? = some a) {r p P} (hP : a.take s.tags (fun _ => False) r p = some (.inr P)) :
    ((s.put c (OnlineRun.took a r)).ends g c (OnlineRun.took a r) P).2.Tidy g cs := by
  have ha := List.mem_of_getElem? h
  obtain ⟨C, hC, -⟩ := T.runs a ha
  obtain ⟨k, hk⟩ := take_wait hP
  obtain ⟨T', nk⟩ := T.took h hk r
  rcases (truth G g s cs hG T a ha C hC).1 r p P hP with rfl | ⟨rfl, re⟩
  · exact T'
  · have h' := put_get h (OnlineRun.took a r)
    have re' : (s.put c (OnlineRun.took a r)).Reached C a.party (OnlineRun.took a r).transcript := re.mono fun _ => id
    exact ends (a := OnlineRun.took a r) (foldl_did (a := OnlineRun.took a r) hC _ _ (fun _ => id) T' (List.mem_of_getElem? h') re')
      h' hC re' rfl nk
theorem opened (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) {pool ts r} (hk : a.result = some (some pool))
    (o : s.Opens a pool ts) (hr : r.request.1 = ts) : let b : OnlineRun G := ⟨a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, a.own, [], none, none⟩
    C.Under b.transcript ∧ C.at b.transcript = 3 ∧ C.rep b.transcript 3 = r ∧ ∃ S key K, C.t = .batch S key K ∧ State.Tidy g (State.did g b
      { s with attemptsSpent := s.spent a ts, runs := s.runs.set c (a.left pool ts) ++ [b] } (.spend key (g (.a key.rho)) (C.msg b.transcript))) cs := by
  intro b
  have ha := List.mem_of_getElem? h
  have F := T.fine (T.at_no hC) ha (T.no_eq hC).symm
  obtain ⟨re2, h2, hw, S, key, K, ht, e1, e2, e3, e4, e5⟩ := F.kept pool hk
  have u : C.Under b.transcript := re2.under.cons r
  have h3 : C.at b.transcript = 3 := by rw [re2.under.at_cons, h2]
  have rp : C.rep b.transcript 3 = r := by have := re2.under.rep_cons r; rwa [h2] at this
  have hts : C.ts b.transcript = ts := by rw [Crowd.ts, rp, hr]
  have wv : C.Wave b.transcript := ⟨by simp [ht], h3.ge⟩
  have tries : C.Tries b.transcript := fun _ => hts ▸ ⟨o.1, o.2.1, fun τ h e => o.2.2.1 τ h (by
    rw [(e4 τ).resolve_left (o.2.2.1 τ h), Crowd.pool]; simp only [e, Option.map_none])⟩
  refine ⟨u, h3, rp, S, key, K, ht, ?_⟩
  let s₀ := s.did g b (.spend key (g (.a key.rho)) (C.msg b.transcript))
  have T₀ : s₀.Tidy g cs := T.same rfl rfl rfl rfl rfl (List.subset_cons_self ..)
  have l : RunAfter cs a (OnlineRun.left a pool ts) := ⟨rfl, rfl, .refl _, fun _ _ => id, fun _ => ⟨_, rfl⟩⟩
  have T₁ := T₀.put (c := c) h l hC ((T₀.fine (T.at_no hC) ha (T.no_eq hC).symm).put h l hC
    (F.owns rfl rfl (iff_of_true (.inr ⟨_, rfl⟩) (.inr ⟨_, hk⟩))) F.under.2.2
    (fun k hk => by simp [OnlineRun.left, hw] at hk) fun p e => by
      obtain rfl := Option.some.inj (Option.some.inj e)
      refine ⟨re2.mono fun _ => id, h2, hw, S, key, K, ht, e1, e2, e3, fun τ => ?_, fun b hb x y w τ hτ => ?_⟩
      · dsimp only; split_ifs
        exacts [.inl rfl, e4 τ]
      · dsimp only; rw [e5 b hb x y w τ hτ, ite_self])
  have hl : OnlineRun.left a pool ts ∈ (s₀.put c (OnlineRun.left a pool ts)).runs := List.mem_of_getElem? (put_get (s := s₀) h _)
  refine T₁.add (b := b) (n := s.spent a ts) hC ⟨⟨u, re2.seat, tries⟩, F.owns rfl rfl (iff_of_true (.inl wv) (.inr ⟨_, hk⟩)), nofun, nofun,
    fun S' key' K' ht' _ => ?_, fun _ => ⟨_, List.mem_append_left _ hl, rfl, rfl, _, rfl⟩⟩ (fun x hx e e' C' hC' => ?_) ⟨?_, o.2.2.2⟩
    fun x hx p hp e e' _ τ hτ => ?_
  · obtain rfl : key = key' := by rw [ht] at ht'; cases ht'; rfl
    have : b.transcript.upto (C.len + 3) = b.transcript := by rw [← h3]; exact Crowd.upto_at u
    rw [this]; exact List.mem_cons_self
  · obtain rfl : C = C' := Option.some.inj (hC.symm.trans (e' ▸ hC'))
    refine ⟨.inr wv, fun w _ τ h1 h2' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact o.2.2.1 τ (hts ▸ h2') (e5 x hx e e' w τ h1)
    · have : 3 ≤ C.at a.transcript := w.2; omega
  · show s.attemptsSpent + spends cs b ≤ s.attemptsSpent + _
    simp only [spends, show cs[b.own.1]? = some C from hC, Option.elim, wv, and_true]
    rw [hts, ← F.under.1.t]
  · have n := e'.symm.trans (T.no_eq hC).symm
    have := ((T₁.fine (T.at_no hC) hx n).kept p hp).2.1
    obtain rfl := T₁.run_eq (T.at_no hC) hx hl e.symm n (T.no_eq hC).symm
      (.inl ⟨fun w => by have := w.2; omega, fun w => by have : 3 ≤ C.at a.transcript := w.2; omega⟩)
    obtain rfl := Option.some.inj (Option.some.inj hp)
    exact if_pos (hts ▸ hτ)
theorem wave (hG : G.Ok) (h : s.runs[c]? = some a) {pool ts msg} (hk : a.result = some (some pool)) (o : s.Opens a pool ts) :
    ((s.waved c a pool ts msg).ends g s.runs.length (OnlineRun.wave a ts msg)
      ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)).2.Tidy g cs := by
  have ha := List.mem_of_getElem? h
  obtain ⟨C, hC, F⟩ := T.runs a ha
  obtain ⟨e, re, h3, hts, hm⟩ := (truth G g s cs hG T a ha C hC).2 pool ts msg hk o.1 o.2.1 o.2.2.1
  obtain ⟨-, -, -, S, key, K, ht, T'⟩ := T.opened h hC (r := { request := (ts, msg) }) hk o rfl
  rw [e]
  refine ends (a := OnlineRun.wave a ts msg) ?_ (waved_get ..) hC (re.mono fun _ => id) rfl nofun
  rw [State.called, (Crowd.spend_of (d := (OnlineRun.wave a ts msg).transcript) ht h3).1]
  exact T'
theorem enter {e : Entry G} (hC : cs[e.runNo]? = some C) (u : C.Under e.transcript) (h0 : C.at e.transcript = 0)
    (seat : e.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) (of : e.keyNo = C.of) (told : e.revealed = C.told)
    (out : fill e.transcript.task e.party ((s.share e.transcript.task e.party).getD 0) e.out = C.E e.party)
    (fresh : ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) (v : Vals) : e.flow = C.flow g e.party e.transcript ∧
      ((s.add (e.run s v)).ends g s.runs.length (e.run s v) e.flow).2.Tidy g cs := by
  have nw : ¬ C.Wave e.transcript := fun w => by have := w.2; omega
  have fl : e.flow = C.flow g e.party e.transcript := by
    obtain ⟨no, -, h1, h4, -⟩ := T.crowds.2 _ C hC
    unfold Entry.flow; rw [u.t, ← no, of, told]
    rcases ht : C.t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · rw [Crowd.flow_make ht, h0, ← u.pre.reply (k := 1) (by omega), ht]; rfl
    · rw [Crowd.flow_batch ht, h0, ← u.pre.reply (k := 4) (by have := h4 (by rw [ht]; rfl); omega), ht]; rfl
    · rw [Crowd.flow_hand ht, h0, ht]; rfl
  have re {s' : State G} : s'.Reached C e.party e.transcript := ⟨u, seat, (absurd · nw), by omega, fun _ _ _ h => by omega, fun w => nw w.1⟩
  have T' : (s.add (e.run s v)).Tidy g cs := T.add (b := e.run s v) (n := s.attemptsSpent) hC
    ⟨⟨u, seat, (absurd · nw)⟩, ⟨v, by
      rw [Crowd.owns, if_neg (show ¬ C.Past (e.run s v) from fun p => p.elim nw nofun)]; exact congrArg (fun o => o + Pi.single .wideMask v) out⟩, nofun, nofun, fun _ _ _ _ => (absurd · nw), (absurd · nw)⟩
    (fun a ha e1 e2 => absurd e2 (fresh a ha e1)) ⟨by
      simp only [spends, show cs[(e.run s v).own.1]? = some C from hC, Option.elim,
        show ¬ C.Wave (e.run s v).transcript from nw, and_false, if_false, add_zero, le_refl], T.met.2⟩
    fun _ _ _ _ _ _ => (absurd · nw)
  refine ⟨fl, ?_⟩
  rw [fl]
  exact ends (a := e.run s v) (foldl_did (a := e.run s v) hC _ _ (fun _ => id) T' (List.mem_of_getElem? (add_get ..)) re)
    (add_get ..) hC re rfl nofun
theorem append (rid : C.base.sid ∉ cs.map (·.base.sid)) (h : C.no = cs.length ∧ C.t.Ok ∧ 1 ≤ C.base.past.length ∧
    (C.t.receivers = ∅ → 4 ≤ C.base.past.length) ∧ ∀ τ, (C.told τ).isSome → τ < C.t.attempts) : s.Tidy g (cs ++ [C]) := by
  have up {n : ℕ} {C' : Crowd G} (h : cs[n]? = some C') : (cs ++ [C])[n]? = some C' := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  have same {a : OnlineRun G} (ha : a ∈ s.runs) : (cs ++ [C])[a.own.1]? = cs[a.own.1]? := by
    obtain ⟨C', hC', -⟩ := T.runs a ha; rw [up hC', hC']
  refine ⟨⟨?_, fun n C' hn => ?_⟩, fun a ha => (T.runs a ha).imp fun _ h => ⟨up h.1, h.2⟩,
    T.apart.imp_of_mem fun ha _ r => by rw [same ha]; exact r,
    fun τ hτ => let ⟨a, ha, C', hC', x⟩ := T.tags τ hτ; ⟨a, ha, C', up hC', x⟩,
    fun τ hτ => let ⟨a, ha, C', hC', x⟩ := T.recs τ hτ; ⟨a, ha, C', up hC', x⟩,
    fun τ hτ => let ⟨C', hC', x⟩ := T.reports τ hτ; ⟨C', List.mem_append_left _ hC', x⟩, ?_, T.met.2⟩
  · rw [List.map_append]
    exact List.nodup_append.2 ⟨T.crowds.1, List.nodup_singleton _, fun x hx y hy e => rid (by
      rw [e, List.mem_singleton.1 hy] at hx; exact hx)⟩
  · rcases Nat.lt_or_ge n cs.length with lt | ge
    · rw [List.getElem?_append_left lt] at hn; exact T.crowds.2 n C' hn
    · rw [List.getElem?_append_right ge, List.getElem?_singleton] at hn
      split_ifs at hn with z; cases hn
      exact ⟨by omega, h.2⟩
  · rw [List.map_congr_left (g := spends cs) fun a ha => by unfold spends; rw [same ha]]; exact T.met.1
end State.Tidy
end MoulinHelped.Adaptive
