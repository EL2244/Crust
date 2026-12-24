-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TidyShort`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
import MoulinHelped.Adaptive.Static.Proof.Simulation.TidyMoves
open Common
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {a a' : OnlineRun G} {c : ℕ}

theorem short_congr {t : Task G} {i : Party G} {p p' : ReadyBatch} {ts : List ℕ} {m : Bytes} (key : p.key = p'.key) (A : p.A = p'.A)
    (e : p.maskedKey = p'.maskedKey) (hon : p.on ts = p'.on ts) : fastSigning t i p ts m = fastSigning t i p' ts m := by
  have : shortGv t i p ts = shortGv t i p' ts := by
    funext mu z; unfold shortGv tildes; rw [A, e, hon]
  rw [short_eq, short_eq, key, A, hon, this]
theorem did_side (s : State G) (x : Ask) : (s.did g a x).fast = s.fast := by cases x <;> rfl
theorem dids_side : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).fast = s.fast
  | [], _ => rfl
  | x :: l, s => (dids_side l _).trans (did_side s x)

namespace State.Shorts
variable (S : s.Shorts g cs)
include S
theorem keep (waits : s'.fast.waits ⊆ s.fast.waits) (marks : s'.fast.marks.map (·.1) = s.fast.marks.map (·.1))
    (old : ∀ (c : ℕ) a, s.runs[c]? = some a → ∀ C ∈ cs[a.own.1]?, C.Short a.transcript → s'.runs[c]? = some a)
    (new : ∀ a ∈ s'.runs, ∀ C ∈ cs[a.own.1]?, C.Short a.transcript → a ∈ s.runs) : s'.Shorts g cs := by
  have m (j d) : s'.Marked j d ↔ s.Marked j d := by unfold State.Marked; rw [marks]
  refine ⟨fun a ha C hC sh => ?_, fun c k h => ?_, marks ▸ S.once, fun j d h => ?_⟩
  · simpa only [m] using S.runs a (new a ha C hC sh) C hC sh
  · obtain ⟨a, ha, C, hC, f, x⟩ := S.waits c k (waits h)
    exact ⟨a, old c a ha C hC f.1, C, hC, f, fun h => (m ..).2 (x h)⟩
  · obtain ⟨a, ha, C, hC, e, had, k, f⟩ := S.marks j d ((m ..).1 h)
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    exact ⟨a, List.mem_of_getElem? (old c a hc C hC (f.1.of_pre had.pre)), C, hC, e, had, k, f⟩
theorem same (runs : s'.runs = s.runs) (side : s'.fast = s.fast) : s'.Shorts g cs :=
  S.keep (side ▸ fun _ => id) (by rw [side]) (fun _ _ h _ _ _ => runs ▸ h) fun _ h _ _ _ => runs ▸ h
theorem set (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (own : a'.own.1 = a.own.1) (n : ¬ C.Short a.transcript) (n' : ¬ C.Short a'.transcript)
    (runs : s'.runs = s.runs.set c a') (side : s'.fast = s.fast) : s'.Shorts g cs := by
  refine S.keep (side ▸ fun _ => id) (by rw [side]) (fun c' b hb C' hC' sh => ?_) fun b hb C' hC' sh => ?_
  · rw [runs, List.getElem?_set_ne, hb]
    rintro rfl
    obtain rfl := Option.some.inj (h.symm.trans hb)
    exact n (Option.some.inj (hC'.symm.trans hC) ▸ sh)
  · refine (List.mem_or_eq_of_mem_set (runs ▸ hb)).resolve_right ?_
    rintro rfl
    exact n' (Option.some.inj ((own ▸ hC' : cs[a.own.1]? = some C').symm.trans hC) ▸ sh)
theorem add (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (runs : s'.runs = s.runs ++ [a]) (side : s'.fast = s.fast) :
    s'.Shorts g cs := by
  refine S.keep (side ▸ fun _ => id) (by rw [side]) (fun c' b hb _ _ _ => ?_) fun b hb C' hC' sh => ?_
  · rw [runs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1, hb]
  · refine (List.mem_append.1 (runs ▸ hb)).resolve_right fun e => ?_
    obtain rfl := List.mem_singleton.1 e
    exact n (Option.some.inj (hC'.symm.trans hC) ▸ sh)
theorem ends (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (p : PostCommit G (Option ReadyBatch)) :
    (s.ends g c a p).2.Shorts g cs := by
  have r := called_runs g s a p
  have e : (s.called g a p).fast = s.fast := dids_side _ s
  unfold State.ends; dsimp only; split
  · rename_i f k _
    exact S.set (a' := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) h hC rfl n n (by rw [← r]; rfl) e
  · rename_i b _
    exact S.set (a' := a.ready b) h hC rfl n n (by
      show List.modify _ _ _ = _
      rw [r, List.modify_eq_set_getElem?, h]; rfl) e
  · exact S.same r e
theorem append (T : s.Tidy g cs) : s.Shorts g (cs ++ [C]) := by
  have up {n : ℕ} {C' : Crowd G} (h : cs[n]? = some C') : (cs ++ [C])[n]? = some C' := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  refine ⟨fun a ha C' hC' => ?_, fun c k h => ?_, S.once, fun j d h => ?_⟩
  · obtain ⟨C₁, h₁, -⟩ := T.runs a ha
    exact S.runs a ha C' (Option.some.inj ((up h₁).symm.trans hC') ▸ h₁)
  · obtain ⟨a, ha, C', hC', x⟩ := S.waits c k h; exact ⟨a, ha, C', up hC', x⟩
  · obtain ⟨a, ha, C', hC', x⟩ := S.marks j d h; exact ⟨a, ha, C', up hC', x⟩
theorem move (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (l : RunAfter cs a a') (runs : s'.runs = s.runs.set c a')
    (marks : ∀ j d, s.Marked j d → s'.Marked j d) (once : (s'.fast.marks.map (·.1)).Nodup)
    (run : a'.wait = none ∧ a'.result = none ∧ a'.party ∈ C.t.signers ∧ ∀ n ∈ Icc 3 5, n < C.at a'.transcript → s'.Marked a'.party (a'.transcript.upto (C.len + n)))
    (waits : ∀ c' k, (c', k) ∈ s'.fast.waits → (c', k) ∈ s.fast.waits ∧ (c' ≠ c ∨ a'.transcript = a.transcript) ∨
      c' = c ∧ C.Forms g a'.party a'.transcript k ∧ (C.at a'.transcript < 6 → s'.Marked a'.party a'.transcript))
    (new : ∀ j d, s'.Marked j d → s.Marked j d ∨ j = a'.party ∧ d = a'.transcript ∧ ∃ k, C.Forms g j d k) : s'.Shorts g cs := by
  have get : s'.runs[c]? = some a' := runs ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
  have hC' : cs[a'.own.1]? = some C := l.own ▸ hC
  refine ⟨fun b hb C' h' sh => ?_, fun c' k hk => ?_, once, fun j d hj => ?_⟩
  · rcases List.mem_or_eq_of_mem_set (runs ▸ hb) with hb | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := S.runs b hb C' h' sh
      exact ⟨h1, h2, h3, fun n hn lt => marks _ _ (h4 n hn lt)⟩
    · exact Option.some.inj (hC'.symm.trans h') ▸ run
  · rcases waits c' k hk with ⟨hk, e⟩ | ⟨rfl, f⟩
    · obtain ⟨b, hb, C', h', f, x⟩ := S.waits c' k hk
      by_cases e' : c' = c
      · subst e'
        obtain rfl := Option.some.inj (h.symm.trans hb)
        have e := e.resolve_left (· rfl)
        exact ⟨a', get, C', l.own ▸ h', by rw [e, l.seat]; exact ⟨f, fun h => marks _ _ (x h)⟩⟩
      · exact ⟨b, by rw [runs, Option.mem_def, List.getElem?_set_ne (Ne.symm e')]; exact hb, C', h', f, fun h => marks _ _ (x h)⟩
    · exact ⟨a', get, C, hC', f⟩
  · rcases new j d hj with hj | ⟨rfl, rfl, f⟩
    · obtain ⟨b, hb, C', h', e, had, f⟩ := S.marks j d hj
      obtain ⟨b', hb', l'⟩ := later_put h l b hb
      exact ⟨b', runs ▸ hb', C', l'.own ▸ h', l'.seat.trans e, l'.had h' had, f⟩
    · exact ⟨a', List.mem_of_getElem? get, C, hC', rfl, ⟨le_rfl, (Transcript.Pre.refl _).2, id⟩, f⟩
end State.Shorts

theorem briefly_keeps {S' key K} (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (ht : C.t = .batch S' key K) (sh : C.Short a.transcript)
    (T : (s.called g a (C.brief g a.party a.transcript key)).Tidy g cs) (S : s.Shorts g cs) (fresh : ¬ s.Marked a.party a.transcript) {y}
    (hy : s.Briefly g c a (C.brief g a.party a.transcript key) y) : y.2.Tidy g cs ∧ y.2.Shorts g cs ∧
      ∃ a', y.2.runs = s.runs.set c a' ∧ a'.party = a.party ∧ a'.own = a.own := by
  have r := called_runs g s a (C.brief g a.party a.transcript key)
  have e : (s.called g a (C.brief g a.party a.transcript key)).fast = s.fast := dids_side _ s
  replace S := S.same r e
  replace fresh : ¬ (s.called g a (C.brief g a.party a.transcript key)).Marked a.party a.transcript := by unfold State.Marked at fresh ⊢; rwa [e]
  unfold State.Briefly at hy
  rw [← r] at h ⊢
  generalize s.called g a (C.brief g a.party a.transcript key) = s at T S h fresh hy
  split at hy
  · rename_i f k hd
    obtain ⟨v, _, ⟨pads, notes, extra, m, hm, rfl⟩, rfl⟩ := hy
    have ha := List.mem_of_getElem? h
    have F := T.fine (T.at_no hC) ha (T.no_eq hC).symm
    obtain ⟨hw, hk, rest⟩ := S.runs a ha C hC sh
    obtain ⟨rfl, -, -, holds⟩ := Crowd.brief_fly hd
    let a' : OnlineRun G := { a with log := (C.briefSent g a.party a.transcript key, { sum := v }) :: a.log }
    have l : RunAfter cs a a' := ⟨rfl, rfl, .refl _, fun _ _ => id, id⟩
    have fm : C.Forms g a.party a.transcript k := ⟨sh, S', key, K, ht, hd⟩
    refine ⟨(T.put h l hC (F.put h l hC F.own F.under.2.2 (fun k hk => by simp [a', hw] at hk) fun p e => by simp [a', hk] at e)).same
      rfl rfl rfl rfl rfl fun _ => id, ?_, a', rfl, rfl, rfl⟩
    have mono (j d) (h : s.Marked j d) : (j, d) ∈ (m.toList.map ((a.party, a.transcript), ·) ++ s.fast.marks).map (·.1) := by
      rw [List.map_append]; exact List.mem_append_right _ h
    refine S.move h hC l rfl mono ?_ ⟨hw, hk, rest.1, fun n hn lt => mono _ _ (rest.2 n hn lt)⟩ (fun c' k' h' => ?_) fun j d hj => ?_
    · cases m with
      | none => exact S.once
      | some y => exact List.nodup_cons.2 ⟨fresh, S.once⟩
    · rcases List.mem_cons.1 h' with e | h'
      · cases e
        refine .inr ⟨rfl, fm, fun h6 => ?_⟩
        obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (hm (holds h6))
        exact List.mem_cons_self
      · exact .inl ⟨h', .inr rfl⟩
    · cases m with
      | none => exact .inl hj
      | some y => exact (List.mem_cons.1 hj).symm.imp_right fun e => by cases e; exact ⟨rfl, rfl, k, fm⟩
  · subst hy
    exact ⟨T, S, a, by obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact (List.set_getElem_self lt).symm, rfl, rfl⟩

variable (T : s.Tidy g cs) (S : s.Shorts g cs)
include T S
theorem brief_opens (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) {pool ts msg} (hk : a.result = some (some pool))
    (o : s.Opens a pool ts) (keeper : a.party ∈ a.transcript.task.signers) : let b := a.short ts msg; let s₁ := s.briefed c a pool ts msg
    ∃ S' key K, C.t = .batch S' key K ∧ C.Short b.transcript ∧ C.at b.transcript = 3 ∧ C.ts b.transcript = ts ∧ C.msg b.transcript = msg ∧
      fastSigning a.transcript.task a.party pool ts msg = C.brief g b.party b.transcript key ∧
      (s₁.called g b (C.brief g b.party b.transcript key)).Tidy g cs ∧ s₁.Shorts g cs ∧ ¬ s₁.Marked b.party b.transcript := by
  intro b s₁
  have ha := List.mem_of_getElem? h
  have F := T.fine (T.at_no hC) ha (T.no_eq hC).symm
  obtain ⟨u, h3, rp, S', key, K, ht, T'⟩ := T.opened h hC (r := { request := (ts, msg), fast := true }) hk o rfl
  obtain ⟨re2, h2, hw, S₂, key₂, K₂, ht₂, e1, e2, e3, e4, e5⟩ := F.kept pool hk
  obtain rfl : key₂ = key := by rw [ht] at ht₂; cases ht₂; rfl
  replace h3 : C.at b.transcript = 3 := h3
  replace rp : C.rep b.transcript 3 = _ := rp
  have hts : C.ts b.transcript = ts := by rw [Crowd.ts, rp]
  have hm : C.msg b.transcript = msg := by rw [Crowd.msg, rp]
  have sh : C.Short b.transcript := ⟨⟨by simp [ht], h3.ge⟩, by rw [rp]⟩
  have n : ¬ C.Short a.transcript := re2.long
  have S₀ : (s.put c (a.left pool ts)).Shorts g cs := S.set (a' := a.left pool ts) h hC rfl n n rfl rfl
  refine ⟨S', key₂, K, ht, sh, h3, hts, hm, ?_, ?_, ⟨fun x hx C' hC' sx => ?_, fun c' k hk => ?_, S.once, fun j d hj => ?_⟩, fun m => ?_⟩
  · unfold Crowd.brief
    rw [h3, hts, hm, F.under.1.t]
    exact short_congr e1 e2 e3 (funext fun τ => by
      unfold ReadyBatch.on; split_ifs with h
      exacts [by rw [(e4 τ).resolve_left (o.2.2.1 τ h)], rfl])
  · rcases C.brief_cases g b.party b.transcript key₂ with ⟨-, e, -⟩ | ⟨n, -⟩ | ⟨n, -⟩ | ⟨n, -⟩ | ⟨-, e⟩
    any_goals omega
    · rw [State.called, e]; exact T'
    · unfold Crowd.brief at e; rw [h3, short_eq] at e; cases e
  · rcases List.mem_append.1 hx with hx | hx
    · exact S₀.runs x hx C' hC' sx
    · obtain rfl := List.mem_singleton.1 hx
      obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
      exact ⟨rfl, rfl, F.under.1.t ▸ keeper, fun n hn lt => absurd (h3 ▸ lt) (mem_Icc.1 hn).1.not_gt⟩
  · obtain ⟨x, hx, rest⟩ := S₀.waits c' k hk
    exact ⟨x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, rest⟩
  · obtain ⟨x, hx, rest⟩ := S₀.marks j d hj
    exact ⟨x, List.mem_append_left _ hx, rest⟩
  · obtain ⟨x, hx, e, nx, had, sx, -⟩ := T.mark_run (T.at_no hC) S m u
    obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ o.1
    exact o.2.2.1 τ hτ (e5 x hx e (nx.trans (T.no_eq hC)) sx.1 τ (Crowd.ts_pre had.pre h3.ge ▸ hts ▸ hτ))
theorem brief_goes (h : s.runs[c]? = some a) {k} (hk : (c, k) ∈ s.fast.waits) (r : Broadcast G) (l : Party G → MoulinMajority.Vals) :
    let b := a.on r; let s₁ := s.onward c a r
    ∃ C ∈ cs[a.own.1]?, ∃ S' key K, C.t = .batch S' key K ∧ C.Short b.transcript ∧ C.Forms g a.party a.transcript k ∧ k r l = C.brief g b.party b.transcript key ∧
      (s₁.called g b (C.brief g b.party b.transcript key)).Tidy g cs ∧ s₁.Shorts g cs ∧ ¬ s₁.Marked b.party b.transcript := by
  intro b s₁
  obtain ⟨a', h', C, hC, fm, mk⟩ := S.waits c k hk
  obtain rfl := Option.some.inj (h.symm.trans h')
  have ha := List.mem_of_getElem? h
  have F := T.fine (T.at_no hC) ha (T.no_eq hC).symm
  obtain ⟨sh, S', key, K, ht, hd⟩ := id fm
  obtain ⟨hw, hp, keeper, ms⟩ := S.runs a ha C hC sh
  have p := a.transcript.pre_cons r
  have nx : C.at b.transcript = C.at a.transcript + 1 := F.under.1.at_cons r
  have h3 := sh.1.2
  have la : RunAfter cs a b := ⟨rfl, rfl, p, fun C' hC' _ => Option.some.inj (hC.symm.trans hC') ▸ sh.1, id⟩
  have T₁ : s₁.Tidy g cs := (T.put h la hC (F.put h la hC (F.owns rfl rfl (iff_of_true (.inl (sh.1.of_pre p)) (.inl sh.1)))
    (F.under.2.2.cons F.under.1 (fun _ => by omega) r) (fun k hk => by simp [b, OnlineRun.on, hw] at hk)
    fun p e => by simp [b, OnlineRun.on, hp] at e)).same rfl rfl rfl rfl rfl fun _ => id
  refine ⟨C, hC, S', key, K, ht, sh.of_pre p, fm, Crowd.brief_next F.under.1 hd r l, ?_, ?_, fun m => ?_⟩
  · have go : ∀ x : List Ask, (∀ y ∈ x, y matches .offsets ..) → ∀ s : State G, x.foldl (State.did g b) s = s := fun x => by
      induction x with
      | nil => exact fun _ _ => rfl
      | cons y x ih =>
        intro h s
        have := h y List.mem_cons_self
        rw [List.foldl_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
        cases y <;> first | rfl | cases this
    rw [State.called, go _ fun y hy => (Crowd.brief_asks y hy).resolve_right fun e => by omega]
    exact T₁
  · refine S.move h hC la rfl (fun _ _ => id) S.once ⟨hw, hp, keeper, fun n hn lt => ?_⟩ (fun c' k' h' => ?_) fun _ _ => .inl
    · have len := F.under.1.length
      show s.Marked a.party (Transcript.upto ⟨a.transcript.task, r :: a.transcript.past⟩ _)
      rw [Transcript.upto_next (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (nx ▸ lt) with lt | rfl
      · exact ms n hn lt
      · rw [Crowd.upto_at F.under.1]; exact mk (by have := (mem_Icc.1 hn).2; omega)
    · exact .inl ⟨(List.mem_filter.1 h').1, .inl (of_decide_eq_true (List.mem_filter.1 h').2)⟩
  · obtain ⟨x, hx, e, nx', had, sx, -⟩ := T.mark_run (T.at_no hC) S m (F.under.1.cons r)
    obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ (F.under.2.2 sh.1).1
    obtain rfl := T.run_eq (T.at_no hC) hx ha e nx' (T.no_eq hC).symm
      (.inr ⟨sx.1, sh.1, τ, Crowd.ts_pre (p.trans had.pre) h3 ▸ hτ, hτ⟩)
    exact Nat.not_succ_le_self _ had.1
end MoulinHelped.Adaptive
