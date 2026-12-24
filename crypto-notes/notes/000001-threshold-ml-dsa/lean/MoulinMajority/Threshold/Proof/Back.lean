import MoulinMajority.Threshold.Converse
import MoulinMajority.Threshold.Proof.Lineage.Back
import MoulinMajority.Threshold.Proof.Top
open Common.Threshold MoulinMajority.Approvals MoulinMajority.ByteMove.Tie MoulinMajority.Lineage
noncomputable section
namespace MoulinMajority.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch MoulinMajority.ByteMove.Tie
open MoulinMajority.Approvals (Does pubs Flew)
open MoulinMajority.Lineage (Wet)
open MoulinMajority.Linking.Keep (rid_cons)
open Common.Hop (fixed_bind fixed_map)
variable {G : Setup} {α : Type} {o : Oracles} {z z' : GameState G}

def Can (o : Oracles) (i : Party G) (p : Prog (Ask G) Ask.Ans α) (z : GameState G) (r : α) (z' : GameState G) : Prop :=
  (r, z') ∈ (fixed o (p.serve (res (some i)) z)).support
theorem can_pure {i} (a : α) : Can o i (pure a) z a z := (PMF.mem_support_pure_iff _ _).2 rfl
theorem can_look {i} {k : View G → Prog (Ask G) Ask.Ans α} {r} (h : Can o i (k (viewOf z)) z r z') : Can o i (call Ask.look >>= k) z r z' := by
  unfold Can; rw [serve_ask, res_look]; exact h
theorem can_do {i x y z₁} {k : Response G → Prog (Ask G) Ask.Ans α} {r} (d : Acts o i x z y z₁) (h : Can o i (k y) z₁ r z') :
    Can o i (call (Ask.act x) >>= k) z r z' := by
  unfold Can; rw [serve_ask, fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨(y, z₁), ?_, h⟩
  cases x <;> (show _ ∈ (fixed o ((call _).serve core z)).support; rw [serve_call]; exact d)
theorem reach_step {c : Config (scheme G)} {i n x r} (h : Reaches o c) (hon : ¬ c.log.Corrupt i) (fresh : x.isLeft → ∀ t, ¬ c.log.Started i n t)
    (can : Can o i (step (c.state i) n x) c.shared r z') :
    Reaches o ⟨c.log.add (.step i n x r.1.1 r.1.2), update c.state i r.2, z'⟩ := by
  refine .step (x := .step i n x) (y := some r.1) h ?_
  rw [answer_eq, front, if_pos ⟨hon, fresh⟩, serve_map', via_serve', fixed_map, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, z'), can, rfl⟩
theorem Reaches.inv (hG : G.Ok) {c : Config (scheme G)} (h : Reaches o c) : Inv c.log c.state c.shared := by
  induction h with
  | first => exact inv_first
  | step _ d ih => exact answer_keeps hG o _ _ ih _ d
theorem fresh_label (w : Log (scheme G)) (m : Machine G) (i) : ∃ n, (∀ t, ¬ w.Started i n t) ∧ ∀ x, (n, x) ∉ m := by
  obtain ⟨n, u⟩ := Infinite.exists_notMem_finset ((w.events.map fun e : Event (scheme G) => match e with | .step _ n .. => n | _ => 0) ++ m.map Prod.fst).toFinset
  simp only [List.mem_toFinset, List.mem_append, not_or] at u
  exact ⟨n, fun t ⟨_, _, v⟩ => u.1 (List.mem_map.2 ⟨_, v, rfl⟩), fun x v => u.2 (List.mem_map.2 ⟨_, v, rfl⟩)⟩
theorem lookup_other {m : Machine G} {n n' x y} (h : m.lookup n' = some y) (ne : n' ≠ n) : List.lookup n' ((n, x) :: m) = some y := by
  rw [List.lookup_cons, show (n' == n) = false by simpa using ne, h]

structure Full (w : Log (scheme G)) (st : Party G → Machine G) (z : GameState G) : Prop where
  wet : Wet z.2
  waits : ∀ (c : ℕ) a, z.1.runs[c]? = some a → a.wait.isSome → ∃ n, (st a.party).lookup n = some (.early c a.transcript)
  placed : ∀ (c : ℕ) j d, (late z)[c]? = some (j, d) → (∃ n d' b, (st j).lookup n = some (.late c d' b)) ∧
    (ByteMove.Tie.Plain d → ∃ n d', (n, .late c d' true) ∈ st j)
  single : ∀ i n n' c c' d d', (n, .late c d true) ∈ st i → (n', .late c' d' true) ∈ st i → d.sid = d'.sid → c = c'
  fair : ∀ i n h c aux, w.Started i n (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty
theorem Full.next {w st} (F : Full w st z) {i n x y l} {m' : Machine G} (wet : Wet z'.2) (sub : st i ⊆ m')
    (old : ∀ n' u, (st i).lookup n' = some u → m'.lookup n' = some u ∨ n' = n ∧ ∃ c d, u = .early c d)
    (waits : ∀ (c : ℕ) a, z'.1.runs[c]? = some a → a.wait.isSome → a.party = i ∧ m'.lookup n = some (.early c a.transcript) ∨
      z.1.runs[c]? = some a ∧ (a.party = i → ∀ u, (st i).lookup n = some u → m'.lookup n = some u ∨ u ≠ .early c a.transcript))
    (placed : ∀ (c : ℕ) j d, (late z')[c]? = some (j, d) → (∃ d₀, (late z)[c]? = some (j, d₀) ∧ (ByteMove.Tie.Plain d → ByteMove.Tie.Plain d₀)) ∨
      j = i ∧ ∃ d' b, m'.lookup n = some (.late c d' b) ∧ (ByteMove.Tie.Plain d → b = true))
    (single : ∀ n₁ c d, (n₁, .late c d true) ∈ m' → (n₁, .late c d true) ∈ st i ∨
      ∀ n₂ c' d', (n₂, .late c' d' true) ∈ m' → d.sid = d'.sid → c = c')
    (fair : ∀ h c aux, x = .inl (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty) :
    Full (w.add (.step i n x y l)) (update st i m') z' := by
  refine ⟨wet, fun c a h u => ?_, fun c j d h => ?_, fun j n₁ n₂ c c' d d' u v e => ?_, fun j n' h c aux ⟨_, _, m⟩ => ?_⟩
  · rcases waits c a h u with ⟨e, v⟩ | ⟨v, k⟩
    · exact ⟨n, by rw [e, update_self]; exact v⟩
    obtain ⟨n', s⟩ := F.waits c a v u
    by_cases e : a.party = i
    swap; · exact ⟨n', by rw [update_of_ne e]; exact s⟩
    rw [e] at s; rw [e, update_self]
    rcases old _ _ s with t | ⟨rfl, -⟩
    exacts [⟨_, t⟩, ⟨_, (k e _ s).resolve_right (· rfl)⟩]
  · rcases placed c j d h with ⟨d₀, v, pl⟩ | ⟨rfl, d', b, v, pl⟩
    swap; · rw [update_self]; exact ⟨⟨n, d', b, v⟩, fun u => ⟨n, d', pl u ▸ lookup_mem v⟩⟩
    obtain ⟨⟨n', d', b, s⟩, t⟩ := F.placed c j d₀ v
    by_cases e : j = i
    swap; · rw [update_of_ne e]; exact ⟨⟨n', d', b, s⟩, fun u => t (pl u)⟩
    subst e; rw [update_self]
    exact ⟨⟨n', d', b, (old _ _ s).resolve_right fun ⟨_, _, _, u⟩ => nomatch u⟩, fun u => let ⟨n, d, m⟩ := t (pl u); ⟨n, d, sub m⟩⟩
  · by_cases k : j = i
    swap; · rw [update_of_ne k] at u v; exact F.single _ _ _ _ _ _ _ u v e
    subst k; rw [update_self] at u v
    rcases single _ _ _ u with a | a
    swap; · exact a _ _ _ v e
    rcases single _ _ _ v with b | b
    exacts [F.single _ _ _ _ _ _ _ a b e, (b _ _ _ u e.symm).symm]
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact fair _ _ _ rfl
    · exact F.fair j n' h c aux ⟨_, _, m⟩
theorem get_set {A : Type} {l : List A} {e c : ℕ} {a b} (h : (l.set e a)[c]? = some b) : c = e ∧ b = a ∨ c ≠ e ∧ l[c]? = some b := by
  by_cases k : e = c
  · subst k; rw [List.getElem?_set_self (by simpa using get_lt h)] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne k] at h; exact .inr ⟨Ne.symm k, h⟩
theorem get_last {A : Type} {l : List A} {c : ℕ} {a b} (h : (l ++ [a])[c]? = some b) : c = l.length ∧ b = a ∨ l[c]? = some b := by
  by_cases k : c < l.length
  · rw [List.getElem?_append_left k] at h; exact .inr h
  · have := get_lt h
    obtain rfl : c = l.length := by simp at this; omega
    simp at h; exact .inl ⟨rfl, h.symm⟩
theorem early_at {c : ℕ} {a} (h : z.1.runs[c]? = some a) : (early z)[c]? = some (a.party, a.transcript) := by simp [early, h]

theorem follows (hG : G.Ok) {c : Config (scheme G)} (h : Reaches o c) (F : Full c.log c.state c.shared) {x y} (q : Unnamed x)
    (d : Does o x c.shared y z') : ∃ c', Reaches o c' ∧ c'.shared = z' ∧ Full c'.log c'.state z' := by
  have J := h.inv hG
  have stay (e : z' = c.shared) : ∃ c', Reaches o c' ∧ c'.shared = z' ∧ Full c'.log c'.state z' := ⟨c, h, e.symm, e ▸ F⟩
  have hon {j} (u : j ∉ G.corrupt) : ¬ c.log.Corrupt j := fun v => u ((J.bad j).1 v)
  have kept {z' : GameState G} (e : late z' = late c.shared) (i) (n : ℕ) (m' : Machine G) (k : ℕ) (j d) (u : (late z')[k]? = some (j, d)) :
      (∃ d₀, (late c.shared)[k]? = some (j, d₀) ∧ (ByteMove.Tie.Plain d → ByteMove.Tie.Plain d₀)) ∨
        j = i ∧ ∃ d' b, List.lookup n m' = some (Run.late k d' b) ∧ (ByteMove.Tie.Plain d → b = true) := .inl ⟨d, e ▸ u, id⟩
  obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o x (by rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> exact q) J.core d
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | e | _ | (_ | ⟨e, r, p⟩ | ⟨e, ts, msg⟩ | _)
  · by_cases f : Flew y
    swap; · exact stay (start_idle d f)
    obtain ⟨e₂, mv⟩ := mv
    obtain ⟨-, e₁, ok, hj⟩ := mv.resolve_left fun u => u.1 f
    obtain ⟨n, fr, new⟩ := fresh_label c.log (c.state j) j
    have can : Can o j (step (c.state j) n (.inl (commandOf t))) c.shared
        (((y, none), []), (n, .early c.shared.1.runs.length ⟨t, []⟩) :: c.state j) z' := by
      rw [show step (c.state j) n (.inl (commandOf t)) = begin (c.state j) n t by cases t <;> exact if_pos rfl]
      refine can_look (can_do (x := .start t) d ?_)
      rw [if_pos (sent_iff.2 f)]; exact can_pure _
    refine ⟨_, reach_step h (hon (mem_sdiff.1 hj).2) (fun _ => fr) can, rfl, F.next (e₂ ▸ F.wet) (List.subset_cons_self _ _)
      (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v))) (fun k a u _ => ?_) (kept (late_same e₂) _ _ _)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun h' c' aux u => ?_⟩
    · have old (v : c.shared.1.runs[k]? = some a) : c.shared.1.runs[k]? = some a ∧ (a.party = j → ∀ u, (c.state j).lookup n = some u →
          List.lookup n ((n, Run.early c.shared.1.runs.length ⟨t, []⟩) :: c.state j) = some u ∨ u ≠ .early k a.transcript) :=
        ⟨v, fun _ _ v => (new _ (lookup_mem v)).elim⟩
      rcases start_runs d with v | ⟨b, v⟩
      · exact .inr (old (v ▸ u))
      rcases get_last (v ▸ u) with ⟨rfl, rfl⟩ | u'
      swap; · exact .inr (old u')
      have := early_at u
      rw [e₁, show c.shared.1.runs.length = (early c.shared).length by simp [early], List.getElem?_concat_length] at this
      obtain ⟨u₁, u₂⟩ := Prod.mk.inj (Option.some.inj this)
      exact .inl ⟨u₁.symm, by simp [← u₂]⟩
    · cases t <;> cases u
      exact ⟨_, rfl, ok.2.2.2.2.2⟩
  · by_cases wt : ∀ a ∈ c.shared.1.runs[e]?, a.wait = none
    · exact stay (reply_idle d wt)
    push Not at wt
    obtain ⟨a, ha, wt⟩ := wt
    replace wt := Option.isSome_iff_ne_none.2 wt
    obtain ⟨n, lk⟩ := F.waits e a ha wt
    obtain ⟨E, ok, hj⟩ := J.core.sane.early a (List.mem_of_getElem? ha)
    obtain ⟨a', er, fl⟩ := reply_runs d E ha wt
    have can : Can o a.party (step (c.state a.party) n (.inr (.reply r p))) c.shared (((y, none), []),
        (n, if (late c.shared).length < (late z').length then .late (late c.shared).length (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit true
          else if sent y then .early e ⟨a.transcript.task, r :: a.transcript.past⟩ else .over) :: c.state a.party) z' := by
      rw [show step (c.state a.party) n (.inr (.reply r p)) = hear (c.state a.party) n r p from if_pos q, hear, lk, ← steps_length, ← steps_length]
      exact can_look (can_do (x := .reply e r p) d (can_look (can_pure _)))
    refine ⟨_, reach_step h (hon (mem_sdiff.1 hj).2) (fun u => Bool.noConfusion u) can, rfl, F.next (wet_reply d q J.core.sane.plain.1 F.wet)
      (List.subset_cons_self _ _) (fun n' u v => ?_) (fun k b u w' => ?_) (fun k j d' u => ?_) (fun n₁ k d' u => ?_) fun _ _ _ u => nomatch u⟩
    · by_cases k : n' = n
      exacts [.inr ⟨k, _, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩, .inl (lookup_other v k)]
    · rcases get_set (er ▸ u) with ⟨rfl, rfl⟩ | ⟨ne, u'⟩
      swap; · exact .inr ⟨u', fun _ _ v => .inr fun s => ne (Run.early.inj (Option.some.inj ((s ▸ v).symm.trans lk))).1⟩
      obtain ⟨f, e₂⟩ := fl w'
      obtain ⟨j, d₁, a₁, e₁, -⟩ := mv.resolve_left fun v => v.1 f
      cases (early_at ha).symm.trans a₁
      have := early_at u
      rw [e₁, List.getElem?_set_self (get_lt a₁)] at this
      obtain ⟨u₁, u₂⟩ := Prod.mk.inj (Option.some.inj this)
      exact .inl ⟨u₁.symm, by simp [late_same e₂, sent_iff.2 f, ← u₂]⟩
    · rcases mv with v | ⟨j₁, d₁, a₁, -, v | ⟨-, -, v, -⟩⟩
      · exact kept (late_same v.2.2) _ _ _ _ _ _ u
      · exact kept (late_same v.1) _ _ _ _ _ _ u
      cases (early_at ha).symm.trans a₁
      rcases get_last (v ▸ u) with ⟨rfl, s⟩ | u'
      · cases s; exact .inr ⟨rfl, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit, true, by simp [v], fun _ => rfl⟩
      · exact .inl ⟨_, u', id⟩
    · refine (List.mem_cons.1 u).symm.imp_right fun v n₂ k' d₂ m s => ?_
      rcases List.mem_cons.1 m with v' | m
      · cases v.trans v'.symm; rfl
      split_ifs at v <;> cases v
      obtain ⟨⟨d₃, at₃, -, r₃⟩, -⟩ := J.second _ _ _ _ _ m
      obtain ⟨b, mb, eb⟩ := List.mem_map.1 (List.mem_of_getElem? at₃)
      obtain ⟨-, -, -, I, hI, e', a₁, v₁, v₂, v₃⟩ := J.core.sane.late b mb
      obtain ⟨u₁, u₂⟩ := Prod.mk.inj eb
      rename_i lt
      obtain ⟨j₁, d₁, a₂, e₁, v⟩ := mv.resolve_left fun v => by rw [late_same v.2.2] at lt; exact lt_irrefl _ lt
      cases (early_at ha).symm.trans a₂
      obtain ⟨-, -, v, -⟩ := v.resolve_left fun v => by rw [late_same v.1] at lt; exact lt_irrefl _ lt
      obtain ⟨b', mb', eb'⟩ := List.mem_map.1 (show (a.party, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit) ∈ late z' by rw [v]; simp)
      obtain ⟨w₁, w₂⟩ := Prod.mk.inj eb'
      have seat := (mem_sdiff.1 (core.sane.late b' mb').2.2.1).1
      rw [w₁, w₂] at seat
      have ha' : z'.1.runs[e]? = some a' := by rw [er, List.getElem?_set_self (get_lt ha)]
      have := early_at ha'
      rw [e₁, List.getElem?_set_self (get_lt a₂)] at this
      obtain ⟨x₁, x₂⟩ := Prod.mk.inj (Option.some.inj this)
      obtain ⟨I₀, h₀⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I := by
        unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (List.cons_ne_nil r a.transcript.past)]; exact ⟨_, rfl⟩
      obtain ⟨I₁, h₁, eI⟩ := rid_after h₀ seat
      cases (Option.mem_def.1 h₁).symm.trans (s.trans (r₃.symm.trans (u₂ ▸ hI)))
      cases (eI.trans (x₁ ▸ core.sane.own e a' ha' I₀ (x₂ ▸ h₀))).symm.trans (u₁ ▸ v₁)
      cases ha.symm.trans v₂
      rw [v₃] at wt; cases wt
  · obtain ⟨u, -⟩ | ⟨a, ha, u⟩ := stop_runs d
    · exact stay u
    rcases wt : a.wait with _ | k
    · exact stay (by rw [u, ← wt, set_same ha])
    obtain ⟨n, lk⟩ := F.waits e a ha (by rw [wt]; rfl)
    have can : Can o a.party (step (c.state a.party) n (.inr .stop)) c.shared (((y, none), []), (n, .over) :: c.state a.party) z' := by
      simp only [step, lk]
      exact can_do (x := .stop e) d (can_pure _)
    refine ⟨_, reach_step h (hon (mem_sdiff.1 (J.core.sane.early a (List.mem_of_getElem? ha)).2.2).2) (fun u => Bool.noConfusion u) can, rfl,
      F.next (mv.2 ▸ F.wet) (List.subset_cons_self _ _) (fun n' u v => ?_) (fun k b v w' => ?_) (kept (late_same mv.2) _ _ _)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun _ _ _ u => nomatch u⟩
    · by_cases k : n' = n
      exacts [.inr ⟨k, _, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩, .inl (lookup_other v k)]
    · rw [u] at v
      rcases get_set v with ⟨-, rfl⟩ | ⟨ne, u'⟩
      · cases w'
      · exact .inr ⟨u', fun _ _ v => .inr fun s => ne (Run.early.inj (Option.some.inj ((s ▸ v).symm.trans lk))).1⟩
  · exact stay mv
  · exact stay mv
  · obtain u | ⟨j, d₀, a₀, e₁, -⟩ := mv.2
    · exact stay u.2
    obtain ⟨⟨n, d', b, lk⟩, -⟩ := F.placed e j d₀ a₀
    obtain ⟨a, ma, ea⟩ := List.mem_map.1 (List.mem_of_getElem? a₀)
    obtain ⟨k, l, can⟩ : ∃ k l, Can o j (step (c.state j) n (.inr (.reply r p))) c.shared (((y, k), l), c.state j) z' := by
      rw [show step (c.state j) n (.inr (.reply r p)) = hear (c.state j) n r p from if_pos q, hear, lk]
      exact ⟨_, _, can_look (can_do (x := .next e r p) d (can_look (can_pure _)))⟩
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine ⟨_, reach_step h (hon ((show a.party = j from congrArg Prod.fst ea) ▸ (mem_sdiff.1 (J.core.sane.late a ma).2.2.1).2))
      (fun u => Bool.noConfusion u) can, rfl,
      F.next (wet_next d q F.wet) (List.Subset.refl _) (fun _ _ => .inl) (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ => .inl⟩)
      (fun k j' d' u => .inl ?_) (fun _ _ _ => .inl) fun _ _ _ u => nomatch u⟩
    rcases get_set (e₁ ▸ u) with ⟨rfl, s⟩ | ⟨-, u'⟩
    · cases s; exact ⟨d₀, a₀, fun pl x m => pl x (List.mem_cons_of_mem _ m)⟩
    · exact ⟨_, u', id⟩
  · obtain u | ⟨f, j, d₀, a₀, bt, e₁, -⟩ := mv.2.2
    · exact stay u.2
    obtain ⟨ne, a, ha, pool, hp⟩ := wave_ready d f
    have ma := List.mem_of_getElem? ha
    obtain ⟨rfl, rfl⟩ : a.party = j ∧ a.transcript = d₀ := by simpa [late, Option.mem_def.1 ha] using a₀
    obtain ⟨n₀, d₁, mem⟩ := (F.placed e _ _ a₀).2 ((F.wet a ma).resolve_right fun v => v.1 pool hp)
    obtain ⟨⟨d₂, a₂, t₂, r₂⟩, -⟩ := J.second _ _ _ _ _ mem
    cases a₀.symm.trans a₂
    obtain ⟨sid, hs⟩ := late_rid J.core a₀
    obtain ⟨S, key, K, ht⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
      rcases ht : a.transcript.task with _ | ⟨S, key, K⟩ | _ <;> simp only [ht] at bt
      · cases bt
      · exact ⟨_, _, _, rfl⟩
      · cases bt
    obtain ⟨n, fr, new⟩ := fresh_label c.log (c.state a.party) a.party
    let ρ : Request (types G) := ⟨holding G key, S, msg, .attempts sid ts⟩
    obtain ⟨⟨n₁, u⟩, fd⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, mem,
      decide_eq_true (show Serves ρ sid (.late e d₁ true) from ⟨r₂ ▸ hs, key, K, t₂ ▸ ht, rfl⟩)⟩ :
        ((c.state a.party).find? fun x => decide (Serves ρ sid x.2)).isSome)
    have sv := of_decide_eq_true (List.find?_some (p := fun x : ℕ × Run G => decide (Serves ρ sid x.2)) fd)
    obtain ⟨e', d₃, rfl⟩ : ∃ e' d₃, u = .late e' d₃ true := by
      rcases u with _ | ⟨_, _, _ | _⟩ | _
      exacts [sv.elim, sv.elim, ⟨_, _, rfl⟩, sv.elim]
    cases F.single _ _ _ _ _ _ _ (List.mem_of_find?_eq_some fd) mem (sv.1.trans (hs.symm.trans r₂))
    have can : Can o a.party (step (c.state a.party) n (.inl (.sign ρ))) c.shared
        (((y, none), []), (n, .late (late c.shared).length d₃ false) :: c.state a.party) z' := by
      rw [show step (c.state a.party) n (.inl (.sign ρ)) = sign (c.state a.party) n ρ sid ts from rfl, sign, fd, ← steps_length]
      refine can_look (can_do (x := .sign e ts msg) d ?_)
      rw [if_pos (sent_iff.2 f)]; exact can_pure _
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine ⟨_, reach_step h (hon (mem_sdiff.1 (J.core.sane.late a ma).2.2.1).2) (fun _ => fr) can, rfl,
      F.next (wet_wave d F.wet) (List.subset_cons_self _ _) (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v)))
      (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ v => (new _ (lookup_mem v)).elim⟩) (fun k j' d' u => ?_)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun _ _ _ u => nomatch u⟩
    rcases get_last (e₁ ▸ u) with ⟨rfl, s⟩ | u'
    · cases s; exact .inr ⟨rfl, d₃, false, by simp, fun pl => (ne (pl _ List.mem_cons_self)).elim⟩
    · exact .inl ⟨_, u', id⟩
  · exact stay mv
theorem fit_of (hG : G.Ok) {w st} (J : Inv w st z) {h : Holding (types G)} {ρ} (e : h.com = committee G ρ) (ne : (G.members ρ).Nonempty) :
    (model G).Fit w h := by
  have a := (hG.2 ρ).2.1
  have b := ((hG.2 ρ).2.2.resolve_left ne.ne_empty).1
  have c := card_le_card (show {c ∈ h.com.parties | ¬ (model G).Honest w h c} ⊆ G.members ρ ∩ G.corrupt from fun x m =>
    mem_inter.2 ⟨by have := (mem_filter.1 m).1; rwa [e] at this, (J.bad x).1 (by_contra fun u => (mem_filter.1 m).2 (honest_iff.2 u))⟩)
  have d : h.com.T = G.threshold ρ := by rw [e]; rfl
  unfold Setup.f at a
  exact ⟨by rw [d]; omega, by show _ ≤ (h.com.T - 1) / 2; rw [d]; omega⟩
theorem converse : Converse := fun G o z hG h => by
  obtain ⟨c, rc, e, F⟩ : ∃ c, Reaches o c ∧ c.shared = z ∧ Full c.log c.state z := by
    induction h with
    | init => exact ⟨_, .first, rfl, nofun, nofun, nofun, nofun, fun _ _ _ _ _ ⟨_, _, m⟩ => by simp at m⟩
    | step _ q d ih => obtain ⟨c, rc, rfl, F⟩ := ih; exact follows hG rc F q d
  subst e
  have J := rc.inv hG
  refine ⟨c, rc, rfl, fun x m => ?_⟩
  obtain ⟨key, -, -, line, born⟩ := J.line _ (List.mem_map_of_mem m)
  refine ⟨_, ⟨born, fun h u => ?_⟩, line⟩
  induction u with
  | first => obtain ⟨j, m, -⟩ := born.resolve_left id; exact fit_of hG J rfl ⟨j, m⟩
  | next _ a ih =>
    obtain ⟨aux, a⟩ := a
    obtain ⟨j, m, u⟩ := exists_mem_notMem_of_card_lt_card (ih.1.trans_le a)
    obtain ⟨_, -, n, s⟩ := (mem_filter.1 m).2.resolve_right fun v => u (mem_filter.2 ⟨(mem_filter.1 m).1, v⟩)
    obtain ⟨ρ, e, ne⟩ := F.fair _ _ _ _ _ s
    exact fit_of hG J e ne
end MoulinMajority.Threshold
