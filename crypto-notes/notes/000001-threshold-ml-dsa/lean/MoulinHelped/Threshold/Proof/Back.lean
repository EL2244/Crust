import MoulinHelped.Threshold.Converse
import MoulinHelped.Threshold.Proof.Lineage.Back
import MoulinHelped.Threshold.Proof.Top
open Common.Threshold MoulinHelped.Approvals MoulinHelped.ByteMove.Tie MoulinHelped.Lineage
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch MoulinHelped.ByteMove.Tie
open MoulinHelped.Approvals (Does pubs Flew)
open MoulinHelped.Lineage (Wet Calm)
open MoulinHelped.Linking.Keep (rid_cons)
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
    (can : Can o i (step i (c.state i) n x) c.shared r z') :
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
  placed : ∀ (c : ℕ) j d, (late z)[c]? = some (j, d) → ((∃ n d' b, (st j).lookup n = some (.late c d' b)) ∨ ∀ a ∈ z.2.runs[c]?, a.wait = none) ∧
    (ByteMove.Tie.Plain d → ∃ n d', (n, .late c d' true) ∈ st j)
  shorts : ∀ c ∈ z.2.fast.waits.map (·.1), ∃ j d n, (late z)[c]? = some (j, d) ∧ (st j).lookup n = some (.short c)
  single : ∀ i n n' c c' d d', (n, .late c d true) ∈ st i → (n', .late c' d' true) ∈ st i → d.sid = d'.sid → c = c'
  fair : ∀ i n h c aux, w.Started i n (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty
theorem Full.next {w st} (F : Full w st z) {i n x y l} {m' : Machine G} (wet : Wet z'.2) (sub : st i ⊆ m') {new}
    (calm : Lineage.Calm new z.2 z'.2) (stay : ∀ (c : ℕ) j d, (late z)[c]? = some (j, d) → ∃ d', (late z')[c]? = some (j, d'))
    (short : ∀ c, new c → ∃ d, (late z')[c]? = some (i, d) ∧ m'.lookup n = some (.short c))
    (old : ∀ n' u, (st i).lookup n' = some u → m'.lookup n' = some u ∨ n' = n ∧ ((∃ c d, u = .early c d) ∨ ∃ c d ts m, u = .opening c d ts m))
    (waits : ∀ (c : ℕ) a, z'.1.runs[c]? = some a → a.wait.isSome → a.party = i ∧ m'.lookup n = some (.early c a.transcript) ∨
      z.1.runs[c]? = some a ∧ (a.party = i → ∀ u, (st i).lookup n = some u → m'.lookup n = some u ∨ u ≠ .early c a.transcript))
    (placed : ∀ (c : ℕ) j d, (late z')[c]? = some (j, d) → (∃ d₀, (late z)[c]? = some (j, d₀) ∧ (ByteMove.Tie.Plain d → ByteMove.Tie.Plain d₀)) ∨
      j = i ∧ (∃ d' b, m'.lookup n = some (.late c d' b) ∧ (ByteMove.Tie.Plain d → b = true)) ∨ ¬ ByteMove.Tie.Plain d ∧ ∀ a ∈ z'.2.runs[c]?, a.wait = none)
    (single : ∀ n₁ c d, (n₁, .late c d true) ∈ m' → (n₁, .late c d true) ∈ st i ∨
      ∀ n₂ c' d', (n₂, .late c' d' true) ∈ m' → d.sid = d'.sid → c = c')
    (fair : ∀ h c aux, x = .inl (.reshare h c aux) → ∃ ρ, c = committee G ρ ∧ (G.members ρ).Nonempty) :
    Full (w.add (.step i n x y l)) (update st i m') z' := by
  refine ⟨wet, fun c a h u => ?_, fun c j d h => ?_, fun c m => ?_, fun j n₁ n₂ c c' d d' u v e => ?_, fun j n' h c aux ⟨_, _, m⟩ => ?_⟩
  · rcases waits c a h u with ⟨e, v⟩ | ⟨v, k⟩
    · exact ⟨n, by rw [e, update_self]; exact v⟩
    obtain ⟨n', s⟩ := F.waits c a v u
    by_cases e : a.party = i
    swap; · exact ⟨n', by rw [update_of_ne e]; exact s⟩
    rw [e] at s; rw [e, update_self]
    rcases old _ _ s with t | ⟨rfl, -⟩
    exacts [⟨_, t⟩, ⟨_, (k e _ s).resolve_right (· rfl)⟩]
  · rcases placed c j d h with ⟨d₀, v, pl⟩ | ⟨rfl, d', b, v, pl⟩ | ⟨u, v⟩
    rotate_left
    · rw [update_self]; exact ⟨.inl ⟨n, d', b, v⟩, fun u => ⟨n, d', pl u ▸ lookup_mem v⟩⟩
    · exact ⟨.inr v, fun k => (u k).elim⟩
    obtain ⟨s, t⟩ := F.placed c j d₀ v
    have idle (s : ∀ a ∈ z.2.runs[c]?, a.wait = none) : ∀ a ∈ z'.2.runs[c]?, a.wait = none := fun a' h' =>
      have lt : c < z.2.runs.length := by simpa [late] using get_lt v
      calm.runs c _ a' (List.getElem?_eq_getElem lt) h' (s _ (List.getElem?_eq_getElem lt))
    by_cases e : j = i
    swap; · rw [update_of_ne e]; exact ⟨s.imp_right idle, fun u => t (pl u)⟩
    subst e; rw [update_self]
    exact ⟨s.imp (fun ⟨n', d', b, s⟩ => ⟨n', d', b, (old _ _ s).resolve_right fun ⟨_, u⟩ => by
      rcases u with ⟨_, _, u⟩ | ⟨_, _, _, _, u⟩ <;> cases u⟩) idle, fun u => let ⟨n, d, m⟩ := t (pl u); ⟨n, d, sub m⟩⟩
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    rcases calm.side y my with u | u
    · obtain ⟨d, v, s⟩ := short _ u; exact ⟨i, d, n, v, by rw [update_self]; exact s⟩
    obtain ⟨j, d, n', v, s⟩ := F.shorts _ u
    obtain ⟨d', v'⟩ := stay _ _ _ v
    refine ⟨j, d', n', v', ?_⟩
    by_cases e : j = i
    swap; · rw [update_of_ne e]; exact s
    subst e; rw [update_self]
    exact (old _ _ s).resolve_right fun ⟨_, u⟩ => by rcases u with ⟨_, _, u⟩ | ⟨_, _, _, _, u⟩ <;> cases u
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

theorem found {w st} (F : Full w st z) {i n e d sid} {p : Run G → Prop} (mem : (n, .late e d true) ∈ st i) (rid : d.sid = some sid)
    (hp : p (.late e d true)) (all : ∀ u, p u → ∃ e' d', u = .late e' d' true ∧ d'.sid = some sid) :
    ∃ n' d', (st i).find? (fun x => decide (p x.2)) = some (n', .late e d' true) := by
  obtain ⟨⟨n₁, u⟩, fd⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, mem, decide_eq_true hp⟩ :
    ((st i).find? fun x => decide (p x.2)).isSome)
  obtain ⟨e', d', rfl, r⟩ := all u (of_decide_eq_true (List.find?_some (p := fun x : ℕ × Run G => decide (p x.2)) fd))
  cases F.single _ _ _ _ _ _ _ (List.mem_of_find?_eq_some fd) mem (r.trans rid.symm)
  exact ⟨_, _, fd⟩
theorem follows (hG : G.Ok) {c : Config (scheme G)} (h : Reaches o c) (F : Full c.log c.state c.shared) {x y} (q : Unnamed x)
    (d : Does o x c.shared y z') : ∃ c', Reaches o c' ∧ c'.shared = z' ∧ Full c'.log c'.state z' := by
  have J := h.inv hG
  have stay (e : z' = c.shared) : ∃ c', Reaches o c' ∧ c'.shared = z' ∧ Full c'.log c'.state z' := ⟨c, h, e.symm, e ▸ F⟩
  have hon {j} (u : j ∉ G.corrupt) : ¬ c.log.Corrupt j := fun v => u ((J.bad j).1 v)
  have kept {z' : GameState G} (e : late z' = late c.shared) (i) (n : ℕ) (m' : Machine G) (k : ℕ) (j d) (u : (late z')[k]? = some (j, d)) :
      (∃ d₀, (late c.shared)[k]? = some (j, d₀) ∧ (ByteMove.Tie.Plain d → ByteMove.Tie.Plain d₀)) ∨
        j = i ∧ (∃ d' b, List.lookup n m' = some (Run.late k d' b) ∧ (ByteMove.Tie.Plain d → b = true)) ∨
          ¬ ByteMove.Tie.Plain d ∧ ∀ a ∈ z'.2.runs[k]?, a.wait = none := .inl ⟨d, e ▸ u, id⟩
  have still {z' : GameState G} (e : z'.2 = c.shared.2) : Lineage.Calm (fun _ => False) c.shared.2 z'.2 := by rw [e]; exact .refl ..
  have held {z' : GameState G} (e : late z' = late c.shared) (k : ℕ) (j d) (u : (late c.shared)[k]? = some (j, d)) :
      ∃ d', (late z')[k]? = some (j, d') := ⟨d, e ▸ u⟩
  have grown {z' : GameState G} {b} (e : late z' = late c.shared ++ [b]) (k : ℕ) (j d) (u : (late c.shared)[k]? = some (j, d)) :
      ∃ d', (late z')[k]? = some (j, d') := ⟨d, e ▸ get_append u⟩
  have moved {z' : GameState G} {e : ℕ} {j₀ d₀ d₁} (a : (late c.shared)[e]? = some (j₀, d₀)) (s : late z' = (late c.shared).set e (j₀, d₁))
      (k : ℕ) (j d) (u : (late c.shared)[k]? = some (j, d)) : ∃ d', (late z')[k]? = some (j, d') := by
    by_cases q : e = k
    · subst q; cases a.symm.trans u; exact ⟨_, by rw [s, List.getElem?_set_self (get_lt a)]⟩
    · exact ⟨d, by rw [s, List.getElem?_set_ne q, u]⟩
  obtain ⟨core, mv, nx, -⟩ := Lineage.step hG o x (by rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> exact q) J.core d
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | e | _ | (_ | ⟨e, r, p⟩ | ⟨e, ts, msg⟩ | _ | ⟨e, ts, msg, x⟩ | ⟨e, r, x⟩ | ⟨e, r⟩)
  · by_cases f : Flew y
    swap; · exact stay (start_idle d f)
    obtain ⟨e₂, mv⟩ := mv
    obtain ⟨-, e₁, ok, hj⟩ := mv.resolve_left fun u => u.1 f
    obtain ⟨n, fr, new⟩ := fresh_label c.log (c.state j) j
    have can : Can o j (step j (c.state j) n (.inl (commandOf t))) c.shared
        (((y, none), []), (n, .early c.shared.1.runs.length ⟨t, []⟩) :: c.state j) z' := by
      rw [show step j (c.state j) n (.inl (commandOf t)) = begin (c.state j) n t by cases t <;> exact if_pos rfl]
      refine can_look (can_do (x := .start t) d ?_)
      rw [if_pos (sent_iff.2 f)]; exact can_pure _
    refine ⟨_, reach_step h (hon (mem_sdiff.1 hj).2) (fun _ => fr) can, rfl, F.next (e₂ ▸ F.wet) (List.subset_cons_self _ _)
      (still e₂) (held (late_same e₂)) nofun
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
    have can : Can o a.party (step a.party (c.state a.party) n (.inr (.reply r p))) c.shared (((y, none), []),
        (n, if (late c.shared).length < (late z').length then .late (late c.shared).length (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit true
          else if sent y then .early e ⟨a.transcript.task, r :: a.transcript.past⟩ else .over) :: c.state a.party) z' := by
      rw [show step a.party (c.state a.party) n (.inr (.reply r p)) = hear (c.state a.party) n r p from if_pos q, hear, lk, ← steps_length, ← steps_length]
      exact can_look (can_do (x := .reply e r p) d (can_look (can_pure _)))
    refine ⟨_, reach_step h (hon (mem_sdiff.1 hj).2) (fun u => Bool.noConfusion u) can, rfl, F.next (wet_reply d q J.core.sane.plain.1 F.wet)
      (List.subset_cons_self _ _) (calm_reply d) (fun k j d' u => ?_) nofun (fun n' u v => ?_) (fun k b u w' => ?_) (fun k j d' u => ?_) (fun n₁ k d' u => ?_) fun _ _ _ u => nomatch u⟩
    · rcases mv with v | ⟨_, _, -, -, v | ⟨-, -, v, -⟩⟩
      exacts [held (late_same v.2.2) _ _ _ u, held (late_same v.1) _ _ _ u, grown v _ _ _ u]
    · by_cases k : n' = n
      exacts [.inr ⟨k, .inl ⟨_, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩⟩, .inl (lookup_other v k)]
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
      · cases s; exact .inr (.inl ⟨rfl, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).afterCommit, true, by simp [v], fun _ => rfl⟩)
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
    · exact stay (by rw [u, ← wt, Lineage.set_same ha])
    obtain ⟨n, lk⟩ := F.waits e a ha (by rw [wt]; rfl)
    have can : Can o a.party (step a.party (c.state a.party) n (.inr .stop)) c.shared (((y, none), []), (n, .over) :: c.state a.party) z' := by
      simp only [step, lk]
      exact can_do (x := .stop e) d (can_pure _)
    refine ⟨_, reach_step h (hon (mem_sdiff.1 (J.core.sane.early a (List.mem_of_getElem? ha)).2.2).2) (fun u => Bool.noConfusion u) can, rfl,
      F.next (mv.2 ▸ F.wet) (List.subset_cons_self _ _) (still mv.2) (held (late_same mv.2)) nofun (fun n' u v => ?_) (fun k b v w' => ?_) (kept (late_same mv.2) _ _ _)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun _ _ _ u => nomatch u⟩
    · by_cases k : n' = n
      exacts [.inr ⟨k, .inl ⟨_, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩⟩, .inl (lookup_other v k)]
    · rw [u] at v
      rcases get_set v with ⟨-, rfl⟩ | ⟨ne, u'⟩
      · cases w'
      · exact .inr ⟨u', fun _ _ v => .inr fun s => ne (Run.early.inj (Option.some.inj ((s ▸ v).symm.trans lk))).1⟩
  · exact stay mv
  · exact stay mv
  · obtain u | ⟨j, d₀, a₀, e₁, -⟩ := mv.2
    · exact stay u.2
    obtain ⟨⟨n, d', b, lk⟩ | u, -⟩ := F.placed e j d₀ a₀
    swap; · exact stay (next_idle d u)
    obtain ⟨a, ma, ea⟩ := List.mem_map.1 (List.mem_of_getElem? a₀)
    obtain ⟨k, l, can⟩ : ∃ k l, Can o j (step j (c.state j) n (.inr (.reply r p))) c.shared (((y, k), l), c.state j) z' := by
      rw [show step j (c.state j) n (.inr (.reply r p)) = hear (c.state j) n r p from if_pos q, hear, lk]
      exact ⟨_, _, can_look (can_do (x := .next e r p) d (can_look (can_pure _)))⟩
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine ⟨_, reach_step h (hon ((show a.party = j from congrArg Prod.fst ea) ▸ (mem_sdiff.1 (J.core.sane.late a ma).2.2.1).2))
      (fun u => Bool.noConfusion u) can, rfl,
      F.next (wet_next d q F.wet) (List.Subset.refl _) (calm_next d) (moved a₀ e₁) nofun (fun _ _ => .inl) (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ => .inl⟩)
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
    obtain ⟨x, d₃, nr, ex⟩ : ∃ x d₃, (∀ h c aux, x ≠ .reshare h c aux) ∧
        step a.party (c.state a.party) n (.inl x) = wave (c.state a.party) n e d₃ ts msg := by
      by_cases kp : a.party ∈ a.transcript.task.signers
      · obtain ⟨n₁, d₃, fd⟩ := found F (p := Serves ⟨holding G key, a.transcript.task.signers, msg, .attempts sid ts false⟩ sid) mem (r₂ ▸ hs)
          ⟨r₂ ▸ hs, S, key, K, t₂ ▸ ht, rfl, t₂ ▸ rfl⟩ fun u v => by
            rcases u with _ | ⟨_, _, _ | _⟩ | _ | _ | _
            exacts [v.elim, v.elim, ⟨_, _, rfl, v.1⟩, v.elim, v.elim, v.elim]
        exact ⟨.sign ⟨holding G key, a.transcript.task.signers, msg, .attempts sid ts false⟩, d₃, nofun, (if_pos kp).trans (by rw [sign, fd]; rfl)⟩
      · obtain ⟨n₁, d₃, fd⟩ := found F (p := Helps a.party sid) mem (r₂ ▸ hs) ⟨r₂ ▸ hs, t₂ ▸ kp⟩ fun u v => by
          rcases u with _ | ⟨_, _, _ | _⟩ | _ | _ | _
          exacts [v.elim, v.elim, ⟨_, _, rfl, v.1⟩, v.elim, v.elim, v.elim]
        exact ⟨.other (.assist sid ts msg), d₃, nofun, show assist _ _ _ _ _ _ = _ by rw [assist, fd]⟩
    have can : Can o a.party (step a.party (c.state a.party) n (.inl x)) c.shared
        (((y, none), []), (n, .late (late c.shared).length d₃ false) :: c.state a.party) z' := by
      rw [ex, ← steps_length]
      refine can_look (can_do (x := .sign e ts msg) d ?_)
      rw [if_pos (sent_iff.2 f)]; exact can_pure _
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine ⟨_, reach_step h (hon (mem_sdiff.1 (J.core.sane.late a ma).2.2.1).2) (fun _ => fr) can, rfl,
      F.next (wet_wave d F.wet) (List.subset_cons_self _ _) (calm_wave d) (grown e₁) nofun
      (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v)))
      (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ v => (new _ (lookup_mem v)).elim⟩) (fun k j' d' u => ?_)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun _ _ _ u => (nr _ _ _ (Sum.inl.inj u)).elim⟩
    rcases get_last (e₁ ▸ u) with ⟨rfl, s⟩ | u'
    · cases s; exact .inr (.inl ⟨rfl, d₃, false, by simp, fun pl => (ne (pl _ List.mem_cons_self)).elim⟩)
    · exact .inl ⟨_, u', id⟩
  · exact stay mv
  · obtain u | ⟨f, j, d₀, a₀, bt, e₁, -⟩ := mv.2.2
    · exact stay u.2
    obtain ⟨ne, a, ha, kp, pool, hp⟩ := brief_ready d f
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
    let ρ : Request (types G) := ⟨holding G key, a.transcript.task.signers, msg, .attempts sid ts true⟩
    obtain ⟨n₁, d₃, fd⟩ := found F (p := Serves ρ sid) mem (r₂ ▸ hs) ⟨r₂ ▸ hs, S, key, K, t₂ ▸ ht, rfl, t₂ ▸ rfl⟩ fun u v => by
      rcases u with _ | ⟨_, _, _ | _⟩ | _ | _ | _
      exacts [v.elim, v.elim, ⟨_, _, rfl, v.1⟩, v.elim, v.elim, v.elim]
    have hi := hon (mem_sdiff.1 (J.core.sane.late a ma).2.2.1).2
    have can₁ : Can o a.party (step a.party (c.state a.party) n (.inl (.sign ρ))) c.shared
        (((.quiet, none), []), (n, .opening e d₃ ts msg) :: c.state a.party) c.shared := by
      rw [show step a.party (c.state a.party) n (.inl (.sign ρ)) = sign (c.state a.party) n ρ sid ts true from if_pos kp, sign, fd]
      exact can_pure _
    have h₁ := reach_step h hi (fun _ => fr) can₁
    have F₁ := F.next (x := .inl (.sign ρ)) (y := (.quiet, none)) (l := []) F.wet (List.subset_cons_self (n, .opening e d₃ ts msg) _)
      (.refl (fun _ => False) _) (held rfl) nofun (fun n' u v => .inl (lookup_other v fun k => new _ (k ▸ lookup_mem v)))
      (fun k b v _ => .inr ⟨v, fun _ _ v => (new _ (lookup_mem v)).elim⟩) (kept rfl _ _ _)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun _ _ _ u => nomatch u
    generalize hs₁ : update c.state a.party ((n, Run.opening e d₃ ts msg) :: c.state a.party) = st₁ at h₁ F₁
    have lk : (st₁ a.party).lookup n = some (.opening e d₃ ts msg) := by rw [← hs₁, update_self]; simp
    have can : Can o a.party (step a.party (st₁ a.party) n (.inr (.pad x))) c.shared
        (((y, none), []), (n, .short (late c.shared).length) :: st₁ a.party) z' := by
      rw [show step a.party (st₁ a.party) n (.inr (.pad x)) = padded (st₁ a.party) n x from rfl, padded, lk, ← steps_length]
      refine can_look (can_do (x := .brief e ts msg x) d ?_)
      rw [if_pos (sent_iff.2 f)]; exact can_pure _
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    obtain ⟨wet, calm, idle⟩ := brief_form d F.wet
    have len : (late c.shared).length = c.shared.2.runs.length := List.length_map _
    refine ⟨_, reach_step h₁ (fun v => hi ((grown_add ..).2 _ |>.1 v)) (fun u => Bool.noConfusion u) can, rfl,
      F₁.next wet (List.subset_cons_self _ _) calm (grown e₁) (fun k u => ⟨⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩,
        by rw [u, ← len, e₁]; simp, by rw [u, len]; simp⟩)
      (fun n' u v => ?_) (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ v => .inr fun s => nomatch (s ▸ v).symm.trans lk⟩) (fun k j' d' u => ?_)
      (fun _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) fun _ _ _ u => nomatch u⟩
    · by_cases k : n' = n
      exacts [.inr ⟨k, .inr ⟨_, _, _, _, Option.some.inj ((k ▸ v).symm.trans lk)⟩⟩, .inl (lookup_other v k)]
    rcases get_last (e₁ ▸ u) with ⟨rfl, s⟩ | u'
    · cases s; exact .inr (.inr ⟨fun pl => ne (pl _ List.mem_cons_self), len ▸ idle⟩)
    · exact .inl ⟨_, u', id⟩
  · obtain u | ⟨mem, wet, calm⟩ := onward_form d J.core.sane q F.wet
    · exact stay u
    obtain u | ⟨j, d₀, a₀, -, e₁, -⟩ := mv.2.2
    · exact stay u.2
    obtain ⟨j', d', n, a₁, lk⟩ := F.shorts e mem
    cases a₀.symm.trans a₁
    obtain ⟨a, ma, ea⟩ := List.mem_map.1 (List.mem_of_getElem? a₀)
    obtain ⟨l, can⟩ : ∃ l, Can o j (step j (c.state j) n (.inr (.onward r x))) c.shared (((y, none), l), c.state j) z' := by
      rw [show step j (c.state j) n (.inr (.onward r x)) = onward (c.state j) n r x from if_pos q, onward, lk]
      exact ⟨_, can_do (x := .onward e r x) d (can_pure _)⟩
    have w₀ := (Core.does_after (U := fun _ => True) d (at_any fun _ => trivial)).1
    refine ⟨_, reach_step h (hon ((show a.party = j from congrArg Prod.fst ea) ▸ (mem_sdiff.1 (J.core.sane.late a ma).2.2.1).2))
      (fun u => Bool.noConfusion u) can, rfl, F.next wet (List.Subset.refl _) calm (moved a₀ e₁) nofun (fun _ _ => .inl)
      (fun k b v _ => .inr ⟨w₀ ▸ v, fun _ _ => .inl⟩) (fun k j' d' u => .inl ?_) (fun _ _ _ => .inl) fun _ _ _ u => nomatch u⟩
    rcases get_set (e₁ ▸ u) with ⟨rfl, s⟩ | ⟨-, u'⟩
    · cases s; exact ⟨d₀, a₀, fun pl x m => pl x (List.mem_cons_of_mem _ m)⟩
    · exact ⟨_, u', id⟩
  · exact stay mv
theorem fit_of (hG : G.Ok) {w st} (J : Inv w st z) {h : Holding (types G)} {ρ} (e : h.com = committee G ρ) (ne : (G.members ρ).Nonempty) :
    (model G).Fit w h := by
  have a := (hG.2 ρ).2.1
  have b := ((hG.2 ρ).2.2.resolve_left ne.ne_empty).1.2
  have c := card_le_card (show {c ∈ h.com.parties | ¬ (model G).Honest w h c} ⊆ G.members ρ ∩ G.corrupt from fun x m =>
    mem_inter.2 ⟨by have := (mem_filter.1 m).1; rwa [e] at this, (J.bad x).1 (by_contra fun u => (mem_filter.1 m).2 (honest_iff.2 u))⟩)
  have d : h.com.T = G.threshold ρ := by rw [e]; rfl
  exact ⟨by rw [d]; omega, by show _ ≤ G.f h.com.label; rw [show h.com.label = ρ by rw [e]; rfl]; omega⟩
theorem converse : Converse := fun G o z hG h => by
  obtain ⟨c, rc, e, F⟩ : ∃ c, Reaches o c ∧ c.shared = z ∧ Full c.log c.state z := by
    induction h with
    | init => exact ⟨_, .first, rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ _ _ _ ⟨_, _, m⟩ => by simp at m⟩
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
end MoulinHelped.Threshold
