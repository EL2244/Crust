import MoulinUnaided.Proof.Whole.Channels.PadHide
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open scoped ENNReal
open Moulin.Engine (Task Tossed)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_bind' avg_map val_ret val_draw val_ask)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s s' : Box.State G} {a b : Request G} {r c : ℕ} {j : Party G} {u : Run G} {L : Seen G}
  {x : Call G} {m : Msg} {y : Option Msg} {d : Key G} {P : Finset (Party G)}

def Done (s : Box.State G) (r : ℕ) (L : Seen G) : Prop := ∃ P, (senders s (P, r, L)).Nonempty ∧ P \ G.C ⊆ senders s (P, r, L)
theorem Done.sent (h : Done s r L) (hu : s.runs[r]? = some u) : u.parties \ G.C ⊆ senders s (u.parties, r, L) := by
  obtain ⟨P, ⟨i, hi⟩, h⟩ := h
  have := (mem_filter.1 hi).2.1
  rw [hu] at this; cases this; exact h
theorem Done.wave (h : Done s r L) (hu : s.runs[r]? = some u) (hj : j ∈ u.parties \ G.C) :
    ∃ a ∈ s.requests, a.party = j ∧ a.run = r ∧ L ∈ steps a := (mem_filter.1 (h.sent hu hj)).2.2
theorem Shape.root_seen (S : Shape s a) : root a.seen = a.start := by
  have := S.root_start.1
  cases S.form <;> rename_i h1 _ _ _ <;> rw [h1] <;> exact this
theorem Shape.root_suffix (S : Shape s a) (h : L <:+ a.seen) (hc : ¬ Calm L) : root L = a.start := by
  have e := S.root_start.1
  obtain ⟨ts, m, L₀, -, -, -, e₀, -⟩ := S.start
  have stop (h : L <:+ a.start) : root L = a.start := by
    rw [e₀, List.suffix_cons_iff] at h
    exact h.elim (fun h => by rw [h, e₀]; rfl) fun h => absurd (fun ts m hm => S.tail _ _ _ e₀ ts m (h.subset hm)) hc
  cases S.form <;> rename_i h1 _ _ _ <;> simp only [h1, List.suffix_cons_iff] at h
  · exact stop h
  all_goals rcases h with rfl | h; exact e
  · exact stop h
  · exact stop h
  all_goals rcases h with rfl | h; exact e
  · exact stop h
  · exact h.elim (fun h => h ▸ e) stop
theorem veil_up (I : Good s) (x : {x : Call G // Outer x}) (hx : ∀ c, x.1 ≠ .unpad c) (cs : Tossed (eng G)) :
    Join.answer (.up x) (veiled (Done s) s, cs) = (fun o => (o.1, veiled (Done s) o.2.1, o.2.2)) <$> Join.answer (.up x) (s, cs) := by
  have k : Box.answer x.1 (veiled (Done s) s) = (fun o => (o.1, veiled (Done s) o.2)) <$> Box.answer x.1 s := by
    obtain ⟨x, h⟩ := x
    cases x with
    | ora z => rfl
    | look => exact congrArg (fun v => pure (v, _)) (look_veil ..)
    | relay r j L => exact veil_inRun _ _ _ fun u _ => veil_follow ..
    | unpad c => exact absurd rfl (hx c)
    | net r j x =>
      refine veil_inRun _ _ _ fun u hu => veil_step _ _ _ _ _ _ fun ts m d dw pool hs h1 h2 ⟨P, key, e⟩ hD => ?_
      obtain ⟨hC, u', hu', hP⟩ := I.live r j (by rw [hs]; nofun)
      cases hu.symm.trans hu'; subst e
      obtain ⟨a, ha, rfl, rfl, h⟩ := hD.wave hu (mem_sdiff.2 ⟨hP _ _ rfl, hC⟩)
      obtain ⟨ts', m', L, d', dw', pool', h3, ⟨i, hi⟩, h5, h6⟩ := (I.shape a ha).start
      cases h3.symm.trans ((I.shape a ha).of_step h).1.symm
      cases hs.symm.trans h5
      exact absurd (h2 i hi) (by rw [h6 i hi]; nofun)
    | turn c y =>
      simp only [Box.answer, State.inRequest, List.getElem?_map]
      rcases e : s.requests[c]? with _ | a
      · rfl
      refine veil_inRun _ _ _ fun u hu => ?_
      have S := I.shape a (List.mem_of_getElem? e)
      by_cases hy : ∃ ts m, y = .request ts m
      · obtain ⟨ts, m, rfl⟩ := hy; rfl
      refine veil_turn _ _ _ _ _ _ fun hD => ?_
      obtain ⟨P, key, h1, h2⟩ := S.run
      obtain ⟨a', ha', e₁, e₂, h⟩ := hD.wave h1 h2
      obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 ha'
      obtain ⟨h3, h4, -⟩ := (I.shape a' ha').of_step h
      have : root (y :: a.seen) = a.start := by cases y <;> first | exact S.root_seen | exact absurd ⟨_, _, rfl⟩ hy
      cases I.same hc' e e₁ e₂ (h3.symm.trans this)
      cases hc'.symm.trans e
      simpa using h4.length_le
    | _ => exact h.elim
  rw [Join.answer, Join.answer, k, Functor.map_map, Functor.map_map]

def hidden (s : Box.State G) (d : Key G) : Long := if s.runs[d.2.1]?.map Run.parties = some d.1 then
  ∑ c ∈ range s.requests.length, s.requests[c]?.elim 0 fun a => if a.run = d.2.1 then out a d.2.2 else 0 else 0
theorem sum_waves {V : Type} [AddCommGroup V] (g : Request G → V) {N : ℕ} (h : s.requests.length ≤ N) :
    ∑ c ∈ range s.requests.length, s.requests[c]?.elim 0 g = ∑ c ∈ range N, s.requests[c]?.elim 0 g :=
  sum_subset (range_subset_range.2 h) fun c _ hc => by rw [List.getElem?_eq_none (by simpa using hc)]; rfl
theorem four_not_key (S : Shape s a) {v l} : .four v :: l ∉ keys a := by
  obtain ⟨ts, m, L, -, -, -, e, -⟩ := S.start
  cases S.form <;> rename_i h1 h2 h3 h4 <;> simp [keys, outs, h1, h2, h3, h4, e]
theorem Waved.five (V : Waved x s m s' c b y) {v} (e : m = .cover v) (e' : y = some m) : ∃ z l, b.seen = .four z :: l := by
  have hd := V.due
  obtain ⟨ts, m', L, -, -, -, e₀, -⟩ := V.shape.start
  subst e e'
  cases V.shape.form <;> rename_i h1 h2 h3 h4 <;> simp [PadLayer.due, h1, h2, h3, h4, e₀] at hd ⊢
theorem Waved.hidden (V : Waved x s m s' c b y) (hu : s.runs[b.run]? = some u) : PadLayer.hidden s' d = PadLayer.hidden s d +
    if d = (u.parties, b.run, b.seen) then y.elim 0 (fun y => vec (field b.seen y) - vec (field b.seen m)) else 0 := by
  obtain ⟨P, r, L⟩ := d
  have key : (if b.run = r then out b L else 0) = s.requests[c]?.elim 0 (fun a => if a.run = r then out a L else 0) +
      if r = b.run ∧ L = b.seen then y.elim 0 (fun y => vec (field b.seen y) - vec (field b.seen m)) else 0 := by
    have old : s.requests[c]?.elim 0 (fun a => if a.run = r then out a L else 0) =
        if b.run = r then ((s.requests[c]?.elim [] PadLayer.outs).lookup L).elim 0 fun m => vec (field L m) else 0 := by
      rcases e : s.requests[c]? with _ | a
      · simp
      · simp only [Option.elim_some, (V.old a e).2, out]
    rw [old]
    by_cases hr : b.run = r
    swap; · simp [hr, Ne.symm hr]
    subst hr
    rcases V.outs with ⟨v, rfl, rfl, h⟩ | ⟨rfl, h⟩
    · simp [out, h]
    have nil (L : Seen G) : vec (field L .quiet) = 0 := by unfold field; split <;> first | rfl | contradiction
    rcases y with _ | y
    · simp [out, h]
    have fr : (s.requests[c]?.elim [] PadLayer.outs).lookup b.seen = none := List.lookup_eq_none_iff.2 fun p hp => by
      simpa using fun e : b.seen = p.1 => V.fresh (by
        rcases e' : s.requests[c]? with _ | a <;> rw [e'] at hp
        · cases hp
        · exact key_step (List.mem_map.2 ⟨p, hp, e.symm⟩))
    by_cases hL : L = b.seen
    · subst hL; simp [out, h, List.lookup_append, fr, nil]
    · simp [out, h, List.lookup_append, List.lookup_cons, hL, beq_false_of_ne hL]
  unfold PadLayer.hidden
  rw [V.runs]
  by_cases hP : s.runs[r]?.map Run.parties = some P
  · have lt := (List.getElem?_eq_some_iff.1 V.here).1
    have hc : c ∈ range (s.requests.length + s'.requests.length) := mem_range.2 (by omega)
    rw [if_pos hP, if_pos hP, sum_waves _ (Nat.le_add_left _ s.requests.length), sum_waves _ (Nat.le_add_right _ s'.requests.length),
      ← add_sum_erase _ _ hc, ← add_sum_erase _ _ hc, V.here, Option.elim_some, key, add_right_comm,
      sum_congr rfl fun c' h => by rw [V.other c' (ne_of_mem_erase h)]]
    refine congrArg _ (if_congr ?_ rfl rfl)
    simp only [Prod.mk.injEq, iff_and_self]
    rintro ⟨rfl, -⟩
    rw [hu] at hP; exact (Option.some.inj hP).symm
  · rw [if_neg hP, if_neg hP, if_neg, add_zero]
    rintro ⟨⟩; exact hP (by rw [hu]; rfl)
theorem Shape.between (S : Shape s a) {L' : Seen G} (h : L ∈ steps a) (h1 : a.start <:+ L') (h2 : L' <:+ L) : L' ∈ steps a := by
  have l := h1.length_le
  have stop {l' : Seen G} (h : L' <:+ a.start) : L' = a.start := h.eq_of_length_le l
  obtain ⟨ts, m, L₀, -, -, -, e, -⟩ := S.start
  have h2' := h2.trans (S.of_step h).2.1
  cases S.form <;> rename_i e1 e2 e3 e4 <;>
    simp only [steps, keys, outs, e1, e2, e3, e4, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
      List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.suffix_cons_iff] at h h2' ⊢
  · exact .inl (stop (l' := []) h2')
  · exact stop (l' := []) (h ▸ h2)
  all_goals have := stop (l' := []); tauto
theorem Waved.shown (V : Waved x s .quiet s' c b (some m)) (I : Good s) (hu : s.runs[b.run]? = some u) (hj : b.party ∈ u.parties \ G.C)
    (hd : u.parties \ G.C ⊆ insert b.party (senders s (u.parties, b.run, b.seen))) (cs : Tossed (eng G)) :
    low (unpads b.seen (((s'.look.2.1.zipIdx.filter fun z => z.1.2.1 = b.run ∧ b.seen <:+ z.1.2.2).map (·.2)).take 128))
      (veiled (Done s) s', cs) = pure (PadLayer.hidden s' (u.parties, b.run, b.seen), veiled (Done s') s', cs) := by
  have I' := V.good
  have hu' : s'.runs[b.run]? = some u := V.runs ▸ hu
  have all (i) (hi : i ∈ u.parties \ G.C) : i ∈ senders s' (u.parties, b.run, b.seen) :=
    (V.mem_senders hu).2 ((mem_insert.1 (hd hi)).symm.imp id fun e => ⟨rfl, e, rfl⟩)
  have D1 : Done s' b.run b.seen := ⟨_, ⟨_, all _ hj⟩, all⟩
  have D0 : ¬ Done s b.run b.seen := fun h => V.fresh' (h.sent hu hj)
  have other (r L) (h : ¬ (r = b.run ∧ L = b.seen)) : Done s' r L ↔ Done s r L := by
    have (P : Finset (Party G)) : senders s' (P, r, L) = senders s (P, r, L) := Finset.ext fun i => (V.mem_senders hu).trans
      (or_iff_left fun ⟨_, _, e⟩ => h (by cases e; exact ⟨rfl, rfl⟩))
    simp only [Done, this]
  have kb : b.seen ∈ keys b := by
    rcases V.outs with ⟨_, e, -⟩ | ⟨-, e⟩
    · cases e
    · simp [keys, e]
  have rb := (V.shape.of_step (key_step kb))
  have key {a} (ha : a ∈ s'.requests) (h : b.seen ∈ PadLayer.steps a) : b.seen ∈ keys a := by
    refine (List.mem_append.1 h).elim id fun h => ?_
    split at h
    · next e => exact absurd kb (by rw [List.mem_singleton.1 h, e]; exact four_not_key V.shape)
    · cases h
  set l := (s'.look.2.1.zipIdx.filter fun z => z.1.2.1 = b.run ∧ b.seen <:+ z.1.2.2).map (·.2) with hl
  have mem (i) : i ∈ l ↔ ∃ a, s'.requests[i]? = some a ∧ a.run = b.run ∧ b.seen <:+ a.seen := by
    simp only [hl, State.look, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?, List.getElem?_map, decide_eq_true_eq,
      Option.map_eq_some_iff, Prod.exists, exists_eq_right]
    exact ⟨fun ⟨_, _, _, ⟨a, h, e⟩, h'⟩ => by cases e; exact ⟨a, h, h'⟩, fun ⟨a, h, h'⟩ => ⟨_, _, _, ⟨a, h, rfl⟩, h'⟩⟩
  have nd : l.Nodup := (List.Nodup.sublist (List.filter_sublist.map _) (by rw [List.zipIdx_map_snd]; exact List.nodup_range'))
  have listed {i : ℕ} {a : Request G} (h : s'.requests[i]? = some a) (e : a.run = b.run) (h' : b.seen <:+ a.seen) :
      a.party ∈ u.parties \ G.C ∧ b.seen ∈ keys a ∧ a.start = b.start := by
    have S := I'.shape a (List.mem_of_getElem? h)
    obtain ⟨P, k, h1, h2⟩ := S.run
    rw [e, hu'] at h1; cases h1
    obtain ⟨a', ha', e₁, e₂, h3⟩ := D1.wave hu' h2
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ha'
    have st : a.start = b.start := (S.root_suffix h' (V.shape.not_calm rb.2.2)).symm.trans rb.1
    cases I'.same hi' h e₁ (e₂.trans e.symm) (((I'.shape a' ha').of_step h3).1.symm.trans (rb.1.trans st.symm))
    cases hi'.symm.trans h
    exact ⟨h2, key ha' h3, st⟩
  let w (i : ℕ) := s'.requests[i]?.getD b
  have hw {i : ℕ} {a : Request G} (h : s'.requests[i]? = some a) : w i = a := by simp only [w, h, Option.getD_some]
  have len : l.length ≤ 128 := by
    obtain ⟨P, k, h1, -⟩ := V.shape.run
    rw [← List.toFinset_card_of_nodup nd]
    cases hu'.symm.trans h1
    refine (card_le_card_of_injOn (fun i => (w i).party) (fun i hi => ?_) fun i hi i' hi' e => ?_).trans
      (I'.small P k (List.mem_of_getElem? h1))
    · obtain ⟨a, h, e, h'⟩ := (mem i).1 (by simpa using hi)
      exact show (w i).party ∈ P from hw h ▸ (mem_sdiff.1 (listed h e h').1).1
    · obtain ⟨a, h, e₁, h'⟩ := (mem i).1 (by simpa using hi)
      obtain ⟨a', h₂, e₂, h₂'⟩ := (mem i').1 (by simpa using hi')
      dsimp only at e; rw [hw h, hw h₂] at e
      exact I'.same h h₂ e (e₁.trans e₂.symm) ((listed h e₁ h').2.2.trans (listed h₂ e₂ h₂').2.2.symm)
  obtain ⟨ws, e, hws⟩ := low_unpads (D' := Done s') b.seen cs (fun i => hide (Done s) (w i)) w l nd (veiled (Done s) s') fun i hi => by
    obtain ⟨a, h, e, h'⟩ := (mem i).1 hi
    obtain ⟨-, ka, st⟩ := listed h e h'
    have S := I'.shape a (List.mem_of_getElem? h)
    rw [hw h]
    refine ⟨by rw [List.getElem?_map, h]; rfl, u, show s'.runs[a.run]? = _ from e ▸ hu', fun ws => unpad_hide S.form ka (e ▸ D0) (e ▸ D1)
      (fun L _ hn => other _ _ fun h => hn h.2) (fun L hL hn => ?_) fun i hi => ?_⟩
    · have sL := S.of_step (key_step hL)
      refine (other _ _ fun h => by rw [h.2] at hn; exact hn.false).1 ⟨u.parties, ⟨b.party, ?_⟩, ?_⟩
      on_goal 2 => intro i hi
      all_goals
        obtain ⟨a', ha', e₁, e₂, h3⟩ := D1.wave hu' ‹_›
        have S' := I'.shape a' ha'
        exact mem_filter.2 ⟨mem_univ _, by rw [e, hu']; rfl, a', ha', e₁, e₂.trans e.symm, S'.between h3
          (by rw [← (S'.of_step h3).1, rb.1, ← st]; exact sL.2.2) (List.suffix_of_suffix_length_le sL.2.1 h' hn.le)⟩
    · obtain ⟨a', ha', e₁, e₂, h3⟩ := D1.wave hu' hi
      exact (I'.tags _ _ _ _ (V.shape.not_calm rb.2.2)).2 ⟨rfl, a', ha', e₁, e₂.trans e.symm, key ha' h3⟩
  rw [List.take_of_length_le len, e]
  congr 2
  · rw [← List.sum_toFinset _ nd, PadLayer.hidden, if_pos (by rw [hu']; rfl)]
    refine (sum_congr rfl fun i hi => ?_).trans (sum_subset (fun i hi => ?_) fun i _ hi => ?_)
    · obtain ⟨a, h, e, -⟩ := (mem i).1 (by simpa using hi)
      rw [hw h, h, Option.elim_some, if_pos e]
    · obtain ⟨a, h, -⟩ := (mem i).1 (by simpa using hi)
      exact mem_range.2 (List.getElem?_eq_some_iff.1 h).1
    · rcases h : s'.requests[i]? with _ | a
      · rfl
      rw [Option.elim_some]
      exact ite_eq_right_iff.2 fun e => out_zero fun hk => hi (List.mem_toFinset.2 ((mem i).2 ⟨a, h, e,
        ((I'.shape a (List.mem_of_getElem? h)).of_step (key_step hk)).2.1⟩))
  · refine congrArg (fun ws => (({ s' with requests := ws } : Box.State G), cs)) (List.ext_getElem? fun i => ?_)
    rw [hws, List.getElem?_map, List.getElem?_map]
    split_ifs with hi
    · obtain ⟨a, h, -⟩ := (mem i).1 hi; rw [hw h, h]; rfl
    · rcases h : s'.requests[i]? with _ | a
      · rfl
      exact congrArg some (hide_congr fun L hL => (other _ _ fun ⟨e, e'⟩ => hi ((mem i).2 ⟨a, h, e,
        e' ▸ ((I'.shape a (List.mem_of_getElem? h)).of_step (key_step hL)).2.1⟩)).symm)
end MoulinUnaided.Whole.PadLayer
