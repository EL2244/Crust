import MoulinUnaided.Proof.Whole.Channels.PadMid
open MoulinUnaided.Box MoulinUnaided.Join
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Tossed)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ : Type} (D : ℕ → Seen G → Prop) (s : Box.State G) {a b : Request G} {r c : ℕ} {j : Party G} {u : Run G}
  {L : Seen G}

def hide (a : Request G) : Request G := { a with
  out2 := if D a.run a.start then none else a.out2, out3 := a.out3.filter (¬ D a.run ·.1), out4 := a.out4.filter (¬ D a.run ·.1) }
abbrev veiled (s : Box.State G) : Box.State G := { s with requests := s.requests.map (hide D) }
def onTry (o : Option (Msg × Box.State G)) : Option (Msg × Box.State G) := o.map fun p => (p.1, veiled D p.2)
theorem ite_try {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a a' : Msg × Box.State G} (h : p ↔ q) (e : a' = (a.1, veiled D a.2)) :
    (if p then some a' else none) = onTry D (if q then some a else none) := by
  subst e
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq)]; rfl
  · rw [if_neg hq, if_neg (mt h.1 hq)]; rfl
theorem veil_after (r j u L y yq) (k : Then G) : (veiled D s).after r j u L y yq k = onTry D <$> s.after r j u L y yq k := by
  cases k with
  | rho dq db tie tee => simp only [State.after, _root_.map_bind, map_pure]; rfl
  | tee rho g dq yq => exact congrArg pure (ite_try D Iff.rfl rfl)
  | serve d dw pool => rfl
  | weights d dq db tie => simp only [State.after, _root_.map_bind, map_pure]; rfl
  | tie g dq => exact congrArg pure (ite_try D Iff.rfl rfl)
theorem veil_begin (r j u key L d dw pool ts m) (h : ts.Nonempty → (∀ i ∈ ts, (pool.attempts i).isSome) → ¬ D r (.request ts m :: L)) :
    (veiled D s).begin r j u key L d dw pool ts m = onTry D <$> s.begin r j u key L d dw pool ts m := by
  unfold State.begin
  dsimp only
  generalize (if lead u.parties = some j then #ts else 0) = n
  split_ifs with hc
  · simp only [_root_.map_bind, map_pure]
    refine bind_congr fun _ => congrArg pure ?_
    simp [onTry, veiled, hide, h hc.1 hc.2.1, State.put]
  · rfl
theorem veil_step (r j u x) (h : ∀ ts m d dw pool, (s.place r j).stage = .serving d dw pool → ts.Nonempty →
    (∀ i ∈ ts, (pool.attempts i).isSome) → (∃ P key, u = .batch P key) → ¬ D r (.request ts m :: (s.place r j).seen)) :
    (veiled D s).step r j u x = onTry D <$> s.step r j u x := by
  unfold State.step
  dsimp only
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg pure (ite_try D Iff.rfl rfl)
  · show ite _ _ _ = _
    split_ifs with h h' h'
    exacts [veil_after .., absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_try D Iff.rfl rfl)
  · next hs => exact veil_begin _ _ _ _ _ _ _ _ _ _ _ _ fun h1 h2 => h _ _ _ _ _ hs h1 h2 ⟨_, _, rfl⟩
  all_goals rfl
theorem veil_follow (r j u L) : (veiled D s).follow r j u L = onTry D <$> s.follow r j u L := by
  unfold State.follow
  dsimp only
  split
  · show ite _ _ _ = _
    split_ifs with h h' h'
    · simp only [_root_.map_bind, map_pure]; rfl
    exacts [absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_try D Iff.rfl rfl)
  · rfl
theorem veil_turn (u n a x) (h : ¬ D a.run (x :: a.seen)) : (veiled D s).turn u n (hide D a) x = onTry D <$> s.turn u n a x := by
  unfold State.turn
  dsimp only [hide]
  split
  · simp only [_root_.map_bind, map_pure]
    refine bind_congr fun _ => congrArg pure ?_
    split_ifs <;> simp [onTry, veiled, State.padded, State.request, List.map_set, hide, Option.filter_some, *]
  · simp [onTry, veiled, State.padded, State.request, List.map_set, hide, Option.filter_some, h]
  · simp [onTry, veiled, State.request, List.map_set, hide]
  · rfl
theorem veil_inRun (r) {f f' : Run G → X (Option (Msg × Box.State G))} (h : ∀ u, s.runs[r]? = some u → f' u = onTry D <$> f u) :
    (veiled D s).inRun r f' = (fun o => (o.1, veiled D o.2)) <$> s.inRun r f := by
  unfold State.inRun State.tried
  dsimp only
  rcases e : s.runs[r]? with _ | u
  · rfl
  · simp only [Option.elim_some, h u e, Functor.map_map]
    exact congrArg (· <$> f u) (funext fun o => by cases o <;> rfl)
theorem veil_gate (rid a u out) (c : Tossed (eng G)) : Join.answer (.gate rid a u out) (veiled D s, c) =
    (fun o => (o.1, veiled D o.2.1, o.2.2)) <$> Join.answer (.gate rid a u out) (s, c) := by
  rw [Join.answer, Join.answer]
  unfold Join.translate
  dsimp only
  split
  · rw [Join.serve_call, Join.serve_call, Box.answer, Box.answer, show (synced (veiled D s, c)).canKeygen _ = (synced (s, c)).canKeygen _ from rfl]
    rcases (synced (s, c)).canKeygen _ with _ | ⟨h, o⟩
    · rfl
    · simp only [_root_.map_bind, map_pure]; rfl
  · split_ifs
    swap; · rfl
    rw [Join.serve_call, Join.serve_call, Box.answer, Box.answer,
      show (synced (veiled D s, c)).canBatch _ _ _ _ = (synced (s, c)).canBatch _ _ _ _ from rfl]
    rcases (synced (s, c)).canBatch _ _ _ _ with _ | ⟨h, o⟩
    · rfl
    · simp only [_root_.map_bind, map_pure]; rfl
  · split_ifs
    swap; · rfl
    rw [Join.serve_call, Join.serve_call, Box.answer, Box.answer,
      show (synced (veiled D s, c)).canReshare _ _ _ = (synced (s, c)).canReshare _ _ _ from rfl]
    rcases (synced (s, c)).canReshare _ _ _ with _ | ⟨h, o⟩
    · rfl
    · simp only [_root_.map_bind, map_pure]; rfl
theorem look_veil : (veiled D s).look = s.look := by simp only [State.look, List.map_map]; rfl
variable {D s} {D' : ℕ → Seen G → Prop}
theorem hide_congr (h : ∀ L ∈ keys a, (D a.run L ↔ D' a.run L)) : hide D a = hide D' a := by
  obtain ⟨_, r, st, _, _, _, _, _, _, _, _, _, _, _, o2, o3, o4⟩ := a
  simp only [keys, outs, List.map_append, List.mem_append] at h
  simp only [hide, Request.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · cases o2; · simp
    exact if_congr (h _ (by simp)) rfl rfl
  · rcases o3 with _ | v; · rfl
    simp only [Option.filter_some, h v.1 (.inl (.inr (by simp)))]
  · rcases o4 with _ | v; · rfl
    simp only [Option.filter_some, h v.1 (.inr (by simp))]
def out (a : Request G) (L : Seen G) : Long := ((outs a).lookup L).elim 0 fun m => vec (field L m)
theorem out_zero (h : L ∉ keys a) : out a L = 0 := by
  rw [out, List.lookup_eq_none_iff.2 fun p hp => by simpa using fun e : L = p.1 => h (List.mem_map.2 ⟨p, hp, e.symm⟩)]; rfl
theorem unpad_hide (f : Form a) (hL : L ∈ keys a) (h0 : ¬ D a.run L) (h1 : D' a.run L)
    (h2 : ∀ L' ∈ keys a, L' ≠ L → (D' a.run L' ↔ D a.run L'))
    (h3 : ∀ L' ∈ keys a, L'.length < L.length → D a.run L') (ht : s.Tagged u.parties a.run L) :
    ∃ m, vec (field L m) = out a L ∧ s.unpad u c (hide D a) = some (m, s.request c (hide D' a)) := by
  have n1 {x : Item G} {l : Seen G} : l ≠ x :: l := fun e => by simpa using congrArg List.length e
  have n2 {x x' : Item G} {l : Seen G} : l ≠ x :: x' :: l := fun e => by have := congrArg List.length e; simp at this; omega
  have b1 {x : Item G} {l : Seen G} : (x :: l == l) = false := beq_false_of_ne n1.symm
  have b2 {x x' : Item G} {l : Seen G} : (x :: x' :: l == l) = false := beq_false_of_ne n2.symm
  cases f <;> rename_i e1 e2 e3 e4 <;>
    simp only [keys, outs, out, e1, e2, e3, e4, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, List.append_nil, List.cons_append, List.nil_append,
      forall_eq_or_imp, forall_eq] at hL h2 h3 ⊢
  all_goals
    rcases hL with rfl | rfl | rfl <;>
    simp [State.unpad, hide, List.lookup_cons, e2, e3, e4, h0, h1, ht, b1, b2, n1, n2, n1.symm, n2.symm] at h2 h3 ⊢ <;>
    simp [Option.filter_some, *]
def low (p : Below G β) (w : W G) : X (β × W G) := p.serve (fun | .inl x, w => Join.answer x w | .inr e, _ => e.elim) w
theorem low_bind (p : Below G β) (f : β → Below G γ) (w : W G) : low (p >>= f) w = low p w >>= fun r => low (f r.1) r.2 :=
  Law.serve_bind p f w
theorem low_pass (x : Ask G) (w : W G) : low (pass x) w = Join.answer x w := bind_pure (Join.answer x w)
theorem low_then (x : Ask G) (f : x.Reply → Below G γ) (w : W G) :
    low (pass x >>= f) w = Join.answer x w >>= fun r => low (f r.1) r.2 := by rw [low_bind, low_pass]
theorem low_map (f : β → γ) (p : Below G β) (w : W G) : low (f <$> p) w = (fun r => (f r.1, r.2)) <$> low p w := low_bind p _ w
theorem low_unpads (L : Seen G) (cs : Tossed (eng G)) (src dst : ℕ → Request G) (l : List ℕ) (hl : l.Nodup) (s : Box.State G)
    (h : ∀ c ∈ l, s.requests[c]? = some (src c) ∧ ∃ u, s.runs[(src c).run]? = some u ∧ ∀ ws, ∃ m, vec (field L m) = out (dst c) L ∧
      ({ s with requests := ws } : Box.State G).unpad u c (src c) = some (m, State.request { s with requests := ws } c (hide D' (dst c)))) :
    ∃ ws, low (unpads L l) (s, cs) = pure ((l.map fun c => out (dst c) L).sum, { s with requests := ws }, cs) ∧
      ∀ c, ws[c]? = if c ∈ l then some (hide D' (dst c)) else s.requests[c]? := by
  induction l generalizing s with
  | nil => exact ⟨s.requests, rfl, fun _ => rfl⟩
  | cons c l ih =>
    obtain ⟨h1, u, h2, h3⟩ := h c (.head _)
    obtain ⟨m, h3, h4⟩ := h3 s.requests
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hl
    obtain ⟨ws, e, hw⟩ := ih n2 (s.request c (hide D' (dst c))) fun c' hc' => let ⟨a, b⟩ := h c' (.tail _ hc')
      ⟨(List.getElem?_set_ne fun e : c = c' => n1 (e ▸ hc')).trans a, b⟩
    refine ⟨ws, ?_, fun c' => ?_⟩
    · refine (low_then (.up ⟨.unpad c, trivial⟩) _ _).trans ?_
      rw [Join.answer, Box.answer, State.inRequest, h1, Option.elim_some, State.inRun, h2, Option.elim_some, h4]
      refine (low_map _ (unpads L l) (s.request c (hide D' (dst c)), cs)).trans ?_
      rw [e, List.map_cons, List.sum_cons, ← h3]; rfl
    · rw [hw]
      by_cases e : c' = c
      · subst e; simp [n1, State.request, (List.getElem?_eq_some_iff.1 h1).1]
      · simp [e, State.request, List.getElem?_set_ne (Ne.symm e)]
end MoulinUnaided.Whole.PadLayer
