import Common.Tools.Law
import MoulinHelped.Adaptive.Proof.WrapOnPads
/-! # A step of four rounds in both games -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {s : State G} {l : Pads G} {a : OnlineRun G} {c : ℕ} {L : List (Task G)} {h h₂ : Held G} {w' : World G} {t : τ} {x : Vals}
  {p : PostCommit G Unit} {opened : List (Party G × Task G × ℕ)} {y₀ : World G × Held G × τ} {ask : Vals → Calls G (Response G)}

theorem Pair.draw_left {α γ δ : Type} {S : γ → δ → Prop} (p : PMF α) {f : α → PMF γ} {q : PMF δ} (e : ∀ a ∈ p.support, Pair S (f a) q) :
    Pair S (p.bind f) q := by
  have := Pair.draw p (f' := fun _ => q) e
  rwa [PMF.bind_const] at this
theorem brief_kit (t : τ) : ∀ s : State G, s.runs[c]? = some a → State.fastSettle (K.hooks g C) c x p s t = match p.head g with
    | .send f k => (K.pad C a f x (s.called g a p) t).map fun r => (r.1.2.flew c a f k r.1.1, r.2)
    | _ => PMF.pure ((.quiet, s.called g a p), t) := by
  induction p with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ => intro s h; simp only [State.fastSettle, h, Option.elim, onK_map]; rfl
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    show ((fixed g (s.serve a z)).map _).bind _ = _
    rw [@fixed_serve ⟨fun _ => False⟩, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ ((@did_runs ⟨fun _ => False⟩ G g s a z).symm ▸ h)
theorem runs_called {β : Type} {p : PostCommit G β} : (s.called g a p).runs = s.runs := by rw [called_form]
theorem Sides.called {β : Type} {p : PostCommit G β} {u} (h : Sides K C s l u) : Sides K C (s.called g a p) l u :=
  h.runs (called_side s) (by rw [runs_called]) fun _ _ x hx e1 e2 e3 => ⟨x, by rw [runs_called]; exact hx, e1, e2, e3⟩
theorem Far.called_out {β : Type} {p : PostCommit G β} (far : Far K C s l opened h) (ha : a.party ∉ C) :
    Far K C (s.called g a p) l opened { h with s := h.s.called g a p } := by
  have side := far.fast.called (g := g) (a := a) (p := p)
  rw [← called_side (g := g) (a := a) (p := p) h.s] at side
  refine ⟨by simp only [runs_called, far.runs], ?_, ?_, ?_, ?_, by rw [runs_called]; exact far.ghosts, side⟩
  all_goals rw [called_form h.s]
  · rw [called_form s]; exact far.tags
  · rw [called_form s]
    simp only
    rw [List.filter_append, far.stored, (List.filter_eq_self (l := (none'.called g a p).stored)).2 fun y hy => by simpa [called_party y hy] using ha]
  · rw [called_form s]
    exact List.append_subset.2 ⟨List.subset_append_left .., List.Subset.trans far.sessions (List.subset_append_right ..)⟩
  · exact far.spent
theorem Far.called_in {β : Type} {p : PostCommit G β} (far : Far K C s l opened h) (ha : a.party ∈ C) : Far K C (s.called g a p) l opened h := by
  refine ⟨by simp only [runs_called, far.runs], ?_, ?_, ?_, far.spent, by rw [runs_called]; exact far.ghosts, far.fast.called⟩
  all_goals rw [called_form s]
  · exact far.tags
  · simp only
    rw [List.filter_append, far.stored, (List.filter_eq_nil_iff (l := (none'.called g a p).stored)).2 fun y hy => by simpa [called_party y hy] using ha]; rfl
  · exact List.Subset.trans far.sessions (List.subset_append_right ..)
theorem Far.flew_out {f k v} (far : Far K C s l opened h) (hc : s.runs[c]? = some a) (ha : a.party ∉ C)
    (idle : a.wait = none ∧ a.result = none ∧ a.party ∈ a.transcript.task.signers) :
    Far K C (s.flew c a f k v).2 l opened { h with s := (h.s.flew (num C s c) a f k v).2 } := by
  have side := far.fast.flew (f := f) (k := k) (v := v) hc idle
  rw [if_neg ha] at side
  exact ⟨by simp only [State.flew]; rw [filter_set_yes hc (by simpa using ha) (by simpa using ha), far.runs]; rfl, far.tags, far.stored, far.sessions,
    far.spent, by simp only [State.flew]; rw [filter_set_no hc (by simpa using ha) (by simpa using ha)]; exact far.ghosts, side⟩
theorem Far.flew_in {f k v} (far : Far K C s l opened h) (hc : s.runs[c]? = some a) (ha : a.party ∈ C)
    (idle : a.wait = none ∧ a.result = none ∧ a.party ∈ a.transcript.task.signers) : Far K C (s.flew c a f k v).2 l opened h := by
  have side := far.fast.flew (f := f) (k := k) (v := v) hc idle
  rw [if_pos ha] at side
  refine ⟨by simp only [State.flew]; rw [filter_set_no hc (by simpa using ha) (by simpa using ha), far.runs], far.tags, far.stored, far.sessions,
    far.spent, ?_, side⟩
  simp only [State.flew]
  rw [filter_set_yes hc (by simpa using ha) (by simpa using ha)]
  exact forall₂_left far.ghosts _ fun _ => ⟨fun _ => idle.2.1, fun e => by simp [idle.1, idle.2.1] at e⟩
theorem Far.sides {l' : Pads G} {u u'} (far : Far K C s l opened h) (side : Sides K C { s with fast := u } l' u') :
    Far K C { s with fast := u } l' opened { h with s := { h.s with fast := u' } } :=
  ⟨far.runs, far.tags, far.stored, far.sessions, far.spent, far.ghosts, side⟩
theorem Homes.flew {f k v} (homes : Homes L s) (hc : s.runs[c]? = some a) : Homes L (s.flew c a f k v).2 :=
  homes.put (b := { a with log := (f, { sum := v }) :: a.log }) (homes a (List.mem_of_getElem? hc))
theorem Homes.called {β : Type} {p : PostCommit G β} (homes : Homes L s) : Homes L (s.called g a p) := fun b hb => homes b (runs_called ▸ hb)

/-- The streams on d in the game and in the blank state. -/
theorem link_pair {σ : Type} {H : (x : Move G) → σ → PMF (x.Reply × σ)} (d : Transcript G) (y : σ) :
    Pair (fun u v => v = ((veilT C u.1, veilL C u.2), y) ∧ u.2.lookup d = some u.1 ∧ ∀ d', (l.lookup d').isSome → u.2.lookup d' = l.lookup d') (linkLaw l d)
      (lawWith H (((veilL C l).lookup d).elim ((fun π => (veilT C π, veilL C l ++ [(d, veilT C π)])) <$> sample (unif (Table G))) fun π => pure (π, veilL C l) :
        Calls G _) y) := by
  rw [linkLaw, lookup_veilL]
  rcases e : l.lookup d with _ | π
  · simp only [Option.map_none, Option.elim]
    rw [lawWith_map]
    show Pair _ _ (((unif (Table G)).map (·, y)).map _)
    rw [PMF.map_comp]
    refine Pair.both _ fun π _ => ⟨by simp only [comp, veilL, List.map_append]; rfl, ?_, fun d' hd => ?_⟩
    · simp only [List.lookup_append, e, List.lookup_cons_self, Option.none_or]
    · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hd
      simp only [List.lookup_append, hT, Option.some_or]
  · exact Pair.pure ⟨rfl, e, fun _ _ => rfl⟩
variable (K C) in
/-- Both games give one reply, and the states stay related. -/
def Turns (L : List (Task G)) (opened : List (Party G × Task G × ℕ)) (w' : World G) (h : Held G) (l : Response G × State G × Pads G × τ)
    (y : (Response G × State G × Pads G) × World G × Held G × τ) : Prop :=
  y.1.2.2 = veilL C l.2.2.1 ∧ Lands K C L l.2.2.1 opened w' h h.used (l.1, l.2.1, l.2.2.2) ((y.1.1, y.1.2.1), y.2)
theorem veilO_transcript : (veilO C a).transcript = a.transcript := by unfold veilO; split_ifs <;> rfl

theorem turn_in (far : Far K C s l opened h₂) (homes : Homes L s) (inv : K.Inv t) (hc : s.runs[c]? = some a) (ha : a.party ∈ C)
    (idle : a.wait = none ∧ a.result = none ∧ a.party ∈ a.transcript.task.signers) (same : h₂.buf = h.buf ∧ h₂.lost = h.lost ∧ h₂.used = h.used)
    (hask : ∀ v, ∃ ρ, lawWith (K.static g C) (ask v) y₀ = PMF.pure (ρ, w', h₂, t)) :
    Pair (Turns K C L opened w' h) (K.turn g C true F c a x p s l t)
      (lawWith (K.static g C) (turnB g C F (veilS C s) (veilL C l) c (veilO C a) x p ask) y₀) := by
  have far' := far.called_in (g := g) (p := p) ha
  have ev := called_veil (g := g) (C := C) (s := s) (a := a) (p := p)
  have hc' : (s.called g a p).runs[c]? = some a := by rw [runs_called]; exact hc
  rw [show veilO C a = a from if_pos ha] at ev ⊢
  unfold Kit.turn turnB
  have quiet : Pair (Turns K C L opened w' h) (PMF.pure (.quiet, s.called g a p, l, t))
      (lawWith (K.static g C) ((fun _ => (Response.quiet, veilS C ((veilS C s).called g a p), veilL C l)) <$> ask x) y₀) := by
    obtain ⟨ρ, e⟩ := hask x
    rw [lawWith_map, e, PMF.pure_map]
    exact Pair.pure ⟨rfl, by rw [ev], rfl, rfl, inv, far', homes.called, same⟩
  rcases p.head g with _ | _ | ⟨f, k⟩ | _
  case send =>
    dsimp only
    rw [lawWith_seq, PMF.bind_bind]
    refine (link_pair (C := C) (l := l) a.transcript y₀).bind ?_
    rintro ⟨π, l'⟩ _ ⟨rfl, -, old⟩
    have far'' := far'.sides (u := (s.called g a p).fast) (far'.fast.links fun d hd => old d (far'.fast.linked d hd))
    obtain ⟨ρ, e⟩ := hask (x + outer C F a.transcript (veilT C π) a.party)
    rw [again, if_neg fun q => q.2.1 ha, PMF.pure_bind, lawWith_seq, e, PMF.pure_bind, Kit.padAt]
    simp only [if_pos ha, last_veil ev ha]
    split_ifs with ho
    · rw [PMF.pure_map]
      refine Pair.pure ⟨rfl, ?_, rfl, rfl, inv, (far''.sides (far''.fast.formed_in (f := f) ha)).flew_in hc' ha idle, Homes.flew homes.called hc', same⟩
      simp only [State.roundOn, veilT, pad_mine ha]
      exact Prod.ext rfl (flew_veil (by rw [formed_in ha, formed_in ha, ev]) rfl)
    · rw [PMF.pure_map]
      exact Pair.pure ⟨rfl, Prod.ext rfl (flew_veil ev rfl), rfl, rfl, inv, far''.flew_in hc' ha idle, Homes.flew homes.called hc', same⟩
  all_goals exact quiet
/-- The pads among parties outside C in both games. -/
theorem pads_pair {π : Table G} {u : FastState G} {d : Transcript G} {P : Prop} (side : Sides K C s l u) (hl : l.lookup d = some π) (hP : P ↔ ¬ Used C s d) :
    Pair (fun y V => y.2.lookup d = some y.1 ∧ outer C F d y.1 = outer C F d π ∧ veilL C y.2 = veilL C l ∧ Sides K C s y.2 u ∧ (K.keeps → V = inner C d y.1) ∧
        (¬ K.keeps → V = 0)) (again C P d (π, l))
      (if K.keeps then (u.pads.lookup d).elim ((unif (Table G)).map (inner C d)) PMF.pure else PMF.pure 0) := by
  unfold again
  by_cases us : Used C s d
  · rw [if_neg fun q => hP.1 q us]
    split_ifs with k
    · rw [side.pads k d, if_pos us, hl]
      exact Pair.pure ⟨hl, rfl, rfl, side, fun _ => rfl, fun n => (n k).elim⟩
    · exact Pair.pure ⟨hl, rfl, rfl, side, fun n => (k n).elim, fun _ => rfl⟩
  · have one (π' : Table G) : (relink C l d π').lookup d = some (merge C π π') ∧ outer C F d (merge C π π') = outer C F d π ∧
        veilL C (relink C l d π') = veilL C l ∧ Sides K C s (relink C l d π') u :=
      ⟨by rw [lookup_relink, hl, Option.map_some, if_pos rfl], funext fun _ => outer_merge, veilL_relink, side.links fun d' hd => by
        rw [lookup_relink]; simp only [if_neg fun e : d' = d => us (e ▸ hd), Option.map_id']⟩
    rw [if_pos (hP.2 us)]
    split_ifs with k
    · rw [side.pads k d, if_neg us]
      exact Pair.both _ fun π' _ => ⟨(one π').1, (one π').2.1, (one π').2.2.1, (one π').2.2.2, fun _ => inner_merge.symm, fun n => (n k).elim⟩
    · exact Pair.draw_left _ fun π' _ => Pair.pure ⟨(one π').1, (one π').2.1, (one π').2.2.1, (one π').2.2.2, fun n => (k n).elim, fun _ => rfl⟩
theorem turn_out (S : Set K g C) (sub : F ⊆ C) (far : Far K C s l opened h₂) (homes : Homes L s) (inv : K.Inv t) (hc : s.runs[c]? = some a) (ha : a.party ∉ C)
    (idle : a.wait = none ∧ a.result = none ∧ a.party ∈ a.transcript.task.signers) (same : h₂.buf = h.buf ∧ h₂.lost = h.lost ∧ h₂.used = h.used)
    (hask : ∀ v, lawWith (K.static g C) (ask v) y₀ =
      (State.fastSettle (K.hooks g C) (num C s c) v p h₂.s t).map fun r => (r.1.1, w', { h₂ with s := r.1.2 }, r.2)) :
    Pair (Turns K C L opened w' h) (K.turn g C true F c a x p s l t)
      (lawWith (K.static g C) (turnB g C F (veilS C s) (veilL C l) c (veilO C a) x p ask) y₀) := by
  have far' := far.called_out (g := g) (p := p) ha
  have ev := called_veil (g := g) (C := C) (s := s) (a := a) (p := p)
  have hc' : (s.called g a p).runs[c]? = some a := by rw [runs_called]; exact hc
  have nc : num C (s.called g a p) c = num C s c := num_parties (by rw [runs_called]) c
  simp only [brief_kit t h₂.s (far.cut.at hc ha)] at hask
  unfold Kit.turn turnB
  have quiet (e : lawWith (K.static g C) (ask x) y₀ = PMF.pure (.quiet, w', { h₂ with s := h₂.s.called g a p }, t)) :
      Pair (Turns K C L opened w' h) (PMF.pure (.quiet, s.called g a p, l, t))
      (lawWith (K.static g C) ((fun _ => (Response.quiet, veilS C ((veilS C s).called g (veilO C a) p), veilL C l)) <$> ask x) y₀) := by
    rw [lawWith_map, e, PMF.pure_map]
    exact Pair.pure ⟨rfl, by rw [ev], rfl, rfl, inv, far', homes.called, same⟩
  revert hask
  rcases p.head g with _ | _ | ⟨f, k⟩ | _
  case send =>
    intro hask
    dsimp only
    rw [lawWith_seq, PMF.bind_bind, veilO_transcript]
    refine (link_pair (C := C) (l := l) a.transcript y₀).bind ?_
    rintro ⟨π, l'⟩ _ ⟨rfl, hl, old⟩
    have far'' := far'.sides (u := (s.called g a p).fast) (far'.fast.links fun d hd => old d (far'.fast.linked d hd))
    rw [lawWith_seq, hask, veilO_who, veilT, outer_merge]
    simp only [if_neg ha, Kit.pad, Kit.padAt, last_out far'.fast.marks ha, PMF.bind_map, PMF.map_comp]
    by_cases ho : f.holds ((s.called g a p).last a)
    · simp only [if_pos ho, PMF.map_comp, PMF.bind_bind, PMF.bind_map]
      refine (pads_pair (F := F) far''.fast hl (by simp [ha, ho, Used])).bind fun y V r => ?_
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
      have same' : K.round a f (h₂.s.called g a p) (V a.party) = K.round a f (s.called g a p) (inner C a.transcript y.1 a.party) := by
        rw [S.fine.round_cut a f _ _ _ far'.runs far'.fast.marks]
        by_cases k : K.keeps
        · rw [r5 k]
        · rw [S.fine.round_free k, S.fine.round_free k a f _ (inner C a.transcript y.1 a.party)]
      rw [pad_split sub idle.2.2 ha, r2, same']
      refine Pair.draw _ fun m hm => Pair.pure ⟨r3.symm, ?_, rfl, rfl, S.fine.round_inv _ _ _ _ _ inv m hm, ?_, Homes.flew homes.called hc', same⟩
      · exact Prod.ext rfl (flew_veil (by rw [formed_out ha, ev]) veilO_idem)
      · exact nc ▸ (far''.sides (r4.formed_out (f := f) ha r1 r5)).flew_out hc' ha idle
    · rw [again, if_neg fun q => ho q.2.2.1]
      simp only [if_neg ho, PMF.pure_bind, PMF.pure_map]
      exact Pair.pure ⟨rfl, Prod.ext rfl (flew_veil ev veilO_idem), rfl, rfl, inv, nc ▸ far''.flew_out hc' ha idle, Homes.flew homes.called hc', same⟩
  all_goals exact fun hask => quiet ((hask x).trans (PMF.pure_map ..))
end MoulinHelped.Adaptive.Wrap
