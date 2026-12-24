import Graupel.Turns.Whole.Proof.JoinOpen
/-! Graupel with tokens, from ideal pads to stored shares: the opening of w keeps the invariant. -/
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Ground (handle_kind)
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w : World C S} {r : ℕ} {i : Fin 56}

theorem opened_content {a : At S} {W : Content S} {h st c v n t l} (B i k) : (G.opened w a W h st c v n t l).content B i k =
    if B = W.toFixed ∧ i = a.i ∧ k = a.party then some W else w.content B i k := by
  by_cases e1 : B = W.toFixed <;> by_cases e2 : i = a.i <;> by_cases e3 : k = a.party <;> simp [opened, e1, e2, e3]
theorem kept_opens (nm : Names) (z : G.Inv s w) : G.Kept w s (.opens r i) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next a W m T =>
  obtain ⟨rfl, rfl, hold, ⟨c, own, blk, h, u, e, k⟩, mu, log, mem⟩ := show G.Trying s w r i (.marked ..) from T ▸ z.ran.tries r i
  have low {n} (l : 2 < n) : (s.tries a.run a.i).rank < n := by rw [T]; exact l
  have d := z.due (x := .w W.toFixed a.i) hold (low (by decide : 2 < 3))
  have none := z.unsent (x := .w W.toFixed a.i) hold (low (by decide : 2 < 3))
  by_cases clear : Up.Pad.Clear (pads G.R G.N) (.w W.toFixed a.i :: w.asked)
  swap; · exact (lost_opens u k e d clear).map fun _ _ f => f.elim
  obtain ⟨lt, hb⟩ := (z.ran.coined hold).2.block blk
  have ready (l) := moment_ready (m := m) (body := (w.body h).2) z hold l nm (low (by decide)) clear log mem lt
  have holds (l k o) := (moment_holds (m := m) (body := (w.body h).2) z hold l k o).1
  refine (sim_opens u k e d _ fun l => ⟨ready l, fun j o => ⟨_, z.has (holds l j o)⟩,
    fun j o k o' t => (holds_same (holds l j o) (t ▸ holds l k o')).1, moment_value z hold l blk hb⟩).map ?_
  rintro _ w' ⟨v, n, rfl, hw⟩ al
  dsimp only at hw
  set M := G.moment w a W m (w.body h).2
  set α := streamsOf G.top W.tau W.task.nb ⟨a.i / 7, lt⟩
  set Y := G.shown W.task.target (w.share W.task) M α
  let V := G.onW a W.task.set (w.share W.task a.party)
  obtain ⟨t, l, rfl⟩ : ∃ t l, w' = G.opened w a W h (.w (W.rid G.N) a.i a.party) c v n t l := by
    split_ifs at hw; exacts [let ⟨_, _, _, _, e⟩ := hw; ⟨_, _, e⟩, ⟨_, _, hw⟩]
  set w' := G.opened w a W h (.w (W.rid G.N) a.i a.party) c v n t l
  have blocks : t.blocks = w.t.blocks := by
    split_ifs at hw; exacts [let ⟨_, _, _, _, e⟩ := hw; congrArg (·.t.blocks) e, congrArg (·.t.blocks) hw]
  have lm := later_put (s := s) (r := a.run) (i := a.i) (y := .opened a W) (by simp [T, Try.rank])
  have fresh : w.content W.toFixed a.i a.party = Option.none := by
    rcases o : w.content W.toFixed a.i a.party with _ | W'
    · rfl
    · simpa [none] using (z.padded.content _ _ _ _ o).1
  have g : G.Grow (some h) s _ w w' := ⟨lm, keeps_open e _ n, List.subset_cons_self .., List.Subset.refl _,
    send_keeps (v := V) none, fun B i k W' o => by
      rw [opened_content, if_neg fun p => by simp [p.1, p.2.1, p.2.2, fresh] at o]; exact o, fun h' _ _ v d =>
      ⟨by simpa [w', opened, State.openAt, show h' ≠ h from fun x => d (x ▸ rfl)] using v, rfl, rfl⟩,
    fun _ _ _ => id⟩
  have sent : w'.sent (.w W.toFixed a.i) a.party = some (a.run, v) := (send_sent (v := V) ..).trans (if_pos ⟨rfl, rfl⟩)
  have cont : w'.content W.toFixed a.i a.party = some W := (opened_content ..).trans (if_pos ⟨rfl, rfl, rfl⟩)
  have mine : w'.lots.stage h = .opened (.w (W.rid G.N) a.i a.party) (c, G.written w a W h v) := by
    simp [w', opened, State.openAt]
  have rank : 3 ≤ ((s.put a.run a.i (.opened a W)).tries a.run a.i).rank := by rw [put_self]; exact le_rfl
  have told (W' ρ i' ct k) : w'.sent (.l W' ρ i' ct) k = w.sent (.l W' ρ i' ct) k :=
    (send_other (w := w) (u := v) (a := a) (x := .w W.toFixed a.i) (v := V) (by simp)).1
  have full {W' i'} (f : G.Full w' W' i') : G.Full w W' i' ∨ W' = W ∧ i' = a.i ∧
      ∀ k ∈ ((Input.w W.toFixed a.i).hon G.R).erase a.party, w.content W.toFixed a.i k = some W := by
    by_cases p : W'.toFixed = W.toFixed ∧ i' = a.i
    · obtain ⟨p, rfl⟩ := p
      obtain rfl : W = W' := Option.some.inj (cont.symm.trans (p ▸ f a.party (p ▸ d.1)))
      exact .inr ⟨rfl, rfl, fun k o => by simpa [w', opened_content, ne_of_mem_erase o] using f k (mem_of_mem_erase o)⟩
    · exact .inl fun k o => ((opened_content ..).trans (if_neg fun x => p ⟨x.1, x.2.1⟩)).symm.trans (f k o)
  refine (fun p (b : _ ∧ _) => ⟨al, g.sealed z.sealed (z.sealed.apart.openAt e _ n) (fun h' st y v => ?_) rfl,
    z.ran.put g ⟨rfl, rfl, blk, cont, _, sent⟩ nofun rfl (fun h' o => ⟨?_, fun a' B c' ⟨_, h'', x, _, y⟩ x' => ?_⟩),
    g.based z.sealed z.based rfl rfl blocks fun _ _ => id, g.pad z.padded p fun B i k W' o => ?_, b.1, b.2, z.stored⟩) (fun y k => ?_) ?_
  rotate_left 2
  · by_cases o : h' = h
    · obtain ⟨rfl, -⟩ : Up.Stem.w (W.rid G.N) a.i a.party = st ∧ (c, G.written w a W h _) = y := by simpa [o, mine] using v
      exact .inr ⟨_, rfl, List.mem_cons_self, d.1⟩
    · exact .inl (by simpa [w', opened, State.openAt, o] using v)
  · cases o; rw [(handle_kind u).1]; nofun
  · cases o; cases x.symm.trans x'; cases k.symm.trans y; exact ⟨rfl, rfl⟩
  · rw [opened_content] at o; split_ifs at o with p
    · obtain ⟨rfl, rfl, rfl⟩ := p; cases o; exact .inr ⟨by simp [sent], rfl, log, h, c, _, own, mine⟩
    · exact .inl o
  · by_cases p : y = .w W.toFixed a.i ∧ k = a.party
    · obtain ⟨rfl, rfl⟩ := p
      exact .inr ⟨_, _, sent, List.mem_cons_self, d.1, hold, rank, _, (send_memo ..).trans (if_pos ⟨rfl, rfl⟩), _,
        z.has hold, a.b, blk, rfl⟩
    · exact .inl (send_other (v := V) p)
  split_ifs at hw with last
  swap
  · obtain ⟨rfl, rfl⟩ : t = w.t ∧ l = w.read := ⟨congrArg (·.t) hw, congrArg (·.read) hw⟩
    exact ⟨g.boxed z.boxed rfl rfl rfl (fun _ _ _ => rfl) (fun W' i' _ f => (full f).resolve_right fun p => last fun k o =>
      (z.padded.content _ _ _ _ (p.2.2 k o)).1) (fun W' ρ i' ct u k o => told .. ▸ u k o) (send_low (v := V) (by decide : 3 < 7)),
      g.drawn z.drawn rfl⟩
  obtain ⟨hv, tk, l', tok, hw⟩ := hw
  obtain ⟨rfl, rfl⟩ : t = _ ∧ l = _ := ⟨congrArg (·.t) hw, congrArg (·.read) hw⟩
  have all := z.all lm last hold rank
  replace holds := holds last
  have new : w.t.stage (W.rid G.N, a.i) = .new := (ready last).2.1
  have stage (τ) (p : τ ≠ (W.rid G.N, a.i)) : w'.t.stage τ = w.t.stage τ := update_of_ne p ..
  have here : w'.t.stage (W.rid G.N, a.i) = (M.pick G.top G.T Y.1).elim .over fun o =>
    .picked ⟨M, α, o.1, o.2, tk, Y.2⟩ := update_self ..
  have named : M.m.isSome ↔ ∀ k ∈ ((Input.w W.toFixed a.i).hon G.R).erase a.party, w.content W.toFixed a.i k = some W := by
    simp only [M, moment]; split_ifs with p; exacts [iff_of_true rfl p, iff_of_false nofun p]
  have runs (k) (p : k ∈ W.hon G.R) : ∃ y, w'.sent (.w W.toFixed a.i) k = some (M.who k, y) := by
    by_cases x : k = a.party
    · exact ⟨v, by simpa [x, M, moment] using sent⟩
    · obtain ⟨y, -, p, -⟩ := (moment_holds (m := m) (body := (w.body h).2) z hold last k p).2 x
      exact ⟨y, (g.sent _ _ _ p).1⟩
  have loose (o) : ¬ G.Steers w.lots W a.i o := fun st => (st.1 _ d.1).1 ⟨h, by rw [own]; exact e⟩
  have apart {W' i'} (n' : (W'.hon G.R).Nonempty) (f : G.Full w W' i') : (W'.rid G.N, i') ≠ (W.rid G.N, a.i) := fun p => by
    have := z.boxed.staged W' i' n' f
    rw [p, new] at this; exact this
  refine ⟨⟨fun W' i' n' f => ?_, fun τ p => ?_, fun x p => ?_, ?_, fun x p => ?_, fun W' i' n' f => ?_,
    fun _ _ p => g.tests z.boxed p⟩, g.more z.drawn (List.append_assoc ..).symm (List.nodup_append.2 ⟨tok.1, cells_nodup _ holds,
      fun c u c' u' t => ?_⟩) fun c u => (List.mem_append.1 u).elim (fun u => ?_) fun u => ?_⟩
  rotate_right 4
  · rcases full f with f' | ⟨rfl, rfl, one⟩
    · exact g.crewed (z.boxed.crewed W' i' n' f') (update_of_ne (apart n' f') ..) rfl
        fun _ _ _ _ _ _ => send_low (x := .w _ _) (v := V) (by decide : 3 < 7) _ _ onZ_rank
    refine ⟨⟨tk, update_self .., fun k p => let ⟨y, u⟩ := runs k p; ⟨_, y, u, tok.2.2 (named.2 one) k p⟩⟩,
      fun k a' ρ o ls t _ p => ?_⟩
    obtain ⟨⟨r', y⟩, p⟩ := Option.isSome_iff_exists.1 (send_low (x := .w _ _) (v := V) (by decide : 3 < 7) _ _ onZ_rank p)
    obtain ⟨-, -, -, -, _, -, _, -, p⟩ := z.padded.sent _ _ _ _ p
    obtain ⟨_, _, -, st, -⟩ := formed_onZ.1 p
    exact (loose _ (t ▸ st)).elim
  · obtain ⟨-, _, -, rfl⟩ := tok.2.1 c u
    obtain ⟨_, -, rfl⟩ := mem_cells u'
    exact absurd (congrArg (·.2.2) t) nofun
  · obtain ⟨ms, k, p, rfl⟩ := tok.2.1 c u
    have one := named.1 ms
    have f : G.Full w' W a.i := fun k p => by
      by_cases x : k = a.party
      exacts [x ▸ cont, g.content _ _ _ _ (one k (mem_erase.2 ⟨x, p⟩))]
    refine ⟨fun ⟨k', W', h1, h2, h3⟩ => ?_, k, W, g.holds _ _ _ (holds k p), f k p, .inl f⟩
    obtain ⟨rfl, t⟩ := holds_same (holds k p) h1
    by_cases x : k = a.party
    · simp [← t, x, fresh] at h2
    obtain rfl : W = W' := Option.some.inj ((one k (mem_erase.2 ⟨x, p⟩)).symm.trans (t ▸ h2))
    exact h3.elim (fun f => by simpa [fresh] using f _ d.1) fun ⟨⟨_, st⟩, _⟩ => loose _ st
  · obtain ⟨k, u', rfl⟩ := mem_cells u
    exact g.noise (holds k u') (z.not_all hold (low (by decide : 2 < 3))) all
  · rcases full f with f' | ⟨rfl, rfl, one⟩
    · rw [stage _ (apart n' f')]
      exact g.staged (z.boxed.staged W' i' n' f') fun ρ ct u k o => told .. ▸ u k o
    · have st := moment_steers (n := n) (x := G.written w a W' h v) z rfl e own d.1 (fun _ => z.clean_w nm fun y o =>
        clear _ List.mem_cons_self _ (List.mem_cons_of_mem _ o)) mu one hv
      rw [here]
      rcases o : M.pick G.top G.T Y.1 with _ | o <;> rw [o] at st
      · exact .inl st
      refine ⟨⟨rfl, rfl, rfl, hb ▸ blk, st, runs, (shown_eq _ _ M α rfl).2, rfl, fun k p => z.has (holds k p), rfl,
        tok.2.2 (named.2 one)⟩, fun ρ ct u => ?_⟩
      · simpa [told, z.unsent (x := .l W' ρ a.i ct) hold (low (by decide : 2 < 5))] using u _ d.1
  · by_cases x : τ = (W.rid G.N, a.i)
    · subst x; exact ⟨_, rfl, List.mem_cons_self, all⟩
    · exact g.begins z.boxed (stage τ x ▸ p)
  · rcases List.mem_cons.1 p with rfl | p
    exacts [⟨_, a.i, g.agreed (moment_agreed z hold last), Nat.lt_succ_iff.1 lt, rfl, all⟩, g.uses z.boxed (fun _ _ _ => rfl) p]
  · refine (Nat.succ_le_succ z.boxed.count).trans (Set.ncard_lt_ncard ⟨fun τ => g.counted, fun sub => ?_⟩ (Set.toFinite _))
    exact moment_uncounted z hold last (low (by decide)) clear
      (sub (a := (W.sid G.N, a.i)) ⟨⟨_, log, rfl, mem⟩, _, rfl, List.mem_cons_self, all⟩)
  · by_cases one : ∀ k ∈ ((Input.w W.toFixed a.i).hon G.R).erase a.party, w.content W.toFixed a.i k = some W
    · have : w'.t.mus = W.mu :: w.t.mus := by simp only [w', opened, Up.Tokens.Tries.after, moment, if_pos one, mu, Option.elim]
      rcases List.mem_cons.1 (this ▸ p) with rfl | p
      · refine ⟨_, log, rfl, fun k o => ?_⟩
        by_cases x : k = a.party
        exacts [x ▸ log, (z.padded.content _ _ _ _ (one k (mem_erase.2 ⟨x, o⟩))).2.2.1]
      · exact g.signed (z.boxed.mus x p)
    · have : w'.t.mus = w.t.mus := by simp only [w', opened, Up.Tokens.Tries.after, moment, if_neg one, Option.elim]
      exact g.signed (z.boxed.mus x (this ▸ p))
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
