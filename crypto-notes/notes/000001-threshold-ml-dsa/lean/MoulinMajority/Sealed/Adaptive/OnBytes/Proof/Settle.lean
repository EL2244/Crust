import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleFall
/-! # Private tables that are read once are the game's own draws -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V} {s : St G}

/-- Identifiers name runs that have started. -/
def Named (n : ℕ) (I : SessionId G) : Prop := (∀ j c, I.2.1 j = some (.inl c) → c < n) ∧ ∃ j c, I.2.1 j = some (.inl c)
def Known (w : World G) : Prop := Below' w ∧ ∀ a ∈ w.runs, a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers ∧
  ∀ I ∈ a.transcript.sid, Named w.runs.length I
theorem Known.set {w w' : World G} (h : Known w) {c a} (rs : w'.runs = w.runs.set c a) (tb : ∀ x ∈ w'.tables, x ∈ w.tables ∨ a.transcript.sid = some x.1)
    (u : a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers ∧ ∀ I ∈ a.transcript.sid, Named w.runs.length I) : Known w' := by
  have ln : w'.runs.length = w.runs.length := by rw [rs, List.length_set]
  refine ⟨fun x m => ln ▸ (tb x m).elim (fun m => h.1 x m) fun m => u.2 _ m, fun b m => ln ▸ ?_⟩
  rw [rs] at m
  exact (List.mem_or_eq_of_mem_set m).elim (h.2 b) fun e => e ▸ u
theorem known_move (x : Move G) (h : Known s.z.w) : Tr (move x) s fun _ s' => Known s'.z.w ∧ Kept s s' ∧ s'.γ = s.γ := by
  cases x with
  | reply c r p =>
    refine (tr_reply fun _ _ _ _ m => by cases m).mono fun y s' ⟨u, q⟩ => ?_
    obtain ⟨⟨-, ⟨w, -⟩ | ⟨a, ma, w⟩⟩, g⟩ | ⟨a, κ, l, w, v, ma, hw, bl, tb, dt, op, c₁, a', c₂, c₃, c₄, -⟩ := q
    · exact ⟨w ▸ h, u, g⟩
    · exact ⟨h.set (a := { a with wait := none }) (by rw [w]) (fun x m => .inl (by rwa [w] at m)) (h.2 a (List.mem_of_getElem? ma)), u, g⟩
    obtain ⟨I, hI⟩ : ∃ I, (moved a r).transcript.sid = some I := by simp [moved, Transcript.sid, List.getLast?_cons]
    have tb := tb I hI
    refine ⟨h.set (a := a') (by rw [c₂]; obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb <;> rfl) (fun x m => ?_)
      ⟨by rw [c₃, c₄]; exact (h.2 a (List.mem_of_getElem? ma)).1, fun J m => ?_⟩, u, ?_⟩
    · rw [c₁] at m
      obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb
      · exact .inl m
      · exact (List.mem_cons.1 m).elim (fun e => .inr (by rw [c₄, e]; exact hI)) .inl
    · rw [c₄] at m
      by_cases n : a.transcript.past = []
      · simp only [owned, moved, Transcript.sid, n, List.getLast?_singleton, Option.map_some, Option.mem_def, Option.some.injEq] at m
        subst m
        refine ⟨fun j c e => ?_, a.party, c, by simp only [if_pos (h.2 a (List.mem_of_getElem? ma)).1, (bl n).1]⟩
        dsimp only at e; split_ifs at e
        exact (bl n).2 j c (Option.some.inj e)
      · exact (h.2 a (List.mem_of_getElem? ma)).2 J ((@moved_sid G (Bad.of s.z.fallen) _ _ n).symm.trans m)
    · have e₁ : s'.γ.tab = s.γ.tab := tb.elim (·.2.2) fun ⟨_, _, _, e⟩ => e
      have e₂ : s'.γ.eat = s.γ.eat := dt.elim (·.2) fun ⟨_, _, e, _⟩ => by cases e
      obtain ⟨_, _, ⟨_, _, _⟩⟩ := s'
      obtain ⟨_, _, ⟨_, _, _⟩⟩ := s
      dsimp only at e₁ e₂ op ⊢; rw [e₁, e₂, op]
  | look => exact (tr_move (x := .look) (fun _ _ _ e => by cases e) (ends_look s.z)).mono fun _ _ q => ⟨q.1.2 ▸ h, q.2⟩
  | online x => exact (tr_online x none).mono fun _ _ q => ⟨q.1 ▸ h, q.2⟩
  | abort c =>
    refine (tr_move (x := .abort c) (fun _ _ _ e => by cases e) (ends_abort c s.z)).mono fun _ _ q => ⟨?_, q.2⟩
    obtain ⟨-, w, -⟩ | ⟨a, ma, w, -⟩ := q.1 <;> dsimp only at w
    · exact w ▸ h
    · exact h.set (a := { a with wait := none }) (by rw [w]) (fun x m => .inl (by rwa [w] at m)) (h.2 a (List.mem_of_getElem? ma))
  | start j t =>
    refine (tr_move (x := .start j t) (fun _ _ _ e => by cases e) (ends_start j t s.z)).mono fun _ s' q => ⟨?_, q.2⟩
    obtain w | ⟨-, ⟨mem, -⟩, tb, a, rs, pa, d, -⟩ := q.1 <;> dsimp only at *
    · exact w ▸ h
    have le : s.z.w.runs.length ≤ s'.z.w.runs.length := by rw [rs]; simp
    refine ⟨fun x m => ⟨fun j c e => ((h.1 x (tb ▸ m)).1 j c e).trans_le le, (h.1 x (tb ▸ m)).2⟩, fun b m => ?_⟩
    rw [rs] at m
    rcases List.mem_append.1 m with m | m
    · exact ⟨(h.2 b m).1, fun I e => ⟨fun j c x => (((h.2 b m).2 I e).1 j c x).trans_le le, ((h.2 b m).2 I e).2⟩⟩
    · cases List.mem_singleton.1 m; rw [d, pa]; exact ⟨mem, nofun⟩
theorem Known.fell {z : Stand G} (h : Known z.w) (j) : Known (z.without j).w := by
  have ln : (z.without j).w.runs.length = z.w.runs.length := List.length_map _
  refine ⟨fun x m => ln ▸ h.1 x m, fun b m => ln ▸ ?_⟩
  obtain ⟨a, m', rfl⟩ := List.mem_map.1 m; exact h.2 a m'
theorem known_driver (p : Prog (Act G) Act.Reply α) {l} (h : Known s.z.w) (e : l = s.z.falls) :
    Tr (p.serve noting l) s fun r s' => Known s'.z.w ∧ r.2 = s'.z.falls ∧ s'.u = s.u ∧ s'.γ = s.γ := by
  induction p generalizing s l with
  | ret a => exact .ret ⟨h, e, rfl, rfl⟩
  | draw q k ih => exact .draw q fun b => ih b h e
  | ask x k ih =>
    refine Tr.bind (p := noting x l) (Q := fun r s' => Known s'.z.w ∧ r.2 = s'.z.falls ∧ s'.u = s.u ∧ s'.γ = s.γ) ?_ fun y _ u =>
      (ih y.1 u.1 u.2.1).mono fun _ _ v => ⟨v.1, v.2.1, v.2.2.1.trans u.2.2.1, v.2.2.2.trans u.2.2.2⟩
    cases x with
    | move x => exact .map _ ((known_move x h).mono fun _ _ u => ⟨u.1, e.trans u.2.1.2.symm, u.2.1.1, u.2.2⟩)
    | fall j =>
      refine .map _ ((tr_fell j).mono fun _ _ q => ?_)
      obtain ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := q
      exacts [⟨h, e, rfl, rfl⟩, ⟨h.fell j, congrArg (· ++ [j]) e, rfl, rfl⟩]
def origin (G : Setup) : St G := ⟨.init, {}, fun _ => none, fun _ => none, ∅⟩
theorem idle_sample (q : PMF α) : Idle (G := G) (sample q) := fun _ => .draw q fun _ => .ret .refl
theorem tr_falls [Bad] {F : List (Party G)} (l : List (Party G)) (m : ∀ j ∈ l, j ∈ F) (h : Inv ⟨[], [], [], [], F⟩ s) :
    Tr (l.mapM fun j => aid (.fall j)) s fun _ => Inv ⟨[], [], [], [], F⟩ := by
  induction l generalizing s with
  | nil => exact .ret h
  | cons j l ih =>
    rw [List.mapM_cons]
    refine (tr_fall fun x salt _ e _ => by obtain ⟨_, u, -⟩ := h.eat x salt e; cases u).bind fun _ _ e => (ih (fun i u => m i (.tail _ u)) ?_).bind fun _ _ u => .ret u
    exact e ▸ h.dropped (h.vault ▸ m j (.head _))
theorem tr_first : Tr (first D) (origin G) fun r s => Now r.2 s := by
  refine (known_driver _ ⟨fun _ m => (by cases m), fun _ m => by cases m⟩ rfl).bind fun ⟨⟨v, keep⟩, F⟩ s ⟨h, f, u, g⟩ => (idle_online _ s).bind fun _ s₁ u₁ =>
    (idle_sample _ s₁).bind fun _ s₂ u₂ => ?_
  let _ := Bad.of F.toFinset
  refine (tr_falls (F := F) F (fun _ => id) (Inv.still ⟨⟨h.1, fun _ _ => by rw [g]; rfl, nofun, nofun, nofun, fun _ _ e => (by rw [g] at e; cases e),
    fun _ _ e => (by rw [g] at e; cases e), nofun, nofun, fun _ m => (by rw [u] at m; cases m), f, fun _ => ?_⟩, fun _ => List.nil_suffix⟩ (u₁.trans u₂))).bind
    fun _ _ h => .ret h
  exact mem_bad.trans (List.mem_toFinset.trans (f ▸ .rfl))
theorem tr_play (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (b : Books D) (h : Now b s) :
    Tr (p.serve front b) s fun r s' => Now r.2 s' := by
  induction p generalizing b s with
  | ret a => exact .ret h
  | draw q k ih => exact .draw q fun y => ih y b h
  | ask x k ih => exact (tr_front x h).bind fun r _ u => ih r.1 r.2 u
theorem tr_all (pick : Pick D α β) (A) : Tr (Hop.play (first D) front (lastBy pick) A) (origin G) fun _ _ => True :=
  tr_first.bind fun y _ h => (tr_play (A y.1) y.2 h).bind fun _ s _ => (idle_online _ s).bind fun _ _ _ => .ret trivial

theorem books_run (pick : Pick D α β) (A) : (booksBy D pick).run A () = Hop.play (first D) front (lastBy pick) A := by
  have (p : Calls G β) (t) : Prod.fst <$> (alone p).serve (Common.keeps (booksBy D pick).ν) t = p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [← this (Hop.play ..) fun _ => none, alone, via_play]; rfl
/-- The shelf over the game is the host right. -/
theorem routed (p : Calls G α) (u : Shelf G) (z : Stand G) : (p.serve route u).serve (Hop.under Cell.Ans Stand.answer) z =
    (fun r => ((r.1, r.2.2), r.2.1)) <$> p.serve right (z, u) := by
  have cells {β : Type} (q : Cells G β) (z : Stand G) : (q.via fun c => (.ask (.inr c) .ret : Prog (Act G ⊕ Cell G) (Two Act.Reply Cell.Ans) _)).serve
      (Hop.under Cell.Ans Stand.answer) z = (·, z) <$> up q := by
    induction q with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
  induction p generalizing u z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u z)
  | ask x k ih =>
    show Prog.serve _ (route x u >>= _) z = _ <$> (right x (z, u) >>= _)
    rw [serve_then, _root_.map_bind]
    rcases x with x | x
    · show (second (z.answer x.1) >>= _) >>= _ = (_ <$> down _) >>= _
      rw [LawfulMonad.bind_assoc, bind_map_left]
      exact congrArg _ (funext fun r => ih ..)
    · show Prog.serve _ (Prog.via _ _) z >>= _ = (_ <$> up _) >>= _
      rw [cells, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih ..)
theorem routed' (p : Calls G (α × Books D)) (u : Shelf G) (z : Stand G) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (Hop.under Cell.Ans Stand.answer) ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve route u) z =
    (fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)) <$> p.serve right (z, u) := by
  rw [Common.serve_map, routed]; simp only [Functor.map_map]
def hosted (x : Threshold.Move (layered D)) (s : Books D × Shelf G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
theorem nested (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (b : Books D) (u z) :
    p.serve (Law.nest hosted (Hop.under Cell.Ans Stand.answer)) ((b, u), z) =
      (fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)) <$> (p.serve front b).serve right (z, u) := by
  induction p generalizing b u z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun y => ih y b u z)
  | ask x k ih =>
    refine (congrArg (· >>= _) (routed' (front x b) u z)).trans ?_
    show _ = _ <$> Prog.serve right (front x b >>= _) (z, u)
    simp only [serve_then, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih ..)
theorem ended (p : Calls G β) (u : Shelf G) (z : Stand G) (W : β × Stand G → Low G Bool) :
    Prog.serve (Hop.under Cell.Ans Stand.answer) (Prod.fst <$> p.serve route u) z >>= W = p.serve right (z, u) >>= fun r => W (r.1, r.2.1) := by
  rw [Common.serve_map, routed, bind_map_left, bind_map_left]
theorem played (pick : Pick D α β) (A) (W : β × Stand G → Low G Bool) : Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (Hop.under Cell.Ans Stand.answer)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}) Stand.init) (Law.nest hosted (Hop.under Cell.Ans Stand.answer))
      (fun a s => Prog.serve (Hop.under Cell.Ans Stand.answer) (Prod.fst <$> (lastBy pick a s.1.1).serve route s.1.2) s.2 >>= W) A =
    (Hop.play (first D) front (lastBy pick) A).serve right (.init, {}) >>= fun r => W (r.1, r.2.1) := by
  simp only [Hop.play, routed', nested, ended, serve_then, LawfulMonad.bind_assoc, bind_map_left]
theorem tie_origin : Tie (origin G).γ (origin G).u ⟨belowLaw G, fun _ => none⟩ fun _ => none :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, nofun, fun _ _ _ _ _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Settle
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Common Common.Hop Settle
theorem game_on {G : Setup} {V α β : Type} {D : Form G V} (ver : β → Stand G → Moulin.Proof.Box.X Bool) (pick : Pick D α β) (A) :
    (lazily G ver true).chance ((booksBy D pick).run A) ≤ (gameFalls ver).chance ((bareBy D pick).run A) := by
  rw [gameFalls, comp_on, chance_on]
  refine le_of_eq_of_le (chance_on _ _ _ _ _) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  have := tr_all pick A ⟨belowLaw G, fun _ => none⟩ (fun _ => none) (fun r => down (ver r.1 r.2.1))
    (fun r => down (ver r.1 r.2.1)) tie_origin fun a b T T' ⟨γ, e, t, _⟩ => by
      subst e
      have := Sim.down (γ := γ) (u := b.2.2) (Ends.any (ver b.1 b.2.1)) T T' pure pure t fun x y _ _ q => by rw [q.1]; exact le_rfl
      simpa only [bind_pure] using this
  refine le_of_eq_of_le ?_ (this.trans (le_of_eq (congrArg (fun p => lazy (belowLaw G) p (fun _ => none) true) ?_)))
  · rw [← books_run]; rfl
  exact (played pick A fun r => down (ver r.1 r.2)).symm
theorem toGame : ToGame := fun _ _ _ _ _ ver pick A _ => game_on ver pick A
end MoulinMajority.Adaptive.Sealed.OnBytes
