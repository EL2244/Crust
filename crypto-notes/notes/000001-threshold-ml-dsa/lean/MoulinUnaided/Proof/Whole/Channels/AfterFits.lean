import MoulinUnaided.Proof.Whole.Channels.AfterKeeps
open MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {γ : Type} {r : ℕ} {j : Party G} {but : ℕ × Party G → Prop}

theorem serve_call {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) :
    (call x).serve h s = h x s := bind_pure (h x s)
def Flat (y : Item G) : Prop := ∀ ts m, y ≠ .request ts m
theorem moved_flat {y : Item G} (hy : Flat y) (l : List γ) : moved (.net r j y) l = none := by
  cases y <;> first | rfl | exact absurd rfl (hy _ _)

theorem pad_net {y : Item G} (hy : Flat y) (z : PadLayer.State G) : PadLayer.answer (net r j y) z =
    (fun o => ((o.1, none), { z with w := (o.2, z.w.2) })) <$> Box.answer (.net r j y) z.w.1 := by
  refine (bind_map_left (fun o : Option Msg × Box.State G => (o.1, o.2, z.w.2)) _ (z.stepped (.net r j y))).trans ?_
  rw [← bind_pure_comp]
  exact bind_congr fun o => by simp only [State.stepped, trip, moved_flat hy]; rfl
theorem flat_coms (l : Listing G) : Flat (.coms l) := fun _ _ h => by cases h
theorem pad_state {x : Call G} {o} (z : PadLayer.State G) {P : Box.State G → Prop} (h : P o.2.1) :
    Yields (fun y : (Option Msg × Option Long) × PadLayer.State G => P y.2.w.1) (z.stepped x o) := by
  unfold State.stepped
  cases trip x o.1 o.2.1
  exacts [h, fun _ => h]
theorem pad_calm (x : Ask G) (hx : Calm x) (z : PadLayer.State G) : Yields (fun o => Same z.w.1 o.2.w.1) (PadLayer.answer x z) := by
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · have q := up_calm x (by cases x <;> exact hx) z.w.1
    cases x with
    | unpad c => exact same_refl _
    | net r j y => exact Yields.bind (P := fun o => Same z.w.1 o.2.1) (.map q) fun o e => pad_state z (P := Same z.w.1) e
    | turn c y => exact Yields.bind (P := fun o => Same z.w.1 o.2.1) (.map q) fun o e => pad_state z (P := Same z.w.1) e
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact .map (.map q)
  · exact .map (.ite (fun _ => fun _ => same_refl _) fun _ => same_refl _)
  · refine Yields.bind (P := fun o => Same z.w.1 o.2.1) (.map ((Only.serve (Rel := Same) same_refl (fun _ _ _ => Same.trans)
      (fun x s h => up_calm x h s) (only_translate hx) _).mono fun o e => ?_)) fun o e => ?_
    · exact Same.trans (s' := synced z.w) (same_of rfl rfl rfl rfl rfl) (Same.trans e (same_of rfl rfl rfl rfl rfl))
    · unfold State.final
      cases o.1
      exacts [e, fun _ => e]
theorem still_padded {z z' : PadLayer.State G} (h : Keeps but z.w.1 z'.w.1) : padded.Still but z z' :=
  ⟨h.pend, fun r j b p => congrArg (fun a : PartyRun G => PMF.map (held a.stage + ·) (pure 0)) (h.member r j b p), h.left⟩
theorem flat_of_before {y : Item G} (hy : Before y) : Flat y := by rintro _ _ rfl; exact hy
theorem fits_padded : (padded (G := G)).Fits where
  get _ _ := rfl
  calm x z hx := (pad_calm x hx z).mono fun _ => still_padded
  second r j y z hy := by
    refine (show padded.answer (net r j y) z = _ from pad_net (flat_of_before hy) z) ▸ Yields.map ((up_second hy z.w.1).mono fun o e => ?_)
    unfold Second at e
    split_ifs at e ⊢
    exacts [⟨e.1, e.2.1, e.2.2.1, still_padded e.2.2.2⟩, still_padded e]
  third r j l z := by
    have e : padded.answer (net r j (.coms l)) z = _ := pad_net (flat_coms l) z
    rcases up_third (r := r) (j := j) l z.w.1 with ⟨h, -⟩ | ⟨u, hu, L, y, σ, k, ha, -, h⟩
    · exact .inl (e.trans (by rw [h]; rfl))
    · have p : Pend z.w.1 r j := ⟨(List.getElem?_eq_some_iff.1 hu).1, by rw [ha]; trivial⟩
      refine .inr ⟨p, fun σ' => { z with w := (z.w.1.echo r j ⟨.coms l :: L, .opens y l k⟩ σ', z.w.2) }, ?_, fun _ _ => rfl,
        fun _ => ⟨(echo_third ha).1, still_padded (echo_third ha).2⟩⟩
      have := h σ
      rw [← ha, put_self] at this
      refine .inl ⟨σ, (PMF.pure_map _ _).trans (congrArg PMF.pure ((add_zero _).trans ?_)), e.trans (by rw [this]; rfl)⟩
      exact congrArg (held ·.stage) ha

structure Stays (but : ℕ × Party G → Prop) (m m' : Sim G) : Prop where
  keeps : Keeps but m.s m'.s
  told : ∀ r < m.s.runs.length, m'.told r = m.told r
theorem stays_refl (m : Sim G) : Stays (fun _ => False) m m := ⟨same_refl _, fun _ _ => rfl⟩
theorem Stays.trans {m m' m'' : Sim G} (h : Stays (fun _ => False) m m') (h' : Stays but m' m'') : Stays but m m'' :=
  ⟨Same.trans h.keeps h'.keeps, fun r l => (h'.told r (l.trans_le h.keeps.length)).trans (h.told r l)⟩
theorem play_calm (x : Call G) (hx : Quiet x) {m m' : Sim G} (h : Stays (fun _ => False) m m') :
    Yields (fun o => Stays (fun _ => False) m o.2) (m'.play x) :=
  .play ((up_calm x hx m'.s).mono fun _ e => h.trans ⟨e, fun _ _ => rfl⟩)
theorem before_stays {ok} {y : Item G} (hy : ∀ l, y ≠ .coms l) (m : Sim G) :
    Yields (fun m' => m'.s = m.s ∧ m'.told = m.told) (m.before ok r j y) := by
  unfold Sim.before
  cases m.s.runs[r]? with
  | none => exact ⟨rfl, rfl⟩
  | some u =>
    refine .ite (fun _ => ?_) fun _ => ⟨rfl, rfl⟩
    split
    exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, absurd rfl (hy _), ⟨rfl, rfl⟩]
theorem sim_calm (x : Call G) (m : Sim G) (hx : Quiet x) : Yields (fun o => Stays (fun _ => False) m o.2) (Sim.answer x m) := by
  have wave {c a n f} : Stays (fun _ => False) m { m with s := m.s.request c a, notes := n, found := f } :=
    ⟨same_of rfl rfl rfl rfl rfl, fun _ _ => rfl⟩
  have told {s t n f} (h : Same m.s s) : Stays (fun _ => False) m ⟨s, update m.told m.s.runs.length t, n, f⟩ :=
    ⟨h, fun r l => update_of_ne l.ne _ _⟩
  cases x with
  | keygen N =>
    show Yields _ (m.make N)
    unfold Sim.make; split
    · next e => repeat first | exact .pure (told (same_made (lt_of_make e))) | refine .any fun _ => ?_
    · exact stays_refl m
  | batch P key nb y =>
    show Yields _ (m.batch P key nb y)
    unfold Sim.batch; split
    · next e => repeat first | exact .pure (told (same_batch (lt_of_batch e))) | refine .any fun _ => ?_
    · exact stays_refl m
  | reshare P key N =>
    show Yields _ (m.reshare P key N)
    unfold Sim.reshare; split
    · next e => repeat first | exact .pure (told (same_hand (lt_of_hand e))) | refine .any fun _ => ?_
    · exact stays_refl m
  | net r j y =>
    exact (before_stays hx.2 m).bind fun m' e => play_calm _ hx ⟨e.1 ▸ same_refl _, fun _ _ => by rw [e.2]⟩
  | turn c y =>
    unfold Sim.answer Sim.judged
    dsimp only
    split
    exacts [.map (.all fun _ => wave), play_calm _ hx (stays_refl m)]
  | unpad c =>
    unfold Sim.answer Sim.judged
    dsimp only
    split
    · refine .ite (fun _ => Yields.bind (P := Stays (fun _ => False) m) ?_ fun m' e => play_calm _ hx e) fun _ => stays_refl m
      unfold Sim.aim
      dsimp only
      split
      exacts [.map (.all fun _ => wave), .map (.all fun _ => wave), .map (.all fun _ => wave), stays_refl m]
    · exact play_calm _ hx (stays_refl m)
  | _ => exact play_calm _ hx (stays_refl m)
abbrev simSide : (x : Ask G ⊕ Empty) → Sim G → Box.Boxed (Two Ask.Reply Nothing x × Sim G)
  | .inl y, m => (Join.translate y).serve Sim.answer m | .inr e, _ => e.elim
theorem sim_net {y : Item G} (hy : Flat y) (z : Kept G × Sim G) : simulated.answer (net r j y) z =
    (fun o => ((o.1, none), z.1, o.2)) <$> Sim.answer (.net r j y) z.2 := by
  show _ <$> (Prog.bind ((Join.translate (net r j y)).serve Sim.answer z.2) _) = _
  rw [Join.translate, serve_call, ← bind_pure_comp, ← bind_pure_comp]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun o => ?_))
  simp only [PadLayer.cover, moved_flat hy, Option.map_none, Option.bind_fun_none]
  rfl
def Side : Ask G ⊕ Empty → Prop | .inl y => Calm y | .inr e => e.elim
theorem only_unpads (L : Seen G) (l : List ℕ) : Only Side (unpads L l) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
theorem only_cover (x : Call G) (m k) : Only Side (PadLayer.cover x m k) := by
  have mask (y j r L l) : Only Side (PadLayer.mask y j r L l k) := by
    unfold PadLayer.mask
    refine Only.bind (f := fun _ => .ret _) ?_ fun _ => trivial
    split_ifs
    exacts [(only_unpads _ _).bind fun _ => trivial, fun _ => trivial]
  refine Only.bind ⟨trivial, fun _ => trivial⟩ fun v => ?_
  split
  · split_ifs
    exacts [mask .., mask .., trivial]
  · trivial
theorem only_host (x : Ask G) (hx : Calm x) (k) : Only Side (PadLayer.host x k) := by
  rcases x with ⟨x, h⟩ | _ | _
  · cases x with
    | unpad c => trivial
    | net r j y => exact ⟨hx, fun _ => only_cover _ _ _⟩
    | turn c y => exact ⟨hx, fun _ => only_cover _ _ _⟩
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact ⟨hx, fun _ => trivial⟩
  · exact ⟨hx, fun _ => trivial⟩
  · exact ⟨hx, fun | none => trivial | some _ => fun _ => trivial⟩
theorem still_simulated {z z' : Kept G × Sim G} (h : Stays but z.2 z'.2) : simulated.Still but z z' :=
  ⟨h.keeps.pend, fun r j b p => by
    simp only [Inner.due, simulated, h.keeps.member r j b p, h.keeps.runs r p.1, h.told r p.1], h.keeps.left⟩
theorem fits_simulated : (simulated (G := G)).Fits where
  get _ _ := rfl
  calm x z hx := .map ((Only.serve (Rel := Stays fun _ => False) stays_refl (fun _ _ _ => Stays.trans) (h := simSide)
    (fun | .inl y, m, e => Only.serve stays_refl (fun _ _ _ => Stays.trans) sim_calm (only_translate e) m)
    (only_host x hx z.1) z.2).mono fun o e => still_simulated (z := z) (z' := (o.1.2, o.2)) e)
  second r j y z hy := by
    refine sim_net (flat_of_before hy) z ▸ Yields.map ((before_stays (by rintro _ rfl; exact hy) z.2).bind fun m e =>
      .play ((up_second hy m.s).mono fun o h => ?_))
    unfold Second at h
    rw [e.1] at h
    split_ifs at h ⊢
    exacts [⟨h.1, h.2.1, h.2.2.1, still_simulated ⟨h.2.2.2, fun _ _ => by rw [e.2]⟩⟩, still_simulated ⟨h, fun _ _ => by rw [e.2]⟩]
  third r j l z := by
    have e : simulated.answer (net r j (.coms l)) z = _ := sim_net (flat_coms l) z
    obtain ⟨k₀, m⟩ := z
    simp only [Sim.answer, Sim.judged, Sim.before] at e
    rcases up_third (r := r) (j := j) l m.s with ⟨h, n⟩ | ⟨u, hu, L, y, σ, k, ha, t, h⟩
    · have p : m.play (.net r j (.coms l)) = pure (none, m) := by rw [Sim.play, h]; rfl
      refine .inl (e.trans ?_)
      cases hu : m.s.runs[r]? with
      | none => rw [Option.elim_none, pure_bind, p]; rfl
      | some u =>
        rw [Option.elim_some]
        by_cases c : lead u.parties = some j
        · rw [if_pos c]
          rcases e : (m.s.place r j).stage with _ | _ | _ | _ | _ | ⟨y, σ, k⟩ | _ | _ | _ | _ | _ | _
          case coms =>
            dsimp only
            rw [if_pos (Or.inr (n u hu (e ▸ trivial))), pure_bind, p]; rfl
          all_goals exact congrArg (_ <$> ·) p
        · rw [if_neg c, pure_bind, p]; rfl
    · have p : Pend m.s r j := ⟨(List.getElem?_eq_some_iff.1 hu).1, by rw [ha]; trivial⟩
      have play (σ') : Sim.play { m with s := m.s.put r j ⟨L, .coms y σ' k⟩ } (.net r j (.coms l)) =
          pure (some (.opening σ'), { m with s := m.s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ' }) := by rw [Sim.play, h]; rfl
      have now := play σ
      rw [← ha, put_self] at now
      replace now : m.play (.net r j (.coms l)) = _ := now
      have hσ : held (m.s.place r j).stage = σ := by rw [ha]; rfl
      rw [hu, Option.elim_some, ha] at e
      refine .inr ⟨p, fun σ' => (k₀, { m with s := m.s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ' }), ?_,
        fun _ _ => rfl, fun _ => ⟨(echo_third ha).1, still_simulated ⟨(echo_third ha).2, fun _ _ => rfl⟩⟩⟩
      by_cases c : lead u.parties = some j ∧ ¬ (m.told r).Holds (· = (m.told r).d) u L
      · refine .inr ⟨unif Moulin.F, (σ + ·), ?_, e.trans ?_⟩
        · simp only [Inner.due, simulated, hσ]
          rw [if_pos ⟨u, hu, c.1, by rw [ha]; exact c.2⟩]
        · rw [if_pos c.1]
          dsimp only
          rw [if_neg (not_or.2 ⟨c.2, not_not.2 t⟩), bind_map_left]
          simp only [play]; rfl
      · refine .inl ⟨σ, ?_, e.trans ?_⟩
        · simp only [Inner.due, simulated, hσ]
          rw [if_neg fun ⟨u', hu', c'⟩ => c (by cases hu.symm.trans hu'; rw [ha] at c'; exact c')]
          exact (PMF.pure_map _ _).trans (congrArg PMF.pure (add_zero _))
        · by_cases h1 : lead u.parties = some j
          · rw [if_pos h1]
            dsimp only
            rw [if_pos (Or.inl (not_not.1 fun h2 => c ⟨h1, h2⟩)), pure_bind, now]; rfl
          · rw [if_neg h1, pure_bind, now]; rfl
end MoulinUnaided.Whole.CheckLayer
