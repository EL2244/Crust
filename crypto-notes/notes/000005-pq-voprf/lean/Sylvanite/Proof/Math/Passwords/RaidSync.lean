import Sylvanite.Proof.Math.Passwords.RaidSyncStep
/-! The raid with the record and the raid on cells are equal until a clash or the end of the budget. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Sync
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ isOwn Cfg Net Waiting Opened Web Record enrol verify rekey start readMsg enrolled verified)
open Harden.Sync (read_bytes read_ok bytes_ok)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {α β γ δ : Type}
  {ω : Fns O fun _ : ℕ => Block} {shape : Bytes → Option Shape} {I : Idx} {rates : Rate × Rate}

theorem exposeAt_ext (sy f k t a) : Ext (f, a) (f, exposeAt π sy f k t a) := by
  unfold exposeAt; split
  · dsimp only; split_ifs
    · exact .aux _ rfl rfl (fun _ => id) (fun _ => id) (fun _ => id) fun _ => rfl
    · exact .aux _ rfl rfl (fun _ => .tail _) (fun _ => id) (fun _ => id) fun e => recount_spent e
  · exact .aux _ rfl rfl (fun _ => id) (fun _ => id) (fun _ => id) fun _ => rfl
theorem exposeAt_pair (f k t a) (e : Extra) :
    (exposeAt π false f k t a).spent ∧ (exposeAt π true f k t (a.re e)).spent ∨
    exposeAt π true f k t (a.re e) = (exposeAt π false f k t a).re e ∧
      ∃ i, f.owner k = some i ∧ (i, t) ∈ (exposeAt π false f k t a).used := by
  unfold exposeAt; split
  · rename_i i h
    by_cases c : ((a.use (i, t)).recount π f.corrupt).spent
    · exact .inl ⟨c, by dsimp only; erw [if_pos c]⟩
    · exact .inr ⟨by dsimp only; erw [if_neg c]; rfl, i, h, .head _⟩
  · exact .inl ⟨rfl, rfl⟩
theorem guessAt_ext (sy f x a) : Ext (f, a) (f, guessAt π sy f x a) := by
  unfold guessAt; dsimp only; split_ifs
  · exact .aux _ rfl rfl (fun _ => id) (fun _ => id) (fun _ => id) fun _ => rfl
  · exact .aux _ rfl rfl (fun _ => id) (fun _ => id) (fun _ => id) fun e => recount_spent e
theorem guessAt_pair (f x a) (e : Extra) : (guessAt π false f x a).spent ∧ (guessAt π true f x (a.re e)).spent ∨
    guessAt π true f x (a.re e) = (guessAt π false f x a).re e := by
  unfold guessAt
  by_cases c : ({ a with tried := x :: a.tried }.recount π f.corrupt).spent
  · exact .inl ⟨c, by dsimp only; erw [if_pos c]⟩
  · exact .inr (by dsimp only; erw [if_neg c]; rfl)

theorem spend_ext (f a) : Ext (f, a) (f, { a with spent := true }) :=
  .aux _ rfl rfl (fun _ => id) (fun _ => id) (fun _ => id) fun _ => rfl

theorem before_ext (sy q s f a) : ∃ b a', Ext (f, a) (f, a') ∧ before shape π sy q s f a = { a' with second := b } := by
  cases q
  case deliver | reply =>
    refine ⟨true, _, ?_, rfl⟩
    dsimp only
    split
    · split_ifs <;> first | exact exposeAt_ext .. | exact spend_ext ..
    · exact .refl _
  case steal i =>
    refine ⟨false, _, ?_, rfl⟩
    cases s.made[i]?
    · exact .refl _
    · dsimp only [Option.elim]; split_ifs; exacts [spend_ext .., exposeAt_ext ..]
  all_goals exact ⟨false, _, .refl _, rfl⟩

omit [Fintype O] [Nonempty O] in
theorem before_pair (q) {pw s s' f a} {e : Extra} (h : Inv ob hard ω shape pw s s' (f, a) e.2.2) :
    (before shape π false q s f a).spent ∧ (before shape π true q s' f (a.re e)).spent ∨
    before shape π true q s' f (a.re e) = (before shape π false q s f a).re e ∧ Pre shape s (f, before shape π false q s f a) q := by
  have hh : ∀ k, s'.bends shape k = s.bends shape k := fun _ => by rw [h.eq]; rfl
  cases q
  case deliver j _ | reply j _ =>
    have := forall₂_join (R := JobR shape _ _) trivial h.jobs j
    simp only [before, Pre]
    cases x : s.jobs[j]?.join <;> cases x' : s'.jobs[j]?.join <;> rw [x, x'] at this
    · exact .inr ⟨rfl, trivial, nofun⟩
    · exact this.elim
    · exact this.elim
    rename_i job _
    obtain ⟨-, v, -, rfl, -⟩ := this
    obtain ⟨_, _, p, _ | ⟨_ | _, _⟩ | _⟩ := job
    · exact .inr ⟨rfl, trivial, by rintro _ ⟨⟩ _ _ ⟨⟩⟩
    · exact .inr ⟨rfl, trivial, by rintro _ ⟨⟩ _ _ ⟨⟩⟩
    · simp only [Bool.false_eq_true, if_false, if_true, hh, true_and, false_and]
      first
      | exact (exposeAt_pair f p.record.kref p.tag a e).imp_right fun c =>
          ⟨congrArg ({ · with second := true }) c.1, by rintro _ ⟨⟩ _ _ -; exact c.2⟩
      | by_cases c : s.bends shape p.record.kref
        · exact .inl ⟨by rw [if_pos c], by erw [if_pos c]⟩
        · rw [if_neg c]; erw [if_neg c]
          exact (exposeAt_pair f p.record.kref p.tag a e).imp_right fun d =>
            ⟨congrArg ({ · with second := true }) d.1, by rintro _ ⟨⟩ _ _ -; exact ⟨c, d.2⟩⟩
    · exact .inr ⟨rfl, trivial, by rintro _ ⟨⟩ _ _ ⟨⟩⟩
  case steal i =>
    simp only [before, Pre]
    cases x : s.made[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff.2 (h.len'.trans h.len.symm ▸ List.getElem?_eq_none_iff.1 x)]
      exact .inr ⟨rfl, nofun⟩
    | some m =>
      obtain ⟨m', x', k⟩ := h.made i m x
      rw [x', k.eq]
      dsimp only [Option.elim]
      cases r : m.rogue
      · exact (exposeAt_pair f m.kref m.tag a e).imp_right fun c =>
          ⟨congrArg ({ · with second := false }) c.1, by rintro _ ⟨⟩; exact ⟨r, c.2⟩⟩
      · exact .inl ⟨rfl, rfl⟩
  all_goals exact .inr ⟨rfl, trivial⟩

theorem after_ext' (sy q old new) (s : TS ef ob blank X) : Ext s.2.2 (after ef ob blank X π sy q old new s).2.2 := by
  unfold after; split
  iterate 2
    split
    · split_ifs; exacts [guessAt_ext .., .refl _]
    · exact .refl _
  exact .refl _

theorem after_pair (q) {old old' new new' : St3} {t} (h : Inv ob hard ω shape old.pw old old' t I) (n : new'.tried = new.tried)
    (s : TS ef ob blank X) (e : Extra) :
    (after ef ob blank X π false q old new s).2.2.2.spent ∧ (after ef ob blank X π true q old' new' (reT s e)).2.2.2.spent ∨
    after ef ob blank X π true q old' new' (reT s e) = reT (after ef ob blank X π false q old new s) e := by
  have o : old'.tried = old.tried := by rw [h.eq]; rfl
  cases q
  case deliver j _ | reply j _ =>
    have := forall₂_join (R := JobR shape _ _) trivial h.jobs j
    simp only [after, o, n]
    cases x : old.jobs[j]?.join <;> cases x' : old'.jobs[j]?.join <;> rw [x, x'] at this
    · exact .inr rfl
    · exact this.elim
    · exact this.elim
    rename_i job _
    obtain ⟨-, v, -, rfl, -⟩ := this
    dsimp only
    split_ifs
    · exact (guessAt_pair s.2.2.1 job.p.x s.2.2.2 e).imp_right fun c => congrArg (s.1, s.2.1, s.2.2.1, ·) c
    · exact .inr rfl
  all_goals exact .inr rfl

/-- Clashes and the end of the budget last. -/
theorem tstep_keeps (P : Aux → Prop) (hE : ∀ a b, Ext a b → P a.2 → P b.2) (h₂ : ∀ a b, P a → P { a with second := b })
    (hx : ∀ (a : Aux) x c, P a → P { a with x := x, spent := a.spent || c }) (sym b q) {s : GS ef ob blank X} (h : P s.aux) :
    (tstep ef ob blank hard S X ver shape rates π sym b q s).All fun o => P o.2.aux := by
  obtain ⟨s, l, t, f, a⟩ := s
  rcases q with q | q | q
  · exact .map ((simA_ext ..).mono fun _ e => hE _ _ e.ext h)
  · simp only [tstep]
    obtain ⟨c, a', x, y⟩ := before_ext (π := π) sym q s f a
    refine (All.sim (fun s : TS ef ob blank X => P s.2.2.2) (fun q s h => (tcall_ext sym q s).mono fun _ e => hE _ _ e h) _
      (s := (l, t, f, before shape π sym q s f a)) (y ▸ h₂ _ _ (hE _ _ x h))).bind fun o e => .map ?_
    have := hE _ _ (after_ext' (π := π) sym q s o.1.2 o.2) e
    unfold drawn; split
    exacts [.map (.of_forall _ fun _ => hx _ _ _ this), .pure _ this]
  · exact .pure _ h

variable (hard ω shape) in
def Rel (s s' : GS ef ob blank X × ef.τ) : Prop :=
  s.2 = s'.2 ∧ ∃ e, s'.1.2 = reT s.1.2 e ∧ Inv ob hard ω shape s.1.1.pw s.1.1 s'.1.1 s.1.2.2.2 e.2.2

theorem drawn_pair {old old' s s' : St3} (x : old'.pw = old.pw) (t : TS ef ob blank X) (u) (e : Extra)
    (h : Inv ob hard ω shape old.pw s s' t.2.2 e.2.2) :
    Lift (Rel hard ω shape) 0 ((drawn ef ob blank X π old (s, t)).run (hd ef ob blank hard ω) u) ((drawn ef ob blank X π old' (s', reT t e)).run (hd ef ob blank hard ω) u) := by
  have hp : s'.pw = s.pw := by rw [h.eq]; rfl
  simp only [drawn, x, hp]
  cases ho : old.pw with
  | some d => exact .pure ⟨rfl, e, rfl, (h.stay (by simp [ho])).symm ▸ h⟩
  | none =>
    cases hn : s.pw with
    | none => exact .pure ⟨rfl, e, rfl, by dsimp only; rw [hn, ← ho]; exact h⟩
    | some d =>
      simp only [run_map, run_blk, PMF.pure_map]
      obtain ⟨a, b, c⟩ := h.fresh ho
      refine .pure ⟨rfl, e, rfl, h.eq, h.keys, h.secrets, h.cache, ?_, fun _ => rfl, by simp [hn], by simp [a], ?_, h.len, h.len',
        by simp [b]⟩
      · intro d' m; rw [hn] at m; cases m; rfl
      · have := h.jobs
        dsimp only
        generalize s.jobs = l at this c
        generalize s'.jobs = l' at this
        induction this with
        | nil => exact .nil
        | @cons j j' _ _ k _ ih =>
          cases c _ (.head _)
          exact .cons (by cases j' <;> exact k) (ih fun j m => c j (.tail _ m))

theorem tstep_pair [Ver shape ver] (b q) {s s' : GS ef ob blank X × ef.τ} (h : Rel hard ω shape s s') :
    Lift (fun o o' => (o.2.1.aux.Clash ∨ o.2.1.aux.spent ∧ o'.2.1.aux.spent) ∨ (o.1 = o'.1 ∧ Rel hard ω shape o.2 o'.2)) 0
      (compose (tstep ef ob blank hard S X ver shape rates π false b) (hd ef ob blank hard ω) q s) (compose (tstep ef ob blank hard S X ver shape rates π true b) (hd ef ob blank hard ω) q s') := by
  have sp := fun sy q s => tstep_keeps (hard := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) (π := π)
    (·.spent) (fun _ _ e => e.spent) (fun _ _ => id) (fun _ _ _ e => by simp [e]) sy b q (s := s)
  obtain ⟨⟨s, l, t, f, a⟩, u⟩ := s
  obtain ⟨⟨s', _⟩, _⟩ := s'
  obtain ⟨rfl, e, rfl, h⟩ := h
  refine .map_iff ?_
  rcases q with q | q | q
  · simp only [tstep, reT, simA_re, run_map, PMF.map_comp]
    refine .map_iff ((simA_both (.inl q) t (f, a) u).mono_support ?_)
    rintro o ho _ - (x | rfl)
    · exact .inl (.inr x)
    · have h := h.ext ((simA_ext ..).run _ _ _ ho).ext
      have x : s' = syncWith s s'.jobs s'.made s'.failed := h.eq
      exact .inr ⟨rfl, rfl, e, rfl, by dsimp only [Function.comp]; rw [x]; rfl, h.keys, h.secrets, h.cache, h.x, h.stay, h.fresh,
        h.opened, h.jobs, h.len, h.len', h.made⟩
  · simp only [tstep, reT, Bool.false_eq_true, if_false, if_true, run_bind, run_sim, PMF.bind_map, run_map]
    have dr : ∀ (P : Aux → Prop) (hE : ∀ a b, Ext a b → P a.2 → P b.2)
        (hx : ∀ (a : Aux) x c, P a → P { a with x := x, spent := a.spent || c }) sy (old z : St3) (v : TS ef ob blank X) w,
        P v.2.2.2 → ∀ o ∈ ((drawn ef ob blank X π old (z, after ef ob blank X π sy q old z v)).run (hd ef ob blank hard ω) w).support,
        P o.1.aux := fun P hE hx sy old z v w k => by
      have := hE _ _ (after_ext' (π := π) sy q old z v) k
      refine All.run (Φ := fun o : GS ef ob blank X => P o.aux) ?_ _ _
      unfold drawn; split
      exacts [.map (.of_forall _ fun _ => hx _ _ _ this), .pure _ this]
    have ds := dr (·.spent) (fun _ _ e => e.spent) (fun _ _ _ e => by simp [e])
    have px : Lift _ 0 _ ((stepS shape rates b q s').run (pc ef ob blank hard S X ver π ω true) ((l, t, f, before shape π true q s' f (a.re e)), u)) :=
      show Lift (fun o o' => (o.2.1.2.2.2.Clash ∨ o.2.1.2.2.2.spent ∧ o'.2.1.2.2.2.spent) ∨
        ∃ e, o'.2 = re2 o.2 e ∧ o.1.1 = o'.1.1 ∧ Inv ob hard ω shape s.pw o.1.2 o'.1.2 o.2.1.2.2 e.2.2) 0
        ((Site.step shape rates b q s).run (pc ef ob blank hard S X ver π ω false) ((l, t, f, before shape π false q s f a), u)) _ by
      rcases before_pair (π := π) q h with ⟨x, y⟩ | ⟨x, y⟩
      · exact .of_forall fun o ho o' ho' => .inl (.inr ⟨(run_ext _ _ _ o ho).spent x, (run_ext _ _ _ o' ho').spent y⟩)
      · rw [x]
        obtain ⟨c, a', z, w⟩ := before_ext (π := π) false q s f a
        exact (step_pair b q ((l, t, f, before shape π false q s f a), u) (w ▸ (h.ext z).flag c) y e.1 e.2.1).mono
          (fun _ _ k => k.imp_right fun ⟨e, a, _, _, b⟩ => ⟨e, a, b⟩) le_rfl
    refine zero_add (0 : ℝ≥0∞) ▸ Lift.bind px ?_
    rintro ⟨⟨r, z⟩, v, w⟩ - ⟨⟨r', z'⟩, v', w'⟩ - ((x | ⟨x, y⟩) | ⟨e', x, rfl, k⟩)
    · exact .map_iff (.of_forall fun o ho o' _ => .inl (.inl (dr (·.Clash) (fun _ _ e => e.clash) (fun _ _ _ => id) _ _ _ _ _ x o ho)))
    · exact .map_iff (.of_forall fun o ho o' ho' => .inl (.inr ⟨ds _ _ _ _ _ x o ho, ds _ _ _ _ _ y o' ho'⟩))
    · cases x
      refine .map_iff ?_
      rcases after_pair (π := π) q h (new := z) (new' := z') ((congrArg Site.tried k.eq).trans rfl) v e' with ⟨x, y⟩ | x
      · refine .of_forall fun o ho o' ho' => .inl (.inr ⟨?_, ?_⟩)
        · refine All.run (Φ := fun o : GS ef ob blank X => o.aux.spent) ?_ _ _ o ho
          unfold drawn; split
          exacts [.map (.of_forall _ fun _ => by simp [GS.aux, x]), .pure _ x]
        · refine All.run (Φ := fun o : GS ef ob blank X => o.aux.spent) ?_ _ _ o' ho'
          unfold drawn; split
          exacts [.map (.of_forall _ fun _ => by simp [GS.aux, y]), .pure _ y]
      · dsimp only
        rw [x]
        exact (drawn_pair (congrArg Site.pw h.eq) _ w e' (k.ext (after_ext' ..))).mono (fun _ _ e => .inr ⟨rfl, e⟩) le_rfl
  · exact .pure (.inr ⟨rfl, rfl, e, rfl, h⟩)

theorem top_pair [Ver shape ver] {b} (A : Adv M Leak Op Op.Ans α) (ω : Fns O fun _ : ℕ => Block) :
    Lift (fun o o' => (o.2.aux.Clash ∨ o.2.aux.spent ∧ o'.2.aux.spent) ∨
        (o.1 = o'.1 ∧ o.2.1.view = o'.2.1.view ∧ o.2.aux.spent = o'.2.aux.spent)) 0
      (ef.ev blank ω (via (realEnv ef ob blank hard) (top ef ob blank hard S X ver shape rates π false b A)))
      (ef.ev blank ω (via (realEnv ef ob blank hard) (top ef ob blank hard S X ver shape rates π true b A))) := by
  have hb : ∀ (P : Aux → Prop), (∀ a b, Ext a b → P a.2 → P b.2) → (∀ a b, P a → P { a with second := b }) →
      (∀ (a : Aux) x c, P a → P { a with x := x, spent := a.spent || c }) → ∀ sym q (s : GS ef ob blank X × ef.τ), P s.1.aux →
      ∀ o ∈ (compose (tstep ef ob blank hard S X ver shape rates π sym b) (hd ef ob blank hard ω) q s).support, P o.2.1.aux := fun P h₁ h₂ h₃ sym q s h o ho => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact (tstep_keeps P h₁ h₂ h₃ sym b q h).run _ _ a ha
  have sp := hb (·.spent) (fun _ _ e => e.spent) (fun _ _ => id) fun _ _ _ e => by simp [e]
  simp only [ev_via, top, run_sim, PMF.map_comp]
  refine .map_iff ((run_until_three (Rel hard ω shape) (·.1.aux.Clash) (·.1.aux.spent) (·.1.aux.spent)
    (hb (·.Clash) (fun _ _ e => e.clash) (fun _ _ => id) (fun _ _ _ => id) false) (sp false) (sp true)
    (fun q _ _ => tstep_pair b q) A ⟨rfl, ([], [], []), rfl, rfl, by simp, by simp, by simp, by simp, fun _ => rfl,
      fun _ => ⟨rfl, rfl, by simp⟩, by simp, .nil, rfl, rfl, by simp⟩).mono ?_ le_rfl)
  rintro ⟨a, ⟨s, t⟩, u⟩ ⟨_, ⟨s', _⟩, _⟩ (x | ⟨rfl, rfl, e, rfl, h⟩)
  · exact .inl x
  · exact .inr ⟨rfl, ((congrArg Site.view h.eq).trans rfl).symm, rfl⟩

variable {b : Bool} {A : Adv M Leak Op Op.Ans α}

theorem _root_.Sylvanite.Pw.Raid.sync_up [Ver shape ver] (E : α → Site Unit Unit Unit → Prop) :
    Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A))
        (fun o => E o.1 o.2.1.view ∧ ¬ o.2.aux.spent ∧ ¬ o.2.aux.Clash) ≤
      Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π true b A))
        fun o => E o.1 o.2.1.view ∧ ¬ o.2.aux.spent :=
  (transfer₁ fun ω => (top_pair A ω).pr_le (by
    rintro o o' ((x | x) | ⟨a, b, c⟩) e
    exacts [absurd x e.2.2, absurd x.1 e.2.1, ⟨a ▸ b ▸ e.1, c ▸ e.2.1⟩])).trans_eq (add_zero _)

theorem _root_.Sylvanite.Pw.Raid.sync_down [Ver shape ver] (E : α → Site Unit Unit Unit → Prop) :
    Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π true b A))
        (fun o => E o.1 o.2.1.view ∧ ¬ o.2.aux.spent) ≤
      Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A))
        fun o => E o.1 o.2.1.view ∨ o.2.aux.Clash := by
  refine (transfer₁ fun ω => ?_).trans_eq (add_zero _)
  have := (top_pair (hard := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) (π := π) (b := b) A ω).pr_le
    (E := fun o => ¬ (E o.1 o.2.1.view ∨ o.2.aux.Clash)) (E' := fun o => ¬ (E o.1 o.2.1.view ∧ ¬ o.2.aux.spent)) (by
      rintro o o' ((x | x) | ⟨a, b, -⟩) e k
      exacts [e (.inr x), k.2 x.2, e (.inl (a ▸ b ▸ k.1))])
  rw [add_zero] at this ⊢
  have c : ∀ (p : PMF (α × GS ef ob blank X)) P, Pr p P = 1 - Pr p fun o => ¬ P o := fun p P => by
    have := Privacy.Pr_add_not p P
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top one_ne_top (this ▸ le_add_self)) this
  rw [c, c _ fun o => E o.1 o.2.1.view ∨ o.2.aux.Clash]
  exact tsub_le_tsub_left this _

end Sylvanite.Pw.Raid.Sync
