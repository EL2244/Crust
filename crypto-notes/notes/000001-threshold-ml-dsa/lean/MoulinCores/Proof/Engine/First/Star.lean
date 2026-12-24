import MoulinCores.Proof.Engine.First.StarSteps
import MoulinCores.Proof.Engine.Wired

/-! # Loose places show uniform values -/
noncomputable section
namespace MoulinCores.Run.Star
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Unread Proof.Plain
open scoped ENNReal
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}
set_option linter.unusedSectionVars false
variable {u : (F.setting C C').Func} {m : F.Dg → F.Values}

theorem wiredFor (hF : F.Ok) : WiredFor X := fun o => ⟨_, Wired.wired hF, fun a b e h => Prod.ext e (funext fun y => by
  change (if _ then _ else _) = if _ then _ else _
  split_ifs with c
  exacts [rfl, h y fun ⟨_, _, _, l⟩ => c (by simp only [Program.Masked, l])])⟩

theorem mix_pos {S : F.Dg → F.Spot → Prop} {m m' g y} (h : S g y) : mix S m m' g y = m g y := if_pos h
theorem mix_neg {S : F.Dg → F.Spot → Prop} {m m' g y} (h : ¬ S g y) : mix S m m' g y = m' g y := if_neg h

/-! ## A step on other pieces -/
/-- The name whose loose masks a call may read. -/
def Reads (u : (F.setting C C').Func) (rid : F.Dg) : (F.setting C C').Both → Prop
  | .inr (.show g _) => g = rid
  | .inr (.judge i n _) => ∃ k, u.stand i n = .going rid k
  | _ => False
theorem commute (g : Given X) (h : Inv X u) (x) (hm : ∀ rid y, ¬ Junk u rid y → m rid y = pieces u rid y)
    (hr : ∀ rid y, Reads u rid x → Ready u rid y → m rid y = pieces u rid y) :
    code X x (setP u m) = (fun z => (z.1, setP z.2 m)) <$> code X x u := by
  have w := wiredFor (X := X) g.frame
  rcases x with (⟨k, l, v, y⟩ | i | ⟨i, x, v⟩ | ⟨i, n, y⟩ | ⟨i, n⟩ | ⟨i, n, l⟩) |
    (z | k | _ | ⟨i, n⟩ | ⟨rid, e⟩ | ⟨rid, s⟩ | ⟨i, n, e, o⟩ | rid | ⟨i, n, o⟩) <;> simp only [code, user, adversary]
  · rfl
  · split_ifs
    exacts [by rw [Functor.map_map], rfl]
  · split
    · rfl
    split_ifs
    · rw [_root_.map_bind]
      refine congrArg _ (funext fun rid => ?_)
      split_ifs <;> rfl
    · rfl
  · rfl
  · rfl
  · rw [map_pure]
    refine congrArg (fun a => pure (a, setP u m)) ?_
    rcases e : u.went i n with _ | ⟨P, rid⟩
    · rfl
    · obtain ⟨o, rfl⟩ : ∃ o : F.Order, P = _ := h.went i n _ e
      have s (U) : ((setP u m).streams (o.program' (X.layout o)) rid U).1 = (u.streams (o.program' (X.layout o)) rid U).1 := by
        simp only [Func.streams, pick]
        split_ifs
        · rfl
        · cases u.known <;> rfl
      have : (o.program' (X.layout o)).late i (Program.held i ((setP u m).streams (o.program' (X.layout o)) rid)) =
          (o.program' (X.layout o)).late i (Program.held i (u.streams (o.program' (X.layout o)) rid)) := funext fun U => by
        show Option.map (fun y : F.Sources × F.Values => y.1.pool) (if i ∈ U.1 then none else some _) =
          Option.map (fun y : F.Sources × F.Values => y.1.pool) (if i ∈ U.1 then none else some _)
        split_ifs
        · rfl
        · exact congrArg (fun y : F.Sources => some y.pool) (s U)
      simp only [Option.bind_some, this]
      rfl
  · rw [Functor.map_map]
  · rfl
  · rfl
  · rw [map_pure]
    repeat' split
    all_goals rfl
  · rw [map_pure]
    repeat' split
    all_goals rfl
  · rw [map_pure]
    refine congrArg (fun a => pure (a, setP u m)) (funext fun y => ?_)
    dsimp only
    split
    · next r e =>
      split_ifs with c
      · obtain ⟨L, W, o⟩ := off_setP w h e (hm rid)
        exact record_truth W o (fun l => mask_setP h e (hr rid y rfl ⟨r, e, l, c.2.2.1⟩)) _ _
      · rfl
    · rfl
  · repeat' split
    any_goals rfl
    next r e _ _ _ _ =>
      obtain ⟨L, W, o⟩ := off_setP w h e (hm _)
      rw [Functor.map_map]
      simp only [record_enter W o]
      rfl
  · rw [map_pure]
    split
    · next r e =>
      obtain ⟨-, o, -, q⟩ := h.records _ r e
      have s : r.req.prog.Sealed := q ▸ g.sealed o
      rw [if_neg fun c => c.1 s, if_neg fun c => c.1 s]
    · rfl
  · rw [map_pure]
    split
    · next rid k _ _ _ _ st =>
      split
      · next r e =>
        split
        · obtain ⟨L, W, o⟩ := off_setP w h e (hm _)
          simp only [record_allows W o]
          split_ifs with c
          · have all (y) (l : r.req.prog.Loose y) := mask_setP h e (hr rid y ⟨k, st⟩ ⟨r, e, l, by
              obtain ⟨-, o, ho, q⟩ := h.records _ r e
              have := ((g.good.good (.inl o) _ (if_pos ho)).1.shape.places y).2
              have := c.1.2.1
              rw [q] at this ⊢
              omega⟩)
            simp only [record_outputs W o all, record_result W o all]
            rfl
          · rfl
        · rfl
      · rfl
    all_goals rfl

/-- The pieces at one name, fitted to the values `τ`. -/
theorem fit_eq (rid τ) : ({ setP u m with hid := update (setP u m).hid rid (loosened (setP u m) rid τ) } : (F.setting C C').Func) =
    setP u (update m rid (loosened (setP u m) rid τ).2) := by
  have : (loosened (setP u m) rid τ).1 = (u.hid rid).1 := by
    unfold loosened; split
    · exact (congrArg Prod.fst (streams_plus (setP u m) rid) :)
    · rfl
  refine congrArg (fun t => ({ u with hid := t } : (F.setting C C').Func)) (funext fun g => ?_)
  by_cases hg : g = rid
  · subst hg; rw [update_self, update_self, ← this]
  · rw [update_of_ne hg, update_of_ne hg]
theorem fit_near (h : Inv X u) (hm : ∀ rid y, ¬ Junk u rid y → m rid y = pieces u rid y) (rid) {τ : F.Values}
    (hτ : ∀ y, Ready u rid y → τ y = truthAt u rid y) : let m' := update m rid (loosened (setP u m) rid τ).2
    (∀ g y, ¬ Junk u g y → m' g y = pieces u g y) ∧ ∀ y, Ready u rid y → m' rid y = pieces u rid y := by
  intro m'
  refine ⟨fun g y j => ?_, fun y a => ?_⟩
  · by_cases hg : g = rid
    · subst hg
      simp only [m', update_self, loosened]
      split
      · next r e => dsimp only; rw [if_neg fun l => j ((h.junk e).2 l), streams_plus]; exact hm g y j
      · exact hm g y j
    · simp only [m', update_of_ne hg]; exact hm g y j
  · have t := hτ y a
    obtain ⟨r, e, l, -⟩ := a
    have := truth_setP h e (hm rid) l
    simp only [truthAt, e, Option.elim_some] at this t
    simp only [m', update_self, loosened, e, if_pos l, streams_plus, t, this]
    abel
theorem map_congr {Q α β : Type} {R : Q → Type} {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) {f f' : α → β} (e : ∀ a, P a → f a = f' a) :
    f <$> x = f' <$> x := by
  induction x with
  | ret a => exact congrArg _ (e a h)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
theorem commute_star (g : Given X) (h : Inv X u) (x) (hm : ∀ rid y, ¬ Junk u rid y → m rid y = pieces u rid y)
    (hτ : ∀ rid y, Ready u rid y → D.tau F rid y = truthAt u rid y) :
    starCode X x (setP u m) = (fun z => (z.1, setP z.2 m)) <$> code X x u := by
  have plain (x) (n : ∀ rid, ¬ Reads u rid x) := commute g h x hm fun rid _ a => (n rid a).elim
  rcases x with c | (z | k | _ | ⟨i, n⟩ | ⟨rid, e⟩ | ⟨rid, s⟩ | ⟨i, n, e, o⟩ | rid | ⟨i, n, o⟩)
  · exact plain (.inl c) fun _ => id
  · exact plain (.inr (.hash z)) fun _ => id
  · exact plain (.inr (.fix k)) fun _ => id
  · exact plain (.inr .points) fun _ => id
  · exact plain (.inr (.go i n)) fun _ => id
  · exact plain (.inr (.name rid e)) fun _ => id
  · obtain ⟨a, b⟩ := fit_near h hm rid (hτ rid)
    have := commute g h (.inr (.show rid s)) a fun _ y e => e ▸ b y
    simp only [starCode, adv]
    rw [fit_eq]
    refine (congrArg _ this).trans ?_
    rw [Functor.map_map]; rfl
  · exact plain (.inr (.enter i n e o)) fun _ => id
  · exact plain (.inr (.spoil rid)) fun _ => id
  · simp only [starCode, adv, fitted]
    have last (m') : (fun r : Unit × _ => (r.1, { r.2 with hid := (setP u m).hid })) <$> (fun z => (z.1, setP z.2 m')) <$> code X (.inr (.judge i n o)) u =
        (fun z => (z.1, setP z.2 m)) <$> code X (.inr (.judge i n o)) u := by
      rw [Functor.map_map]
      exact map_congr (keeps h _) fun z s => by simp only [setP, s.hid]
    split
    · next rid k st =>
      obtain ⟨a, b⟩ := fit_near h hm rid (hτ rid)
      have := commute g h (.inr (.judge i n o)) a fun _ y ⟨_, e⟩ => by cases st.symm.trans e; exact b y
      rw [fit_eq]
      exact (congrArg _ this).trans (last _)
    · next st => exact (congrArg _ (plain (.inr (.judge i n o)) fun rid ⟨k, e⟩ => st rid k e)).trans (last _)

/-! ## Uniform pieces, exchanged -/
section Swap
variable {Q α : Type} {R : Q → Type}
theorem same_swap {T ι : Type} [Fintype T] [Nonempty T] [Fintype ι] [Nonempty ι] (e : T × ι → T × ι) (he : Involutive e) (f : ι → Prog Q R α) :
    (sample (unif ι) >>= f).Same (sample (unif T) >>= fun c => sample (unif ι) >>= fun m => f (e (c, m)).2) := by
  have : unif ι = (unif T).bind fun c => (unif ι).map fun m => (e (c, m)).2 := ext_mean fun φ => by
    have := mean_unif_equiv he.toPerm fun x => φ x.2
    rw [mean_unif_prod, mean_unif_prod] at this
    simpa only [mean_bind, mean_map, mean_const, Involutive.coe_toPerm] using this.symm
  conv => enter [1]; rw [this]
  exact (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun _ => Prog.Same.sample_map _ _ _)
variable (F) in
abbrev Cells := F.Dg → F.Values
/-- Fresh values `c` go to the pieces in `S₂`, and `a - c` to the shown values in `S₁`. -/
def exchange (S₁ S₂ : F.Dg → F.Spot → Prop) (a : Cells F) (z : Cells F × Cells F × Cells F) : Cells F × Cells F × Cells F :=
  (mix S₂ z.2.1 (mix S₁ (a - z.2.2) z.1), mix S₂ z.1 z.2.1, mix S₁ (a - z.1) z.2.2)
theorem exchange_twice {S₁ S₂ : F.Dg → F.Spot → Prop} (d : ∀ g y, S₁ g y → ¬ S₂ g y) (a : Cells F) : Involutive (exchange S₁ S₂ a) := fun z => by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext g y <;> by_cases b : S₁ g y <;> by_cases c : S₂ g y <;>
    first | exact (d g y b c).elim | simp [exchange, mix, b, c]
end Swap

/-! ## The host in the middle -/
variable (X) in
/-- The pieces of a place are drawn when the place closes. -/
def mid (x : (F.setting C C').Both) (u : (F.setting C C').Func) : Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × (F.setting C C').Func) :=
  code X x u >>= fun z => (fun c => (z.1, setP z.2 (mix (fun g y => Open u g y ∧ ¬ Open z.2 g y) c (pieces u)))) <$> sample (unif (Cells F))
def early (u : (F.setting C C').Func) (c : Cells F × Cells F) : (F.setting C C').Func := setP u (mix (Open u) c.1 (pieces u))
def starred (u : (F.setting C C').Func) (c : Cells F × Cells F) : (F.setting C C').Func × Cells F :=
  (setP u (mix (Junk u) c.1 (pieces u)), mix (Ready u) (truthAt u) c.2)
variable (X) in
def star (x : (F.setting C C').Both) (s : (F.setting C C').Func × Cells F) :
    Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × (F.setting C C').Func × Cells F) :=
  (fun z => (z.1, z.2, s.2)) <$> @starCode _ _ _ _ (D.withTau F s.2) X x s.1
theorem mid_keeps (x u) (h : Inv X u) : Leaves (fun z => Inv X z.2) (mid X x u) :=
  leaves_bind (keeps h x) fun _ s => leaves_map (leaves_all _ fun _ => s.inv.setP _)
/-- A step after the filling is the step in the middle before it. -/
theorem fill_step {σ : Type} {k : (x : (F.setting C C').Both) → σ → Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × σ)}
    (Φ : (F.setting C C').Func → Cells F × Cells F → σ) (Ψ : (F.setting C C').Func → Cells F × Cells F → σ) (h : Inv X u) (x)
    (a : ∀ c, k x (Φ u c) = (fun z => (z.1, Ψ z.2 c)) <$> code X x u)
    (b : ∀ u', Step X u u' → ∃ e : Cells F × Cells F × Cells F → Cells F × Cells F × Cells F, Involutive e ∧ ∀ c m,
      Ψ u' (e (c, m)).2 = Φ (setP u' (mix (fun g y => Open u g y ∧ ¬ Open u' g y) c (pieces u))) m) :
    (sample ((unif _).map (Φ u)) >>= k x).Same (mid X x u >>= fun z => (z.1, ·) <$> sample ((unif _).map (Φ z.2))) := by
  refine (Prog.Same.sample_map _ _ _).trans ?_
  simp only [a, map_eq_pure_bind, mid, bind_assoc, pure_bind]
  refine (Prog.Same.sample_comm _ _ _).trans (same_right (keeps h x) fun z s => ?_)
  obtain ⟨e, he, eq⟩ := b z.2 s
  refine (same_swap e he _).trans (Prog.Same.right _ fun c => ?_)
  simp only [eq]
  exact (Prog.Same.sample_map _ _ fun y => pure (z.1, y)).symm
theorem early_step (g : Given X) (x u) (h : Inv X u) :
    (sample ((unif _).map (early u)) >>= code X x).Same (mid X x u >>= fun z => (z.1, ·) <$> sample ((unif _).map (early z.2))) := by
  refine fill_step early (fun u' c => setP u' (mix (Open u) c.1 (pieces u))) h x
    (fun c => commute g h x (fun _ _ j => if_neg fun o => j o.1) fun _ _ _ a => if_neg fun o => o.2 a) fun u' s =>
    ⟨exchange (fun _ _ => False) (fun g y => Open u g y ∧ ¬ Open u' g y) 0, exchange_twice (fun _ _ => False.elim) _, fun c m => ?_⟩
  refine congrArg (setP u') (funext₂ fun g y => ?_)
  have back (o : Open u' g y) : Open u g y := ⟨s.junk o.1, fun a => o.2 (s.ready a)⟩
  change _ = mix (Open u') m.1 (mix (fun g y => Open u g y ∧ ¬ Open u' g y) c (pieces u)) g y
  by_cases a : Open u' g y <;> by_cases b : Open u g y <;> first | exact (b (back a)).elim | simp [exchange, mix, a, b]
theorem star_step (g : Given X) (x u) (h : Inv X u) :
    (sample ((unif _).map (starred u)) >>= star X x).Same (mid X x u >>= fun z => (z.1, ·) <$> sample ((unif _).map (starred z.2))) := by
  refine fill_step starred (fun u' c => (setP u' (mix (Junk u) c.1 (pieces u)), mix (Ready u) (truthAt u) c.2)) h x (fun c => ?_) fun u' s =>
    ⟨exchange (fun g y => Ready u' g y ∧ ¬ Ready u g y) (fun g y => Junk u g y ∧ ¬ Junk u' g y) (truthAt u' + pieces u),
      exchange_twice (fun _ _ a b => b.2 (s.inv.ready_junk a.1)) _, fun c m => Prod.ext (congrArg (setP u') (funext₂ fun g y => ?_)) (funext₂ fun g y => ?_)⟩
  · have := @commute_star (D.withTau F (mix (Ready u) (truthAt u) c.2)) _ _ _ _ X u (mix (Junk u) c.1 (pieces u)) g h x (fun _ _ j => mix_neg j)
      fun rid y a => by rw [Draws.withTau_tau]; exact mix_pos a
    exact (congrArg _ this).trans (Functor.map_map ..)
  · change _ = mix (Junk u') m.1 (mix (fun g y => Open u g y ∧ ¬ Open u' g y) c (pieces u)) g y
    by_cases a : Junk u' g y <;> by_cases b : Junk u g y
    · simp [exchange, mix, a, b]
    · exact (b (s.junk a)).elim
    · have : ¬ Ready u g y := fun r => a (s.inv.ready_junk (s.ready r))
      simp [exchange, mix, a, b, Open, this]
    · simp [exchange, mix, a, b, Open]
  · change mix (Ready u) (truthAt u) (mix (fun g y => Ready u' g y ∧ ¬ Ready u g y) (truthAt u' + pieces u - c) m.2) g y =
      mix (Ready u') (truthAt (setP u' (mix (fun g y => Open u g y ∧ ¬ Open u' g y) c (pieces u)))) m.2 g y
    by_cases a : Ready u' g y
    · obtain ⟨r, e⟩ := s.had a
      obtain ⟨r', e', l, -⟩ := id a
      have same : pieces u' = pieces u := by unfold pieces; rw [s.hid]
      rw [mix_pos a, truth_setP s.inv e' (fun z j => same ▸ mix_neg fun o => j (s.junk' e o.1.1)) l, same]
      by_cases b : Ready u g y
      · rw [mix_pos b, s.truth h b, mix_neg fun o => o.1.2 b, add_sub_cancel_right]
      · rw [mix_neg b, mix_pos (S := fun g y => Ready u' g y ∧ ¬ Ready u g y) ⟨a, b⟩,
          mix_pos (S := fun g y => Open u g y ∧ ¬ Open u' g y) ⟨⟨s.junk (s.inv.ready_junk a), b⟩, fun o => o.2 a⟩]; rfl
    · rw [mix_neg a, mix_neg fun b => a (s.ready b), mix_neg fun b => a b.1]

theorem serve_star {α : Type} (A : Prog (F.setting C C').Both (Both.Ans _) α) (f τ) :
    Prod.fst <$> A.serve (star X) (f, τ) = Prod.fst <$> A.serve (@starCode _ _ _ _ (D.withTau F τ) X) f := by
  induction A generalizing f with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b f)
  | ask x k ih =>
    refine (_root_.map_bind ..).trans (.trans ?_ (_root_.map_bind ..).symm)
    rw [star, bind_map_left]
    exact congrArg _ (funext fun z => ih z.1 z.2)
/-- At the start the pieces of all tags may be drawn again. -/
theorem same_first {Q α : Type} {R : Q → Type} (f : (F.setting C C').Func → Cells F → Prog Q R α) :
    (sample (unif (Cells F)) >>= fun τ => sample (unif (F.Dg → F.Sources × F.Values)) >>= fun t => f (first t) τ).Same
      (sample (unif (F.Dg → F.Sources × F.Values)) >>= fun t => sample (unif (Cells F × Cells F)) >>= fun c =>
        f (setP (first t) (mix (fun _ => IsTag) c.1 (pieces (first (C := C) (C' := C') t)))) c.2) := by
  let e (z : Cells F × (F.Dg → F.Sources × F.Values)) : Cells F × (F.Dg → F.Sources × F.Values) :=
    (mix (fun _ => IsTag) (fun g => (z.2 g).2) z.1, fun g => ((z.2 g).1, mix (fun _ => IsTag) z.1 (fun g => (z.2 g).2) g))
  have he : Involutive e := fun z => by
    refine Prod.ext ?_ (funext fun g => Prod.ext rfl ?_)
    · funext g y; by_cases b : IsTag y <;> simp [e, mix, b]
    · funext y; by_cases b : IsTag y <;> simp [e, mix, b]
  refine (Prog.Same.right _ fun τ => same_swap e he _).trans ?_
  rw [unif_prod]
  refine .trans ?_ (Prog.Same.right _ fun t => Prog.Same.sample_pair _ _ fun a b => f (setP (first t) (mix (fun _ => IsTag) a (pieces (first t)))) b)
  refine (Prog.Same.right _ fun τ => Prog.Same.sample_swap _ _ _).trans ((Prog.Same.sample_swap _ _ _).trans (Prog.Same.right _ fun t => ?_))
  exact Prog.Same.sample_swap _ _ _
omit D in
theorem _root_.MoulinCores.Run.starLeft : StarLeft := fun D p F C C' X g α A φ => by
  have inv (t) : Star.Inv X (first t) := ⟨nofun, nofun, nofun⟩
  have a := fun t => serve_fill (k := code X) (k' := mid X) (fun u => (unif _).map (early u)) (Star.Inv X) mid_keeps (early_step g) A _ (inv t)
  have b := fun t => serve_fill (k := star X) (k' := mid X) (fun u => (unif _).map (starred u)) (Star.Inv X) mid_keeps (star_step g) A _ (inv t)
  have junk (t) : Junk (first (F := F) (C := C) (C' := C') t) = fun _ => IsTag := funext₂ fun _ _ => propext ⟨(·.1), fun z => ⟨z, nofun⟩⟩
  have ready (t) : Ready (first (F := F) (C := C) (C' := C') t) = fun _ _ => False := funext₂ fun _ _ => propext ⟨fun ⟨_, e, _⟩ => (by cases e), False.elim⟩
  have opn (t) : Open (first (F := F) (C := C) (C' := C') t) = fun _ => IsTag := funext₂ fun _ _ => by simp only [Open, junk, ready, not_false_eq_true, and_true]
  have s₁ := (Prog.Same.sample_const (unif (Cells F)) _).symm.trans (same_first fun f _ => Prod.fst <$> A.serve (code X) f)
  have s₂ := same_first fun f τ => Prod.fst <$> A.serve (star X) (f, τ)
  have s := s₁.trans (Prog.Same.trans (Prog.Same.right _ fun t => by
    have a' := (Prog.Same.sample_map _ _ _).symm.trans (a t)
    have b' := (Prog.Same.sample_map _ _ _).symm.trans (b t)
    have none' (x y : Cells F) : mix (fun _ _ => False) x y = y := funext₂ fun _ _ => mix_neg id
    simp only [early, starred, opn, junk, ready, none'] at a' b'
    exact a'.trans b'.symm) s₂.symm)
  have e := congrArg (mean · fun r => φ r.1) (s _ (ro (Setting.Hash.law _)) fun _ => none)
  simp only [mean_lawWith_sample_seq, serve_star, mean_lawWith_map, mean_lawWith_serve] at e
  refine Eq.trans ?_ e
  have ans : (func X.profile X.matching).answer = under (ro (Setting.Hash.law _)) (code X) := by
    unfold func; dsimp only; congr 1; funext x; rcases x with x | x <;> rfl
  rw [Env.law, ans]
  exact (mean_bind _ _ _).trans ((mean_bind _ _ _).trans (congrArg _ (funext fun t => (mean_map _ _ _).trans ((mean_pure _ _).trans (mean_map _ _ _)))))

end MoulinCores.Run.Star
