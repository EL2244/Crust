import AllLive.Proof.Sessions.FlatMask
/-! # Responses are uniform until the last -/
noncomputable section
namespace AllLive.Proof.Mk
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {G : Setting} {α : Type} (g : Tbl G)

/-- A Flag on the session `a` had the label `lb`. -/
def Labelled (b : Fixed G) (K : Kept G) (a lb : Dig) : Prop :=
  ∃ i t e o, (i, t, e, o) ∈ K.tested ∧ e.ssid = a ∧ lb = g.value (.s (labelOf e (picksAt g b e o)))
def Spent (s : Front G) (n : ℕ) : Prop := ∃ i gid, s.states[n]? = some (i, gid, .spent)
/-- A response left from a state that is used up. -/
def Done (s : Front G) (K : Kept G) (σ : Sent G) : Prop :=
  ∀ x j, (σ x j).isSome → ∃ t e o, (j, t, e, o) ∈ K.tested ∧ e.ssid = x.1 ∧ Spent s t.n
def Rel (l : All G × Tb G) (r : All G) : Prop := Inv g r ∧ ∃ σ, r = (l.1.1, l.1.2.1, l.1.2.2.put σ) ∧
  Tie (Labelled g l.1.1 l.1.2.2) l.2 σ ∧ Done l.1.2.1 l.1.2.2 σ
variable {g}
theorem spent_put {s : Front G} {n i gid p} (e : s.states[n]? = some (i, gid, p)) : Spent (s.put n i gid .spent) n :=
  ⟨i, gid, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1⟩
theorem Spent.put {s : Front G} {m n i gid p p'} (h : Spent s m) (e : s.states[n]? = some (i, gid, p)) (c : p = .spent → p' = .spent) :
    Spent (s.put n i gid p') m := by
  obtain ⟨j, gd, x⟩ := h
  by_cases q : n = m
  · subst q; rw [e] at x; cases x; rw [c rfl]; exact spent_put e
  · exact ⟨j, gd, (List.getElem?_set_ne q).trans x⟩
theorem move_keeps {b : Fixed G} {s s' : Front G} {K K' : Kept G} (m : Move g b s K s' K') :
    (∀ x ∈ K.tested, x ∈ K'.tested) ∧ ∀ n, Spent s n → Spent s' n := by
  have add {i gid p n} (h : Spent s n) : Spent (s.add i gid p) n := by
    obtain ⟨j, gd, x⟩ := h
    exact ⟨j, gd, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1).trans x⟩
  cases m with
  | idle | deal | load => exact ⟨fun _ => id, fun _ => id⟩
  | void | commit => exact ⟨fun _ => id, fun _ => add⟩
  | drop _ _ _ _ _ e l => exact ⟨fun _ x => l.fields.2.2.1 ▸ x, fun _ h => h.put e fun _ => rfl⟩
  | reveal _ _ _ _ _ _ _ _ _ _ e => exact ⟨fun _ => id, fun _ h => h.put e nofun⟩
  | flag _ _ _ _ _ _ _ _ e o => exact ⟨fun _ x => List.mem_cons_of_mem _ (o.1.fields.2.2.2 ▸ x), fun _ h => h.put e nofun⟩
theorem leaves_run {P : α → Prop} {p : L G α} (h : Leaves P p) (T) : ∀ r ∈ (run g p T).support, P r.1 := by
  have via : Leaves P (p.via (pin g)) := by
    induction p with
    | ret a => exact h
    | draw q k ih => exact fun x => ih x (h x)
    | ask z k ih => exact leaves_bind (leaves_true _) fun x _ => ih x (h x)
  exact leaves_of_path via
variable (g)
def left (x : Ora G.r G.κ ⊕ Req G) (s : All G × Tb G) : PMF (Reply G x × All G × Tb G) :=
  (run g (reply (masked (inner false)) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
variable {g}
theorem plain_or (x : Req G) (s : Front G) : Plain x s ∨ ∃ n want i gid t e lb picks bits, x = .respond n want ∧
    s.states[n]? = some (i, gid, .flagged t e lb picks bits) ∧ Wanted bits want := by
  by_contra h
  simp only [Plain, not_or, not_forall, not_not, not_exists, not_and] at h
  obtain ⟨⟨n, want, i, gid, t, e, lb, picks, bits, a, b, c⟩, h⟩ := h
  exact h n want i gid t e lb picks bits a b c
theorem left_dead (x) (s : All G × Tb G) (d : ¬ s.1.2.2.Apart) : ∀ r ∈ (left g x s).support, ¬ r.2.1.2.2.Apart := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases x with (z | z) | x
  · exact leaves_run (P := fun y : _ × All G => ¬ y.2.2.2.Apart) (leaves_map _ fun _ => d) _ y hy
  · exact leaves_run (P := fun y : _ × All G => ¬ y.2.2.2.Apart) (leaves_map _ fun _ => d) _ y hy
  · rcases plain_or x s.1.2.1 with p | ⟨n, want, i, gid, t, e, lb, picks, bits, rfl, q, w⟩
    · rw [run_quiet g (p := reply _ (.inr x) s.1) (Law.calls_map.2 ((calm_step _ _ p).1.calls _))] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact fun a => d (apart_reply inner_keeps _ _ z hz a)
    · rw [reply, respond_eq _ _ q w] at hy
      rw [run_map] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      have ez := leaves_run ((Sends'.each (sends_answers _ _ inner_keeps i t e lb picks want)).bind (fun _ => .pure _) _) _ z hz
      show ¬ z.1.2.Apart
      rw [ez]; exact d
theorem left_le (x) (s : All G × Tb G) (s' : All G) (F : Reply G x × All G × Tb G → ℝ≥0∞) (F' : Reply G x × All G → ℝ≥0∞)
    (h : Rel g s s') (dead : ∀ r s, ¬ s.1.2.2.Apart → F (r, s) = 0) (le : ∀ r s s', Rel g s s' → F (r, s) ≤ F' (r, s')) :
    avg (left g x s) F ≤ avg (fixed g (reply (masked summed) x s')) F' := by
  by_cases A : s.1.2.2.Apart
  swap
  · rw [avg_zero _ fun r hr => dead r.1 r.2 (left_dead x s A r hr)]; exact bot_le
  obtain ⟨⟨b, s, K⟩, T⟩ := s
  obtain ⟨I, σ, rfl, tie, done⟩ := h
  rw [left, avg_map]
  rcases x with (z | z) | x
  · rw [reply, reply, run_map, run_quiet g (p := (masked (inner false)).f z) (quiet_call rfl), fixed_map, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨I, σ, rfl, tie, done⟩
  · rw [reply, reply, run_map, run_quiet g (quiet_h _ _ _ z), fixed_map, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨I, σ, rfl, tie, done⟩
  rcases plain_or x s with p | ⟨n, want, i, gid, t, e, lb, picks, bits, rfl, q, w⟩
  · have inv := inv_reply summed_keeps (.inr x) I
    obtain ⟨c, same⟩ := calm_step (inner false) b p
    simp only [reply, same summed, c.frame, fixed_map, PMF.map_comp] at inv
    simp only [reply, same summed, c.frame]
    rw [run_map, run_quiet g (c.calls K), fixed_map, fixed_map, avg_map, avg_map, avg_map, avg_map]
    refine avg_le_avg fun y hy => ?_
    obtain ⟨m₁, m₂⟩ := move_keeps (step_move b inner_keeps x y hy)
    exact le _ _ _ ⟨inv _ ((PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩), σ, rfl,
      tie.mono fun _ _ ⟨i, t, e, o, m, r⟩ => ⟨i, t, e, o, m₁ _ m, r⟩,
      fun u j z => let ⟨t, e, o, m, r, k⟩ := done u j z; ⟨t, e, o, m₁ _ m, r, m₂ _ k⟩⟩
  · have R : Records g b _ s (K.put σ) := I.records
    obtain ⟨hi, -, tn, -, pads, me, rfl, rfl⟩ := R.state _ _ _ _ q
    have fit : Fit (Labelled g b K) e.ssid (g.value (.s (labelOf e (picksAt g b e pads)))) :=
      ⟨⟨i, t, e, pads, me, rfl, rfl⟩, fun _ ⟨_, _, _, _, m, r, l⟩ => r.symm.trans (R.label A m me l.symm),
        fun _ ⟨_, _, _, _, m, r, l⟩ => by obtain ⟨rfl, rfl⟩ := R.pads A m me r; exact l⟩
    simp only [reply, respond_eq _ _ q w]
    rw [run_map, fixed_map, avg_map, avg_map]
    refine ((judge_answers b hi fit _ want σ).bind (S := fun y T σ' => y.2 = s.put n i gid .spent ∧ Inside _ i e.ssid σ G.r.K T σ')
      fun _ => .pure _ fun _ _ x => ⟨rfl, x⟩) T σ _ _ ⟨tie, fun m _ => by_contra fun c => ?_, fun _ _ => .inl⟩ fun y T' σ' ⟨ey, x⟩ => ?_
    · obtain ⟨t', e', o', m', r, j, gd, k⟩ := done _ _ (Option.isSome_iff_ne_none.2 c)
      obtain ⟨rfl, -⟩ := R.once A (R.tested _ _ _ _ m').1 (R.tested _ _ _ _ me).1 r
      rw [tn, q] at k; cases k
    · refine le _ ((b, y.2, K), T') (b, y.2, K.put σ') ⟨?_, σ', rfl, x.1, fun u j z => ?_⟩
      · rw [ey]; exact I.move (.drop n i gid _ (K.put σ') q (Grown.refl g _))
      · rw [ey]
        rcases x.2.2 u j z with o | ⟨r, rfl⟩
        · obtain ⟨t', e', o', m', r, k⟩ := done u j o; exact ⟨t', e', o', m', r, k.put q nofun⟩
        · exact ⟨t, e, pads, me, r.symm, by rw [tn]; exact spent_put q⟩
theorem lazy_final (o : Output) (s : All G) (T : Tb G) : lazy (fun _ => unif _) ((final (masked (inner false)) true o s).via (pin g)) T =
    fixed g (final (masked (inner false)) true o s) := by
  rw [lazy_eq_map, ← run, run_quiet g (p := final _ true o s) (Law.calls_map.2 ((calm_onF _ _).calls _)), PMF.map_comp]
  exact PMF.map_id _

/-! ## The masks of honest pairs as a table of the state -/
abbrev Joint (G : Setting) : Low G ⊕ At G → Type := Two Low.Ans fun _ => Vec 5 Fq
def place : Low G → Low G ⊕ At G | .mk i j lb k => .inr (i, j, lb, k) | z => .inl z
def back : (z : Low G) → Joint G (place z) → z.Ans
  | .mk .., v | .s _, v | .f _, v | .lasting .., v | .name _, v | .under .., v | .tok _, v | .pads .., v => v
theorem fixed_joint (p : L G α) (T : Tb G) : fixed g (Prod.fst <$> (p.via fun z => back z <$> call (place z)).serve
    (keeps fun _ => unif (Vec 5 Fq)) T) = lazy (fun _ => unif _) (p.via (pin g)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun x => ih x T)
  | ask z k ih =>
    cases z
    case mk i j lb m =>
      show fixed g (Prod.fst <$> (keeps _ (.inr (i, j, lb, m)) T).bind _) = lazy _ (.ask (i, j, lb, m) _) T
      rw [keeps, lazy]
      cases T (i, j, lb, m) with
      | some v => exact ih v T
      | none => exact congrArg (PMF.bind _) (funext fun v => ih v _)
    all_goals exact ih _ T
theorem countable_low (z : Low G) : Countable z.Ans := by
  rcases z with x | _ | _ | _ | ⟨_, u⟩ | _ | _ | _
  · cases x
    case deal _ u => cases u <;> (dsimp only [Low.Ans, Point.Ans, Use.Ans]; infer_instance)
    all_goals dsimp only [Low.Ans, Point.Ans]; infer_instance
  case under => cases u <;> (dsimp only [Low.Ans, Under.Ans]; infer_instance)
  all_goals dsimp only [Low.Ans]; infer_instance
end Mk
open Common Common.Hop Mk in
theorem flats : Flats := by
  intro G A _ _ σ
  have := countable_low (G := G)
  rw [← masked_inner, ← masked_summed, stored, stored, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← tables.1 _ _ _ _ (Joint G) _ (laws (Low.law true) fun _ => unif _) place back _
    (fun a b h => by cases a <;> cases b <;> simp_all [place]) fun z => by cases z <;> exact PMF.map_id _]
  have e := moved _ _ _ _ _ (Low.law (G := G) true) (fun _ : At G => unif (Vec 5 Fq)) ((play (begin σ) (reply (masked (inner false)))
    (final (masked (inner false)) true) A).via fun z => back z <$> call (place z)) (fun _ => none) fun _ => none
  refine le_of_eq_of_le (congrArg (· true) (.trans ?_ e.symm)) ?_
  · congr 1 <;> funext z <;> cases z <;> rfl
  refine (Hop.lazy_le _ _ (play (begin σ) (reply (masked summed)) (final (masked summed) true) A) (pure false) 1 0 fun g => ?_).trans
    (by simp [lazy_pure])
  refine le_trans ?_ (by simp only [one_mul, add_zero]; exact le_self_add)
  rw [fixed_joint, via_play, play, play, lazy_bind, fixed_bind, bind_true, bind_true, ← run,
    run_quiet g (p := begin σ) fun _ _ _ _ _ _ => trivial, avg_map]
  refine avg_le_avg fun y hy => ?_
  have start := leaves_fixed (t := g) (P := fun y : Input G × All G => y.2.2 = (.start, .empty)) (p := begin σ) (fun _ _ _ => rfl) y hy
  simp only [Function.comp_apply]
  rw [lazy_run _ _ fun o s => (final (masked (inner false)) true o s).via (pin g), fixed_run]
  refine val_le_dead (h := left g) (Rel g) (fun s => ¬ s.1.2.2.Apart) (fun o s d => ?_) left_dead (fun o s t r => ?_) left_le _ _ _ ?_
  · rw [lazy_final]; exact final_dead g _ o (.inr d)
  · obtain ⟨-, σ', rfl, -⟩ := r
    rw [lazy_final, fixed_final, fixed_final]; exact le_rfl
  · obtain ⟨i, b, y⟩ := y
    obtain rfl : y = (.start, .empty) := start
    exact ⟨inv_start b, fun _ _ => none, rfl, ⟨nofun, nofun⟩, nofun⟩
end AllLive.Proof
