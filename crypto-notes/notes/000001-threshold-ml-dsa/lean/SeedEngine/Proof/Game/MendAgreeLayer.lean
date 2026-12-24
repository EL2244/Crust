import SeedEngine.Statement.OwnLists
import Common.Tools.Law
/-! Layers that make one call for each call, and own lists that are not sent back. -/
noncomputable section
namespace SeedEngine.Proof.Game.Layer
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α β σ τ : Type}

theorem few_map {Q γ : Type} {R : Q → Type} {f : (c : Q) → R c → Option γ} {m : ℕ} {p : Prog Q R α} {S : Finset γ} (g : α → β)
    (h : Few f m p S) : Few f m (g <$> p) S := by
  induction p generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun r => ih r (h r)

/-- The layer answers each call by one call of the same class, and hands on the answer to a start. -/
def OneForOne (h : (c : G.Call) → σ → Prog G.Call (Call.Ans G) (Call.Ans G c × σ)) : Prop := ∀ c s,
  ∃ (c' : G.Call) (g : Call.Ans G c' → Call.Ans G c × σ), h c s = g <$> call c' ∧ (∀ r, c'.taken r = c.taken (g r).1) ∧
    (c' = c ∨ ∃ i n e e' y, c = .reply i n e y ∧ c' = .reply i n e' y)

theorem OneForOne.bound {h : (c : G.Call) → σ → Prog G.Call (Call.Ans G) (Call.Ans G c × σ)} (one : OneForOne h) {N : Counts}
    {A : Prog G.Call (Call.Ans G) α} (hN : N.Bound A) (s : σ) (g : α × σ → β) : N.Bound (g <$> A.serve h s) := by
  have calls : ∀ {o : G.Call → Bool} {m : ℕ}, (∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) → A.Calls o m →
      (g <$> A.serve h s).Calls o m := fun {o m} ho hA => by
    refine .map ((Prog.Calls.serve (o' := o) (k := 1) (h := h) (fun c s => ?_) hA s).mono (one_mul m).le)
    obtain ⟨c', g, e, -, k⟩ := one c s
    have : o c' = o c := by
      rcases k with rfl | ⟨i, n, e, e', y, rfl, rfl⟩
      exacts [rfl, ho ..]
    rw [e, one_mul, ← this]
    exact .map (.call _)
  refine ⟨calls (fun _ _ _ _ _ => rfl) hN.1, calls (fun _ _ _ _ _ => rfl) hN.2.1, calls (fun _ _ _ _ _ => rfl) hN.2.2.1,
    calls (fun _ _ _ _ _ => rfl) hN.2.2.2.1, few_map g ?_⟩
  have hA := hN.2.2.2.2
  clear calls hN
  generalize (∅ : Finset G.Name) = S at hA ⊢
  induction A generalizing s S with
  | ret a => exact hA
  | draw l k ih => exact fun b => ih b s S (hA b)
  | ask c k ih =>
    obtain ⟨c', g, e, t, -⟩ := one c s
    show Few _ _ ((h c s).bind _) S
    rw [e]
    intro r
    rw [t]
    exact ih _ _ _ (hA _)

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem lawWith_abs_inv {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (abs : σ → τ) {Inv : σ → Prop} (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map Prod.fst = (lawWith h' p (abs s)).map Prod.fst := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (keep x s hs r hr)

theorem fillVoids : FillVoids := fun G X fill puts Q R ask P j v sent e m => by
  intro e' hm
  simp only [advance, hm]
  rw [if_neg fun ⟨x, a, b, c⟩ => c (puts P j _ sent e m hm x a b), if_neg fun ⟨x, _, _, c⟩ => c rfl]

variable {fill : G.Fill}

theorem desk_one : OneForOne (desk X fill) := fun c s => by
  cases c with
  | reply i n e y => exact ⟨_, _, rfl, fun _ => rfl, .inr ⟨_, _, _, _, _, rfl, rfl⟩⟩
  | _ => exact ⟨_, _, rfl, fun _ => rfl, .inl rfl⟩

/-- The layer knows the program, round and message of each run. -/
structure Knows (d : G.Desk) (s : G.Real) : Prop where
  count : d.count = s.count
  joining : ∀ i n L, s.runs i n = .joining L → d.runs i n = some (L.req.prog, 0, L.sent) ∧ L.view.len = 0
  live : ∀ i n L, s.runs i n = .live L → d.runs i n = some (L.req.prog, L.view.len + 1, L.sent)

theorem put_at {γ : Type} (s : G.H → ℕ → γ) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  unfold put
  by_cases e : j = i
  · subst e
    by_cases e' : m = n
    · subst e'; simp
    · simp [e']
  · simp [e]

/-- One run changes on both sides. -/
theorem Knows.put {d : G.Desk} {s : G.Real} (h : Knows d s) {d' : G.Desk} {s' : G.Real} (i : G.H) (n : ℕ) (u : G.Run)
    (c : d'.count = d.count) (c' : s'.count = s.count) (r : s'.runs = put s.runs i n u)
    (off : ∀ j m, ¬ (j = i ∧ m = n) → d'.runs j m = d.runs j m)
    (jo : ∀ L, u = .joining L → d'.runs i n = some (L.req.prog, 0, L.sent) ∧ L.view.len = 0)
    (li : ∀ L, u = .live L → d'.runs i n = some (L.req.prog, L.view.len + 1, L.sent)) : Knows d' s' := by
  refine ⟨c.trans (h.count.trans c'.symm), fun j m L e => ?_, fun j m L e => ?_⟩ <;> rw [r, put_at] at e <;> split_ifs at e with k
  · rw [k.1, k.2]; exact jo L e
  · rw [off j m k]; exact h.joining j m L e
  · rw [k.1, k.2]; exact li L e
  · rw [off j m k]; exact h.live j m L e

theorem ends_bind {Q : Type} {R : Q → Type} {E : α → Prop} {E' : β → Prop} {p : Prog Q R α} (hp : Common.Leaves E p)
    {f : α → Prog Q R β} (hf : ∀ a, E a → Common.Leaves E' (f a)) : Common.Leaves E' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

theorem ends_any {Q : Type} {R : Q → Type} (p : Prog Q R α) : Common.Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem advance_len (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Common.Leaves (fun r => ∀ v', r = some v' → v'.len = v.len + 1) (advance (call (R := Hash.Ans G)) X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · split_ifs
    · exact nofun
    all_goals
      refine ends_bind (ends_any _) fun _ _ => ends_bind (ends_any _) fun _ _ => ends_bind (ends_any _) fun _ _ v' k => ?_
      split_ifs at k
      cases k
      simp [View.len]

/-- After a send the layer knows the run. -/
theorem send_knows (L : G.Live) (t : G.Table) (i : G.H) (y : G.Entry) : Common.Leaves (fun o => ∀ (d : G.Desk) n,
    d.runs i n = some (L.req.prog, L.view.len, L.sent) → (d.sent i n o.1).count = d.count ∧
      (∀ j m, ¬ (j = i ∧ m = n) → (d.sent i n o.1).runs j m = d.runs j m) ∧
      (d.sent i n o.1).runs i n = some (o.2.req.prog, o.2.view.len + 1, o.2.sent)) (L.send X t i y) := by
  unfold Live.send
  dsimp only
  split_ifs
  · exact ends_bind (ends_any _) fun z _ d n e => ⟨rfl, fun j m k => by simp [Desk.sent, put_at, k], by simp [Desk.sent, put_at, e]⟩
  · exact fun d n e => ⟨rfl, fun j m k => by simp [Desk.sent, put_at, k], by simp [Desk.sent, put_at, e]⟩
  · exact fun d n e => ⟨rfl, fun j m k => by simp [Desk.sent, put_at, k], by simp [Desk.sent, put_at, e]⟩

theorem knows_reply {d : G.Desk} {s : G.Real} (h : Knows d s) (i n e y) :
    Common.Leaves (fun r => Knows (d.sent i n r.1) r.2) (engine X (.reply i n e y) s) := by
  have stop : Knows d { s with runs := put s.runs i n .stopped } := h.put i n _ rfl rfl rfl (fun _ _ _ => rfl) nofun nofun
  simp only [engine]
  split
  · next L hL =>
    split_ifs
    · refine ends_bind (advance_len ..) fun a ha => ?_
      cases a with
      | none => exact stop
      | some v =>
        refine ends_bind (send_knows { L with view := v } ..) fun o ho => ?_
        obtain ⟨a, b, c⟩ := ho d n (by rw [h.live i n L hL, ha v rfl])
        exact h.put i n _ a rfl rfl b nofun fun L' k => by cases k; exact c
    · exact stop
  · exact h

theorem knows_step {d : G.Desk} {s : G.Real} (h : Knows d s) (c : G.Call) : ∃ (c' : G.Call) (g : Call.Ans G c' → Call.Ans G c × G.Desk),
    desk X fill c d = g <$> call c' ∧ (fun r => ((g r.1).1, r.2)) <$> engine X c' s = filling X fill c s ∧
      Common.Leaves (fun r => Knows (g r.1).2 r.2) (engine X c' s) := by
  cases c with
  | hash z => exact ⟨_, _, rfl, rfl, fun _ => h⟩
  | fix k => exact ⟨_, _, rfl, rfl, ⟨h.1, h.2, h.3⟩⟩
  | store k l v y => exact ⟨_, _, rfl, rfl, ⟨h.1, h.2, h.3⟩⟩
  | result i n => exact ⟨_, _, rfl, rfl, h⟩
  | peek i n late => exact ⟨_, _, rfl, rfl, h⟩
  | draw i =>
    refine ⟨_, _, rfl, id_map _, ?_⟩
    simp only [engine]
    split_ifs
    · exact fun a => ⟨by simp [h.count], h.2, h.3⟩
    · exact h
  | start i x priv =>
    refine ⟨_, _, rfl, id_map _, ?_⟩
    simp only [engine]
    split
    · exact h
    · next y hy =>
      split_ifs
      · refine fun rid => h.put i (s.count i) _ rfl rfl rfl (fun j m k => by simp [put_at, h.count, k]) (fun L k => ?_) nofun
        cases k
        exact ⟨by simp [put_at, h.count, hy], rfl⟩
      · exact h
  | join i n y entry =>
    refine ⟨_, _, rfl, id_map _, ?_⟩
    simp only [engine]
    split
    · next L hL =>
      split_ifs
      · refine ends_bind (send_knows L ..) fun o ho => ?_
        obtain ⟨a, b, c⟩ := ho d n (by rw [(h.joining i n L hL).1, (h.joining i n L hL).2])
        exact h.put i n _ a rfl rfl b nofun fun L' k => by cases k; exact c
      · exact h.put i n _ rfl rfl rfl (fun _ _ _ => rfl) nofun nofun
    · exact h
  | reply i n e y =>
    refine ⟨_, _, rfl, (id_map _).trans ?_, knows_reply h ..⟩
    simp only [filling]
    split
    · next L hL => rw [h.live i n L hL]; rfl
    · next no =>
      simp only [engine]
  | aside i n p y =>
    refine ⟨_, _, rfl, id_map _, ?_⟩
    simp only [engine]
    split
    · next L hL =>
      refine h.put i n _ rfl rfl rfl (fun _ _ _ => rfl) (fun L' k => ?_) fun L' k => ?_ <;> split_ifs at k <;> cases k
      exact h.live i n L hL
    · exact h
  | verdict i n y =>
    refine ⟨_, _, rfl, id_map _, ?_⟩
    simp only [engine]
    split
    · split_ifs <;> exact h.put i n _ rfl rfl rfl (fun _ _ _ => rfl) nofun nofun
    · exact h

/-- The parties that fill are the engine behind the layer. -/
theorem realFilled_eq (A : Prog G.Call (Call.Ans G) α) :
    (realFilled X fill).law A = ((real X).served (desk X fill) ⟨0, fun _ _ => none⟩).law A := by
  simp only [Env.law, Env.served, realFilled, PMF.bind_map]
  refine bind_congr_support _ fun u hu => Eq.symm ?_
  refine lawWith_abs_inv (h := under (real X).answer (desk X fill)) Prod.snd (Inv := fun u => Knows u.1 u.2.1)
    (fun c u hu => ?_) (fun c u hu r hr => ?_) A (s := (_, u)) ?_
  · obtain ⟨c', g, e, e', -⟩ := knows_step (X := X) (fill := fill) hu c
    simp only [under, e, ← e', lawWith_map, lawWith_call, real, PMF.map_comp]
    rfl
  · obtain ⟨c', g, e, -, k⟩ := knows_step (X := X) (fill := fill) hu c
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [e] at hy
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact lawWith_leaves k _ w hw
  · obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    exact ⟨rfl, nofun, nofun⟩

theorem realizesFilled_of (h : Realizes) : RealizesFilled := fun G _ ok X M hX k link one res hl fill α A N hN => by
  rw [realFilled_eq, idealFilled, ← Env.law_serve, ← Env.law_serve]
  exact h G ok X M hX k link one res hl α _ N (desk_one.bound hN _ _)

end SeedEngine.Proof.Game.Layer
