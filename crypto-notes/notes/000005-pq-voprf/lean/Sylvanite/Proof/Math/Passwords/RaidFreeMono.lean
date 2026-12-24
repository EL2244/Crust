import Sylvanite.Proof.Math.Passwords.RaidFreeSwap
/-! On cells the candidates only grow, stay within the budget and stand still once it is spent. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par}
  {shape : Bytes → Option Shape} {rates : Rate × Rate}

structure Mono (π : Par) (a b : Aux) : Prop where
  sub : a.cand ⊆ b.cand
  card : a.cand.card ≤ π.g → b.cand.card ≤ π.g
  spent : a.spent = true → b.spent = true ∧ b.cand = a.cand
  x : b.x = a.x

theorem Mono.rfl {a} : Mono π a a := ⟨subset_rfl, id, fun e => ⟨e, _root_.rfl⟩, _root_.rfl⟩
theorem Mono.trans {a b c} (h : Mono π a b) (h' : Mono π b c) : Mono π a c :=
  ⟨h.sub.trans h'.sub, fun e => h'.card (h.card e),
    fun e => ⟨(h'.spent (h.spent e).1).1, (h'.spent (h.spent e).1).2.trans (h.spent e).2⟩, h'.x.trans h.x⟩
theorem Mono.of {a b : Aux} (c : b.cand = a.cand) (s : a.spent = true → b.spent = true) (x : b.x = a.x) : Mono π a b :=
  ⟨c ▸ subset_rfl, c ▸ id, fun e => ⟨s e, c⟩, x⟩
theorem Mono.recount (a : Aux) (c) : Mono π a (a.recount π c) := .of _root_.rfl (fun e => by simp [Aux.recount, e]) _root_.rfl
/-- A guarded addition. -/
theorem Mono.guard {a b : Aux} (c) (h : a.cand ⊆ b.cand) (s : b.spent = a.spent) (x : b.x = a.x) :
    Mono π a (if true && (b.recount π c).spent then { a with spent := true } else b.recount π c) := by
  split
  · exact .of _root_.rfl (fun _ => _root_.rfl) _root_.rfl
  · rename_i e
    simp only [Aux.recount, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at e
    exact ⟨h, fun _ => e.1.2, fun c => absurd (s.trans c) e.1.1, x⟩

theorem sub_test (a : Aux) (t) : a.cand ⊆ (a.test t).cand := fun x => by
  simp only [Aux.cand, Aux.test, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_cons]
  exact Or.imp_left fun ⟨y, e, e'⟩ => ⟨y, ⟨.inr e.1, e.2⟩, e'⟩
theorem sub_use (a : Aux) (t) : a.cand ⊆ (a.use t).cand := fun x => by
  simp only [Aux.cand, Aux.use, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_cons,
    decide_eq_true_eq]
  exact Or.imp_left fun ⟨y, e, e'⟩ => ⟨y, ⟨e.1, .inr e.2⟩, e'⟩

theorem mono_expose (f k t) (a : Aux) : Mono π a (exposeAt π true f k t a) := by
  unfold exposeAt; split
  · exact .guard _ (sub_use ..) rfl rfl
  · exact .of rfl (fun _ => rfl) rfl
theorem mono_guess (f x) (a : Aux) : Mono π a (guessAt π true f x a) :=
  .guard _ (fun y => by simp only [Aux.cand, Finset.mem_union, List.mem_toFinset]; exact Or.imp_right (.tail _)) rfl rfl

theorem mono_read (t f a) : (readOwn ef blank π true t f a).All fun o => Mono π a o.2.2 := by
  have := Mono.guard (π := π) f.corrupt (sub_test a t) rfl rfl
  unfold readOwn; dsimp only
  split <;> rename_i e
  · rw [if_pos e] at this; exact .pure _ this
  · rw [if_neg e] at this; exact .map (.of_forall _ fun _ => this)

theorem mono_sim (q t s) : (simA ef ob blank X π true q t s).All fun o => Mono π s.2 o.2.2.2 := by
  refine .map (Comp.All.sim (fun u : Uc.Fn × Aux => Mono π s.2 u.2) ?_ _ .rfl)
  rintro ((e | q | p) | t) ⟨f, a⟩ h
  · exact .map (.of_forall _ fun _ => h)
  · exact .map (.of_forall _ fun _ => h)
  · unfold acc; dsimp only; split
    · exact .pure _ h
    · rcases p with ⟨i | _, t⟩
      · exact (mono_read ..).mono fun _ => h.trans
      · exact .map (.of_forall _ fun _ => h)
  · unfold acc; dsimp only; split
    · exact .map ((mono_read ..).mono fun _ => h.trans)
    · exact .pure _ h

theorem mono_call (q s) : (tcall ef ob blank hard S X ver π true q s).All fun o => Mono π s.2.2.2 o.2.2.2.2 := by
  obtain ⟨l, u, f, a⟩ := s
  have z : ∀ {b : Aux}, b.cand = a.cand → b.spent = a.spent → b.x = a.x → Mono π a b := fun c s x => .of c (s ▸ id) x
  rcases q with _ | _ | _ | _ | i | ⟨i, t, r⟩ | ⟨pk, r⟩ | ⟨k, t, x⟩ | ⟨j | (_ | _ | _ | _), r⟩ <;> simp only [tcall]
  · exact .map (.of_forall _ fun _ => z rfl rfl rfl)
  · split <;> exact .map (.of_forall _ fun _ => z rfl rfl rfl)
  · exact .pure _ .rfl
  · exact (mono_sim ..).bind fun _ e => .pure _ e
  · split
    · exact .pure _ .rfl
    · exact .map ((mono_sim ..).mono fun _ e => (Mono.recount ..).trans e)
  · split
    · exact .pure _ .rfl
    refine (mono_sim ..).bind ?_
    rintro ⟨⟨_, ok⟩, _, _, _⟩ e
    dsimp only
    split
    · exact .pure _ e
    · exact (mono_sim ..).bind fun _ e' => .pure _ (e.trans e')
  · exact (mono_sim ..).bind fun _ e => .pure _ e
  · split
    · exact .pure _ .rfl
    · exact (mono_sim ..).bind fun _ e => .pure _ e
  · split
    · exact .pure _ .rfl
    refine (mono_sim ..).bind ?_
    rintro ⟨⟨_, v⟩, _, _, _⟩ e
    dsimp only
    split <;> exact .pure _ e
  · split
    · split
      · exact .pure _ .rfl
      · exact .map (.of_forall _ fun _ => .rfl)
    · exact .pure _ .rfl
  · exact .pure _ (z rfl rfl rfl)
  · exact .pure _ .rfl
  · split
    · split
      · exact .map (.of_forall _ fun _ => .rfl)
      · exact .pure _ .rfl
    · exact .pure _ .rfl

theorem all_sim_fst {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {Φ : α → Prop} {c : Comp Q R α} (h : c.All Φ)
    (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : (c.sim k s).All fun o => Φ o.1 := by
  induction h generalizing s with
  | pure a h => exact .pure _ h
  | query q _ _ ih => exact (Comp.All.triv _).bind fun o _ => ih _ _
  | sample p _ _ ih => exact .sample _ _ fun b e => ih b e _

section
variable {s : Site ℕ St' ℕ}
theorem pw_send (t m n) : (s.send shape rates t m n).All fun o => o.2.pw = s.pw :=
  (Comp.All.triv _).bind fun ⟨r, _⟩ _ => .pure _ (by rcases r with _ | ⟨_, _, _⟩ <;> rfl)
theorem pw_begin (c f) : (s.begin c f).All fun o => o.2.pw = s.pw :=
  (Comp.All.triv _).bind fun r _ => by rcases r with _ | ⟨_, _, _⟩ <;> exact .pure _ rfl
theorem pw_finish (j r g) : (finishS s j r g).All fun o => o.2.pw = s.pw := by
  unfold finishS; split <;> exact .map (.of_forall _ fun _ => rfl)
theorem pw_step (h : s.pw.isSome) (b q) : (stepS shape rates b q s).All fun o => o.2.pw = s.pw := by
  cases q <;> simp only [stepS, Site.step]
  case key =>
    refine (Comp.All.triv _).bind ?_
    rintro (_ | ⟨_, _, _⟩) _
    · exact .pure _ rfl
    · exact (Comp.All.triv _).bind fun _ _ => .pure _ rfl
  case load => exact .map (.of_forall _ fun _ => rfl)
  case corrupt i => cases s.secrets[i]?; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
  case draw => rw [if_pos h]; exact .pure _ rfl
  case send => exact pw_send ..
  case again i _ => cases s.made[i]?; exacts [.pure _ rfl, pw_begin ..]
  case deliver j _ =>
    cases s.jobs[j]?.join
    · exact .pure _ rfl
    refine (pw_send ..).bind ?_
    rintro ⟨_ | _, _⟩ e
    · exact .pure _ e
    · exact .map ((pw_finish ..).mono fun _ e' => e'.trans e)
  case reply j _ =>
    cases s.jobs[j]?.join
    · exact .pure _ rfl
    · simp only [Option.elim]; split; exacts [pw_finish (s := s.close j) .., .pure _ rfl]
  case steal i => cases s.made[i]?; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
  all_goals exact pw_begin ..
end

theorem mono_before (q u f a) : Mono π a (before shape π true q u f a) := by
  have z : ∀ {b : Aux} (c), Mono π a b → Mono π a { b with second := c } := fun _ h => ⟨h.1, h.2, h.3, h.4⟩
  have st : Mono π a { a with spent := true } := .of rfl (fun _ => rfl) rfl
  cases q <;> simp only [before] <;> try exact z _ .rfl
  · refine z _ ?_; split
    · split_ifs <;> first | exact mono_expose .. | exact st
    · exact .rfl
  · refine z _ ?_; split
    · split; exacts [st, mono_expose ..]
    · exact .rfl
  · refine z _ ?_
    rename_i i; cases u.made[i]?
    · exact .rfl
    · simp only [Option.elim]; split; exacts [st, mono_expose ..]

theorem mono_tstep (b q) {s : GS ef ob blank X} (h : s.1.pw.isSome) :
    (tstep ef ob blank hard S X ver shape rates π true b q s).All fun o => o.2.1.pw = s.1.pw ∧ Mono π s.aux o.2.aux := by
  obtain ⟨u, l, t, f, a⟩ := s
  rcases q with q | q | q
  · exact .map ((mono_sim ..).mono fun _ e => ⟨rfl, e⟩)
  · simp only [tstep, if_true]
    refine ((all_sim_fst (pw_step h b q) _ _).and (Comp.All.sim (fun z : TS ef ob blank X => Mono π a z.2.2.2)
      (fun q z e => (mono_call q z).mono fun _ => e.trans) _ (mono_before ..))).bind fun o e => .map ?_
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
    dsimp only at hd
    simp only [drawn, hd]
    refine .pure _ ⟨e.1.trans hd, ?_⟩
    simp only [GS.aux]
    rw [after_eq]; split
    exacts [e.2.trans (mono_guess ..), e.2]
  · exact .pure _ ⟨rfl, .rfl⟩

/-- Simulation until both sides hold facts that last. -/
theorem run_lift_pair {Q σ τ ι : Type} {R : Q → Type} {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}
    {w v : Q → ℕ} {ε : ℝ≥0∞} (Φ : ℕ → σ → τ → Prop) (B : ι → σ → Prop) (B' : ι → τ → Prop)
    (hb : ∀ i q s, B i s → ∀ o ∈ (h q s).support, B i o.2) (hb' : ∀ i q t, B' i t → ∀ o ∈ (h' q t).support, B' i o.2)
    (step : ∀ q m s t, Φ (v q + m) s t →
      Lift (fun o o' => (∃ i, B i o.2 ∧ B' i o'.2) ∨ (o.1 = o'.1 ∧ Φ m o.2 o'.2)) (w q * ε) (h q s) (h' q t))
    {c : Comp Q R α} {n m : ℕ} (hw : c.Cost w n) (hv : c.Cost v m) {s : σ} {t : τ} (hst : Φ m s t) :
    Lift (fun o o' => (∃ i, B i o.2 ∧ B' i o'.2) ∨ (o.1 = o'.1 ∧ ∃ m, Φ m o.2 o'.2)) (n * ε) (c.run h s) (c.run h' t) := by
  induction hw generalizing m s t with
  | pure a n => exact Lift.pure (by exact .inr ⟨rfl, m, hst⟩) _
  | query q k n _ ih =>
    obtain ⟨hm, hk⟩ := hv.of_query
    rw [Comp.run_query, Comp.run_query, Nat.cast_add, add_mul]
    refine (step q (m - v q) s t (by rwa [Nat.add_sub_cancel' hm])).bind ?_
    rintro ⟨r, s'⟩ - ⟨r', t'⟩ - (⟨i, e, e'⟩ | ⟨e, he⟩)
    · exact Lift.of_forall (fun a ha b hb2 =>
        .inl ⟨i, Comp.run_inv h _ (hb i) _ _ e a ha, Comp.run_inv h' _ (hb' i) _ _ e' b hb2⟩) _
    · cases e; exact ih r (hk r) he
  | sample p k n _ ih => exact Lift.bind_same p fun b _ => ih b (hv.of_sample b) hst

end Sylvanite.Pw.Raid
