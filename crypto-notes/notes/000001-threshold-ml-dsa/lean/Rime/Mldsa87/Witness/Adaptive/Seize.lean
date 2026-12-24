import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.Adaptive.GuessRel
import Rime.Mldsa87.Proof.Game.Face
import Rime.Mldsa87.Witness.Adaptive.Spec
open Common.Hop Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
def Ends (P : α → Prop) (p : OptionT (Prog Q R) α) : Prop := Leaves (fun o : Option α => ∀ a ∈ o, P a) p.run
theorem ends_then {P : α → Prop} {P' : β → Prop} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : Ends P p)
    (h' : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) :=
  leaves_bind (p := p.run) h fun | some a, e => h' a (e a rfl) | none, _ => fun _ e => nomatch e
theorem ends_true (p : OptionT (Prog Q R) α) : Ends (fun _ => True) p := by
  unfold Ends
  generalize p.run = q
  induction q with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact ih
  | ask y k ih => exact ih
theorem ends_bind {P' : β → Prop} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h' : ∀ a, Ends P' (f a)) :
    Ends P' (p >>= f) := ends_then (ends_true p) fun a _ => h' a
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : Ends P (pure a : OptionT (Prog Q R) α) := fun _ e => by cases e; exact h
theorem leaves_via {P : α → Prop} (h : (y : Q) → Prog Q' R' (R y)) {p : Prog Q R α} (l : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw p k ih => exact fun b => ih b (l b)
  | ask y k ih => exact leaves_bind (p := h y) (leaves_true _) fun r _ => ih r (l r)
theorem leaves_support {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (g : (y : Q) → R y) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact l
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (l b) a hb
  | ask z k ih => exact ih _ (l _)
theorem leaves_drawn {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) : Leaves (fun r => P r.1) (drawn p) := by
  induction p with
  | ret a => exact l
  | draw p k ih => exact fun b => leaves_bind (p := drawn (k b)) (ih b (l b)) fun _ h => h
  | ask z k ih => exact fun r => ih r (l r)
end
theorem load_party {G : Setting} {T : Signer G} (P : Public G) (i : Party G) (secret : List Key) :
    Ends (fun a : Held G => a.i = i) (load (T := T) P i secret) := by
  unfold load
  refine ends_bind fun ⟨K, ks⟩ => ends_bind fun A => ends_bind fun _ => ?_
  dsimp only
  split <;> repeat first | exact ends_pure rfl | refine ends_bind fun _ => ?_
theorem recover_party {G : Setting} {T : Signer G} (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) :
    Ends (fun v : Group G × Held G => v.2.i = i) (recover (T := T) p seed i r) := by
  unfold recover
  exact ends_bind fun _ => ends_bind fun _ => ends_then (load_party _ _ _) fun a e => ends_pure e

section
variable {Q Q' Z β γ δ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_drawless : ∀ p : Prog Z V β, Drawless p → ∃ b, fixed g p = PMF.pure b
  | .ret a, _ => ⟨a, rfl⟩
  | .draw _ _, h => h.elim
  | .ask z k, h => fixed_drawless (k (g z)) (h _)
theorem fixed_each {n : ℕ} (f : Fin n → Prog Z V β) (v : Fin n → β) (h : ∀ i, fixed g (f i) = PMF.pure (v i)) :
    fixed g (each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    show fixed g (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → β)) = _
    rw [fixed_bind, h 0, PMF.pure_bind, fixed_bind, ih _ _ fun i => h i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem each_via (h : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (p : Fin n → Prog Q R β) :
    (each n p).via h = each n fun i => (p i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Hop.via_bind ..).trans (congrArg _ (funext fun _ => (Hop.via_bind ..).trans (congrArg (· >>= _) (ih _))))
theorem avg_drawn (h : (x : Q) → Prog Z V (R x)) (p : Prog Q R β) (L : Prog Q R γ) (f : β → γ) (hL : L = f <$> p)
    (f' : β × List Bytes → δ) (F : γ → ℝ≥0∞) (F' : δ → ℝ≥0∞) (P : β → Prop) (l : Leaves P p)
    (e : ∀ o, P o.1 → F (f o.1) ≤ F' (f' o)) :
    avg (fixed g (L.via h)) F ≤ avg (fixed g ((f' <$> drawn p).via h)) F' := by
  rw [hL, map_drawn, Hop.via_map, Hop.via_map]
  exact avg_same g _ _ _ F F' fun o ho => e o (leaves_support (leaves_via h (leaves_drawn l)) g o ho)
theorem avg_pure_le (h : (x : Q) → Prog Z V (R x)) (a : γ) (b : δ) (F : γ → ℝ≥0∞) (F' : δ → ℝ≥0∞) (e : F a ≤ F' b) :
    avg (fixed g ((pure a : Prog Q R γ).via h)) F ≤ avg (fixed g ((pure b : Prog Q R δ).via h)) F' := by
  rw [Hop.via_pure, Hop.via_pure, fixed_pure, fixed_pure, avg_pure, avg_pure]; exact e
theorem fixed_decide_le {a b : Prop} [Decidable a] [Decidable b] (e : a → b) :
    fixed g (pure (decide a) : Prog Z V Bool) true ≤ fixed g (pure (decide b) : Prog Z V Bool) true := by
  rw [fixed_pure, fixed_pure]
  by_cases h : a
  · rw [decide_eq_true h, decide_eq_true (e h)]
  · rw [decide_eq_false h]; simp
theorem fixed_bind_le (p : Prog Z V β) (f f' : β → Prog Z V Bool) (e : ∀ b, fixed g (f b) true ≤ fixed g (f' b) true) :
    fixed g (p >>= f) true ≤ fixed g (p >>= f') true := by
  rw [fixed_bind, fixed_bind, bind_true, bind_true]; exact avg_le_avg fun b _ => e b
end

variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (x : Tests)
theorem serve_takeAll (l : List (Fin ρ.n)) (s : Model.State ρ W) (B : Adaptive.Side ρ) :
    (takeAll l).serve (Adaptive.host Φ x) (s, B) = pure ((), (s, { B with bad := l.toFinset ∪ B.bad })) := by
  induction l generalizing B with
  | nil => simp only [List.toFinset_nil, empty_union]; rfl
  | cons j l ih =>
    refine (ih { B with bad := insert j B.bad }).trans ?_
    simp only [List.toFinset_cons, union_insert, insert_union]
def passed (y : Φ.O ⊕ Move ρ W) (s : Adaptive.State ρ W) : Prog Φ.Z Φ.V (Model.Replies Φ y × Adaptive.State ρ W) := (pass y).serve (Adaptive.host Φ x) s
theorem serve_pass {α : Type} (p : Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) α) (s : Adaptive.State ρ W) :
    (p.via pass).serve (Adaptive.host Φ x) s = p.serve (passed Φ x) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih => exact (serve_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem passed_ora (o : Φ.O) (s : Adaptive.State ρ W) : passed Φ x (.inl o) s = (·, s) <$> Φ.shown o := map_bind' ..
theorem passed_move (y : Move ρ W) (s : Adaptive.State ρ W) : passed Φ x (.inr y) s = (Adaptive.answer x (.move y) s).via Φ.text :=
  bind_pure (m := Prog Φ.Z Φ.V) _
def seized : Prog Φ.Z Φ.V (Model.Keys ρ W × Adaptive.State ρ W) :=
  (fun y => (fun j => if j ∈ W.C then none else y.1 j, y.2.1, { y.2.2 with bad := W.C ∪ y.2.2.bad })) <$> opening.via Φ.text
theorem seize_on (c k least weak) (B : Model.Player Φ (Output ρ W)) : Adaptive.chance Φ x c k least weak (seize B) =
    (Game.on Φ.ν (seized Φ) (passed Φ x) fun f s => (Adaptive.final c k least weak f s).via Φ.text).chance B := by
  unfold Adaptive.chance Adaptive.game
  rw [chance_on, chance_on]
  congr 3
  unfold play seized seize
  rw [map_bind']
  refine congrArg _ (funext fun ⟨vk, s, S⟩ => ?_)
  rw [serve_bind, serve_takeAll, Finset.toList_toFinset]
  exact congrArg (· >>= _) (serve_pass ..)
theorem static_on (k least weak) (B : Model.Player Φ (Output ρ W)) : Model.chance x Φ k least weak B =
    (Game.on Φ.ν (setup.via Φ.text) (Model.host x Φ) fun f s => (Model.final k least weak (f, 0) s).via Φ.text).chance B := by
  unfold Model.chance Model.game
  rw [chance_on, chance_on]
  congr 3
  unfold play
  simp only [Adaptive.serve_map, map_bind']

structure Same (t : Model.State ρ W) (s : Adaptive.State ρ W) : Prop where
  eq : s.1 = { t with vk := s.1.vk }
  vk : ∀ j ∉ W.C, s.1.vk j = t.vk j
  bad : s.2.bad = W.C
  runs : ∀ r ∈ t.runs, r.1 ∉ W.C
  procs : ∀ v ∈ t.processes, v.2.i ∉ W.C
  log : ∀ e ∈ t.log, e.2.1 ∉ W.C
theorem first_le (hd : ∀ z, Drawless (Φ.text z)) (g : (z : Φ.Z) → Φ.V z) (F : Model.Keys ρ W × Model.State ρ W → ℝ≥0∞)
    (F' : Model.Keys ρ W × Adaptive.State ρ W → ℝ≥0∞) (e : ∀ i t s, Same t s → F (i, t) ≤ F' (i, s)) :
    avg (fixed g (setup.via Φ.text)) F ≤ avg (fixed g (seized Φ)) F' := by
  have one (k : Key) : ∃ o, fixed g ((H (T := signer ρ W) (.identity k)).run.via Φ.text) = PMF.pure o :=
    fixed_drawless g _ (Small.drawless_via (fun _ => trivial) hd)
  choose v hv using one
  unfold seized setup opening
  simp only [Hop.via_bind, each_via, bind_map', Hop.via_pure]
  rw [fixed_bind, fixed_bind, avg_bind, avg_bind]
  refine avg_le_avg fun seed _ => ?_
  rw [fixed_bind, fixed_bind, fixed_each g _ (fun j => if j ∉ W.C then v (seed j) else none) fun j => by
      by_cases hj : j ∈ W.C <;> simp only [hj, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> first | exact hv _ | rfl,
    fixed_each g _ (fun j => v (seed j)) fun j => hv _,
    PMF.pure_bind, PMF.pure_bind]
  refine (avg_pure _ _).trans_le (le_of_le_of_eq ?_ (avg_pure _ _).symm)
  refine le_of_le_of_eq (e _ _ ⟨_, _⟩ ⟨rfl, fun j hj => ?_, union_empty _, nofun, nofun, nofun⟩) (congrArg F' (Prod.ext ?_ rfl))
  · simp [hj]
  · funext j; by_cases hj : j ∈ W.C <;> simp [hj]
theorem step_le (g : (z : Φ.Z) → Φ.V z) (y : Φ.O ⊕ Move ρ W) (t : Model.State ρ W) (s : Adaptive.State ρ W)
    (F : Model.Replies Φ y × Model.State ρ W → ℝ≥0∞) (F' : Model.Replies Φ y × Adaptive.State ρ W → ℝ≥0∞) (h : Same t s)
    (e : ∀ r t' s', Same t' s' → F (r, t') ≤ F' (r, s')) :
    avg (fixed g (Model.host x Φ y t)) F ≤ avg (fixed g (passed Φ x y s)) F' := by
  rcases y with o | y
  · rw [passed_ora]; exact avg_same g _ _ _ F F' fun r _ => e r t s h
  rw [passed_move]
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := t
  obtain ⟨⟨seed', vk', params', runs', procs', kept', log'⟩, ⟨bad, past⟩⟩ := s
  have h₀ := h
  obtain ⟨eq, hvk, hb, hr, hp, hl⟩ := h
  cases eq; dsimp only at hb hvk hr hp hl; subst hb
  have keep (r) := e r _ _ h₀
  show avg (fixed g ((Model.answer x y _).via Φ.text)) F ≤ _
  cases y with
  | name p =>
    simp only [Adaptive.answer, Model.answer]
    refine avg_pure_le g _ _ _ F F' ?_
    have c : (∀ j ∉ W.C, vk' j = some (p.keys j)) ↔ ∀ j ∉ W.C, vk j = some (p.keys j) :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hvk j hj]
    simp only [c]
    split
    · exact e _ _ _ ⟨rfl, hvk, rfl, hr, hp, hl⟩
    · exact keep _
  | start j =>
    cases params with
    | none => exact avg_pure_le g _ _ _ F F' (keep _)
    | some p =>
      simp only [Adaptive.answer, Model.answer]
      split
      · rename_i hj
        refine avg_drawn g _ _ _ _ rfl _ F F' _ (leaves_true _) fun o _ => e _ _ _ ⟨rfl, hvk, rfl, fun r m => ?_, hp, hl⟩
        rcases List.mem_append.1 m with m | m
        · exact hr r m
        · rw [List.mem_singleton.1 m]; exact hj
      · exact avg_pure_le g _ _ _ F F' (keep _)
  | deliver m r =>
    cases params with
    | none => exact avg_pure_le g _ _ _ F F' (keep _)
    | some p =>
      simp only [Adaptive.answer, Model.answer]
      rcases hm : runs[m]? with _ | ⟨j, _ | a⟩
      · exact avg_pure_le g _ _ _ F F' (keep _)
      · exact avg_pure_le g _ _ _ F F' (keep _)
      · have hj : j ∉ W.C := hr _ (List.mem_of_getElem? hm)
        simp only [if_pos hj]
        refine avg_drawn g _ _ _ _ rfl _ F F' _ (leaves_true _) fun o _ => e _ _ _ ⟨rfl, hvk, rfl, fun r m => ?_, hp, hl⟩
        rcases List.mem_or_eq_of_mem_set m with m | m
        · exact hr r m
        · rw [m]; exact hj
  | recover j r =>
    cases params with
    | none => exact avg_pure_le g _ _ _ F F' (keep _)
    | some p =>
      simp only [Adaptive.answer, Model.answer]
      split
      · rename_i hj
        refine avg_drawn g _ _ _ _ rfl _ F F' _ (recover_party p _ j r) fun o ho => e _ _ _ ⟨rfl, hvk, rfl, hr, fun v m => ?_, hl⟩
        rcases List.mem_append.1 m with m | m
        · exact hp v m
        · rw [ho v (Option.mem_toList.1 m)]; exact hj
      · exact avg_pure_le g _ _ _ F F' (keep _)
  | ack j gid =>
    simp only [Adaptive.answer, Model.answer]
    split
    · exact avg_drawn g _ _ _ _ (bind_map' ..).symm _ F F' _ (leaves_true _) fun o _ => e _ _ _ ⟨rfl, hvk, rfl, hr, hp, hl⟩
    · exact avg_pure_le g _ _ _ F F' (keep _)
  | request m y =>
    simp only [Adaptive.answer, Model.answer]
    rcases hm : procs[m]? with _ | ⟨q, a⟩
    · exact avg_pure_le g _ _ _ F F' (keep _)
    · have hj : a.i ∉ W.C := hp _ (List.mem_of_getElem? hm)
      simp only [if_pos hj]
      refine avg_drawn g _ _ _ _ rfl _ F F' _ (leaves_true _) fun o _ => e _ _ _ ⟨rfl, hvk, rfl, hr, hp, fun z m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · obtain ⟨n, -, rfl⟩ := List.mem_map.1 m; exact hj
      · exact hl z m
theorem wins_of {c : ℕ} (hc : #W.C < c) {k least weak} {t : Model.State ρ W} {s : Adaptive.State ρ W} (h : Same t s) {gid msg y}
    (w : if weak = true then ∀ j S con, (j, Note.bind S con msg) ∉ under (G := setting ρ W) t.log gid
      else ¬ Model.Released (under (G := setting ρ W) t.log gid) y) (i : Model.Within k least t) : Adaptive.Wins c k least weak s gid msg y := by
  obtain ⟨s, B⟩ := s
  obtain ⟨eq, -, hb, -, -, hl⟩ := h
  dsimp only at eq hb
  have el : s.log = t.log := by rw [eq]
  have i' : Adaptive.Within k least W.C s := by rw [eq]; exact i
  unfold Adaptive.Wins
  split
  · rename_i hw
    rw [if_pos hw] at w
    have : spent (s, B) gid msg = W.C := by
      unfold spent
      rw [hb, el, filter_false_of_mem fun j _ ⟨S, con, m⟩ => w j S con m, union_empty]
    rw [this]; exact ⟨hc, i'⟩
  · rename_i hw
    rw [if_neg hw] at w
    dsimp only
    rw [hb, el, List.filter_eq_self.2 fun e m => decide_eq_true (hl e m)]
    exact ⟨hc, w, i'⟩
theorem last_le {c : ℕ} (hc : #W.C < c) (k least weak) (g : (z : Φ.Z) → Φ.V z) (f : Output ρ W) (t : Model.State ρ W)
    (s : Adaptive.State ρ W) (h : Same t s) : fixed g ((Model.final k least weak (f, 0) t).via Φ.text) true ≤
      fixed g ((Adaptive.final c k least weak f s).via Φ.text) true := by
  have ep : s.1.description = t.description := by rw [h.eq]
  unfold Model.final Adaptive.final Adaptive.judge
  rw [ep]
  cases t.description with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some, Hop.via_bind]
    refine fixed_bind_le g _ _ _ fun o => ?_
    cases o with
    | none => exact le_rfl
    | some q =>
      simp only [Option.elim_some, Hop.via_bind, Hop.via_pure]
      refine fixed_bind_le g _ _ _ fun a => ?_
      exact fixed_decide_le g fun ⟨l, ⟨y, hy, w⟩, i, _⟩ => ⟨l, y, hy, wins_of hc h w i⟩
theorem stronger : Stronger := fun ρ W Φ x c k least weak B st hc => by
  have := st.1
  rw [static_on, seize_on]
  exact on_le Φ.ν (fun _ => Same) (first_le Φ st.2.2) (step_le Φ x) (last_le Φ hc k least weak) B
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
