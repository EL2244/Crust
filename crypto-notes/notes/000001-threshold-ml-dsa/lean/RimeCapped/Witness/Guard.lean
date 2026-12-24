import RimeCapped.Witness.GuardMoves
import RimeCapped.Witness.GuardClaims
import RimeCapped.Witness.ControlLone
import RimeCapped.Witness.Algebra
/-! # With all rules, the callers of the controls fail -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row Apart
open scoped ENNReal
set_option exponentiation.threshold 512
variable {ρ : Row} {α β : Type} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {s : State ρ} {gid : Dig} {h N : ℕ} {ε : ℝ≥0∞}

/-- The state after a Commit with the result o. -/
abbrev added (s : State ρ) (o : Option ((Dig × Dig × (Fin ρ.K → ρ.Index)) × Committed ρ)) : State ρ :=
  { s with sessions := s.sessions ++ (o.map (.committed ·.2)).toList }
theorem at_commit (g : s.gid = some gid) {K : Option _ → Lead D α} {E : α × State ρ → Prop} {Hit : Dig → Tab (Ans D) → Prop} {f : Dig → Cell ρ}
    (inj : Injective f) (rare : ∀ tk, Rare (laws D) N (cell (f tk)) (Hit tk) ε) {T} (hT : Tab.size T + (ρ.K + 5 : ℕ) ≤ N)
    (k : ∀ o T' (O : Ora D) r, Grows (laws D) T T' → (∀ c v, T' (cell c) = some v → O.C c = v) →
      Can O.rel ((K (o.map (·.1))).serve (answer D i a x) (added s o)) r → E r → ∃ b u, o = some (b, u) ∧
        ((∀ j, ∃ v, T' (cell (.draw u.tk 0 j)) = some v ∧ D.nonce a.2 v = some (u.y j)) → T' (cell (.seeds u.tk)) = some (u.sd, u.sd') →
        (∃ p, T' (cell (.low gid i u.sd)) = some (u.cm, p)) → (∃ p, T' (cell (.high gid i u.sd')) = some (u.cm', p)) → Hit u.tk T')) :
    from' ((call Move.commit >>= K).serve (answer D i a x) s >>= fun r => pure (E r)) T ≤
      ε + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 384) := by
  rw [serve_seq, serve_call, bind_assoc, from_bind, answer, g, Option.elim, mean_lawWith_map]
  refine commit_le (g := fun tk => cell (f tk)) (fun _ _ e => inj (Sum.inl.inj (Sum.inr.inj e))) nofun rare hT (fun _ => from_le_one _ _) fun r gr z => ?_
  by_contra n
  refine z (le_zero_iff.1 ((from_le_ind fun O ag c => ?_).trans_eq (ind_neg not_false)))
  obtain ⟨u, c, e⟩ := can_bind.1 c
  exact n (k r.1 r.2 O u gr ag (by rw [added, g]; exact c) (of_eq_true (can_pure.1 e).symm))
theorem pinned_added (n : s.sessions.length = h) (b u j) : h < (added s (some (b, u))).sessions.length ∧
    Pinned i (u.cm, u.cm') j (u.y j).1 ((added s (some (b, u))).sessions.getD h .gone) :=
  ⟨by simp [n], by rw [show (added s (some (b, u))).sessions.getD h .gone = .committed u from getD_last n _]; exact ⟨rfl, rfl⟩⟩
theorem mean_padded {γ : Type} [Fintype γ] [Nonempty γ] (short : PMF Bool) (d : Dig) :
    mean (padded short γ) (fun v => ind (v.1 = d)) ≤ 1 / 2 ^ 512 := by
  simp only [padded, bind, pure, mean_bind, mean_pure, mean_const]
  exact mean_dig id injective_id d
theorem rare_low (tk d) : Rare (laws D) N (cell (.seeds tk)) (fun T => ∃ v, T (cell (.seeds tk)) = some v ∧
    ∃ w, T (cell (.low gid i v.1)) = some w ∧ w.1 = d) (1 / 2 ^ 512 + N * (1 / 2 ^ 384)) :=
  rare_step (ν := laws D) (z := cell (.seeds tk)) (fun v => cell (.low gid i v.1)) (fun y => (mean_unif_prod _).trans_le (by
    simp only [mean_const]; exact mean_seed _ (fun _ _ e => by cases e; rfl) y)) (fun _ => rare_value (mean_padded _ d)) nofun
theorem rare_high (tk d) : Rare (laws D) N (cell (.seeds tk)) (fun T => ∃ v, T (cell (.seeds tk)) = some v ∧
    ∃ w, T (cell (.high gid i v.2)) = some w ∧ w.1 = d) (1 / 2 ^ 512 + N * (1 / 2 ^ 384)) :=
  rare_step (ν := laws D) (z := cell (.seeds tk)) (fun v => cell (.high gid i v.2)) (fun y => (mean_unif_prod _).trans_le
    (mean_le _ fun _ _ => mean_seed _ (fun _ _ e => by cases e; rfl) y)) (fun _ => rare_value (mean_padded _ d)) nofun
theorem from_early (z : Point ρ) (p : Code D Prop) :
    from' p (fun _ => none) = mean (laws D z) fun v => from' p (update (fun _ => none) z (some v)) := by
  convert ro_early (laws D) z p (fun _ => none) rfl (φ := fun r => ind r.1) fun _ _ _ => rfl using 3 <;> rw [from']
  congr!
theorem size_one (z : Point ρ) (v) : Tab.size (update (fun _ => none) z (some v) : Tab (Ans D)) ≤ 1 := by
  convert Tab.size_update_le (V := Ans D) (fun _ => none) z v; simp [Tab.size, Tab.dom]
theorem half_pow (n : ℕ) : (1 / 2 ^ n : ℝ≥0∞) = .ofReal (1 / 2 ^ n) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem tail_le {e δ : ℝ} (h0 : 0 ≤ e) (k : e + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 384) ≤ δ) :
    .ofReal e + (N : ℝ≥0∞) * (1 / 2 ^ 512) + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 384) ≤ .ofReal δ := by
  rw [half_pow, half_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add h0 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal k
theorem digest_le : (1 / 2 ^ 512 + (2 ^ 19 : ℕ) * (1 / 2 ^ 384) : ℝ≥0∞) + (2 ^ 19 : ℕ) * (1 / 2 ^ 512) + (2 ^ 19 : ℕ) * (1 / 2 ^ 512) +
    (2 ^ 19 : ℕ) * (1 / 2 ^ 384) ≤ .ofReal (1 / 2 ^ 360) := by
  refine le_trans (le_of_eq ?_) (tail_le (N := 2 ^ 19) (e := 1 / 2 ^ 512 + (2 ^ 19 : ℕ) * (1 / 2 ^ 384)) (by positivity) (by norm_num))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← half_pow, ← half_pow]

variable (D i) in
/-- What begin does after Commit. -/
def more (gid : Dig) (h : ℕ) (S : Fin ρ.K → ρ.Index) (c : Dig × Dig × (Fin ρ.K → ρ.Index)) : OptionT (Lead D) ((Fin ρ.T → Dig × Dig) × Seed) := do
  let d ← (each _ fun l => do pure ((← ask D (.low gid l 0)).1, (← ask D (.high gid l 0)).1) : Lead D _)
  let list := update d i (c.1, c.2.1)
  pure (list, ← OptionT.mk (call (Move.open h list S) : Lead D _))
variable (D i) in
/-- What lone does from Refine to Sign. -/
def later (r : Rule) (a : Rho × Mat) (t : Vec 6 Fq) (gid : Dig) (h : ℕ) (msg : Bytes) (e : Fin ρ.J) (v : (Fin ρ.T → Dig × Dig) × Seed) :
    OptionT (Lead D) Unit := do
  let live ← OptionT.mk (call (Move.refine h (update 0 i v.2) fun _ => some e) : Lead D _)
  let q : Asked ρ := ⟨gid, v.1, 0, update 0 i v.2, update 0 i (if r = .tops then 0 else v.2), fun _ => some e, live⟩
  let mu ← (digest (hash D) (.of a t) msg : Lead D _)
  discard (each _ fun j => (do discard (hash D (mu ++ w1Encode (← aimed D a.2 q j).2)) : OptionT (Lead D) _).run : Lead D _)
  let sd' ← OptionT.mk (call (Move.reveal h msg live) : Lead D _)
  let _ ← OptionT.mk (call (Move.sign h (update 0 i (if r = .tops then 0 else sd'))) : Lead D _)
  pure ()
theorem lone_eq {r t msg e} {j : Fin ρ.K} : (lone D i r a t gid h msg e j).run = call Move.commit >>= fun o =>
    (need o >>= fun c => more D i gid h 0 c >>= later D i r a t gid h msg e >>= fun _ => OptionT.mk (call (Move.respond h j))).run := by
  simp only [lone, begin, more, later, bind_assoc, pure_bind]
  rfl
/-- The state after the key and the name. -/
abbrev named (a : Rho × Mat) (x : Pair) (gid : Dig) : State ρ := ⟨some (image a.2 (whole x) + 0), some gid, [], .empty, [], []⟩

theorem serve_sessions (r msgs e j l) : (sessions D i r gid msgs e j (a, l)).serve (answer D i a x) start =
    (msgs.zipIdx.mapM fun y => (lone D i r a (image a.2 (whole x)) gid y.2 y.1 e j).run).serve (answer D i a x) (named a x gid) := by
  simp only [sessions, serve_seq, serve_call, answer, pure_bind]
  rfl
theorem steer_fails (hT : ρ.T ≤ 256) (hK : ρ.K ≤ 256) (j : Fin ρ.K) (e I hi lo) :
    odds D (answer D i) (steer D i gid e I hi lo) (fun v => pure (∃ u, v.state.sessions = [.refined u])) ≤ 1 / 2 ^ 360 := by
  refine odds_le (E := fun _ s _ => ∃ u, s.sessions = [.refined u]) (by positivity) fun a x l => ?_
  rw [from_early (cell (.low gid i 0))]
  refine mean_le _ fun v₀ _ => ?_
  let rest (p : Fin ρ.T → LowPads ρ) (o) : Lead D Unit := discard (need o >>= more D i gid 0 fun j => pad (fun x => (if x ∈ I.1 then hi else lo) +
    ∑ l, p l j x - ((moved a.2 e x + ρ.dA / 2) / ρ.dA : ℕ)) 0).run >>= fun _ => discard (call (Move.refine 0 0 fun _ => some e))
  show from' (((each ρ.T fun l => (·.2.getD 0) <$> ask D (.low gid l 0)) >>= fun p => call Move.commit >>= rest p).serve (answer D i a x)
    (named a x gid) >>= _) _ ≤ _
  rw [serve_seq, bind_assoc, from_bind]
  refine mean_le _ fun ⟨⟨p, s⟩, T⟩ m => ?_
  obtain ⟨-, rfl⟩ := (Reads.each (P := passing_answer i a x) fun l => (Reads.ask (.low gid l 0)).map (·.2.getD 0)).eq _ _ (can_of_ro m).2.over
  have size := (ro_table_grows _ (Prog.Calls.serve (all_answer hT hK) (.each (a := 1) fun _ => (Prog.Calls.call_one _).map) _).law
    (fun _ => rfl) _ _ m).trans (add_le_add_left (size_one _ _) _)
  refine (at_commit rfl (fun _ _ => Cell.seeds.inj) (rare_low (gid := gid) (i := i) · v₀.1)
    ((add_le_add_left size _).trans (by norm_cast; omega)) fun o T' O r gr ag c ⟨w, hw⟩ => ?_).trans digest_le
  obtain ⟨u₁, c₁, c₂⟩ := can_bind.1 (serve_seq _ _ _ _ ▸ c)
  simp only [Functor.discard, map_const, comp_apply, serve_map, serve_call, can_map] at c₂
  obtain ⟨u₂, c₂, rfl⟩ := c₂
  have f := follows_run rfl c₁
  obtain ⟨v, e₁, e₂⟩ := refine_passes f.1 c₂ hw
  rcases o with _ | ⟨b, u⟩
  · cases c₁; cases e₁
  have pin := pinned_added (i := i) (s := named a x gid) (h := 0) rfl b u j
  replace pin := (f.2.2 0 _ j _ pin.1 pin.2).2
  rw [e₁] at pin
  refine ⟨b, u, rfl, fun _ sd ⟨p, lo⟩ _ => ⟨_, sd, _, lo, ?_⟩⟩
  rw [← ag _ _ (gr.1 _ _ ((can_of_ro m).1.1 _ v₀ (update_self ..)))]
  exact (e₂.trans (congrArg (·.1) pin.1)).symm

/-! ## The seeds 0 at Sign -/
section
variable {d : Dig × Dig} {j : Fin ρ.K} {Y : Vec 5 ℤ}
variable (i gid d j Y) in
/-- No flag was set, and the first session holds d. -/
def Unflagged (s : State ρ) : Prop := s.gid = some gid ∧ s.flagged = [] ∧ 0 < s.sessions.length ∧ Pinned i d j Y (s.sessions.getD 0 .gone)
theorem goes_keep {p : OptionT (Lead D) α} {f : α → OptionT (Lead D) β} {P : Prop} (k : Goes O i a x p.run s fun _ => Unflagged i gid d j Y)
    (n : ∀ v s', Unflagged i gid d j Y s' → Goes O i a x (f v).run s' fun _ s' => s'.flagged ≠ [] → P) :
    Goes O i a x (p >>= f).run s fun _ s' => s'.flagged ≠ [] → P := goes_bind fun r c => by
  cases r.1
  exacts [goes_pure fun h => absurd (k r c).2.1 h, n _ _ (k r c)]
theorem keep_call {m : Move ρ} (u : Unflagged i gid d j Y s) (n : ∀ h sds, m ≠ .sign h sds) :
    Goes O i a x (call m) s fun _ => Unflagged i gid d j Y := goes_call fun _ c =>
  have f := effect u.1 c; ⟨f.1.1.trans u.1, (f.2 n).trans u.2.1, f.1.2.2 0 d j Y u.2.2.1 u.2.2.2⟩
end
theorem tops_fails (hT : ρ.T ≤ 256) (hK : ρ.K ≤ 256) (msg e j) :
    odds D (answer D i) (sessions D i .tops gid [msg] e j) (fun v => pure (v.state.flagged ≠ [])) ≤ 1 / 2 ^ 360 := by
  refine odds_le (E := fun _ s _ => s.flagged ≠ []) (by positivity) fun a x l => ?_
  rw [from_early (cell (.high gid i 0))]
  refine mean_le _ fun v₀ _ => ?_
  let K (o) : Lead D (List (Option (Vec 5 ℤ))) := (need o >>= fun c => more D i gid 0 0 c >>= later D i .tops a (image a.2 (whole x)) gid 0 msg e >>= fun _ =>
    OptionT.mk (call (Move.respond 0 j))).run >>= fun o => pure [o]
  have e₀ : (sessions D i .tops gid [msg] e j (a, l)).serve (answer D i a x) start = (call Move.commit >>= K).serve (answer D i a x) (named a x gid) := by
    simp only [serve_sessions, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, pure_bind, lone_eq, bind_assoc, K]
  rw [e₀]
  refine (at_commit (s := named a x gid) rfl (fun _ _ => Cell.seeds.inj) (rare_high (gid := gid) (i := i) · v₀.1)
    ((add_le_add_left (size_one _ _) _).trans (by norm_cast; omega)) fun o T' O r gr ag c hr => ?_).trans digest_le
  rcases o with _ | ⟨b, u⟩
  · cases c; exact absurd rfl hr
  refine ⟨b, u, rfl, fun _ sd _ ⟨p, hi⟩ => ⟨_, sd, _, hi, ?_⟩⟩
  rw [← ag _ _ (gr.1 _ v₀ (update_self ..))]
  refine (?_ : Goes O i a x _ _ fun _ s' => s'.flagged ≠ [] → u.cm' = (O.C (.high gid i 0)).1) r c hr
  have U : Unflagged i gid (u.cm, u.cm') j (u.y j).1 (added (named a x gid) (some (b, u))) := ⟨rfl, rfl, pinned_added (s := named a x gid) (h := 0) rfl b u j⟩
  refine goes_bind fun r c => goes_pure ((?_ : Goes O i a x _ _ fun _ s' => s'.flagged ≠ [] → u.cm' = (O.C (.high gid i 0)).1) r c)
  show Goes O i a x (more D i gid 0 0 b >>= later D i .tops a (image a.2 (whole x)) gid 0 msg e >>= fun _ => OptionT.mk (call (Move.respond 0 j))).run _ _
  simp only [later, bind_assoc, pure_bind]
  refine goes_keep (p := more D i gid 0 0 b) (gid := gid) (d := (u.cm, u.cm')) (j := j) (Y := (u.y j).1) (goes_bind (goes_reads (Reads.lift (.each fun _ => (Reads.ask _).bind ((Reads.ask _).bind (.pure _))))
    (goes_bind fun r c => ?_))) fun v s U => ?_
  · have k := keep_call (m := .open ..) U (by simp) r c
    cases r.1 <;> exact goes_pure k
  refine goes_keep (keep_call U (by simp)) fun live s U => goes_keep (goes_reads (Reads.lift (.digest _ _)) U) fun mu s U => ?_
  refine goes_keep (goes_reads (Reads.obind (f := fun _ => pure ()) (Reads.lift (.each fun _ => .obind (.aimed _ _ _) fun _ =>
    .obind (f := fun _ => pure ()) (Reads.lift (.hash _)) fun _ => .opure _)) fun _ => .opure _) U) fun _ s U => ?_
  refine goes_keep (keep_call U (by simp)) fun sd' s U => goes_bind (goes_call fun r c => ?_)
  have P (k : r.2.flagged ≠ []) : u.cm' = (O.C (.high gid i 0)).1 := by
    obtain ⟨v, e₁, e₂⟩ := sign_passes U.1 c (U.2.1 ▸ k)
    have pin := U.2.2.2
    rw [e₁] at pin
    rw [update_self, if_pos rfl, pin.1] at e₂
    exact e₂.symm
  cases r.1
  · exact goes_pure P
  · exact goes_call fun r' c' k => P ((effect ((effect U.1 c).1.1.trans U.1) c').2 (by simp) ▸ k)

/-! ## Two sessions on fresh bytes -/
theorem ends_respond {p : OptionT (Lead D) Unit} {j z s'} (c : Can O.rel ((p >>= fun _ => OptionT.mk (call (Move.respond h j))).run.serve
    (answer D i a x) s) (some z, s')) : ∃ u, Can O.rel (p.run.serve (answer D i a x) s) u ∧ Can O.rel (answer D i a x (.respond h j) u.2) (some z, s') := by
  rw [OptionT.run_bind, Option.elimM, serve_seq] at c
  obtain ⟨⟨_ | _, u⟩, c₁, c₂⟩ := can_bind.1 c
  · cases c₂
  · exact ⟨_, c₁, serve_call (answer D i a x) (.respond h j) u ▸ c₂⟩
theorem fresh_fails (hT : ρ.T ≤ 256) (hK : ρ.K ≤ 256) (msg msg' e j) {ε : ℝ} (h0 : 0 ≤ ε)
    (hε : ∀ A z, D.coins.toOuterMeasure {v | (D.nonce A v).map (·.1) = some z} ≤ .ofReal ε) :
    odds D (answer D i) (sessions D i .fresh gid [msg, msg'] e j) (fun v => pure (∃ z z' I I' c c', v.out = [some z, some z'] ∧
      v.state.books.charged = [(I', c'), (I, c)] ∧ z - z' = scale (c - c') (whole v.x).1)) ≤ 2 ^ 30 * ε + 1 / 2 ^ 340 := by
  refine odds_le (E := fun o s x => ∃ z z' I I' c c', o = [some z, some z'] ∧ s.books.charged = [(I', c'), (I, c)] ∧
    z - z' = scale (c - c') (whole x).1) (by positivity) fun a x l => ?_
  simp only [serve_sessions, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc, zero_add]
  rw [serve_seq, bind_assoc, from_bind]
  refine mean_le _ fun r m => ?_
  obtain ⟨⟨o₀, s⟩, T⟩ := r
  have size := ro_table_grows _ (Prog.Calls.serve (all_answer hT hK) (all_lone hT hK ..) _).law (fun _ => rfl) _ _ m
  rw [show Tab.size (fun _ => none : Tab (Ans D)) = 0 by simp [Tab.size, Tab.dom]] at size
  have c₀ := (can_of_ro m).2.over
  rcases o₀ with _ | z
  · exact (from_le_ind (P := False) fun O _ c => by
      simp only [serve_seq, serve_pure, can_bind, can_pure] at c
      obtain ⟨_, ⟨_, -, rfl⟩, k⟩ := c
      obtain ⟨_, _, _, _, _, _, k, -⟩ := of_eq_true k.symm
      cases k).trans (by simp [ind])
  have g : s.gid = some gid := (follows_run rfl c₀).1
  obtain ⟨len, I₀, c₀, ch⟩ : s.sessions.length = 1 ∧ ∃ I c, s.books.charged = [(I, c)] := by
    obtain ⟨log, k⟩ := relog [] c₀
    obtain ⟨τ, k, -⟩ := (Runs.lone (r := .fresh) (by decide) rfl (congrArg some (add_zero _)) rfl k).resolve_left nofun
    simp only [Trace.last] at k
    rcases hv : τ.ready x (image a.2 (whole x)) msg e j with _ | v <;> rw [hv] at k
    · cases k
    rw [Option.bind_some] at k
    split_ifs at k
    · rw [show s = _ from congrArg (·.2) k]; exact ⟨rfl, _, _, rfl⟩
    · cases k
  rw [lone_eq, bind_assoc]
  refine (at_commit g (f := (.draw · 0 j)) (fun _ _ e => (Cell.draw.inj e).1) (N := 2 ^ 29) (fun tk => rare_value (z := cell (.draw tk 0 j))
    (W := fun v => (D.nonce a.2 v).map (·.1) = some (z - scale c₀ (whole x).1)) ((mean_ind _ _).trans_le (hε _ _)))
    ((add_le_add_left size _).trans (by norm_cast; omega)) fun o T' O r _ _ k hr => ?_).trans
    (tail_le h0 (by have : ε ≤ 2 ^ 30 * ε := le_mul_of_one_le_left h0 (by norm_num); norm_num at this ⊢; linarith))
  simp only [serve_seq, serve_pure, can_bind, can_pure] at k
  obtain ⟨⟨o', s'⟩, k, rfl⟩ := k
  obtain ⟨z₀, z', I, I', c, c', ⟨⟩, ch', diff⟩ := hr
  rcases o with _ | ⟨b, u⟩
  · cases k
  obtain ⟨w, k₁, k₂⟩ := ends_respond k
  obtain ⟨f, ready, v, hv, st, rfl, ch''⟩ := respond_passes k₂
  have fo := follows_run (s := added s _) g k₁
  have pin := pinned_added (i := i) len b u j
  replace pin := (fo.2.2 1 _ j _ pin.1 pin.2).2
  rw [st] at pin
  obtain ⟨⟨⟩, e₂⟩ := List.cons.inj (ch''.symm.trans ch')
  have e₃ := fo.2.1
  rw [e₂, show (added s _).books.charged = _ from ch] at e₃
  cases e₃.eq_of_length rfl
  refine ⟨b, u, rfl, fun n _ _ _ => (n j).imp fun w n => ⟨n.1, ?_⟩⟩
  rw [n.2, Option.map_some, ← pin v hv, sub_scale, sub_eq_iff_eq_add] at *
  rw [diff]; congr 1; abel

theorem guarded : Guarded := by
  refine ⟨fun ρ D i gid msg msg' e j hT hK => ⟨steer_fails hT hK j e, tops_fails hT hK msg e j, fun ε => fresh_fails hT hK msg msg' e j⟩,
    fun ρ hL A e I k p r => ?_⟩
  have (p' : Top) : highs A e I (k - pad p p') r = highs A e I (k - pad p 0) r - p' := by
    rw [eq_sub_iff_add_eq, ← highs_add_pad hL]
    congr 1; funext x; simp only [Pi.add_apply, Pi.sub_apply, pad, Pi.zero_apply, ZMod.val_zero]; push_cast; ring
  rw [funext this]
  exact unif_map_sub _
end RimeCapped.Wit
