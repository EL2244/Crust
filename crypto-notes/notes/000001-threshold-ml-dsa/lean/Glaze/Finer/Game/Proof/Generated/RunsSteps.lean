import Glaze.Finer.Game.Proof.Generated.RunsWorld
-- A copy of `Glaze.Game.Proof.Generated.RunsSteps` for cells of 11 bits and more signers.
/-! # Honest key generation: the frame of a step -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop} {u α : Type} {k : ℕ → Prop} {i : Party Γ.ρ}

/-! ## The calls that a step makes -/
def FineOp (k : ℕ → Prop) : Op₅ Γ → Prop
  | .ora z => Salted z → k 3 ∨ k 6 | .sign (.inr _) => k 6 | .deal _ => k 0 | .commit .. => k 3 | .session .. => False | _ => True
theorem only_ora {z : Ora₅ Γ.ρ} (h : Salted z → k 3 ∨ k 6) : Only (Fine k) (ora₅ z) := only_call h
theorem only_operate (run) (x : Op₅ Γ) (s) (h : FineOp k x) : Only (Fine k) (operate₅ test i run x s) := by
  cases x with
  | ora z => exact only_map (only_ora h)
  | sign x => cases x <;> exact only_map (only_call h)
  | check l x => exact only_map (only_call trivial)
  | toss => exact only_bind only_sample fun _ => only_map (only_ora False.elim)
  | deal v => exact only_bind only_sample fun _ => only_bind (only_across fun _ => only_ite (only_call h) only_pure) fun _ => only_pure
  | digests v =>
    exact only_bind (only_across fun _ => only_ite only_pure (only_call trivial)) fun _ =>
      only_ite (only_map (only_across fun _ => only_elim only_pure fun _ => only_ora False.elim)) only_pure
  | commit t salt A =>
    exact only_bind (only_across fun _ => only_elim only_pure fun _ => only_ora fun _ => .inl h) fun _ =>
      only_bind (only_across fun _ => only_ite only_pure (only_bind (only_ora False.elim) fun _ => only_map (only_ora fun _ => .inl h))) fun _ =>
      only_bind (only_each fun _ => only_ora fun _ => .inl h) fun _ => only_bind only_sample fun _ =>
      only_bind (only_each fun _ => only_ite (only_call trivial) only_pure) fun _ => only_bind only_sample fun _ => only_map (only_ora False.elim)
  | session => exact h.elim
  | _ => exact only_pure
theorem only_post (t : Trail Γ.ρ) (b) : Only (FineOp k) (post t b) := only_bind (only_call trivial) fun _ => only_pure
theorem only_expand (t : Trail Γ.ρ) (h : k 3 ∨ k 6) : Only (FineOp k) (expand t) :=
  only_bind (only_call fun _ => h) fun _ => only_bind (only_call fun _ => h) fun _ => only_pure
/-- Steps 2 to 8, after the checks of the signatures. -/
def after (binds : Prop) (i : Party Γ.ρ) (r : Run Γ.ρ) (es : Entries Γ.ρ) : Code₅ Γ (Said₅ Γ × Option (Run Γ.ρ)) :=
  let t := r.trail ++ [es]; let v := t.step 1; let stop := pure (.quiet, none)
  match t.length + 1 with
  | 2 => do op₅ (.deal v); pure (.quiet, some { r with trail := t, dealt := true })
  | 3 => do (← op₅ (.digests v)).elim stop fun d => post t { digests := d }
  | 4 => if ∀ U : PieceSet Γ.ρ, i ∉ U.1 → ∀ l ∉ U.1, (es l).digests U = r.own.digests U then do post t { bytes := ← op₅ (.coin v) } else stop
  | 5 => do
    let d ← each _ fun l => op₅ (.ora (.coin l (es l).bytes))
    if ∀ l, d l = (v l).digest then let (salt, _, A) ← expand t; post t { digest := ← op₅ (.commit t salt A) } else stop
  | 6 => post t {}
  | 7 => do let (x, s) ← op₅ (.open t); post t { part := x, bytes := s }
  | 8 => do
    let d ← each _ fun l => op₅ (.ora (.commit l (t.take 4) (es l).part (es l).bytes))
    if binds → ∀ l, d l = (t.step 5 l).digest then
      let (salt, a) ← expand t; let y := ∑ l, trim Γ.ρ (es l).part
      let x : Ident Γ.ρ := ⟨v, salt, (a, y.2 - image a.2 (centredPair y.1)), y.1⟩
      if ← op₅ (.test x) then op₅ (.sign (.inr x)); pure (.signed (.inr x), some { trail := t, own := {}, ident := some x }) else stop
    else stop
  | _ => stop
theorem advance_eq (r : Run Γ.ρ) (es) : advance binds i r es = (each _ fun l => op₅ (.check l (.inl (r.trail, es l)))) >>= fun ok =>
    if ¬ ((∀ l, ok l) ∧ es i = r.own ∧ ¬ r.dealt) then pure (.quiet, none) else after binds i r es := rfl
theorem only_after (r : Run Γ.ρ) (es) : Only (FineOp (· = r.trail.length)) (after binds i r es) := by
  unfold after; dsimp only
  split <;> rename_i e <;> try simp only [List.length_append, List.length_singleton] at e
  · exact only_bind (only_call (show 0 = _ by omega)) fun _ => only_pure
  · exact only_bind (only_call trivial) fun _ => only_elim only_pure fun _ => only_post ..
  · exact only_ite (only_bind (only_call trivial) fun _ => only_post ..) only_pure
  · exact only_bind (only_each fun _ => only_call False.elim) fun _ => only_ite (only_bind (only_expand _ (.inl (by omega))) fun _ =>
      only_bind (only_call (show 3 = _ by omega)) fun _ => only_post ..) only_pure
  · exact only_post ..
  · exact only_bind (only_call trivial) fun _ => only_post ..
  · exact only_bind (only_each fun _ => only_call False.elim) fun _ => only_ite (only_bind (only_expand _ (.inr (by omega))) fun _ =>
      only_bind (only_call trivial) fun _ => only_ite (only_bind (only_call (show 6 = _ by omega)) fun _ => only_pure) only_pure) only_pure
  · exact only_pure
theorem only_step {x} {s : (scheme₅ Γ test binds).State} (h : Only (FineOp k) (control₅ binds i x (s.1 0).1)) :
    Only (Fine k) ((scheme₅ Γ test binds).step i 0 x () s) := only_map (only_serve h (fun x s => only_operate 0 x s) _)
theorem only_next {es r} {s : (scheme₅ Γ test binds).State} (e : (s.1 0).1 = some r) :
    Only (Fine (· = r.trail.length)) ((scheme₅ Γ test binds).step i 0 (.inr (.next es)) () s) := only_step <| by
  rw [e]
  exact only_bind (only_each fun _ => only_call trivial) fun _ => only_ite only_pure (only_after r es)

/-! ## The frame -/
variable {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)} {bad : Party Γ.ρ → Prop} {w : Around Γ u}
/-- What code of party `i` gives, from the secrets `s`. -/
abbrev Does (H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)) (test : Pair → Prop) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (c : Code₅ Γ α)
    (s : Secrets Γ.ρ × Loaded Γ) (w : Around Γ u) (P : α × Secrets Γ.ρ × Loaded Γ → Around Γ u → Prop) : Prop :=
  Sat (lo H bad i) (c.serve (operate₅ test i 0) s) w P
variable {s : Secrets Γ.ρ × Loaded Γ}
theorem does_bind {β} {c : Code₅ Γ α} {f : α → Code₅ Γ β} {P}
    (a : Does H test bad i c s w fun r w' => Does H test bad i (f r.1) r.2 w' P) : Does H test bad i (c >>= f) s w P := by
  rw [Does, serve_seq]; exact sat_bind.2 a
theorem does_op {x : Op₅ Γ} {P} (a : Sat (lo H bad i) (operate₅ test i 0 x s) w P) : Does H test bad i (op₅ x) s w P := by
  rwa [Does, op₅, serve_call]
theorem does_oras {n} {z : Fin n → Ora₅ Γ.ρ} (e : ∀ l, (z l).Ans = Dig) {P}
    (a : ∀ d T, Keeps w.2.2 T → (∀ l, T (z l) = some (cast (e l).symm (d l))) → P (d, s) (w.1, w.2.1, T))
    {f : Fin n → Code₅ Γ Dig} (hf : ∀ l, HEq (f l) (op₅ (.ora (z l)))) : Does H test bad i (each n f) s w P := by
  rw [Does, serve_each (g := fun l => cast (e l) <$> ora₅ (z l)) fun l => ?_]
  · refine sat_map.2 ((sat_each (fun w' => w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ Keeps w.2.2 w'.2.2) (fun l v w' => w'.2.2 (z l) = some (cast (e l).symm v))
      (fun l w' x => sat_map.2 (sat_ora fun r hr => ?_)) ⟨rfl, rfl, fun _ _ => id⟩).mono fun d w' c => ?_)
    · have k := ro_keeps hr
      exact ⟨⟨x.1, x.2.1, fun _ _ c => k.1 _ _ (x.2.2 _ _ c)⟩, by simpa using k.2.1, fun _ _ _ => k.1 _ _⟩
    · obtain ⟨_, _, T⟩ := w'
      obtain ⟨⟨⟨⟩, ⟨⟩, k⟩, c⟩ := c
      exact a d T k c
  · have key {y : Ora₅ Γ.ρ} {D : Type} (e : y.Ans = D) (p : Code₅ Γ D) (h : HEq p (op₅ (.ora y))) :
        p.serve (operate₅ test i 0) s = (·, s) <$> cast e <$> ora₅ y := by
      subst e; obtain rfl := eq_of_heq h
      exact (serve_call ..).trans (congrArg _ (id_map _).symm)
    exact key _ _ (hf l)
theorem sat_holds {z : Ora₅ Γ.ρ} : Sat (lo H bad i) (ora₅ z) w fun v w' => w'.2.2 z = some v := sat_ora fun _ hr => (ro_keeps hr).2.1
theorem does_checks {x : Party Γ.ρ → Item Γ.ρ} {P} (a : P (fun l => x l ∈ w.1.signed l, s) w) :
    Does H test bad i (each _ fun l => op₅ (.check l (x l))) s w P := by
  rw [Does, serve_each (g := fun l => ask₅ (.check l (x l))) fun l => serve_call ..]
  exact sat_map.2 ((gives_each (f := fun l => ask₅ (.check l (x l))) fun _ => gives_check).sat a)
/-- The step ends with a signed message on the view `t`. -/
def Posted (i : Party Γ.ρ) (t : Trail Γ.ρ) (F : Body Γ.ρ → Secrets Γ.ρ → Around Γ u → Prop) (y : Said₅ Γ) (r : Option (Run Γ.ρ) × Secrets Γ.ρ)
    (w : Around Γ u) : Prop := ∃ b, y = .signed (.inl (t, b)) ∧ r.1 = some ⟨t, b, none, false⟩ ∧ .inl (t, b) ∈ w.1.signed i ∧ F b r.2 w
theorem does_post {t b} {F : Body Γ.ρ → Secrets Γ.ρ → Around Γ u → Prop} (a : ∀ w', Ext w w' → w'.1.mail = w.1.mail → F b s.1 w') :
    Does H test bad i (post t b) s w fun r w' => Posted i t F r.1.1 (r.1.2, r.2.1) w' :=
  does_bind (does_op (sat_map.2 ((sat_ext _).and (sat_sign (P := fun _ w' => w'.1.mail = w.1.mail ∧ .inl (t, b) ∈ w'.1.signed i)
    ⟨rfl, by simp⟩) |>.mono fun _ w' c => sat_pure.2 ⟨b, rfl, rfl, c.2.2, a w' c.1 c.2.1⟩)))
theorem sat_turn {x} {s : (scheme₅ Γ test binds).State} {P : Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Loaded Γ → Around Γ u → Prop}
    (a : Does H test bad i (control₅ binds i x (s.1 0).1) ((s.1 0).2, s.2) w fun r w' => P r.1.1 (r.1.2, r.2.1) r.2.2 w') :
    Sat (lo H bad i) ((scheme₅ Γ test binds).step i 0 x () s) w fun r w' => P r.1.1 (r.2.1 0) r.2.2 w' :=
  sat_map.2 (a.mono fun _ _ c => by simpa using c)
theorem does_advance {t es P} (signed : ∀ l, .inl (t, es l) ∈ w.1.signed l) (a : Does H test bad i (after binds i ⟨t, es i, none, false⟩ es) s w P) :
    Does H test bad i (advance binds i ⟨t, es i, none, false⟩ es) s w P := by
  rw [advance_eq]
  refine does_bind (does_checks ?_)
  dsimp only
  rwa [if_neg (not_not.2 ⟨signed, rfl, nofun⟩)]

/-! ## The states between steps -/
/-- No party was asked to sign, and the coins opened on the view `v` alone. -/
def Logged (v : Entries Γ.ρ) (w : Log (scheme₅ Γ test binds)) : Prop := ∀ i run x y n, .step i run x y n ∈ w.events →
  (∀ q, x ≠ .inl (.sign q)) ∧ ∀ t b, y = .signed (.inl (t, b)) → t.length = 3 → t.step 1 = v
/-- All parties signed the messages `es` on the view `t` and hold the secrets `sec`. No identifier is signed. -/
structure At (bad : Party Γ.ρ → Prop) (t : Trail Γ.ρ) (es : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets Γ.ρ) (r : Turn Γ test binds)
    (z : Outer Γ test binds u) : Prop where
  tied : Tied r.2 z.1
  corrupt : z.1.log.Corrupt = bad
  said : ∀ i, r.1 i = .signed (.inl (t, es i))
  run : ∀ i, (full r.2 z.1 i).1 0 = (some ⟨t, es i, none, false⟩, sec i)
  signed : ∀ i, .inl (t, es i) ∈ z.1.shared.signed i
  unsigned : ∀ l x, .inr x ∉ z.1.shared.signed l
  logged : Logged (Trail.step (t ++ [es]) 1) z.1.log
variable {R₀ Qa Qs Qr : ℕ} {z y : Outer Γ test binds u} {r : Turn Γ test binds} {t : Trail Γ.ρ} {es : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ}
  {γ : Type} {L : PMF γ}
theorem At.bodies (h : At bad t es sec r z) : bodies r.1 = es := funext fun i => by simp only [Generated.bodies, h.said]
theorem lets_inr {x w} (h : ∀ a b, x ≠ .session a b) : Lets (model₅ Γ test binds R₀ Qa Qs Qr) (.inr x) i w := by
  cases x <;> first | exact ⟨trivial, nofun⟩ | exact (h _ _ rfl).elim
theorem Stepped.logged {x v} (h : Stepped k x z r y) (l : Logged v z.1.log) (no : ∀ q, x ≠ .inl (.sign q))
    (said : ∀ i t b, r.1 i = .signed (.inl (t, b)) → t.length = 3 → t.step 1 = v) : Logged v y.1.log := fun i run x' o n m =>
  (h.events _ m).elim (l i run x' o n) fun ⟨j, _, e⟩ => by cases e; exact ⟨no, said _⟩
theorem step_append (h : t ≠ []) (l : Trail Γ.ρ) : Trail.step (t ++ l) 1 = t.step 1 := by
  cases t; exacts [(h rfl).elim, rfl]
theorem Stepped.at {x} {F : Party Γ.ρ → Body Γ.ρ → Secrets Γ.ρ → Around Γ u → Prop} (h : Stepped k x z r y) (no : ¬ k 6)
    (un : ∀ l x, .inr x ∉ z.1.shared.signed l) (l : ∀ es, Logged (Trail.step (t ++ [es]) 1) z.1.log) (ns : ∀ q, x ≠ .inl (.sign q))
    (p : ∀ i, Posted i t (F i) (r.1 i) ((full r.2 y.1 i).1 0) y.around) :
    ∃ es sec, At z.1.log.Corrupt t es sec r y ∧ Grows k z.around y.around ∧ ∀ i, F i (es i) (sec i) y.around := by
  choose es e₁ e₂ e₃ e₄ using p
  refine ⟨es, _, ⟨h.tied, h.corrupt, e₁, fun i => Prod.ext (e₂ i) rfl, e₃, fun l x m => un l x (h.grows.unsigned no l x m),
    h.logged (l es) ns fun i t' b e n => ?_⟩, h.grows, e₄⟩
  cases (e₁ i).symm.trans e
  exact (step_append (fun e => by simp [e] at n) _).symm
theorem via_turn {x} {s : (scheme₅ Γ test binds).State} {P : γ → Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Around Γ u → Prop}
    (a : Via (lo H bad i) ((control₅ binds i x (s.1 0).1).serve (operate₅ test i 0) ((s.1 0).2, s.2)) w L fun c r w' => P c r.1.1 (r.1.2, r.2.1) w') :
    Via (lo H bad i) ((scheme₅ Γ test binds).step i 0 x () s) w L fun c r w' => P c r.1.1 (r.2.1 0) w' :=
  via_fmap (a.mono fun _ _ _ c => by simpa using c)
/-- A step on the messages `es'`. -/
theorem At.round (h : At bad t es sec r z) (es' : Entries Γ.ρ)
    (P : Party Γ.ρ → γ → Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Around Γ u → Prop)
    (keep : ∀ i j a y s w w', j ≠ i → By (· = t.length) j w w' → P i a y s w → P i a y s w')
    (step : ∀ i bad ld w, Grows (· = t.length) z.around w → w.1.signed i = z.1.shared.signed i → Via (lo H bad i)
      ((advance binds i ⟨t, es i, none, false⟩ es').serve (operate₅ test i 0) (sec i, ld)) w L fun a r w' => P i a r.1.1 (r.1.2, r.2.1) w') :
    Via (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next es')) r.2) z (each Γ.ρ.N fun _ => L) fun a r y =>
      Stepped (· = t.length) (.inr (.next es')) z r y ∧ ∀ i, P i (a i) (r.1 i) ((full r.2 y.1 i).1 0) y.around := by
  refine round_via _ (fun i a y s => P i a y (s.1 0)) h.tied (fun _ => lets_inr nofun) (fun _ _ _ _ _ _ _ => lets_inr nofun)
    (fun i => only_next (r := ⟨t, es i, none, false⟩) (by rw [h.run])) (fun i j a y s => keep i j a y _) fun i bad w g e => via_turn ?_
  rw [h.run]
  exact step i bad _ w g e
theorem At.round' (h : At bad t es sec r z) (es' : Entries Γ.ρ) (P : Party Γ.ρ → Said₅ Γ → Option (Run Γ.ρ) × Secrets Γ.ρ → Around Γ u → Prop)
    (keep : ∀ i j y s w w', j ≠ i → By (· = t.length) j w w' → P i y s w → P i y s w')
    (step : ∀ i bad ld w, Grows (· = t.length) z.around w → w.1.signed i = z.1.shared.signed i →
      Does H test bad i (advance binds i ⟨t, es i, none, false⟩ es') (sec i, ld) w fun r w' => P i r.1.1 (r.1.2, r.2.1) w') :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next es')) r.2) z fun r y =>
      Stepped (· = t.length) (.inr (.next es')) z r y ∧ ∀ i, P i (r.1 i) ((full r.2 y.1 i).1 0) y.around :=
  (h.round (L := .pure ()) es' (fun i _ => P i) (fun i j _ => keep i j) fun i bad ld w g e => (step i bad ld w g e).via).sat.mono fun _ _ ⟨_, h⟩ => h
theorem Posted.keep {F : Body Γ.ρ → Secrets Γ.ρ → Around Γ u → Prop} {y s w'} (p : Posted i t F y s w) (e : Ext w w')
    (keep : ∀ b s, F b s w → F b s w') : Posted i t F y s w' := let ⟨x, p⟩ := p; ⟨x, p.1, p.2.1, e.signed _ p.2.2.1, keep _ _ p.2.2.2⟩
theorem At.logs (h : At bad t es sec r z) (es') : Logged (Trail.step (t ++ [es] ++ [es']) 1) z.1.log := by
  rw [step_append (by simp)]; exact h.logged
/-- One of the steps 3 to 7. -/
theorem At.next (h : At bad t es sec r z) (len : t.length ≠ 6) (F : Party Γ.ρ → Body Γ.ρ → Secrets Γ.ρ → Around Γ u → Prop)
    (keep : ∀ i j b s w w', j ≠ i → By (· = t.length) j w w' → F i b s w → F i b s w')
    (step : ∀ i bad ld w, Grows (· = t.length) z.around w → Does H test bad i (after binds i ⟨t, es i, none, false⟩ es) (sec i, ld) w
      fun r w' => Posted i (t ++ [es]) (F i) r.1.1 (r.1.2, r.2.1) w') :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (Generated.bodies r.1))) r.2) z fun r y =>
      ∃ es' sec', At bad (t ++ [es]) es' sec' r y ∧ Grows (· = t.length) z.around y.around ∧ ∀ i, F i (es' i) (sec' i) y.around := by
  rw [h.bodies]
  exact (h.round' es (fun i => Posted i (t ++ [es]) (F i)) (fun i j _ _ _ _ n b p => p.keep b.toExt fun _ _ => keep i j _ _ _ _ n b)
    fun i bad ld w g _ => does_advance (fun l => g.signed l (h.signed l)) (step i bad ld w g)).mono fun _ _ c =>
      h.corrupt ▸ c.1.at len.symm h.unsigned h.logs nofun c.2

end Glaze.Game.Generated.Runs
