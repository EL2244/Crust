import Common.Threshold.Proof.Rounds.RejectLoop
/-! # Signers with rejection beside cheaters that run the code of the corrupt parties -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} {g : Hash F G N → F} {K : ℕ} {name} {s : ℕ}
  {pub : G × (Fin N → G)} {P : Finset (Fin N)} {r : Request (types F G N)} {k : ℕ}
  {M : Model (scheme Φ bad ex)} {l : List (Record (scheme Φ bad ex))}
local notation "𝕂" => coordinator Φ bad ex K name

/-- The state of a machine, held by the cheaters or by the game. -/
def virt (held : Fin N → Option (Store F G N)) (c : Config (scheme Φ bad ex)) (i : Fin N) : Store F G N := (held i).getD (c.state i)
theorem machine_eq (p) (d : Fin N) : machine (scheme Φ bad ex) p d = some d :=
  machine_of_sole (w := ⟨p, []⟩) fun _ => Iff.rfl
variable {ask : Fin N → Option (Input (scheme Φ bad ex))} {past : List (Frame (scheme Φ bad ex))}
theorem obeys_act {l z z'} (h : Obeys g ask l z z') (nd : l.Nodup) :
    (∀ d, d ∉ l ∨ ask d = none → virt z'.held z'.game d = virt z.held z.game d) ∧ ∀ d ∈ l, ∀ x ∈ ask d, ∃ n,
      z'.said d = some (act Φ bad ex g d x.1 x.2 n (virt z.held z.game d)).1.1 ∧
      virt z'.held z'.game d = (act Φ bad ex g d x.1 x.2 n (virt z.held z.game d)).2 := by
  have cons : ∀ {e l} {z z₁ z' : Stage (scheme Φ bad ex)} {x n}, e ∉ l → ask e = some x → Obeys g ask l z₁ z' →
      z₁.said e = some (act Φ bad ex g e x.1 x.2 n (virt z.held z.game e)).1.1 →
      virt z₁.held z₁.game e = (act Φ bad ex g e x.1 x.2 n (virt z.held z.game e)).2 →
      (∀ d ≠ e, virt z₁.held z₁.game d = virt z.held z.game d) →
      ((∀ d, d ∉ l ∨ ask d = none → virt z'.held z'.game d = virt z₁.held z₁.game d) ∧ ∀ d ∈ l, ∀ x ∈ ask d, ∃ n,
        z'.said d = some (act Φ bad ex g d x.1 x.2 n (virt z₁.held z₁.game d)).1.1 ∧
        virt z'.held z'.game d = (act Φ bad ex g d x.1 x.2 n (virt z₁.held z₁.game d)).2) →
      (∀ d, d ∉ e :: l ∨ ask d = none → virt z'.held z'.game d = virt z.held z.game d) ∧ ∀ d ∈ e :: l, ∀ x ∈ ask d, ∃ n,
        z'.said d = some (act Φ bad ex g d x.1 x.2 n (virt z.held z.game d)).1.1 ∧
        virt z'.held z'.game d = (act Φ bad ex g d x.1 x.2 n (virt z.held z.game d)).2 := by
    intro e l z z₁ z' x n he hx o a b c ih
    refine ⟨fun d hd => ?_, fun d hd x' hx' => ?_⟩
    · have ne : d ≠ e := by rintro rfl; simp [hx] at hd
      rw [ih.1 d (hd.imp_left fun q w => q (List.mem_cons_of_mem _ w)), c d ne]
    · rcases List.mem_cons.1 hd with rfl | hd
      · obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
        exact ⟨n, (o.other he).1.trans a, (ih.1 d (.inl he)).trans b⟩
      · rw [← c d fun q => he (q ▸ hd)]; exact ih.2 d hd x' hx'
  induction h with
  | nil => exact ⟨fun _ _ => rfl, nofun⟩
  | @skip e l z z' hs o ih =>
    have ih := ih (List.nodup_cons.1 nd).2
    have hs : ask e = none := hs.resolve_right (by simp [machine_eq])
    refine ⟨fun d hd => ih.1 d ?_, fun d hd x hx => ih.2 d ((List.mem_cons.1 hd).resolve_left ?_) x hx⟩
    · exact hd.imp_left fun q w => q (List.mem_cons_of_mem _ w)
    · rintro rfl; simp [hs] at hx
  | @honest e l z z' x i y c hx hm hq st o ih =>
    obtain rfl : e = i := Option.some.inj ((machine_eq _ _).symm.trans hm)
    obtain ⟨n, -, a, b, b'⟩ := Steps.act st
    have v : virt z.held z.game e = z.game.state e := by simp [virt, hq]
    refine cons (n := n) (List.nodup_cons.1 nd).1 hx o ?_ ?_ (fun d hd => ?_) (ih (List.nodup_cons.1 nd).2)
    · rw [v, ← a]; exact up_self _ _ _
    · rw [v, ← b]; simp [virt, hq]
    · simp [virt, b' d hd]
  | @corrupt e l z z' x i q n y q' sh hx hm hq _ hr o ih =>
    obtain rfl : e = i := Option.some.inj ((machine_eq _ _).symm.trans hm)
    have a := act_eq g hr
    have v : virt z.held z.game e = q := by simp [virt, hq]
    refine cons (n := n) (List.nodup_cons.1 nd).1 hx o ?_ ?_ (fun d hd => ?_) (ih (List.nodup_cons.1 nd).2)
    · rw [v, ← show y = _ from congrArg (·.1.1) a]; exact up_self _ _ _
    · rw [v, ← show q' = _ from congrArg (·.1.2) a]; simp only [virt, up_self, Option.getD_some]
    · simp only [virt, up_ne _ _ hd]
/-- The law of the reply at one card. -/
theorem mean_obeyAt (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (z : Stage (scheme Φ bad ex)) {d : Fin N} {x} (hx : ask d = some x)
    (bd : z.held d = none ↔ ¬ z.game.log.Corrupt d) (hl : (𝕂).link x.1 = s) (hu : z.mail d = some (x, none))
    (fr : x.2.isLeft → ∀ t, ¬ z.game.log.Started d x.1 t) (ψ : Option (Reply F G) → ℝ≥0∞) :
    mean (guarded g 𝕂 s M past (obeyAt z.game.log.pub ask (z.said, z.held) d) z.mail z.game) (fun a => ψ (a.1.1.1 d)) =
      mean (scheme Φ bad ex).coins fun n => ψ (some (act Φ bad ex g d x.1 x.2 n (virt z.held z.game d)).1.1) := by
  have hc : (ask d).isSome ∧ ∃ i, (scheme Φ bad ex).card z.game.log.pub i = d := ⟨by simp [hx], d, rfl⟩
  have ex' : (ask d).get hc.1 = x := by simp [hx]
  have ch : hc.2.choose = d := hc.2.choose_spec
  unfold obeyAt
  rw [dif_pos hc]
  dsimp only
  rw [ex', ch]
  cases hq : z.held d with
  | none =>
    dsimp only
    rw [Pg.map_eq, guarded_bind_eq, mean_bind]
    unfold guarded
    rw [Pg.serve_call, mean_carry_act hl hu (bd.1 hq) (free _ _ _ _ hl) fr]
    refine mean_congr _ fun n _ => (mean_pure _ _).trans ?_
    simp only [up_self, virt, hq, Option.getD_none, Option.map_some]
  | some q =>
    have hi : z.game.log.Corrupt d := not_not.1 fun n => by rw [bd.2 n] at hq; cases hq
    dsimp only
    rw [mean_guarded_sample]
    refine mean_congr _ fun n _ => ?_
    rw [guarded_bind_eq, mean_bind, ← mean_const (guarded g 𝕂 s M past (obey d ((scheme Φ bad ex).step d x.1 x.2 n q)) z.mail z.game) (ψ _)]
    refine mean_congr _ fun b hb => ?_
    obtain ⟨y, hy, rfl⟩ := guarded_obey _ _ _ hi hb
    rw [act_eq g hy]
    refine (mean_pure _ _).trans ?_
    simp only [up_self, virt, hq, Option.getD_some, Option.map_some]
/-- The reply is a rejection. -/
def Rej (o : Option (Reply F G)) : Prop := ∃ y ∈ o, Rejects y
/-- If each party that is asked accepts with chance `q`, all accept with the product of these chances. -/
theorem fold_law (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (l : List (Fin N)) (nd : l.Nodup) (z : Stage (scheme Φ bad ex)) (bd : ∀ i, z.held i = none ↔ ¬ z.game.log.Corrupt i)
    (fits : ∀ d ∈ l, ∀ x ∈ ask d, (𝕂).link x.1 = s ∧ z.mail d = some (x, none) ∧
      ∀ i, (scheme Φ bad ex).card z.game.log.pub i = d → x.2.isLeft → ∀ t, ¬ z.game.log.Started i x.1 t) {q : ℝ≥0∞}
    (hq : ∀ d ∈ l, ∀ x ∈ ask d, mean (scheme Φ bad ex).coins (fun n =>
      ind (¬ Rej (some (act Φ bad ex g d x.1 x.2 n (virt z.held z.game d)).1.1))) = q) (right : ∀ d, ∀ x ∈ ask d, x.2.isRight) :
    mean (guarded g 𝕂 s M past (l.foldlM (obeyAt z.game.log.pub ask) (z.said, z.held)) z.mail z.game)
      (fun y => ind (∀ d ∈ l, (ask d).isSome → ¬ Rej (y.1.1.1 d))) = q ^ l.countP (ask · |>.isSome) := by
  induction l generalizing z with
  | nil => simp [ind_pos]
  | cons d l ih =>
    obtain ⟨dl, nd'⟩ := List.nodup_cons.1 nd
    rw [List.foldlM_cons, guarded_bind_eq, mean_bind]
    have step : ∀ a ∈ (guarded g 𝕂 s M past (obeyAt z.game.log.pub ask (z.said, z.held) d) z.mail z.game).support,
        mean (guarded g 𝕂 s M past (l.foldlM (obeyAt z.game.log.pub ask) a.1.1) a.1.2 a.2)
          (fun y => ind (∀ e ∈ d :: l, (ask e).isSome → ¬ Rej (y.1.1.1 e))) =
        ind ((ask d).isSome → ¬ Rej (a.1.1.1 d)) * q ^ l.countP (ask · |>.isSome) := by
      intro a ha
      have o : Obeys g ask [d] z ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩ := obeys_fold (past := past) free [d] (List.nodup_singleton d) z bd
        (fun e he => fits e (by simp_all)) (by rw [List.foldlM_cons]; simp only [List.foldlM_nil, bind_pure]; exact ha)
      let z₁ : Stage (scheme Φ bad ex) := ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩
      have ne : ∀ e ∈ l, e ∉ [d] := fun e he q => dl (List.mem_singleton.1 q ▸ he)
      have bd₁ : ∀ i, z₁.held i = none ↔ ¬ z₁.game.log.Corrupt i := fun i =>
        (o.held_iff i).trans ((bd i).trans (not_congr (o.corrupt_iff i).symm))
      have fits₁ : ∀ e ∈ l, ∀ x ∈ ask e, (𝕂).link x.1 = s ∧ z₁.mail e = some (x, none) ∧
          ∀ i, (scheme Φ bad ex).card z₁.game.log.pub i = e → x.2.isLeft → ∀ t, ¬ z₁.game.log.Started i x.1 t := fun e he x hx =>
        ⟨(fits e (List.mem_cons_of_mem _ he) x hx).1, (o.other (ne e he)).2.trans (fits e (List.mem_cons_of_mem _ he) x hx).2.1,
          fun _ _ w => by have := right e x hx; rw [← Sum.not_isLeft] at this; exact absurd w (by simpa using this)⟩
      rw [← ih nd' z₁ bd₁ fits₁ fun e he x hx => by
        rw [(obeys_act o (List.nodup_singleton d)).1 e (.inl (ne e he))]; exact hq e (List.mem_cons_of_mem _ he) x hx, ← mean_mul]
      have e : z₁.game.log.pub = z.game.log.pub := o.pub
      rw [e]
      refine mean_congr _ fun y hy => ?_
      have o' := obeys_fold free l nd' z₁ bd₁ fits₁ (y := y) (by rw [e]; exact hy)
      rw [List.forall_mem_cons, ind_and, show y.1.1.1 d = a.1.1.1 d from (o'.other dl).1]
    rw [mean_congr _ step, mean_mul_const, List.countP_cons]
    cases hx : ask d with
    | none => simp [ind_pos]
    | some x =>
      obtain ⟨a, b, c⟩ := fits d List.mem_cons_self x hx
      simp only [Option.isSome_some, true_imp_iff, if_true, pow_succ]
      rw [mean_obeyAt free z hx (bd d) a b (c d rfl) fun o => ind (¬ Rej o), hq d List.mem_cons_self x hx, mul_comm]

/-- What holds between rounds beside such cheaters, with the machines of `C` corrupt. -/
structure Calm (C : Finset (Fin N)) (pub : G × (Fin N → G)) (l : List (Record (scheme Φ bad ex)))
    (held : Fin N → Option (Store F G N)) (z : Place (scheme Φ bad ex)) : Prop where
  held_iff : ∀ i, held i = none ↔ ¬ z.2.2.log.Corrupt i
  corrupt : ∀ i, z.2.2.log.Corrupt i ↔ i ∈ C
  keys : ∀ i, (virt held z.2.2 i).key = pub.1 ∧ (virt held z.2.2 i).share • Φ.b = pub.2 i
  kept : ∀ f ∈ z.2.1.flatten ++ l.flatMap (·.frames), f.card ∉ C → f.Kept
  signs : ∀ i run y, z.2.2.log.Started i run y → ∃ r, y = .sign r
  mail : z.1 = fun _ => none
variable {C : Finset (Fin N)} {t : Task (types F G N)} {z : Place (scheme Φ bad ex)} {held}
  {next : G × (Fin N → G) → List (Record (scheme Φ bad ex)) → Task (types F G N)}
/-- One round in which the signers are asked, and only replies of corrupt parties may be changed. -/
theorem Calm.round (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (h : Calm C pub l held z) (i : Inv K name s l pub k z) {x : Input (scheme Φ bad ex)} {Q : Finset (Fin N)}
    (hx : ∀ y, x.2 = .inl y → ∃ r, y = .sign r)
    (hs : ∀ c ∈ Q, sent 𝕂 s t l (fun c : Fin N => if c ∈ Q then some x else none) z.2.1 c = some x)
    {y : (((Fin N → Option (Reply F G)) × (obedient (S := scheme Φ bad ex) s next).σ) × Mail (scheme Φ bad ex)) × Config (scheme Φ bad ex)}
    (hy : y ∈ (guarded g 𝕂 s M past ((obedient s next).answer (sent 𝕂 s t l (fun c : Fin N => if c ∈ Q then some x else none) z.2.1)
      (pub, held, t.parties.toList)) (opened 𝕂 s t l (fun c : Fin N => if c ∈ Q then some x else none) z.2.1 z.1) z.2.2).support)
    {said} (same : ∀ c ∉ C, said c = y.1.1.1 c) (some' : ∀ c, (y.1.1.1 c).isSome → (said c).isSome) :
    y.1.1.2 = (pub, y.1.1.2.2.1, t.parties.toList) ∧
    Calm C pub l y.1.1.2.2.1 (after 𝕂 s t l (fun c : Fin N => if c ∈ Q then some x else none) z.2.1 y.1.2 said y.2) ∧
    ∀ c ∈ Q, heard 𝕂 s t l (fun c : Fin N => if c ∈ Q then some x else none) z.2.1 y.1.2 said c = said c ∧ ∃ n,
      y.1.1.1 c = some (act Φ bad ex g c x.1 x.2 n (virt held z.2.2 c)).1.1 ∧
      virt y.1.1.2.2.1 y.2 c = (act Φ bad ex g c x.1 x.2 n (virt held z.2.2 c)).2 := by
  have p := plays_of_guarded _ _ _ y hy
  obtain ⟨e₁, e₂, o⟩ := obeys_round free i.settled h.held_iff (y := y) (by rw [i.keys.1]; exact hy)
  generalize hA : (fun c : Fin N => if c ∈ Q then some x else none) = A at *
  have out : ∀ c ∉ Q, sent 𝕂 s t l A z.2.1 c = none := fun c hc => by simp [sent, ← hA, hc]
  have nd := Finset.nodup_toList t.parties
  have mem : ∀ c ∈ Q, c ∈ t.parties.toList := fun c hc => Finset.mem_toList.2 (sent_some.1 (hs c hc)).2.1
  obtain ⟨a₁, a₂⟩ := obeys_act o nd
  have mail0 : ∀ c ∉ Q, y.1.2 c = none := fun c hc => by
    have : opened 𝕂 s t l A z.2.1 z.1 c = none := by rw [opened_none (out c hc), h.mail]
    rcases p.mail c with q | ⟨_, _, q, _⟩
    · exact q.trans this
    · exact absurd (this.symm.trans q) (by simp)
  have hear : ∀ c ∈ Q, heard 𝕂 s t l A z.2.1 y.1.2 said c = said c := fun c hc => (frame_of_sent (hs c hc) p).choose_spec.2.1
  refine ⟨Prod.ext (e₁.trans i.keys.1) (Prod.ext rfl e₂), ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun f hf hc => ?_, ?_, ?_⟩,
    fun c hc => ⟨hear c hc, a₂ c (mem c hc) x (hs c hc)⟩⟩
  · exact (o.held_iff j).trans ((h.held_iff j).trans (not_congr (o.corrupt_iff j).symm))
  · exact (o.corrupt_iff j).trans (h.corrupt j)
  · by_cases hj : j ∈ Q
    · obtain ⟨n, -, e⟩ := a₂ j (mem j hj) x (hs j hj)
      rw [show virt _ (after 𝕂 s t l A z.2.1 y.1.2 said y.2).2.2 j = _ from e, (act_keeps ..).1, (act_keeps ..).2.1]
      exact h.keys j
    · rw [show virt _ (after 𝕂 s t l A z.2.1 y.1.2 said y.2).2.2 j = _ from a₁ j (.inr (out j hj))]; exact h.keys j
  · simp only [after, List.flatten_cons, List.append_assoc] at hf
    refine (List.mem_append.1 hf).elim (fun hf => ?_) fun hf => h.kept f hf hc
    obtain ⟨-, b, b'⟩ := mem_framesOf.1 hf
    have b := due_sub b
    have hQ : f.card ∈ Q := by_contra fun q => by rw [mail0 _ q] at b; cases b
    obtain ⟨y', w, w'⟩ := ((o.kept nd (mem _ hQ)).2 x (hs _ hQ) _ (machine_eq _ _)).2
      ((h.held_iff _).2 fun q => hc ((h.corrupt _).1 q))
    unfold Frame.Kept
    rw [show f.step = _ from congrArg Prod.snd (Option.some.inj (b.symm.trans w)), b'.trans ((same _ hc).trans w')]; rfl
  · intro j run y' ⟨o', n, e⟩
    rcases o.events _ e with q | ⟨d, -, x', q, _, -, _, _, e'⟩
    · exact h.signs j run y' ⟨o', n, q⟩
    · have : x' = x := by
        have := (sent_some.1 q).1; rw [← hA] at this; dsimp only at this; split_ifs at this; exact (Option.some.inj this).symm
      subst this
      exact hx y' (by injection e' with _ _ e; exact e.symm)
  · funext c
    by_cases hc : c ∈ Q
    · have := some' c ((o.kept nd (mem c hc)).2 x (hs c hc) _ (machine_eq _ _)).1
      simp only [after, closed, hear c hc, this, if_true]
    · simp only [after, closed, mail0 c hc, ite_self]
end Common.Threshold.Rounds.Reject
