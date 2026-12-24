import Common.Threshold.Statement.Rounds.Frost
import Common.Threshold.Proof.Rounds.Obey
import Common.Tools.Law
/-! # The FROST-shaped signer at a fixed hash: steps, and what holds of each log -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal

section General
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S} {t : Task τ} {l : List (Record S)}
theorem fixed_each_call {n : ℕ} {A : Type} (g : O → A) (f : Fin n → O) :
    fixed (V := fun _ => A) g (each n fun j => call (f j)) = .pure fun j => g (f j) := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    show fixed (V := fun _ => A) g (call (f 0) >>= fun a => each n (fun j => call (f j.succ)) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → A)) = _
    rw [call_bind, fixed_ask, fixed_bind, ih]
    simp only [PMF.pure_bind, Pg.pure_eq, fixed_ret]
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
/-- Code that only calls oracles leaves the place as it was. -/
theorem leads_via (p : Prog O RO α) (z : Place S) (Q : α → Place S → Prop) :
    Leads g K s M t l (p.via fun x => call (Act.oracle x)) z Q ↔ ∀ a ∈ (fixed g p).support, Q a z := by
  induction p with
  | ret a => simp [Prog.via, Leads]
  | draw p k ih =>
    simp only [Prog.via, Leads, ih, fixed_draw, PMF.mem_support_bind_iff]
    exact ⟨fun h a ⟨b, hb, ha⟩ => h b hb a ha, fun h b hb a ha => h a ⟨b, hb, ha⟩⟩
  | ask x k ih => exact ih (g x)
theorem runs_via {B : Cheaters S} (p : Prog O RO α) (b : B.σ) (z : Place S) (Q : α → B.σ → Place S → Prop) :
    Runs g K M t l B (p.via fun x => call (Act.oracle x)) b z Q ↔ ∀ a ∈ (fixed g p).support, Q a b z := by
  induction p with
  | ret a => simp [Prog.via, Runs]
  | draw p k ih =>
    simp only [Prog.via, Runs, ih, fixed_draw, PMF.mem_support_bind_iff]
    exact ⟨fun h a ⟨b, hb, ha⟩ => h b hb a ha, fun h b hb a ha => h a ⟨b, hb, ha⟩⟩
  | ask x k ih => exact ih (g x)
/-- A new frame is of a request that went out in this round, or of one that has an older frame. -/
theorem Settled.new_frame {ask u' c' said} {z : Place S} (h : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (p : Plays g K s M (Rounds.opened K s t l ask z.2.1 z.1, z.2.2) (u', c')) {f} (hf : f ∈ framesOf K s t l ask z.2.1 u' said) :
    sent K s t l ask z.2.1 f.card = some f.input ∨ sent K s t l ask z.2.1 f.card = none ∧
      ∃ f' ∈ z.2.1.flatten ++ l.flatMap (·.frames), f'.card = f.card ∧ f'.input = f.input := by
  have e := due_sub (mem_framesOf.1 hf).2.1
  cases q : sent K s t l ask z.2.1 f.card with
  | some x =>
    obtain ⟨y, e', -⟩ := frame_of_sent (said := said) q p
    rw [e] at e'; cases e'; exact .inl rfl
  | none =>
    refine .inr ⟨rfl, ?_⟩
    rcases p.mail f.card with r | ⟨x', y, r, r'⟩
    · exact h.2 _ (f.input, f.step) ((opened_none q).symm.trans (r.symm.trans e))
    · obtain rfl : x' = f.input := congrArg Prod.fst (Option.some.inj (r'.symm.trans e))
      exact h.2 _ (f.input, none) ((opened_none q).symm.trans r)
/-- Where the rule allows the coordinator's requests, the game refuses an open request only at a corrupt machine. -/
theorem Plays.refused (free : ∀ w i run x, K.link run = s → M.allows w i run x) {a b : Mail S × Config S} (p : Plays g K s M a b)
    {d x} (hl : K.link x.1 = s) (open' : a.1 d = some (x, none))
    (fresh : ∀ i, S.card a.2.log.pub i = d → x.2.isLeft → ∀ t, ¬ a.2.log.Started i x.1 t) (e : b.1 d = some (x, some none)) :
    b.2.log.Party d b.2.log.Corrupt := by
  refine (Plays.keeps (I := fun b => (b.1 d = some (x, none) → ∀ i, S.card b.2.log.pub i = d → x.2.isLeft →
    ∀ t, ¬ b.2.log.Started i x.1 t) ∧ (b.1 d = some (x, some none) → b.2.log.Party d b.2.log.Corrupt)) ?_ p
    ⟨fun _ => fresh, fun q => by simp [open'] at q⟩).2 e
  rintro a b ⟨h₁, h₂⟩ m
  have up : a.2.log.Party d a.2.log.Corrupt → b.2.log.Party d b.2.log.Corrupt := fun q =>
    party_suffix m.pub q fun _ q => m.suffix.subset q
  have step : ∀ {c c' : Config S} {j run y z}, Steps g c j run y z c' → ∀ i t, c'.log.Started i x.1 t →
      c.log.Started i x.1 t ∨ j = i ∧ run = x.1 ∧ y.isLeft := by
    rintro c c' j run y z st i t ⟨o, n, q⟩
    rw [st.events] at q
    rcases List.mem_cons.1 q with v | v
    · injection v with v₁ v₂ v₃; exact .inr ⟨v₁.symm, v₂.symm, v₃ ▸ rfl⟩
    · exact .inl ⟨o, n, v⟩
  cases m with
  | foreign hn _ st =>
    exact ⟨fun q i hi l t v => (step st i t v).elim (h₁ q i (st.pub ▸ hi) l t) fun v => hn (v.2.1 ▸ hl), fun q => up (h₂ q)⟩
  | @replay _ _ _ _ y _ _ _ hr _ st =>
    refine ⟨fun q i hi l t v => (step st i t v).elim (h₁ q i (st.pub ▸ hi) l t) fun v => ?_, fun q => up (h₂ q)⟩
    have := v.2.2
    cases y <;> simp at hr this
  | @carry u c j run y z c' _ hu _ st =>
    by_cases q : d = S.card c.log.pub j
    · subst q; simp
    · simp only [update_of_ne q]
      exact ⟨fun v i hi l t w => (step st i t w).elim (h₁ v i (st.pub ▸ hi) l t) fun w => q (by rw [← hi, st.pub, w.1]),
        fun v => up (h₂ v)⟩
  | @refused u c j run y hl' hu n =>
    by_cases q : d = S.card c.log.pub j
    · subst q
      refine ⟨by simp, fun v => ⟨j, rfl, not_not.1 fun w => n ⟨w, free _ _ _ _ hl', ?_⟩⟩⟩
      obtain rfl : (run, y) = x := by simpa using v
      exact h₁ hu j rfl
    · simpa only [update_of_ne q] using And.intro h₁ h₂
  | corrupt => exact ⟨fun q i hi l t v => h₁ q i hi l t ((started_corrupt _ _ _ _ _ _).1 v), fun q => up (h₂ q)⟩
  | ideal => exact ⟨h₁, h₂⟩
theorem kept_some {f : Frame S} {o} (e : f.heard = some o) : f.Kept ↔ ∃ n, f.step = some (some (o, n)) := by
  unfold Frame.Kept
  rw [e]
  rcases f.step with _ | _ | ⟨o', n⟩ <;> simp
theorem kept_none {f : Frame S} (e : f.heard = none) : f.Kept ↔ f.step = some none := by
  unfold Frame.Kept
  rw [e]
  rcases f.step with _ | _ | ⟨o', n⟩ <;> simp
/-- With no key announced, the holders are those of the set-up. -/
theorem holds_iff {w : Log S} (h : ∀ q ∈ l, q.verdict.key = none) {x c} : Holds w l x c ↔ S.given w.pub x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have no : ∀ h' D, ¬ q.Made w h' D := fun _ _ ⟨_, e, _⟩ => by simp [h q List.mem_cons_self] at e
    simp only [Holds, no, false_and, exists_false, false_or, false_imp_iff, implies_true, true_and]
    exact ih fun q m => h q (List.mem_cons_of_mem _ m)
/-- The state of a machine beside obedient cheaters, whether the game or the cheaters hold it. -/
def Stage.state (z : Stage S) (i : τ.Id) : S.State := (z.held i).getD (z.game.state i)
/-- Beside obedient cheaters, each machine with a request takes one step from its state, and the others stand still. -/
theorem Obeys.state {ask L} {z z' : Stage S} (h : Obeys g ask L z z') (nd : L.Nodup) (inj : Injective (S.card z.game.log.pub)) (i) :
    (S.card z.game.log.pub i ∉ L ∨ ask (S.card z.game.log.pub i) = none → z'.state i = z.state i) ∧
    (S.card z.game.log.pub i ∈ L → ∀ x ∈ ask (S.card z.game.log.pub i), ∃ k ∈ S.coins.support, ∃ y bad sh sh',
      ((y, z'.state i), sh') ∈ (fixed g ((S.step i x.1 x.2 k (z.state i)).serve (S.link bad i) sh)).support ∧
        z'.said (S.card z.game.log.pub i) = some y.1) := by
  induction h with
  | nil => exact ⟨fun _ => rfl, nofun⟩
  | @skip d L z z' hs o ih =>
    have nd' := List.nodup_cons.1 nd
    obtain ⟨a, b⟩ := ih nd'.2 inj
    by_cases e : S.card z.game.log.pub i = d
    · refine ⟨fun _ => a (.inl (e ▸ nd'.1)), fun _ x hx => ?_⟩
      rcases hs with q | q
      · rw [e, q] at hx; cases hx
      · exact absurd q (by rw [machine, dif_pos ⟨i, e⟩]; simp)
    · exact ⟨fun q => a (q.imp_left fun q m => q (List.mem_cons_of_mem _ m)), fun q => b ((List.mem_cons.1 q).resolve_left e)⟩
  | @honest d L z z' x j y c hx hm hq st o ih =>
    have nd' := List.nodup_cons.1 nd
    obtain ⟨a, b⟩ := ih nd'.2 (by dsimp only; rw [st.pub]; exact inj)
    dsimp only at a b
    rw [st.pub] at a b
    obtain ⟨-, -, k, hk, q, sh, hs, rfl⟩ := st
    by_cases e : S.card z.game.log.pub i = d
    · obtain rfl : i = j := inj (e.trans (machine_card hm).symm)
      refine ⟨fun q => by rw [e, hx] at q; simp at q, fun _ x' hx' => ?_⟩
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans (e ▸ hx'))
      refine ⟨k, hk, y, z.game.log.Corrupt, z.game.shared, sh, ?_, by rw [e, (o.other nd'.1).1]; simp⟩
      rw [a (.inl (e ▸ nd'.1))]
      simpa only [Stage.state, hq, Option.getD_none, update_self] using hs
    · have ne : i ≠ j := fun q => e (q ▸ machine_card hm)
      simp only [Stage.state, update_of_ne ne] at a b ⊢
      exact ⟨fun q => a (q.imp_left fun q m => q (List.mem_cons_of_mem _ m)), fun q => b ((List.mem_cons.1 q).resolve_left e)⟩
  | @corrupt d L z z' x j q k y q' sh hx hm hq hk hs o ih =>
    have nd' := List.nodup_cons.1 nd
    obtain ⟨a, b⟩ := ih nd'.2 inj
    dsimp only at a b
    by_cases e : S.card z.game.log.pub i = d
    · obtain rfl : i = j := inj (e.trans (machine_card hm).symm)
      refine ⟨fun q => by rw [e, hx] at q; simp at q, fun _ x' hx' => ?_⟩
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans (e ▸ hx'))
      refine ⟨k, hk, y, z.game.log.Corrupt, z.game.shared, sh, ?_, by rw [e, (o.other nd'.1).1]; simp⟩
      rw [a (.inl (e ▸ nd'.1))]
      simpa only [Stage.state, hq, Option.getD_some, update_self] using hs
    · have ne : i ≠ j := fun q => e (q ▸ machine_card hm)
      simp only [Stage.state, update_of_ne ne] at a b ⊢
      exact ⟨fun q => a (q.imp_left fun q m => q (List.mem_cons_of_mem _ m)), fun q => b ((List.mem_cons.1 q).resolve_left e)⟩
/-- The game at fixed oracles, as a host. -/
theorem fixed_serve {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog O RO (R x × σ)) (p : Prog Q R α) (c : σ) :
    fixed g (p.serve h c) = lawWith (fun x c => fixed g (h x c)) p c := by
  induction p generalizing c with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed_draw, lawWith, ih]
  | ask x k ih => simp only [Prog.serve, fixed_bind', lawWith, ih]
end General

namespace Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {place : ℕ → ℕ}
variable (g : Hash F G N → F)

/-- The binding factors, the commitment and the challenge of a request. -/
def chal (r : Request (types F G N)) : (Fin N → F) × G × F :=
  let R := ∑ j ∈ r.signers, ((r.aux j).1 + g (.inl (j, r)) • (r.aux j).2)
  (fun j => g (.inl (j, r)), R, g (.inr (R, r.share.key, r.msg)))
theorem fixed_challenge (r : Request (types F G N)) : fixed (V := fun _ => F) g (challenge r) = .pure (chal g r) := by
  rw [challenge, fixed_bind, fixed_each_call, PMF.pure_bind]; rfl
variable (Φ place)
/-- The share that a step gives, if any. -/
def shareOf (i : Fin N) (run : ℕ) (x : Command (types F G N) ⊕ Empty) (s : Store F G) : Option F :=
  match x, s.nonce (place run) with
  | .inl (.sign r), some d => if r.share = Φ.holding s.key ∧ i ∈ r.signers ∧ r.aux i = Φ.token d then
      some (d.1 + (chal g r).1 i * d.2 + Φ.weight r i * (chal g r).2.2 * s.share) else none
  | _, _ => none
/-- The reply and the notes of a step that gives `z` and draws `n`. -/
def replyOf (z : Option F) (n : F × F) : (Option F × (G × G)) × List (Note (types F G N)) :=
  ((z, Φ.token n), .token (Φ.token n) :: (z.map fun _ => .release ()).toList)
/-- The state after a step that draws `n`. -/
def stateOf (s : Store F G) (run : ℕ) (n : F × F) : Store F G :=
  { s with nonce := update (update s.nonce (place run) none) (place (next run)) (some n) }
variable {Φ place}
theorem fixed_step (i run x n s bad sh) : fixed (V := fun _ => F) g (((scheme Φ place).step i run x n s).serve ((scheme Φ place).link bad i) sh) =
    .pure ((replyOf Φ (shareOf Φ place g i run x s) n, stateOf place s run n), sh) := by
  unfold shareOf
  dsimp only
  generalize s.nonce (place run) = d
  rcases x with (_ | _ | r | _ | _) | x <;> rcases d with _ | d <;> first | rfl | exact x.elim | skip
  dsimp only
  split_ifs
  · rw [serve_onOracles, fixed_map, fixed_challenge, PMF.pure_map]; rfl
  · rfl
variable {g}
theorem steps_iff {c c' : Config (scheme Φ place)} {i run x y} (h : Steps (S := scheme Φ place) g c i run x y c') :
    (∀ t, ¬ c.log.Started i run t) ∧ ∃ n ∈ Φ.nonces.support, y = replyOf Φ (shareOf Φ place g i run x (c.state i)) n ∧
      c' = ⟨c.log.add (.step i run x y.1 y.2), update c.state i (stateOf place (c.state i) run n), c.shared⟩ := by
  obtain ⟨-, a, n, hn, st, z, h, rfl⟩ := h
  rw [fixed_step, PMF.support_pure, Set.mem_singleton_iff] at h
  cases h
  exact ⟨a (by rcases x with _ | x; exacts [rfl, x.elim]), n, hn, rfl, by congr; exact Subsingleton.elim _ _⟩
/-- The distribution of a step that the game lets run. -/
theorem fixed_answer (M : Model (scheme Φ place)) (c : Config (scheme Φ place)) (i run x) :
    fixed (V := fun _ => F) g (M.answer (.step i run x) c) =
      if ¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) then
        Φ.nonces.map fun n => let y := replyOf Φ (shareOf Φ place g i run x (c.state i)) n
          (some y, ⟨c.log.add (.step i run x y.1 y.2), update c.state i (stateOf place (c.state i) run n), c.shared⟩)
      else .pure (none, c) := by
  simp only [Model.answer]
  split_ifs
  · rw [sample_bind, fixed_draw]
    refine congrArg _ (funext fun n => ?_)
    rw [fixed_bind, fixed_step, PMF.pure_bind]
    exact congrArg PMF.pure (by congr; exact Subsingleton.elim _ _)
  · rfl
theorem next_injective : Injective next := fun a b h => by
  simp only [next, Nat.pair_eq_pair, add_left_inj] at h
  rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h.1, h.2]
theorem next_pair (s k : ℕ) : next (Nat.pair s k) = Nat.pair s (k + 1) := by simp [next]
theorem next_ne (a : ℕ) : next a ≠ a := fun h => by
  have := congrArg (·.unpair.2) h; simp [next] at this

variable (Φ) in
/-- The public output of the set-up for the polynomial `p`. -/
def pubOf (p : Polynomial F) : G × (Fin N → G) := (p.eval 0 • Φ.b, fun j => p.eval (Φ.point j) • Φ.b)
/-- A party's own share passes the check. -/
theorem shareOf_passes {p : Polynomial F} {i run x z} {s : Store F G} (hk : s.key = (pubOf Φ p).1) (hs : s.share = p.eval (Φ.point i))
    (h : shareOf Φ place g i run x s = some z) : ∃ r, x = .inl (.sign r) ∧ r.share = Φ.holding (pubOf Φ p).1 ∧ i ∈ r.signers ∧
      Φ.Passes r (chal g r) i ((pubOf Φ p).2 i) z := by
  unfold shareOf at h
  split at h
  · next r d _ =>
    split_ifs at h with hc
    cases h
    refine ⟨r, rfl, hk ▸ hc.1, hc.2.1, ?_⟩
    simp only [Setting.Passes, hc.2.2, Setting.token, pubOf, hs, add_smul, mul_smul]
  · cases h
theorem shareOf_some {i run r d} {s : Store F G} (hd : s.nonce (place run) = some d) (a : r.share = Φ.holding s.key)
    (b : i ∈ r.signers) (c : r.aux i = Φ.token d) : (shareOf Φ place g i run (.inl (.sign r)) s).isSome := by
  simp only [shareOf, hd, if_pos (And.intro a (And.intro b c)), Option.isSome_some]
theorem shareOf_none {i run r d} {s : Store F G} (hd : s.nonce (place run) = some d) (c : r.aux i ≠ Φ.token d) :
    shareOf Φ place g i run (.inl (.sign r)) s = none := by
  simp only [shareOf, hd]; exact if_neg fun h => c h.2.2
/-- Shares that pass their checks add up to a valid signature. -/
theorem shares_add {p : Polynomial F} (low : p.degree < Φ.T) {r : Request (types F G N)} (hT : Φ.T ≤ #r.signers) (z : Fin N → F)
    (h : ∀ c ∈ r.signers, Φ.Passes r (chal g r) c ((pubOf Φ p).2 c) (z c)) :
    (∑ c ∈ r.signers, z c) • Φ.b = (chal g r).2.1 + (chal g r).2.2 • (pubOf Φ p).1 := by
  have e := Lagrange.eq_interpolate (s := r.signers) (v := Φ.point) (f := p) Φ.point.injective.injOn
    (low.trans_le (by exact_mod_cast hT))
  have e0 : p.eval 0 = ∑ c ∈ r.signers, Φ.weight r c * p.eval (Φ.point c) := by
    conv_lhs => rw [e, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun c _ => by simp [Setting.weight, mul_comm]
  rw [Finset.sum_smul, Finset.sum_congr rfl h, Finset.sum_add_distrib]
  congr 1
  simp only [pubOf, e0, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

variable (g Φ) in
/-- The logs that can occur: each run takes one step, each share passes its check, and a request that echoes the token of
the run before it gets a share. -/
inductive Fine (pub : G × (Fin N → G)) : List (Event (scheme Φ)) → Prop
  | nil : Fine pub []
  | corrupt {l} (i) : Fine pub l → Fine pub (.corrupt i :: l)
  | step {l i run x o n} : Fine pub l → (∀ t, ¬ (Log.mk pub l).Started i run t) →
      (∀ z ∈ o.1, ∃ r, x = .inl (.sign r) ∧ r.share = Φ.holding pub.1 ∧ i ∈ r.signers ∧ Φ.Passes r (chal g r) i (pub.2 i) z) →
      (∀ r, x = .inl (.sign r) → r.share = Φ.holding pub.1 → i ∈ r.signers →
        ∀ run₀ x₀ o₀ n₀, .step i run₀ x₀ o₀ n₀ ∈ l → next run₀ = run → o₀.2 = r.aux i → o.1.isSome) →
      Fine pub (.step i run x o n :: l)
theorem started_of_mem {pub} {l : List (Event (scheme Φ place))} {i run x o n} (h : .step i run x o n ∈ l) :
    ∃ t, (Log.mk pub l).Started i run t := by
  rcases x with t | x
  exacts [⟨t, o, n, h⟩, x.elim]
theorem Fine.passes {pub l} (h : Fine Φ g pub l) {i run x o n z} (e : .step i run x o n ∈ l) (hz : o.1 = some z) :
    ∃ r, x = .inl (.sign r) ∧ r.share = Φ.holding pub.1 ∧ i ∈ r.signers ∧ Φ.Passes r (chal g r) i (pub.2 i) z := by
  induction h with
  | nil => cases e
  | corrupt _ _ ih => exact ih (by simpa using e)
  | step _ _ a _ ih =>
    rcases List.mem_cons.1 e with e | e
    · cases e; exact a z hz
    · exact ih e
theorem Fine.once {pub l} (h : Fine Φ g pub l) {i run x o n x' o' n'} (e : .step i run x o n ∈ l) (e' : .step i run x' o' n' ∈ l) :
    x = x' ∧ o = o' := by
  induction h with
  | nil => cases e
  | corrupt _ _ ih => exact ih (by simpa using e) (by simpa using e')
  | step _ a _ _ ih =>
    rcases List.mem_cons.1 e with u | u <;> rcases List.mem_cons.1 e' with v | v
    · cases u; cases v; exact ⟨rfl, rfl⟩
    · cases u; exact absurd (started_of_mem v) (not_exists.2 a)
    · cases v; exact absurd (started_of_mem u) (not_exists.2 a)
    · exact ih u v
/-- A request gets a share if it echoes a token that was issued before its run began. -/
theorem Fine.answers {pub l l₀} (h : Fine Φ g pub l) (suf : l₀ <:+ l) {i run₀ x₀ o₀ n₀ r o n} (e₀ : .step i run₀ x₀ o₀ n₀ ∈ l₀)
    (fresh : ∀ t, ¬ (Log.mk pub l₀).Started i (next run₀) t) (e : .step i (next run₀) (.inl (.sign r)) o n ∈ l)
    (a : r.share = Φ.holding pub.1) (b : i ∈ r.signers) (c : o₀.2 = r.aux i) : o.1.isSome := by
  induction h with
  | nil => cases e
  | corrupt j _ ih =>
    rcases List.suffix_cons_iff.1 suf with rfl | suf
    · exact absurd ⟨_, _, e⟩ (fresh _)
    · exact ih suf (by simpa using e)
  | step _ _ _ q ih =>
    rcases List.suffix_cons_iff.1 suf with rfl | suf'
    · exact absurd ⟨_, _, e⟩ (fresh _)
    · rcases List.mem_cons.1 e with u | u
      · cases u; exact q r rfl a b _ _ _ _ (suf'.subset e₀) rfl c
      · exact ih suf' u

variable (Φ) in
/-- The keys of the set-up stay, wherever nonces are kept. -/
structure Keyed (p : Polynomial F) (c : Config (scheme Φ place)) : Prop where
  low : p.degree < Φ.T
  pub : c.log.pub = pubOf Φ p
  key : ∀ i, (c.state i).key = (pubOf Φ p).1 ∧ (c.state i).share = p.eval (Φ.point i)
variable (g Φ) in
/-- What holds of the game throughout: a party keeps the nonces of a token until the next run begins. -/
structure Regular (p : Polynomial F) (c : Config (scheme Φ)) : Prop extends Keyed Φ p c where
  held : ∀ i run x o n, .step i run x o n ∈ c.log.events → (∀ t, ¬ c.log.Started i (next run) t) →
    ∃ d, (c.state i).nonce (next run) = some d ∧ Φ.token d = o.2
  fine : Fine Φ g c.log.pub c.log.events
theorem setup_support {r} (h : r ∈ (fixed (V := fun _ => F) g (scheme Φ place).setup).support) : ∃ p ∈ Φ.deal.support,
    r = (pubOf Φ p, fun j => ⟨(pubOf Φ p).1, p.eval (Φ.point j), fun _ => none⟩, ()) := by
  rw [fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, by simpa [sample] using hp, rfl⟩
theorem Keyed.start {r} (C) (h : r ∈ (fixed (V := fun _ => F) g (scheme Φ place).setup).support) : ∃ p, Keyed Φ p (start C r) := by
  obtain ⟨p, hp, rfl⟩ := setup_support h
  exact ⟨p, Φ.low p hp, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem Regular.start {r} (C) (h : r ∈ (fixed (V := fun _ => F) g (scheme Φ).setup).support) : ∃ p, Regular Φ g p (start C r) := by
  obtain ⟨p, hp⟩ := Keyed.start C h
  refine ⟨p, hp, fun i run x o n e => by simp at e, ?_⟩
  dsimp only
  induction C.toList with
  | nil => exact .nil
  | cons a l ih => exact .corrupt a ih
theorem Keyed.steps {p} {c c' : Config (scheme Φ place)} (h : Keyed Φ p c) {i run x y} (st : Steps (S := scheme Φ place) g c i run x y c') :
    Keyed Φ p c' := by
  obtain ⟨-, n, -, -, rfl⟩ := steps_iff st
  refine ⟨h.low, h.pub, fun j => ?_⟩
  by_cases e : j = i
  · subst e; simpa [stateOf] using h.key j
  · simpa only [update_of_ne e] using h.key j
theorem Regular.steps {p} {c c' : Config (scheme Φ)} (h : Regular Φ g p c) {i run x y} (st : Steps (S := scheme Φ) g c i run x y c') :
    Regular Φ g p c' := by
  refine ⟨h.toKeyed.steps st, ?_, ?_⟩ <;> obtain ⟨fresh, n, -, e, rfl⟩ := steps_iff st
  · intro j run' x' o' n' m nx
    have new : j = i → next run' ≠ run := by
      rintro rfl rfl
      obtain ⟨t, ht⟩ := started_of_mem (pub := c.log.pub) (List.mem_cons_self (a := .step j (next run') x y.1 y.2) (l := c.log.events))
      exact nx t ht
    rcases List.mem_cons.1 m with m' | m'
    · cases m'; exact ⟨n, by simp [stateOf], by rw [e]; rfl⟩
    · obtain ⟨d, a, b⟩ := h.held j run' x' o' n' m' fun t ht => nx t (started_suffix _ _ (List.suffix_cons _ _) ht)
      refine ⟨d, ?_, b⟩
      by_cases q : j = i
      · subst q
        have : next run' ≠ next run := fun q => by
          obtain rfl := next_injective q; exact absurd (started_of_mem m') (not_exists.2 fresh)
        simp only [update_self, stateOf, id, update_of_ne this, update_of_ne (new rfl), a]
      · simpa only [update_of_ne q] using a
  · refine .step h.fine fresh (fun z hz => ?_) fun r hx a b run₀ x₀ o₀ n₀ m nx q => ?_
    · have := shareOf_passes (place := id) (g := g) (run := run) (x := x) (z := z) (h.key i).1 (h.key i).2 (by rw [e] at hz; exact hz)
      rwa [← h.pub] at this
    · subst hx nx
      obtain ⟨d, u, v⟩ := h.held i run₀ x₀ o₀ n₀ m fresh
      rw [e]
      exact shareOf_some (place := id) u (by rw [a, (h.key i).1, ← h.pub]; rfl) b (q.symm.trans v.symm)
theorem Regular.add_corrupt {p} {c : Config (scheme Φ)} (h : Regular Φ g p c) (i) : Regular Φ g p { c with log := c.log.add (.corrupt i) } :=
  ⟨⟨h.low, h.pub, h.key⟩, fun j run x o n e nx => h.held j run x o n (by simpa [Log.add] using e)
    fun t ht => nx t ((started_corrupt _ _ _ _ _ _).2 ht), .corrupt i h.fine⟩
theorem Regular.moves {K s M p} {a b : Mail (scheme Φ) × Config (scheme Φ)} (h : Regular Φ g p a.2) (m : Moves (S := scheme Φ) g K s M a b) :
    Regular Φ g p b.2 := by
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st => exact h.steps st
  | refused => exact h
  | corrupt => exact h.add_corrupt _
  | @ideal _ _ _ x => exact x.elim
theorem Regular.plays {K s M p} {a b : Mail (scheme Φ) × Config (scheme Φ)} (h : Regular Φ g p a.2) (m : Plays (S := scheme Φ) g K s M a b) :
    Regular Φ g p b.2 := Plays.keeps (I := fun a => Regular Φ g p a.2) (fun _ _ h m => h.moves m) m h
/-- Each answer of the game keeps the invariant. -/
theorem Regular.answer {p} (M : Model (scheme Φ)) (x) {c : Config (scheme Φ)} (h : Regular Φ g p c) :
    ∀ y ∈ (fixed (V := fun _ => F) g (M.answer x c)).support, Regular Φ g p y.2 := by
  intro y hy
  cases x with
  | oracle o =>
    simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact h
  | step i run x =>
    rcases answer_step hy with ⟨rfl, -⟩ | ⟨-, o, -, st⟩
    exacts [h, h.steps st]
  | corrupt i =>
    simp only [Model.answer, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; split_ifs
    exacts [h.add_corrupt i, h]
  | ideal _ x => exact x.elim
theorem clean_iff {w : Log (scheme Φ place)} {c} : w.Clean c ↔ ¬ w.Corrupt c :=
  ⟨fun h q => h.2 ⟨c, rfl, q⟩, fun h => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, q⟩ => h (e ▸ q)⟩⟩
theorem party_iff {w : Log (scheme Φ place)} {c P} : w.Party c P ↔ P c := ⟨fun ⟨_, e, q⟩ => e ▸ q, fun h => ⟨c, rfl, h⟩⟩
end Frost
end Common.Threshold.Rounds
