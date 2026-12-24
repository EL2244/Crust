import Graupel.Witness.Resharing.ReleaseTied
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a true release excuses the message, in each committee -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold Graupel.Luck.Tie
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won Holding pr_not
open Graupel.Reshare.Release (Entry entries)
open Graupel.Live (dealtBy made Told random_le fixed_le fixed_one fixed_zero decided)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans}
  {α β : Type} {κ : Keys} {a₀ : Fin (L.t 0 - 1) → RQ} {W : Conf F} {l' : List (Entry L)} {S : Finset Party} {r : L.Place} {t : Task}
  {I : Finset Attempt} {msg : Bytes} {a : Attempt}
attribute [local irreducible] rings

/-! ## An accepted attempt -/
theorem truth_named {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {hd b K rid x blocks u before rec view cmd y α}
    {w : Graupel.Control.Conf F T N} (h : Reuse.ToldAt F T N g (dealtBy (Live.named F hd) T N κ b K) 1 t rid blocks u I msg before rec w.state view)
    (sh : Graupel.Control.Shape κ.table ∅ 896 cmd w.log)
    (held : ∀ j ∈ t.signers, (before j).secrets = Live.dealt (Live.named F hd) T N κ b K j ∧ (before j).Alive rid)
    (batch : Live.Batch F T N g (dealtBy (Live.named F hd) T N κ b K) t rid x blocks u) (has : ∀ a ∈ I, (blocks[a.val / 7]?).isSome)
    (pos : 0 < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ (∅ : Finset Party)) (small : #t.signers ≤ 4) (most : N ≤ 128)
    (exact : Two.Up.Setup.Exact (Graupel.setup E T N ∅) κ.below) (alike : E.Alike) (passes : ∀ b, E.passes b) (pick : rec.picks a = some y)
    (eb : blocks[a.val / 7]? = some (E.eval κ.table α)) : GoodChallenge y.2.2.2 ∧
      rec.values a = some (rejectionTest (generate (seedOf κ.sk) α) a.position y.2.2.2 κ.s κ.Γ).1 := by
  obtain rfl := h.named
  have kept {a} (m : a ∈ I) {k} (e : blocks[a.val / 7]? = some k) j : (if a ∈ I then (made F T N g (dealtBy (Live.named F hd) T N κ b K) t rec.rid
      blocks u j a).map (·.1) else none) = some (Live.keptOf F (Live.dealt (Live.named F hd) T N κ b K j) t.signers (u j) rec.rid a k) := by
    rw [if_pos m, made, e, Option.map_some, Option.map_some, Live.committed_kept]; rfl
  have told : Told F T N g (C := ∅) (dealtBy (Live.named F hd) T N κ b K) t I msg rec w view fun j a =>
      if a ∈ I then (made F T N g (dealtBy (Live.named F hd) T N κ b K) t rec.rid blocks u j a).map (·.1) else none :=
    ⟨⟨cmd, sh⟩, fun j m => by rw [h.state j m]; exact (held j m).1, fun j m => by rw [h.state j m]; exact (held j m).2, fun j m => told_run h m,
      h.values, h.out, fun a m => let ⟨k, e⟩ := Option.isSome_iff_exists.1 (has a m)
        ⟨k, u, passes k, batch.streams k (List.mem_of_getElem? e), fun j _ => kept m e j, h.picks a m k e⟩⟩
  obtain ⟨formed, -, found, values⟩ := told.scene' (v' := 0) (α := α) many good pick
    fun j _ => ⟨kept (by_contra fun n => by rw [h.out a n] at pick; cases pick) eb j, rfl⟩
  exact ⟨(Live.offsetOf_spec found).1, (values alike.value).trans (congrArg some (value_four (F := Live.named F hd) formed
    ⟨by simpa using pos, most, exact, passes _, (Live.offsetOf_spec found).1, alike⟩ small :))⟩
theorem tame_reported {F : Primitives E} {T N : ℕ} (lie pk b) : Tame t.signers (reported F T N 1 lie pk t b I msg) 384 := by
  refine Tame.bind (n := 128 + (0 + (0 + (0 + (128 + 0))))) (m := 128) ?_ fun _ => tame_round (by rintro _ ⟨⟩)
  unfold Reuse.openRun
  simp only [Misname.round_eq]
  exact (tame_round (by rintro _ ⟨⟩; rfl)).bind fun _ => (tame_asks _).bind fun _ => (tame_asks _).bind fun _ =>
    (tame_asks _).bind fun _ => (tame_round (by rintro _ ⟨⟩)).bind fun _ => trivial
variable (F msg) in
/-- The forger's signature, and whether it counts under the rule new. -/
def verdictOn (new : List (Entry L) → Log (scheme F) → Forgery (types L kem.EK) → Prop) (κ : Keys) (z : Conf F × List (Entry L)) :
    Prog Oracles Oracles.Ans Prop := (breaker F κ.table.pk msg).serve (host F) z >>= fun y => (model F).forged 4 (new y.2.2) y.1 y.2.1
/-- The rule counts at the last message, or R holds, the reports are true and the rule counts at a release. -/
def Either (R : Prop) (lie : Fin P4 → Fin P4) (new : List (Entry L) → Log (scheme F) → Forgery (types L kem.EK) → Prop) : Prop :=
  (new = fun _ => Unsigned F .answered) ∨ R ∧ lie = id ∧ new = Release.Unsigned F
theorem sure_released {R lie new} (rule : Either R lie new) (fits : Fits C) (h : Signing C S r t I) {hd b K old v x view blocks u s n own}
    (tied : Tied C κ a₀ W l' t.signers r (384 + n) v [] (dealtBy (Live.named F.base hd) (L.t r) (L.n r) κ b K) old own)
    (line : ∀ W' : Conf F, old ⊆ W'.log.events → (model F).Line W'.log true ⟨κ.table.pk, committee 0⟩ ⟨κ.table.pk, committee r⟩)
    (ready : Prepared F.base _ _ ∅ (inner g) (dealtBy (Live.named F.base hd) (L.t r) (L.n r) κ b K) t x v view blocks u) (m : a ∈ I)
    (eb : blocks[a.val / 7]? = some (E.eval κ.table s)) (exact : R → Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below)
    (alike : R → E.Alike) (passes : ∀ b, E.passes b) (meets : Graupel.Control.Meets κ.s κ.Γ a.position true (residues (seedOf κ.sk) s)
      (challenges (inner g) κ.table.A (Graupel.Control.digestOf (inner g) κ.table.pk msg) (roundedAt F.base t v.state x.1 a))) :
    Sure g (((reported F.base _ _ 1 lie κ.table.pk t x I msg).serve (playing F C r) own).serve (host F) (W, l') >>= fun z =>
      verdictOn F msg new κ z.2) Not := by
  obtain ⟨-, many, small, good, -, has⟩ := h
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 ((fits.2 r).1.trans_le many)
  have fine j (mj : j ∈ t.signers) : j.val < L.n r ∧ j ∉ (∅ : Finset Party) := ⟨good j mj, notMem_empty _⟩
  rw [ready.rounded eb] at meets
  refine (noted_played fits (tame_reported ..) tied (noted_run (by simpa using (fits.2 r).1) many fine (fits.2 r).2.2 passes exact alike
    ready.shape (by omega) (fun _ _ u => by cases u.1) ready.batch ready.held (fun j m => ready.holding one_ne_zero has m) m eb m₀
    fun right _ _ _ _ _ _ _ told sh held => truth_named told sh held ready.batch (fun a n => ?_) (fits.2 r).1 many fine small (fits.2 r).2.2
      (exact right) (alike right) passes)).bind ?_
  · simpa only [made, Option.isSome_map] using ((ready.ready j₀ m₀).has a).2 (has a n)
  rintro ⟨⟨_, _⟩, W', l''⟩ ⟨v', l, tied, -, -, -, -, -, -, done, got⟩
  obtain ⟨y, done⟩ := done (let ⟨_, e, _⟩ := meets; Option.isSome_of_mem e)
  dsimp only at tied done got
  have ended j (mj : j ∈ t.signers) (honest : (r, j) ∉ C) : Finished W'.log y (r, j) (requestAt κ.table.pk r t x.1 I msg) ∧
      W'.log.Started (r, j) 2 (.sign (requestAt κ.table.pk r t x.1 I msg)) := by
    obtain ⟨⟨live, run, _, _, ⟨_, _, s⟩, ⟨_, o, _, ev, note⟩, second, third⟩, _, _, s'⟩ := done j mj
    obtain ⟨_, _, s, -⟩ := (tied.up _ _ _ _ _ s).2 honest
    obtain ⟨_, _, s', -⟩ := (tied.up _ _ _ _ _ s').2 honest
    obtain ⟨_, _, second, e⟩ := (tied.up _ _ _ _ _ second).2 honest
    obtain rfl := e nofun
    obtain ⟨_, _, third, e⟩ := (tied.up _ _ _ _ _ third).2 honest
    obtain rfl := e nofun
    obtain ⟨rfl, up⟩ := tied.up _ _ _ _ _ ev
    obtain ⟨_, _, ev, e⟩ := up honest
    obtain ⟨_, _, rfl⟩ : ∃ k k', o = Output.openers y.1 k k' := by
      cases o <;> simp [Graupel.notes] at note
      exact ⟨_, _, by rw [note]⟩
    obtain rfl := e nofun
    exact ⟨⟨live, run + 1, _, _, ⟨_, _, s⟩, ⟨_, _, _, ev, List.mem_singleton_self _⟩, second, third⟩, _, _, s'⟩
  show Sure g ((model F).forged 4 (new l'') ⟨⟨κ.table.pk, committee 0⟩, msg, (forged 0 0 (inner g) κ.table.pk msg).sig⟩ W') Not
  refine sure_bind.2 (sure_all _ fun _ => sure_pure.2 fun ⟨_, u⟩ => ?_)
  obtain ⟨done, did, u⟩ : ∃ done, (∀ j ∈ t.signers, (r, j) ∉ C → done (r, j) (requestAt κ.table.pk r t x.1 I msg)) ∧ (model F).New W'.log done true 4
      ⟨⟨κ.table.pk, committee 0⟩, msg, (forged 0 0 (inner g) κ.table.pk msg).sig⟩ := by
    rcases rule with rfl | ⟨right, rfl, rfl⟩
    · exact ⟨_, fun j mj honest => (ended j mj honest).1, u y⟩
    · obtain ⟨z, got⟩ := got right rfl meets
      exact ⟨_, fun j mj honest => ⟨(ended j mj honest).1, 2, (ended j mj honest).2, tied.record _ (got j mj) honest⟩, u y z⟩
  have honest (k c) : (model F).Honest W'.log k c ↔ c ∉ C := by simp [Model.Honest, Log.Party, scheme, model, ← tied.corrupt]
  refine u _ (line W' tied.grow) ⟨requestAt κ.table.pk r t x.1 I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card_of_injOn (Prod.mk r) (fun j mj => mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, good j mj⟩,
      (Classical.em ((r, j) ∈ C)).symm.imp (did j mj) fun bad u => (honest ..).1 u bad⟩)) fun _ _ _ _ e => congrArg Prod.snd e), fun c m' u => ?_, ?_⟩
  · obtain ⟨j, mj, rfl⟩ := mem_image.1 m'
    exact did j mj ((honest ..).1 u)
  · rintro - c' - ⟨y', i, rfl, run, s, -⟩
    obtain ⟨j, mj, rfl⟩ := tied.down _ _ _ s
    exact ⟨mem_image_of_mem _ mj, nofun⟩

/-! ## The calls before the challenge -/
section
variable {K : Oracles → Prop}
def Asking (K : Oracles → Prop) : Ask E L kem.CT → Prop | .oracle z => K z | _ => True
def Calling (K : Oracles → Prop) : Move (scheme F) → Prop
  | .oracle z => K z | .step _ run x => ∀ c : Core E L, Only (Asking (kem := kem) K) (c.step run x) | _ => True
theorem only_core {c : Core E L} {run} {x : Given' L kem} (h : Only (Asking (kem := kem) K) (c.step run x)) (ek i ρ) : Only K ((c.step run x).serve (answer F ek i) ρ) :=
  only_serve (by rintro (_ | _ | _) _ u; exacts [⟨u, fun _ => trivial⟩, trivial, trivial]) h _
theorem only_hosted {p : Player F α} (h : Only (Calling K) p) (s) : Only K (p.serve (host F) s) := by
  refine only_serve (fun x s u => Only.bind (p := (model F).answer x s.1) ?_ fun _ => by exact trivial) h s
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨u, fun _ => trivial⟩
  · rw [Model.answer]
    split_ifs
    swap; · trivial
    refine Only.bind (fun _ => trivial) fun _ => Only.bind (only_serve (K' := fun | .inl z => K z | .inr _ => True) ?_
      (only_via (fun _ => only_call) (Only.bind (only_core (u _) ..) fun _ => by exact trivial)) _) fun _ => trivial
    rintro (_ | e) _ u
    exacts [⟨u, fun _ => trivial⟩, e.elim]
  exacts [trivial, x.elim]
theorem calling_own (i run x) (m : (scheme F).State) (u : Calling K (.step (S := scheme F) i run x)) : Only (Calling K)
    (((m.1.step run x).serve (answer F m.2.2 m.1.seat.2) m.2.1).via fun z => call (Move.oracle (S := scheme F) z) : Player F _) :=
  only_via (fun _ => only_call) (only_core (u _) ..)
theorem asking_sign {P : Call E → Prop} (ora : ∀ z, P (.oracle z) → K (.inl z)) {c : Core E L} {run} {x : Given' L kem} {y}
    (act : action c x = none ∨ action c x = some (.sign y)) (h : ∀ s, Luck.Some.Only P (step s run y)) :
    Only (Asking (kem := kem) K) (c.step run x) := by
  rcases act with e | e <;> simp only [Core.step, e]
  · trivial
  cases c.held
  · trivial
  refine Only.bind (only_via ?_ (Builds.Value.Plain.tie (h _))) fun _ => trivial
  rintro (_ | _ | _) u
  exacts [only_call (ora _ u), only_call trivial, only_call trivial]
attribute [local irreducible] each in
theorem calling_reaching (other : ∀ z, K (.inr z)) (table loc) : Only (Calling K) (reaching F C S r table loc) := by
  have cond {γ : Type} {c : Prop} {_ : Decidable c} {a b : Steps E L kem.CT γ} (h : Only (Asking K) a) (h' : Only (Asking K) b) :
      Only (Asking (kem := kem) K) (ite c a b) := by split_ifs <;> assumption
  refine only_reaching (fun i table c => ?_) (fun i x c => ?_) (fun m _ x u => only_via (fun _ => only_call)
    (Only.bind (only_core (u _) ..) fun _ => by exact trivial)) ..
  · simp only [Core.step, order, action]
    split_ifs
    swap; · trivial
    dsimp only
    split_ifs
    swap; · trivial
    cases c.role _
    · trivial
    refine Only.bind ?_ fun _ => trivial
    unfold greet Reshare.whenever
    exact fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => (only_each fun _ => cond (by exact ⟨trivial, fun _ => trivial⟩) (by exact trivial)).bind fun _ => trivial⟩⟩
  · refine Only.bind ?_ fun _ => trivial
    unfold advance Role.tags Role.heard Reshare.whenever
    dsimp only
    split
    all_goals repeat' first
      | with_reducible refine cond ?_ ?_
      | exact only_call trivial
      | exact only_call (other _)
      | with_reducible refine only_each fun _ => ?_
      | refine Only.bind ?_ fun _ => ?_
      | exact trivial
      | split
      | (unfold Option.elim; split)
theorem only_rounds {F : Primitives E} {T N : ℕ} {c₀ : Move (Graupel.scheme F T N) → Prop} {run x} (h : ∀ j, c₀ (.step j run x)) (M : List Party) :
    Only c₀ (Graupel.Control.round F T N run x M) := by
  induction M with
  | nil => trivial
  | cons j M ih => exact ⟨h j, fun _ => ih.bind fun _ => trivial⟩
end
/-- The point is no point of H and names no streams. -/
def Early : Oracles → Prop | .inl z => Soon z | .inr _ => True
theorem calling_first (own) : Only (Calling Early)
    ((Graupel.Control.round F.base _ _ 0 (.inl (.other (.inl t))) t.signers.toList).serve (playing F C r) own) :=
  only_played (only_rounds (c₀ := fun m => ∃ j, m = .step j 0 (.inl (.other (.inl t)))) (fun j => ⟨j, rfl⟩) _) (by rintro _ ⟨_, ⟨⟩⟩)
    (by rintro _ _ _ ⟨_, ⟨⟩⟩ c; exact asking_sign (fun _ => id) (.inr rfl) fun s => soon_start s _) calling_own _
theorem calling_rest (y own) : Only (Calling fun z => ∀ x, z ≠ .inl (.H x)) ((prepRest F.base _ _ t y).serve (playing F C r) own) := by
  refine only_played (c₀ := fun m => ∃ j y, m = .step j 0 (.inr y) ∧ Builds.Value.Before False y) ?_ (by rintro _ ⟨_, _, ⟨⟩, -⟩) ?_ calling_own _
  · unfold prepRest
    iterate 3 refine Only.bind (only_rounds (fun j => ⟨j, _, rfl, by exact trivial⟩) _) fun _ => ?_
    trivial
  rintro _ _ _ ⟨_, y, ⟨⟩, early⟩ c
  refine asking_sign (P := Builds.Value.Plain False) (y := y) (by rintro _ u _ ⟨⟩; exact u) ?_ fun s => Builds.Value.plain_step _ _ _ early
  cases y <;> first | exact .inl rfl | exact .inr rfl
theorem fixed_inl (p : Prog Oracle Oracle.Ans α) : fixed g (p.via fun z => call (Sum.inl z)) = fixed (inner g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem lazy_inl (p : Prog Oracle Oracle.Ans α) (T : Tab Oracles.Ans) :
    lazy Oracles.dist (p.via fun z => call (Sum.inl z)) T = lazy Oracle.dist p fun z => T (.inl z) := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy Oracles.dist (.ask (Sum.inl z) fun v => (k v).via fun z => call (Sum.inl z)) T = _
    cases e : T (.inl z) with
    | some v => rw [lazy_ask_some _ e, lazy_ask_some _ (T := fun z => T (.inl z)) e]; exact ih v T
    | none =>
      rw [lazy_ask_none _ e, lazy_ask_none _ (T := fun z => T (.inl z)) e]
      refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun z' => ?_)))
      by_cases u : z' = z
      · subst u; simp
      · simp [u]

/-! ## The chance of an accepted attempt -/
theorem fixed_both {p : Prog Oracles Oracles.Ans α} {f : α → Prog Oracles Oracles.Ans Bool} {f' : α → Prog Oracles Oracles.Ans Prop}
    (h : Sure g p fun x => fixed g (f x) true ≤ fixed g (f' x) True) : fixed g (p >>= f) true ≤ fixed g (p >>= f') True := by
  rw [fixed_then, fixed_bind]
  exact (avg_le_avg (sure_support h)).trans_eq (PMF.bind_apply ..).symm
variable (κ r t) in
/-- A sharing that the signers stand for, if there is one. -/
def standing (W : Conf F) : Dealt := @epsilon _ ⟨⟨κ.table, 0, 0, 0⟩⟩ (Stands κ r t W)
variable (F C S r t msg a) in
/-- The run up to the batch, with the streams of one block drawn early, and the calls that pick the challenge. -/
def short : Prog Oracles Oracles.Ans Bool := dealtThen fun k κ a₀ =>
  (reaching F C S r κ.table fun s => (shown C (start F C k κ a₀).state s).getD (dflt F κ.table)).serve (host F) (start F C k κ a₀, []) >>= fun x =>
  ((Graupel.Control.round F.base _ _ 0 (.inl (.other (.inl t))) t.signers.toList).serve (playing F C r) (x.1, [])).serve (host F) x.2 >>= fun y =>
  (blockName F.base (L.t r) (L.n r) (standing κ r t (joint C x.2.1 x.1)) t (fun j => stringAt ((signersAt F r (joint C y.2.1 y.1.2.1)).state j))
    ⟨a.val / 7, by omega⟩).via (fun z => call (Sum.inl z)) >>= fun id => call (Sum.inl (Oracle.streams id)) >>= fun s =>
  ((prepRest F.base _ _ t y.1.1).serve (playing F C r) y.1.2).serve (host F) y.2 >>= fun z =>
  (probe msg a true κ s (roundedAt F.base t (signersAt F r (joint C z.2.1 z.1.2.1)).state z.1.1.1)).via fun z => call (Sum.inl z)
theorem short_low : avg keyGenDist (fun κ => avg (unif Streams) fun s => meets κ.s κ.Γ a.position true (residues (seedOf κ.sk) s)) ≤
    lazy Oracles.dist (short F C S r t msg a) (fun _ => none) true + (slip + (slip + 0)) + 1 / 2 ^ 370 := by
  refine (apart_often fun κ => avg_le_one' _ fun _ => meets_le ..).trans (add_le_add_left ?_ _)
  have law : lazy Oracles.dist dealer (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist
    Oracles.dist Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
  have inl {β : Type} {p : Prog Oracle Oracle.Ans β} (h : Only Soon p) : Only Early (p.via fun z => call (Sum.inl z) : Prog Oracles Oracles.Ans β) :=
    only_via (fun _ => only_call) h
  unfold short dealtThen
  refine low_any _ (K := fun _ => False) (only_via (fun e _ => e.elim) (only_all _)) fun k T₀ h₀ => ?_
  obtain rfl : T₀ = fun _ => none := funext fun z => h₀ z id
  rw [← law]
  refine low_mean Oracles.dist fun x m => ?_
  split_ifs with apart
  swap; · exact zero_le
  have draw : Only Early (sample (unif (Fin (L.t 0 - 1) → RQ)) : Prog Oracles Oracles.Ans _) := fun _ => trivial
  have other (z) : Early (.inr z) := trivial
  with_reducible refine low_any _ draw fun a₀ T₁ h₁ => ?_
  with_reducible refine low_any _ (only_hosted (calling_reaching other ..) _) fun _ T₂ h₂ => ?_
  with_reducible refine low_any _ (only_hosted (calling_first _) _) fun y T₃ h₃ => low_any _ (inl (only_name ..)) fun id T₄ h₄ => ?_
  have new (z) (late : ¬ Early z) : T₄ z = none := by
    rw [h₄ _ late, h₃ _ late, h₂ _ late, h₁ _ late]
    exact only_path _ (inl only_keys) _ x m _ late
  have streams : Draws Oracles.dist (call (Sum.inl (Oracle.streams id))) (· = .inl (.streams id)) (unif Streams) := draws_call _
  unfold Draws at streams
  with_reducible refine streams T₄ ?_ _ _ _ fun s T₅ h₅ => ?_
  · exact fun z e => new z (e ▸ not_false)
  with_reducible refine low_any _ (only_hosted (calling_rest ..) _) fun z T₆ h₆ => ?_
  rw [lazy_inl]
  refine probe_low _ _ _ _ _ _ apart fun x => ?_
  rw [h₆ _ fun u => u x rfl, h₅ (.inl (.H x)) nofun]
  exact new _ not_false
variable (F C S r t I msg) in
def signedRun (lie : Fin P4 → Fin P4) (new : List (Entry L) → Log (scheme F) → Forgery (types L kem.EK) → Prop) (k : Rings L kem) (κ : Keys)
    (a₀ : Fin (L.t 0 - 1) → RQ) : Prog Oracles Oracles.Ans Prop :=
  (reaching F C S r κ.table fun s => (shown C (start F C k κ a₀).state s).getD (dflt F κ.table)).serve (host F) (start F C k κ a₀, []) >>= fun x =>
  ((Graupel.Control.round F.base _ _ 0 (.inl (.other (.inl t))) t.signers.toList).serve (playing F C r) (x.1, [])).serve (host F) x.2 >>= fun y =>
  ((prepRest F.base _ _ t y.1.1).serve (playing F C r) y.1.2).serve (host F) y.2 >>= fun z =>
  ((reported F.base _ _ 1 lie κ.table.pk t z.1.1 I msg).serve (playing F C r) z.1.2).serve (host F) z.2 >>= fun z => verdictOn F msg new κ z.2
theorem signed_eq (lie new) : (dealtThen fun k κ a => (signedAt F C S r t I msg lie ((κ.table, k.1), shown C (start F C k κ a).state)).serve (host F)
    (start F C k κ a, []) >>= fun y => (model F).forged 4 (new y.2.2) y.1 y.2.1) = dealtThen (signedRun F C S r t I msg lie new) := by
  have split (pk b) : reported F.base (L.t r) (L.n r) 1 lie pk t b I msg = session F.base _ _ 1 pk t b I msg >>= fun x =>
      Graupel.Control.round F.base _ _ 1 (.inr (.values fun a => (x.values a).map lie)) t.signers.toList :=
    Eq.symm (Law.bind_assoc (Reuse.openRun F.base _ _ step 1 pk t t.signers b.1 b.2 I msg) ..)
  unfold signedRun verdictOn
  simp only [signedAt_eq, first_session, prepare_eq, split, played_then, Text.serve_then, LawfulMonad.bind_assoc]
theorem late_eq (A : Adversary F) : forge F .answered C A = (Env.random Oracles.dist).Pr (dealtThen fun k κ a =>
    (A ((κ.table, k.1), shown C (start F C k κ a).state)).serve (host F) (start F C k κ a, []) >>= fun y =>
      (model F).forged 4 (Unsigned F .answered) y.1 y.2.1) := by
  have drop {β : Type} (p : Player F β) (w l) : p.serve (model F).answer w = (fun r => (r.1, r.2.1)) <$> p.serve (host F) (w, l) := by
    induction p generalizing w l with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b w l)
    | ask x k ih =>
      refine Eq.symm ((_root_.map_bind (m := Prog _ _) ..).trans ((bind_map_left (m := Prog _ _) ..).trans ?_))
      exact congrArg _ (funext fun r => (ih r.1 r.2 _).symm)
  rw [forge, Model.adv, game_eq]
  unfold rest dealtThen
  simp only [drop (l := []), bind_map_left]
  rfl
theorem same_blocks {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {D : Dealt} {u u' : Party → Seed} (h : ∀ j ∈ t.signers, u j = u' j) :
    Live.blocksOf g E D.table t (tidOf F D t) (Luck.Tie.listOf F T N g D t u) (openersOf F T N D t u) =
      Live.blocksOf g E D.table t (tidOf F D t) (Luck.Tie.listOf F T N g D t u') (openersOf F T N D t u') := by
  congr 1 <;> funext j
  · unfold Luck.Tie.listOf commitOf openerOf; split_ifs with m; exacts [by rw [h j m], rfl]
  · unfold openersOf openerOf; split_ifs with m; exacts [by rw [h j m], rfl]
theorem seldom {R lie new} {δ : ℝ} (rule : Either R lie new) (fits : Fits C) (tol : Tolerated C r) (h : Signing C S r t I) (opened : Opened kem)
    (three : (Env.random Oracles.dist).Pr ((rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ =>
      pure (¬ (R → Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below))) ≤ δ) (alike : R → E.Alike) (passes : ∀ b, E.passes b) :
    (Env.random Oracles.dist).Pr (dealtThen (signedRun F C S r t I msg lie new)) ≤ 1 - (0.19 - (δ + 2 ^ (-1248 : ℝ))) := by
  obtain ⟨a, m⟩ := h.2.2.2.2.1
  have has := h.2.2.2.2.2 a m
  have many := h.2.1
  have few : #(∅ : Finset Party) < L.t r := by simpa using (fits.2 r).1
  have fine j (mj : j ∈ t.signers) : j.val < L.n r ∧ j ∉ (∅ : Finset Party) := ⟨h.2.2.2.1 j mj, notMem_empty _⟩
  let inexact (κ : Keys) : Prop := ¬ (R → Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below)
  let after (B : Keys → Prop) : Prog Oracles Oracles.Ans Prop := (rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ => pure (B κ)
  obtain ⟨run, eq⟩ : ∃ run, run = signedRun F C S r t I msg lie new := ⟨_, rfl⟩
  let either := dealtThen fun k κ a₀ => (fun x => ¬ x ∨ inexact κ ∨ ¬ Short κ) <$> run k κ a₀
  have up : lazy Oracles.dist (short F C S r t msg a) (fun _ => none) true ≤ lazy Oracles.dist either (fun _ => none) True := by
    refine (Text.lazy_of_fixed (p' := (fun x => decide x) <$> either) _ fun g => ?_).trans_eq (by rw [lazy_map, decided])
    rw [Hop.fixed_map, decided]
    unfold short
    refine fixed_both ((sure_rings opened).mono fun k matched => fixed_both (sure_all _ fun κ => fixed_both (sure_all _ fun a₀ => ?_)))
    by_cases bad : inexact κ ∨ ¬ Short κ
    · exact (PMF.coe_le_one ..).trans_eq (fixed_one (sure_map.2 (sure_all _ fun _ => .inr bad))).symm
    obtain ⟨exact, short⟩ := not_or.1 bad
    simp only [eq, signedRun, _root_.map_bind]
    refine fixed_both ((sure_reached fits tol h matched (not_not.1 short)).mono fun x reached => ?_)
    have stands : Stands κ r t (joint C x.2.1 x.1) (standing κ r t (joint C x.2.1 x.1)) := epsilon_spec reached.stands
    have tied := reached.tied (l' := x.2.2) stands
    obtain ⟨hd, b, K, eD⟩ := stands.1
    rw [eD] at tied ⊢
    refine fixed_both ((noted_played (n := 128) (m := 384 + 1536) fits (tame_round (by rintro _ ⟨⟩)) tied (Graupel.Control.Plays.early
      (plays_began passes few many fine) (Builds.early_round (fun _ => by exact trivial) _))).mono ?_)
    rintro ⟨⟨y, own₁⟩, W₁, l₁⟩ ⟨v₁, _, tied, ready, rfl⟩
    dsimp only at tied ready ⊢
    rw [fixed_then, fixed_inl]
    with_reducible refine le_of_le_of_eq (avg_le_avg fun id mid => ?_) (avg_const' ..)
    have eb := sure_name _ _ has id mid
    rw [same_blocks (u' := fun j => stringAt (v₁.state j)) fun j mj => congrArg stringAt (tied.same mj)] at eb
    rw [fixed_then, show fixed g (call (Sum.inl (Oracle.streams id))) = PMF.pure (inner g (.streams id)) from rfl, avg_pure]
    have tame : Tame t.signers (prepRest F.base (L.t r) (L.n r) t y) 384 := (tame_round (by rintro _ ⟨⟩)).bind (m := 128 + (128 + 0)) fun _ =>
      (tame_round (by rintro _ ⟨⟩)).bind fun _ => (tame_round (by rintro _ ⟨⟩)).bind fun _ => trivial
    have early : Builds.Moves (Builds.Early F.base (L.t r) (L.n r)) (prepRest F.base _ _ t y) := by
      unfold prepRest
      iterate 3 refine (Builds.early_round (fun _ => by exact trivial) _).bind fun _ => ?_
      trivial
    refine fixed_both ((noted_played fits tame tied (Graupel.Control.Plays.early ready early)).mono ?_)
    rintro ⟨⟨z, own₂⟩, W₂, l₂⟩ ⟨v₂, _, tied, ⟨view, ready⟩, rfl⟩
    dsimp only at tied ready ⊢
    have rounded : roundedAt F.base t (signersAt F r (joint C W₂ own₂.1)).state z.1 = roundedAt F.base t v₂.state z.1 :=
      funext fun _ => sum_congr rfl fun j mj => by rw [tied.same mj]
    rw [fixed_inl, rounded]
    by_cases meets : Graupel.Control.Meets κ.s κ.Γ a.position true (residues (seedOf κ.sk) (inner g (.streams id)))
      (challenges (inner g) κ.table.A (Graupel.Control.digestOf (inner g) κ.table.pk msg) (roundedAt F.base t v₂.state z.1 a))
    swap; · exact (probe_no meets).trans_le zero_le
    refine (PMF.coe_le_one ..).trans_eq (fixed_one ?_).symm
    rw [← _root_.map_bind]
    exact sure_map.2 ((sure_released (n := 1152) rule fits h tied reached.line ready m eb (not_not.1 exact) alike passes meets).mono fun _ => .inl)
  have low := ((meets_dealt a.position true).trans (add_le_add_left (short_low.trans (add_le_add_left (add_le_add_left up _) _)) _))
  have split : (Env.random Oracles.dist).Pr either ≤ (Env.random Oracles.dist).Pr (Not <$> dealtThen run) +
      (Env.random Oracles.dist).Pr (after fun κ => inexact κ ∨ ¬ Short κ) := by
    refine random_le _ fun g => ?_
    simp only [either, dealtThen, _root_.map_bind]
    refine fixed_le (sure_all _ fun k => fixed_le (sure_all _ fun κ => ?_))
    by_cases bad : inexact κ ∨ ¬ Short κ
    · rw [fixed_one (p := pure (inexact κ ∨ ¬ Short κ)) bad]; exact (PMF.coe_le_one ..).trans le_add_self
    · simp only [bad, or_false]; exact le_self_add
  have two : (Env.random Oracles.dist).Pr (after fun κ => inexact κ ∨ ¬ Short κ) ≤
      (Env.random Oracles.dist).Pr (after inexact) + (Env.random Oracles.dist).Pr (after fun κ => ¬ Short κ) := by
    refine random_le _ fun g => fixed_le (sure_all _ fun _ => fixed_le (sure_all _ fun κ => ?_))
    by_cases a : inexact κ
    · rw [fixed_one (p := pure (inexact κ)) a]; exact (PMF.coe_le_one ..).trans le_self_add
    by_cases b : Short κ
    · exact (fixed_zero (p := pure (inexact κ ∨ ¬ Short κ)) fun u => u.elim a (· b)).trans_le zero_le
    · rw [fixed_one (p := pure (¬ Short κ)) b]; exact (PMF.coe_le_one ..).trans le_add_self
  have real := real_low' (by rw [add_zero, ← two_mul]; gcongr; norm_num) (PMF.apply_ne_top _ _) low
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num [rateOf]), ← Graupel.Out.law_random] at real
  have least : (0.19 : ℝ) + 1 / 2 ^ 20 ≤ rateOf true * Builds.Value.found.toReal := by
    have := Builds.Value.found_ge
    rw [rateOf, if_pos rfl]; linarith
  rw [← eq]
  rw [pr_not] at split
  exact le_sub_comm.1 (sub_le_iff_le_add.2 ((le_sub_iff_add_le.2 least).trans (real.trans (split.trans (add_le_add_right
    (two.trans (add_le_add three (long_le E))) _)))))
theorem trueExcuses : TrueExcuses := fun E L kem F C S r t I msg fits tol ε h opened pos right alike passes => by
  rw [forge_eq, signed_eq]
  refine seldom (R := True) (.inr ⟨trivial, rfl, rfl⟩) fits tol h opened ?_ (fun _ => alike) passes
  simp only [true_imp_iff]
  exact (dealer_law _).trans_le (ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _))
    (Live.inexact_le (fits.2 r).2.1 (fits.2 r).2.2 (by simpa using (fits.2 r).1) pos right))
theorem lateExcuses : LateExcuses := fun E L kem F C S r t I msg fits tol h opened passes lie => by
  rw [late_eq, signed_eq lie fun _ => Unsigned F .answered, ← zero_add (2 ^ _ : ℝ)]
  exact seldom (R := False) (.inl rfl) fits tol h opened (chance_zero _ fun g => sure_skip fun _ => sure_skip fun _ u => u False.elim).le
    False.elim passes
theorem metSigning : MetSigning := by
  obtain ⟨E, passes, right, alike⟩ := Luck.Every.everyBlock
  let kem : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  let L : Line := ⟨1, fun r => if r = 0 then 2 else 3, fun r => if r = 0 then 3 else 5⟩
  have one : bad (L := L) {(1, 4)} 1 = {4} := by
    ext j
    simp only [bad, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, u⟩ => u.2, fun u => ⟨1, rfl, rfl, u⟩⟩
  have zero : bad (L := L) {(1, 4)} 0 = ∅ := filter_eq_empty_iff.2 fun j _ ⟨p, e, u⟩ => by
    obtain rfl : p = 0 := Fin.ext e
    exact absurd (Prod.mk.inj (mem_singleton.1 u)).1 (by decide)
  refine ⟨E, L, kem, {(1, 4)}, {0, 1}, 1, ⟨{0, 1, 4}, 0⟩, {0}, right, alike, passes, fun _ _ _ => rfl, ⟨⟨fun _ => 0, fun _ x => match x with
    | .base x => (Live.silentPrimitives E).prf 0 x
    | .pair .. | .tag _ | .point .. | .capsule .. | .coinKey .. | .stored .. | .draw _ _ .nonce _ | .draw _ _ .blinds _
    | .draw _ _ .bytes _ => 0⟩⟩, by decide, ⟨by rw [zero]; decide, fun r => ?_⟩, ?_,
    ⟨fun _ => ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, singleton_nonempty _,
      fun a m => mem_singleton.1 m ▸ (by decide : 0 < 7 * (0 + 1))⟩, 4, by decide, mem_singleton_self _⟩
  · simp only [L]; split_ifs <;> omega
  · show #{j ∈ bad (L := L) {(1, 4)} 1 | _} < _
    rw [one]; decide
theorem releaseControls : ReleaseControls := ⟨rejectedCounts, falseCounts, trueExcuses, lateExcuses, metSigning⟩
end Graupel.Reshare.Control
