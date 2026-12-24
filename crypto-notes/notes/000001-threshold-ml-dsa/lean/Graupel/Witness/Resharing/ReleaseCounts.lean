import Graupel.Proof.Resharing.Release.Clear
import Graupel.Witness.Release.Two
import Graupel.Witness.Resharing.CountsAfter
import Graupel.Witness.Resharing.ReleaseSpec
import Graupel.Witness.Resharing.Signs
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a rejecting bit and a false value count at a true release -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_pure sure_serve_bind sure_leaves chance_one chance_zero forged
  forged_accepted Causing within_round within_asks)
open Graupel.Luck.Tie (Only only_via only_call)
open Graupel.Release (Opens padInputs)
open Graupel.Reshare.Release (Entry entries)
open Graupel.Live (firstRounds random_le fixed_one fixed_zero)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans}
  {α β : Type} {κ : Keys} {a : Fin (L.t 0 - 1) → RQ} {w : Conf F} {l : List (Entry L)} {S : Finset Party} {r : L.Place} {t : Task}
  {I : Finset Attempt} {msg : Bytes} {pub : Table × (Seat L → kem.EK)} {cmd : Command (types L kem.EK) → Prop}
attribute [local irreducible] rings

/-! ## Runs with the record -/
variable (F) in
def host (x : Move (scheme F)) (g : Conf F × List (Entry L)) : Prog Oracles Oracles.Ans (x.Reply × Conf F × List (Entry L)) :=
  (fun r => (r.1, r.2, entries F (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$> (model F).answer x g.1
variable (F C) in
/-- The set-up, and then k. -/
def dealtThen (k : Rings L kem → Keys → (Fin (L.t 0 - 1) → RQ) → Prog Oracles Oracles.Ans α) : Prog Oracles Oracles.Ans α :=
  (rings L kem).via (·.elim) >>= fun ρ => dealer >>= fun κ => sample (unif _) >>= k ρ κ
theorem forge_eq (A : Adversary F) : Release.forge F C A = (Env.random Oracles.dist).Pr (dealtThen fun k κ a =>
    (A ((κ.table, k.1), shown C (start F C k κ a).state)).serve (host F) (start F C k κ a, []) >>= fun r =>
      (model F).forged 4 (Release.Unsigned F r.2.2) r.1 r.2.1) := by
  have e : (dealt L).via (fun z => call (Sum.inl z)) =
      dealer >>= fun κ => sample (unif _) >>= fun a => (pure (κ.table, shares κ a) : Prog Oracles Oracles.Ans _) := Hop.via_bind ..
  have e' : (scheme F).setup = (rings L kem).via (·.elim) >>= fun k => (dealt L).via (fun z => call (Sum.inl z)) >>= fun d =>
      pure ((d.1, k.1), fun s => (cores F k.1 d.1 d.2 s, k.2 s, k.1), ()) := rfl
  have same (f : Seat L → (scheme F).State) : shown C f = fun i => if i ∈ C then some (f i) else none :=
    funext fun i => by unfold shown; split_ifs <;> rfl
  unfold Release.forge
  simp only [same]
  rw [e', e]
  exact congrArg _ ((LawfulMonad.bind_assoc ..).trans (bind_congr fun k => (LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans
    (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => rfl)))))
theorem mem_entries {core x y e} (m : e ∈ entries F core x y) : ∃ i run vs s t rid view live b k v,
    x = .step i run (.inr (.inl (.values vs))) ∧ (core i).held = some s ∧ s.run run = .told t rid view live ∧ live b = some k ∧ vs b = some v ∧
      Opens (fun j => (core (0, j)).held.getD s) {j | j.val < L.t 0} s.secrets b k v ∧ e.1 = i := by
  unfold entries at m
  split at m
  swap; · cases m
  next i _ _ _ _ =>
  cases held : (core i).held with
  | none => rw [held] at m; cases m
  | some s =>
    rw [held] at m
    dsimp only [Option.elim] at m
    split at m
    swap; · cases m
    next told =>
    obtain ⟨b, -, m⟩ := List.mem_filterMap.1 m
    obtain ⟨k, mk, m⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨v, value, m⟩ := Option.bind_eq_some_iff.1 m
    split_ifs at m with o
    exact ⟨_, _, _, s, _, _, _, _, b, k, v, rfl, held, told, mk, value, o, congrArg (·.1) (Option.some.inj m).symm⟩
/-- The record reads each ciphertext under the dealer's opening key. -/
theorem reads_key (fits : Fits C) {core : Seat L → Core E L} (h : Release.Kept κ a core) (s m ct) : Graupel.Release.plaintext (fun j => (core (0, j)).held.getD s)
    {j | j.val < L.t 0} m ct = Graupel.Release.nearest m (coefficients (phase κ.ok ct) 0) := by
  have most := (fits.2 0).2
  rw [Graupel.Release.plaintext, Graupel.Release.phase_sum (c := a) (ok := κ.ok) (fits.2 0).1
    (Fin.card_filter_val_lt.trans (min_eq_right (most.1.trans most.2))).ge fun j _ => by
      obtain ⟨st, e, rest⟩ := h.2 j; rw [show (core (0, j)).held = some st from e]; exact rest]
variable (C pub cmd κ a) in
def Steady (w : Conf F) : Prop := (∃ n, Shape pub C n cmd w.log) ∧ Release.Kept κ a fun s => (w.state s).1
theorem steady_start (k) : Steady C κ a (κ.table, k.1) cmd (start F C k κ a) := by
  refine ⟨⟨0, (shape_start k κ a).more le_rfl fun _ u => u.elim⟩, fun s => ⟨rfl, fun st m => ?_⟩,
    fun j => ⟨_, by simp only [start, cores]; exact if_pos trivial, rfl, rfl⟩⟩
  simp only [start, cores] at m
  split_ifs at m <;> cases m
  exact ⟨rfl, rfl, fun _ => trivial, nofun⟩
theorem Steady.move (h : Steady C κ a pub cmd w) {x} (ok : ∀ i run c, x = .step i run (.inl c) → cmd c) :
    Sure g ((model F).answer x w) fun y => Steady C κ a pub cmd y.2 := by
  refine Sure.and ?_ (sure_leaves (Release.stays F x w h.2))
  obtain ⟨n, sh⟩ := h.1
  cases x with
  | oracle z => exact ⟨n, sh⟩
  | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨n, sh⟩)
  | ideal _ x => exact x.elim
  | step i run x =>
    refine (answer_log w i run x).mono fun y e => ?_
    rcases e with e | ⟨o, m, e⟩ <;> rw [e]
    exacts [⟨n, sh⟩, ⟨n + 1, sh.pub, Nat.succ_le_succ sh.short, fun j => corrupt_add.trans (sh.corrupt j),
      fun _ _ c u => (started_add u).elim (sh.started _ _ _) fun e => ok i run c (by rw [e.2])⟩]
theorem noted_moves {c : Move (scheme F) → Prop} {K : Entry L → Prop} (ok : ∀ i run x, c (.step i run (.inl x)) → cmd x)
    (new : ∀ (w : Conf F) x y, c x → Release.Kept κ a (fun s => (w.state s).1) → ∀ e ∈ entries F (fun s => (w.state s).1) x y, K e)
    {p : Player F α} (moves : Only c p) (h : Steady C κ a pub cmd w) (old : ∀ e ∈ l, K e) :
    Sure g (p.serve (host F) (w, l)) fun y => Steady C κ a pub cmd y.2.1 ∧ ∀ e ∈ y.2.2, K e := by
  induction p generalizing w l with
  | ret => exact ⟨h, old⟩
  | draw q k ih => exact fun b _ => ih b (moves b) h old
  | ask x k ih => exact sure_bind.2 (sure_map.2 ((h.move fun i run c e => ok i run c (e ▸ moves.1)).mono fun y u =>
      ih y.1 (moves.2 _) u fun e m => (List.mem_append.1 m).elim (new w x y.1 moves.1 h.2 e) (old e)))
variable (r t) in
/-- Moves go to committee r, and requests to sign name the signers of t there. -/
def Ordered (c : Command (types L kem.EK)) : Prop :=
  (∀ h new aux, c = .reshare h new aux → new = committee r) ∧ ∀ q, c = .sign q → q.signers = t.signers.image (r, ·)
theorem sure_counts (fits : Fits C) (tol : Tolerated C r) (h : Steady C κ a pub (Ordered r t) w) (opens : ∃ s, Graupel.Control.Opens pub.1.pk s)
    (left : l = [] ∨ ∃ j ∈ t.signers, (r, j) ∉ C ∧ ∀ e ∈ l, e.1 ≠ (r, j)) :
    Sure g ((breaker F pub.1.pk msg).serve (host F) (w, l) >>= fun y => (model F).forged 4 (Release.Unsigned F y.2.2) y.1 y.2.1) id := by
  obtain ⟨n, sh⟩ := h.1
  have listed {key h} (l : (model F).Reach w.log true ⟨key, committee 0⟩ h) : ∃ p : L.Place, h = ⟨key, committee p⟩ ∧ Tolerated C p := by
    induction l with
    | first => exact ⟨0, rfl, (card_filter_le ..).trans_lt fits.1⟩
    | next _ s ih =>
      obtain ⟨p, rfl, t⟩ := ih
      obtain ⟨aux, s⟩ := s
      obtain ⟨c, i, -, run, s⟩ := one_of sh t s
      exact ⟨r, congrArg _ ((sh.started _ _ _ s).1 _ _ _ rfl), tol⟩
  have reach {key h} (l : (model F).Line w.log true ⟨key, committee 0⟩ h) : (model F).Reach w.log true ⟨key, committee 0⟩ h := by
    induction l with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  have valid : Sure g ((model F).valid w.log 4 ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (inner g) pub.1.pk msg).sig⟩) id :=
    ⟨forged_accepted (T := 0) (N := 0) (g := inner g) (msg := msg) opens, .inl (sh.pub ▸ rfl),
      fun k l => by obtain ⟨p, rfl, t⟩ := listed l; exact few sh _ t⟩
  show Sure g ((model F).forged 4 (Release.Unsigned F l) ⟨⟨pub.1.pk, committee 0⟩, msg, (forged 0 0 (inner g) pub.1.pk msg).sig⟩ w) id
  refine valid.bind fun _ v => ⟨v, fun y z h line => ?_⟩
  obtain ⟨p, rfl, t⟩ := listed (reach line)
  rintro ⟨q, -, enough, all, -⟩
  obtain ⟨_, -, _, s, m⟩ := one_of sh t enough
  rcases left with rfl | ⟨j, mj, honest, none⟩
  · cases m
  obtain ⟨-, _, -, e⟩ := all (r, j) ((sh.started _ _ _ s).2 q rfl ▸ mem_image_of_mem _ mj) ((honest_iff sh ..).2 honest)
  exact none _ e rfl

/-! ## The moves of the adversary -/
variable (r t) in
/-- The move gives an ordered command, and if P holds it reports no value. -/
def Asks (P : Prop) (x : Move (scheme F)) : Prop :=
  (∀ i run c, x = .step i run (.inl c) → Ordered r t c) ∧ (P → ∀ i run v, x ≠ .step i run (.inr (.inl (.values v))))
variable (F C S r) in
def reaching (table : Table) (loc : Seat L → (scheme F).State) : Player F (Seat L → (scheme F).State) :=
  if r = 0 then pure loc else movingL F C table S r 0 loc
theorem only_all {Z : Type} {V : Z → Type} (p : Prog Z V α) : Only (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem only_reaching {c : Move (scheme F) → Prop} (order : ∀ i table, c (.step i 0 (.inl (order F table S r))))
    (msg : ∀ i x, c (.step i 0 (.inr (.inr x)))) (own : ∀ m i x, c (.step i 0 x) → Only c (localStep m x)) (table loc) : Only c (reaching F C S r table loc) := by
  have round {q x} (h : ∀ k, c (.step (q.seat k) 0 (x k))) (loc l) : Only c (roundL F C q x loc l) := by
    induction l generalizing loc with
    | nil => trivial
    | cons k l ih =>
      rw [roundL]
      split_ifs
      exacts [(own _ _ _ (h k)).bind fun _ => (ih _).bind fun _ => trivial, ⟨h k, fun _ => (ih _).bind fun _ => trivial⟩]
  unfold reaching
  split_ifs; · trivial
  unfold movingL
  refine (round (fun _ => order ..) ..).bind fun _ => ?_
  iterate 6 refine Only.bind (round (fun _ => msg ..) ..) fun _ => ?_
  trivial
theorem only_serve {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {K : Z → Prop} {K' : Z' → Prop} {p : Prog Z' V' α}
    {h : (z : Z') → σ → Prog Z V (V' z × σ)} (hr : ∀ z s, K' z → Only K (h z s)) (hp : Only K' p) (s) : Only K (p.serve h s) := by
  induction p generalizing s with
  | ret => trivial
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask z k ih => exact (hr z s hp.1).bind fun v => ih _ (hp.2 _) _
theorem only_played {c : Move (scheme F) → Prop} {c₀} {p : Graupel.Control.Player F.base (L.t r) (L.n r) α} (h : Only c₀ p)
    (ora : ∀ z, c₀ (.oracle z) → c (.oracle (.inl z))) (step : ∀ j run x, c₀ (.step j run x) → c (.step (r, j) (run + 1) (raised r x)))
    (own : ∀ i run x (m : (scheme F).State), c (.step i run x) → Only c (((m.1.step run x).serve (answer F m.2.2 m.1.seat.2) m.2.1).via
      fun z => call (Move.oracle (S := scheme F) z) : Player F _)) (s) : Only c (p.serve (playing F C r) s) := by
  refine only_serve (fun x s u => ?_) h s
  rcases x with z | ⟨j, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨ora z u, fun _ => trivial⟩
  · rw [playing]
    split_ifs
    exacts [trivial, (own _ _ _ _ (step j run x u)).bind fun _ => trivial, (own _ _ _ _ (step j run x u)).bind fun _ => trivial,
      ⟨step j run x u, fun _ => trivial⟩]
  exacts [trivial, x.elim]
theorem only_does {Q : Type} {R : Q → Type} {c : Q → Prop} {p : Prog Q R α} (h : LastMessage.Does (fun _ _ => True) c (fun _ => True) p) : Only c p := by
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun _ => ih _ (h.2 _ trivial)⟩
theorem asks_reaching (P table loc) : Only (Asks r t P) (reaching F C S r table loc) := only_reaching
  (fun _ _ => ⟨by rintro _ _ _ ⟨⟩; exact ⟨by rintro _ _ _ ⟨⟩; rfl, nofun⟩, fun _ => nofun⟩) (fun _ _ => ⟨nofun, fun _ => nofun⟩)
  (fun _ _ _ _ => only_via (K' := fun _ => True) (fun _ _ => only_call ⟨nofun, fun _ => nofun⟩) (only_all _)) ..
variable (t) in
def Named {F : Primitives E} {T N : ℕ} (P : Prop) : Event (Graupel.scheme F T N) → Prop
  | .step _ _ (.inr (.values _)) .. => ¬ P | .step _ _ (.inl (.sign q)) .. => q.signers = t.signers | _ => True
theorem asks_played {P} {p : Graupel.Control.Player F.base (L.t r) (L.n r) α} (h : Causing (Named t P) p) (s) :
    Only (Asks r t P) (p.serve (playing F C r) s) := by
  refine only_played (only_does h) (fun _ _ => ⟨nofun, fun _ => nofun⟩) (fun j run x u => ⟨fun _ _ c e => ?_, fun yes _ _ v e => ?_⟩)
    (fun _ _ _ _ _ => only_via (K' := fun _ => True) (fun _ _ => only_call ⟨nofun, fun _ => nofun⟩) (only_all _)) s
  · have e := (Move.step.inj e).2.2
    rcases x with (_ | _ | q | _ | _) | _ <;> cases e <;> refine ⟨nofun, ?_⟩
    all_goals rintro _ ⟨⟩
    exact congrArg (Finset.image _) (show q.signers = t.signers from u Output.refused [])
  · have e := (Move.step.inj e).2.2
    rcases x with (_ | _ | q | _ | _) | _ <;> cases e
    exact u Output.refused [] yes
theorem named_first {F : Primitives E} {T N : ℕ} (P pk) : Causing (Named t P) (firstRounds F T N pk t I msg) := by
  have round {run x} (h : ∀ j o n, Named (F := F) (T := T) (N := N) t P (.step j run x o n) := by exact fun _ _ _ => trivial) :
      Causing (Named t P) (Graupel.Control.round F T N run x t.signers.toList) := within_round _ fun j _ => h j
  unfold firstRounds Graupel.Control.requested Graupel.Control.prepare
  refine LastMessage.Does.then (LastMessage.Does.then ?_ fun _ => LastMessage.Does.over (round fun _ _ _ => rfl) fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => ?_
  · refine LastMessage.Does.then ?_ fun _ => LastMessage.Does.then ?_ fun _ => LastMessage.Does.then ?_ fun _ => LastMessage.Does.then ?_ fun _ => trivial <;> exact round
  exact (within_asks _).then fun _ => (within_asks _).then fun _ => (within_asks _).then fun _ => LastMessage.Does.then round fun _ => trivial
theorem played_then (p : Graupel.Control.Player F.base (L.t r) (L.n r) α) (f : α → Graupel.Control.Player F.base (L.t r) (L.n r) β) (s) :
    (p >>= f).serve (playing F C r) s = p.serve (playing F C r) s >>= fun x => (f x.1).serve (playing F C r) x.2 := Law.serve_bind ..
theorem signedAt_eq (lie y) : signedAt F C S r t I msg lie y = (reaching F C S r y.1.1 (fun s => (y.2 s).getD (dflt F y.1.1)) >>= fun own =>
    (firstRounds F.base _ _ y.1.1.pk t I msg).serve (playing F C r) (own, [])) >>= fun x => (Graupel.Control.round F.base _ _ 1
      (.inr (.values fun b => (x.1.values b).map lie)) t.signers.toList).serve (playing F C r) x.2 >>= fun _ => breaker F y.1.1.pk msg := by
  simp only [signedAt, reaching, Graupel.Control.stopped_lie, map_eq_pure_bind, played_then, LawfulMonad.bind_assoc]
  rfl
theorem hosted_oracles {p : Prog Oracles Oracles.Ans α} {P} (h : Sure g p P) :
    Sure g ((p.via fun z => call (Move.oracle (S := scheme F) z)).serve (host F) (w, l)) fun y => P y.1 ∧ y.2 = (w, l) := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem rejectedCounts : RejectedCounts := fun E L kem F C S r t I msg fits tol y lie fixed shut => by
  rw [forge_eq]
  refine chance_one _ fun g => sure_skip fun k => sure_dealer.bind fun κ opens => sure_skip fun a => ?_
  dsimp only
  rw [signedAt_eq, ← LawfulMonad.bind_assoc, Text.serve_then, LawfulMonad.bind_assoc]
  refine (noted_moves (c := Asks r t False) (K := fun _ => False) (fun _ _ _ u => u.1 _ _ _ rfl) (fun w x _ _ kept e m => ?_)
    (((asks_reaching ..).bind fun _ => asks_played (named_first ..) _).bind fun _ => asks_played (within_round _ fun _ _ _ _ => by exact not_false) _)
    (steady_start k) fun _ m => by cases m).bind fun z ⟨h, empty⟩ => sure_counts fits tol h opens (.inl (List.eq_nil_iff_forall_not_mem.2 empty))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, o, -⟩ := mem_entries m
  have := o.2
  rw [reads_key fits kept, fixed] at this
  exact shut (by simpa only [phase, zero_mul, add_zero] using this)

/-! ## A false value -/
theorem round_shut {vs j₀ own} (fits : Fits C) (M : List Party) (nd : M.Nodup) (h : Steady C κ a pub cmd w) (none : ∀ e ∈ l, e.1 ≠ (r, j₀))
    (shut : j₀ ∈ M → ∀ s ∈ (w.state (r, j₀)).1.held, ∀ t rid view live, s.run 2 = .told t rid view live → ∀ b, ∀ k ∈ live b, ∀ v ∈ vs b,
      Graupel.Release.nearest P4 (coefficients (phase κ.ok (E.valueAt s.secrets.id s.secrets.table k.1.block (Attempt.position b) k.2.2)) 0) ≠ v.val) :
    Sure g (((Graupel.Control.round F.base _ _ 1 (.inr (.values vs)) M).serve (playing F C r) own).serve (host F) (w, l)) fun y =>
      Steady C κ a pub cmd y.2.1 ∧ ∀ e ∈ y.2.2, e.1 ≠ (r, j₀) := by
  induction M generalizing w l own with
  | nil => exact ⟨h, none⟩
  | cons j M ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have same : Sure g ((model F).answer (.step (r, j) 2 (.inr (.inl (.values vs)))) w) fun y => ∀ i, i ≠ (r, j) → y.2.state i = w.state i := by
      rw [Model.answer]
      split_ifs
      swap; · exact fun _ _ => rfl
      exact sure_skip fun _ => sure_skip fun _ => sure_pure.2 fun i ne => dif_neg ne
    show Sure g ((playing F C r (.step j 1 (.inr (.values vs))) own >>= fun y => (Graupel.Control.round F.base _ _ 1 (.inr (.values vs)) M >>=
      fun x => pure (update x j (y.1.map (·.1)))).serve (playing F C r) y.2).serve (host F) _) _
    simp only [played_then]
    rw [playing]
    by_cases bad : (r, j) ∈ C
    · rw [if_neg (not_not.2 bad), if_neg fun u => Bool.false_ne_true u.1, bind_map_left]
      refine sure_serve_bind.2 ((hosted_oracles (sure_all (P := fun _ => True) _ fun _ => trivial)).mono fun y e => ?_)
      rw [e.2]
      exact sure_serve_bind.2 (Sure.mono (ih nd h none fun m => shut (.tail _ m)) fun _ u => u)
    rw [if_pos bad]
    refine sure_bind.2 (sure_map.2 ((same.and (h.move nofun)).mono fun y ⟨same, h'⟩ => ?_))
    show Sure g (((Graupel.Control.round F.base _ _ 1 (.inr (.values vs)) M).serve (playing F C r) own >>= fun _ => _).serve (host F) (y.2, _)) _
    refine sure_serve_bind.2 (Sure.mono (ih nd h' (fun e m => (List.mem_append.1 m).elim (fun m e' => ?_) (none e)) fun m => ?_) fun _ u => u)
    · obtain ⟨i, run, vs', s, t, rid, view, live, b, k, v, x, held, told, mk, value, o, e⟩ := mem_entries m
      cases x
      obtain rfl : j = j₀ := congrArg Prod.snd (e.symm.trans e')
      exact shut (.head _) s held t rid view live told b k mk v value ((reads_key fits h.2 ..).symm.trans o.1)
    · rw [same (r, j₀) fun e => out ((show j₀ = j from congrArg Prod.snd e) ▸ m)]; exact shut (.tail _ m)
theorem pr_not (p : Prog Oracles Oracles.Ans Prop) : (Env.random Oracles.dist).Pr (Not <$> p) = 1 - (Env.random Oracles.dist).Pr p := by
  simp only [Env.Pr, Graupel.Out.law_random, lazy_map]
  generalize lazy Oracles.dist p _ = q
  have all := q.tsum_coe
  rw [tsum_fintype, Fintype.univ_Prop, sum_pair (by simp)] at all
  have e : q.map Not True = q False := (PMF.map_apply ..).trans ((tsum_eq_single False fun b ne => if_neg fun e =>
    ne (eq_false (of_eq_true e.symm))).trans (if_pos (by simp)))
  have := congrArg ENNReal.toReal all
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
  rw [e]; linarith
theorem random_most {p : Prog Oracles Oracles.Ans Prop} {b : ℝ} (pos : 0 ≤ b) (h : ∀ g, fixed g p True ≤ .ofReal b) :
    (Env.random Oracles.dist).Pr p ≤ b := by
  have := (fixes Unit Empty Unit Oracles Unit (fun _ => Unit) Oracles.Ans Oracles.dist (pure ((), ())) (fun e => e.elim)
    (fun _ _ => pure true) fun _ => pure ()).2.2 ((fun a => decide a) <$> p) (pure false) (pure false) 0 (.ofReal b)
    ENNReal.zero_ne_top ENNReal.ofReal_ne_top fun g => by rw [fixed_map, Live.decided]; exact le_add_left (h g)
  simpa [lazy_map, Live.decided, Env.Pr, Graupel.Out.law_random, lazy_pure, pos] using this
variable (F C S r t I msg) in
def opening : Prog Oracles Oracles.Ans (Keys × (Live.Record × Own F) × Conf F × List (Entry L)) := dealtThen fun k κ a =>
  (κ, ·) <$> (reaching F C S r κ.table (fun s => (shown C (start F C k κ a).state s).getD (dflt F κ.table)) >>= fun own =>
    (firstRounds F.base _ _ κ.table.pk t I msg).serve (playing F C r) (own, [])).serve (host F) (start F C k κ a, [])
variable (C r t msg) in
def lied (v' : Fin P4) (y : Keys × (Live.Record × Own F) × Conf F × List (Entry L)) : Prog Oracles Oracles.Ans Prop :=
  ((Graupel.Control.round F.base _ _ 1 (.inr (.values fun b => (y.2.1.1.values b).map fun _ => v')) t.signers.toList).serve
    (playing F C r) y.2.1.2).serve (host F) y.2.2 >>= fun z => (breaker F y.1.table.pk msg).serve (host F) z.2 >>= fun z =>
      (model F).forged 4 (Release.Unsigned F z.2.2) z.1 z.2.1
theorem lied_eq (v') : Release.forge F C (signedAt F C S r t I msg fun _ => v') =
    (Env.random Oracles.dist).Pr (opening F C S r t I msg >>= lied C r t msg v') := by
  unfold opening lied
  simp only [forge_eq, signedAt_eq, dealtThen, Text.serve_then, LawfulMonad.bind_assoc, bind_map_left]
variable (κ) in
/-- The value that a machine holds for attempt b in its last round. -/
def valueHeld (c : Core E L) (b : Attempt) : ℕ := c.held.elim 0 fun s => match s.run 2 with
  | .told _ _ _ live => (live b).elim 0 fun k => Graupel.Release.nearest P4
      (coefficients (phase κ.ok (E.valueAt s.secrets.id s.secrets.table k.1.block b.position k.2.2)) 0)
  | _ => 0
theorem valueHeld_eq {c : Core E L} {s t rid view live b k} (held : c.held = some s) (told : s.run 2 = .told t rid view live) (mk : live b = some k) :
    valueHeld κ c b = Graupel.Release.nearest P4
      (coefficients (phase κ.ok (E.valueAt s.secrets.id s.secrets.table k.1.block b.position k.2.2)) 0) := by
  rw [valueHeld, held, Option.elim_some, told]
  dsimp only
  rw [mk, Option.elim_some]
theorem sure_lied (fits : Fits C) (tol : Tolerated C r) {j₀} (m₀ : j₀ ∈ t.signers) (honest : (r, j₀) ∉ C) :
    Sure g (opening F C S r t I msg) fun y => ∃ V : Finset ℕ, #V ≤ 56 ∧ ∀ v' : Fin P4, v'.val ∉ V → Sure g (lied C r t msg v' y) id := by
  refine sure_skip fun k => sure_dealer.bind fun κ opens => sure_skip fun a => sure_map.2 ((noted_moves (c := Asks r t True) (K := fun _ => False)
    (fun _ _ _ u => u.1 _ _ _ rfl) (fun w x _ u _ e m => ?_) ((asks_reaching ..).bind fun _ => asks_played (named_first ..) _)
    (steady_start k) fun _ m => by cases m).mono ?_)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact u.2 trivial _ _ _ rfl
  rintro ⟨x, w, l⟩ ⟨h, empty⟩
  refine ⟨univ.image (valueHeld κ (w.state (r, j₀)).1), card_image_le.trans_eq (by simp), fun v' out => ?_⟩
  unfold lied
  refine Sure.bind (round_shut (j₀ := j₀) fits _ t.signers.nodup_toList h (fun e m => (empty e m).elim) ?_) fun z u => ?_
  swap; · exact sure_counts (pub := (κ.table, k.1)) fits tol u.1 opens (.inr ⟨j₀, m₀, honest, u.2⟩)
  intro _ s held _ _ _ live told b k mk v mv e
  obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 mv)
  exact out (mem_image.2 ⟨b, mem_univ _, (valueHeld_eq held told mk).trans (e.trans (congrArg Fin.val same).symm)⟩)
theorem falseCounts : FalseCounts := fun E L kem F C S r t I msg fits tol ⟨j₀, m₀, honest⟩ => by
  have eq := lied_eq (F := F) (C := C) (S := S) (r := r) (t := t) (I := I) (msg := msg)
  have key g := sure_lied (F := F) (g := g) (S := S) (I := I) (msg := msg) fits tol m₀ honest
  generalize opening F C S r t I msg = front at eq key
  generalize lied (F := F) C r t msg = lied at eq key
  have avg : (Env.random Oracles.dist).Pr (sample (unif (Fin P4)) >>= fun v' => Not <$> (front >>= lied v')) ≤ 56 / P4 := by
    refine random_most (by positivity) fun g => ?_
    have swap : fixed g (sample (unif (Fin P4)) >>= fun v' => Not <$> (front >>= lied v')) =
        fixed g (front >>= fun y => sample (unif (Fin P4)) >>= fun v' => Not <$> lied v' y) := by
      simp only [_root_.map_bind, fixed_bind, Text.fixed_sample]
      exact PMF.bind_comm ..
    rw [swap]
    refine (Builds.fixed_most (f' := fun _ => pure False) ((key g).mono fun y ⟨V, few, h⟩ => le_add_right ?_)).trans_eq
      (by rw [fixed_zero (sure_skip fun _ => id), add_zero])
    rw [fixed_bind, Text.fixed_sample, ← mean_ind_true, mean_bind]
    refine le_trans (mean_mono _ fun v' _ => ?_) (Graupel.Control.Inside.few_hits few)
    by_cases m : v'.val ∈ V
    · rw [ind_pos m]; exact mean_ind_le_one _ id
    · exact ((mean_ind_true _).trans (fixed_zero (p := Not <$> lied v' y) (sure_map.2 ((h v' m).mono fun _ u => not_not.2 u)))).trans_le zero_le
  obtain ⟨v', low⟩ := Graupel.Control.Inside.some_low fun v' : Fin P4 => (Env.random Oracles.dist).law (Not <$> (front >>= lied v')) True
  have low := (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (low.trans_eq ((congrArg (fun q : PMF Prop => q True)
    (Env.law_sample_seq ..)).trans (PMF.bind_apply ..)).symm)).trans avg
  exact ⟨v', eq v' ▸ sub_le_comm.1 ((pr_not _).ge.trans low)⟩
end Graupel.Reshare.Control
