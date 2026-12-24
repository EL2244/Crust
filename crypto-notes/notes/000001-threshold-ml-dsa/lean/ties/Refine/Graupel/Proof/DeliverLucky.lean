import Refine.Graupel.Proof.DeliverPlain
/-! # A lucky attempt gives a valid candidate whose hint leads back to w₁ -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes}

theorem valid_of {pk : PK} {s : Sig} (h : Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg s) id) : Valid g pk msg s := by
  obtain ⟨_, ⟨rfl, e⟩, -⟩ := (((plain_accepts pk s).sure g).and h).may.exists
  exact e
theorem scene_strong {s : Scene E} {ct shares} (h : s.Formed F T N) (k : s.Sound T N C)
    (key : s.κ.table.t = _root_.Common.image s.κ.table.A s.κ.s) (right : s.v' = s.value) (acc : s.Accepted) (quiet : s.Quiet F)
    (fits : s.Fits F) (pick : offsetOf g s.κ.table.A (digestOf g s.κ.table.pk msg) s.w = some (s.k, ct, s.c))
    (sent : ∀ j ∈ s.S, (shares j).1 = s.lockShare F j ∧ (shares j).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j)))
    {p : Ends} (e₁ : p.1 s.a = some (s.w, s.k, ct, s.c))
    (e₂ : p.2 s.a = some (combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares)) : Strong g msg s.κ.table.pk p := by
  refine ⟨_, _, _, e₁, e₂, valid_of (scene_accepted h k key right acc quiet fits pick sent), ?_, by convert k.good.2.2.2.2⟩
  have lock : ∑ i ∈ s.S, (shares i).1 = ∑ i ∈ s.S, s.lockShare F i := sum_congr rfl fun j m => (sent j m).1
  have sum : ∑ j ∈ s.S, ((shares j).2 - if j ∈ s.S then
      g (.zMask s.rid s.a j (Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0) = ∑ j ∈ s.S, s.responseShare F j :=
    sum_congr rfl fun j m => by rw [if_pos m, lock, lock_decodes h k quiet right acc j m, (sent j m).2, add_sub_cancel_right]
  have e : combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares =
      let z := ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) + offset s.k
      ⟨List.ofFn ct, z, hint s.κ.table.pk s.c (highPart s.κ.table.pk.A s.w s.k) z⟩ := by
    delta combined
    dsimp only
    rw [sum, response_decodes h k quiet]
  have back := hint_recovers h key (pads_cancel h ..) fits
  rw [e]
  dsimp only at back ⊢
  with_reducible exact back

variable {κ : _root_.Graupel.Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Live.Record} {w : Conf F T N}
  {view : Digest} {kept : Party → ByAttempt (Kept E)}
theorem plays_strong (h : Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (few : #C < T) (most : N ≤ 128)
    (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (exact : Proof.Two.Up.Setup.Exact (setup E T N C) κ.below)
    (alike : E.Alike) (key : κ.table.t = _root_.Common.image κ.table.A κ.s) {a} (luck : Lucky F g κ t r w a) :
    Plays g (lastRound' F T N t κ.table.pk r) w fun z => Strong g msg κ.table.pk z.1 := by
  obtain ⟨y, pick, v', value, k, α, view', live, acc, quiet, fits⟩ := luck
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have told j (m : j ∈ t.signers) : view' = view ∧ kept j a = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [show r.picks a = some y from pick] at e
    refine ⟨ev, ?_⟩
    cases u : kept j a with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain rfl := (told j₀ m₀).1
  obtain ⟨formed, p, found, values⟩ := h.scene (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made a (by_contra fun n => by rw [h.out a n] at pick; cases pick)
    have : b = E.eval κ.table α := (congrArg Kept.block (Option.some.inj ((made j₀ m₀).symm.trans (told j₀ m₀).2))).trans (live j₀ m₀).1
    exact this ▸ ok
  have sound : (sceneOf F g κ t r w a y v' k α view').Sound T N C := ⟨few, most, exact, passes, (offsetOf_spec found).1, alike⟩
  have right : v' = (sceneOf F g κ t r w a y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values alike.value))).trans (value_decodes formed sound quiet)
  obtain ⟨cmd, sh⟩ := h.shape
  rw [lastRound', lastRound, _root_.map_bind]
  refine (round_message sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl, step_responses (h.run j m) (h.alive j m)
    fun b => ?_⟩).bind ?_
  · rw [h.values b]
    by_cases n : b ∈ I
    · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
      dsimp only
      rw [made j m]; cases r.picks b <;> simp
    · simp [h.out b n]
  rintro ⟨z, w'⟩ ⟨sh', yes, -, -⟩
  dsimp only
  rw [map_eq_pure_bind]
  refine Plays.bind (plays_asks (sure_each_eq (v := fun b => (r.picks b).map fun c =>
    combined g κ.table.pk t.signers r.rid b c fun j => (responsesIn (z j) b).getD 0) fun b => ?_) w') ?_
  · cases r.picks b
    exacts [rfl, Sure.image (sure_combine ..)]
  rintro ⟨σ, _⟩ ⟨eσ, rfl⟩
  dsimp only at eσ sh' yes ⊢
  obtain ⟨b, rfl⟩ : ∃ b, b = a := ⟨a, rfl⟩
  show Strong g msg κ.table.pk (r.picks, σ)
  refine scene_strong (ct := y.2.2.1) (shares := fun j => (responsesIn (z j) b).getD 0) formed sound key right acc quiet fits found
    (fun j m => ?_) pick ((congrFun eσ b).trans (congrArg (Option.map _) pick))
  obtain ⟨_, e', e, -⟩ := yes j m
  have table : ((sceneOf F g κ t r w b y v' k α view').p j).table = κ.table := by rw [p j m]; rfl
  have id : ((sceneOf F g κ t r w b y v' k α view').p j).id = j := by rw [p j m]; rfl
  have := responseOf_eq (F := F) (g := g) (ct := y.2.2.1) table id (live j m).1 alike rfl
  rw [show z j = _ from e', show _ = _ from e]
  dsimp only [responsesIn]
  rw [(told j m).2, show r.picks b = some y from pick, show r.values b = some v' from value]
  exact this
end Refine.Graupel.Deliver
