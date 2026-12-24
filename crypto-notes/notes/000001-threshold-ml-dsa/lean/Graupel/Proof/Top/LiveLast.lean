import Graupel.Proof.Top.LiveFirst
import Graupel.Proof.Top.LiveHint
import Graupel.Proof.Top.LiveSums
open Common
/-! # Graupel: a lucky attempt gives a valid signature -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes}

/-! ## The messages of one attempt -/
theorem trailing {α β : Type} (a : α) (b : β) : (a, b).2 = b := rfl
section
variable {s : Scene E} {j : Party} {ct : Seed} (table : (s.p j).table = s.κ.table) (id : (s.p j).id = j)
  (block : (s.kept j).block = s.block)
include id in
theorem coin_eq (u view h) : coin F (s.p j) (s.kept j).string u ⟨view, s.a, h⟩ = s.coins F j u view h := by
  unfold coin Scene.coins; rw [id]
include table id block
theorem valueOf_eq (same : ∀ i, E.valueAt i = E.ctValue) :
    valueOf F (s.p j) s.S s.view s.a (s.kept j, ct, s.c) = s.valueShare F j := by
  simp only [valueOf, Scene.valueShare, Scene.ctv, table, block, coin_eq id, same]
theorem responseOf_eq (alike : E.Alike) (B : s.B = fun i => g (.lockMatrix s.rid s.a ct (lockTag i s.v'))) :
    (responseOf F g (s.p j) s.S s.rid s.view' s.a ((s.kept j, ct, s.c), s.v')).1 = s.lockShare F j ∧
    (responseOf F g (s.p j) s.S s.rid s.view' s.a ((s.kept j, ct, s.c), s.v')).2 =
      s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j)) := by
  delta responseOf Evaluator.lockInput
  rw [alike.switch, alike.value, alike.reject]
  refine ⟨(leading ..).trans ?_, (trailing ..).trans (funext fun i => ?_)⟩
  · delta Scene.lockShare Scene.unlock Scene.lockHash Scene.ct Scene.ctv
    simp only [table, block, coin_eq id, id, B]
  · show _ = s.responseShare F j i + g (.zMask s.rid s.a j (s.unlock F j)) i
    simp only [Scene.responseShare, Scene.ctv, Scene.ctz, Scene.unlock, Scene.lockHash, Scene.ct, table, coin_eq id]
    rw [coin_eq id, table, block, id]
    exact add_right_comm (G := ZMod (2 ^ 8 * q)) ..
end
variable (g) in
def combined (pk : PK) (S : Finset Party) (rid : Digest) (a : Attempt) (y : Rounded × Fin 8192 × Pick)
    (shares : Party → LockShare × ResponseShare) : Sig :=
  let masks (j : Party) : ResponseShare := if j ∈ S then g (.zMask rid a j (decodeString S j (∑ i ∈ S, (shares i).1))) else 0
  let sum := ∑ j ∈ S, ((shares j).2 - masks j)
  let z : Vec 5 Fq := (fun i => ((((sum i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) + offset y.2.1
  ⟨List.ofFn y.2.2.1, z, hint pk y.2.2.2 (highPart pk.A y.1 y.2.1) z⟩
theorem sure_combine (pk S rid a y shares) : Sure g (combine pk S rid a y shares) (· = combined g pk S rid a y shares) := by
  delta combine
  with_reducible refine Sure.next (sure_each_eq (v := fun j =>
    if j ∈ S then g (.zMask rid a j (decodeString S j (∑ i ∈ S, (shares i).1))) else 0) fun j => ?_) (sure_pure.2 ?_)
  · split_ifs
    exacts [sure_ask _, rfl]
  · delta combined
    with_reducible rfl
theorem sure_accepts {pk : PK} {σ : Sig} (h : Sure g (verify (fun x => call (Oracle.H x)) pk msg σ) id) (few : weight σ.h ≤ 55) :
    Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg σ) id := h.bind fun _ v => ⟨v, few⟩
/-- The signature that honest shares give is valid. -/
theorem scene_accepted {s : Scene E} {ct shares} (h : s.Formed F T N) (k : s.Sound T N C)
    (key : s.κ.table.t = _root_.Common.image s.κ.table.A s.κ.s) (right : s.v' = s.value) (acc : s.Accepted) (quiet : s.Quiet F) (fits : s.Fits F)
    (pick : offsetOf g s.κ.table.A (digestOf g s.κ.table.pk msg) s.w = some (s.k, ct, s.c))
    (sent : ∀ j ∈ s.S, (shares j).1 = s.lockShare F j ∧ (shares j).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j))) :
    Sure g (accepts (fun x => call (Oracle.H x)) 55 s.κ.table.pk msg (combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares))
      id := by
  obtain ⟨-, hash, ball⟩ := offsetOf_spec pick
  have lock : ∑ i ∈ s.S, (shares i).1 = ∑ i ∈ s.S, s.lockShare F i := sum_congr rfl fun j m => (sent j m).1
  have sum : ∑ j ∈ s.S, ((shares j).2 - if j ∈ s.S then
      g (.zMask s.rid s.a j (decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0) = ∑ j ∈ s.S, s.responseShare F j :=
    sum_congr rfl fun j m => by rw [if_pos m, lock, lock_decodes h k quiet right acc j m, (sent j m).2, add_sub_cancel_right]
  have e : combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares =
      let z := ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) + offset s.k
      ⟨List.ofFn ct, z, hint s.κ.table.pk s.c (highPart s.κ.table.pk.A s.w s.k) z⟩ := by
    delta combined
    dsimp only
    rw [sum, response_decodes h k quiet]
  have f := fits
  dsimp only [Scene.Fits] at f
  rw [e]
  dsimp only
  refine sure_accepts (sure_verify _ (by dsimp only; with_reducible exact f.1) ?_) (by dsimp only; with_reducible exact f.2.2)
  dsimp only
  rw [← ball, hint_recovers h key (pads_cancel h ..) fits]
  exact hash

/-! ## The last round -/
variable (F T N) in
/-- What the dealer's output fixes, for the keys κ. -/
def dealtBy (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) : Dealt :=
  ⟨κ.table, F.hash (.sharing κ.table.toPublished T N), fun i => ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, K⟩
variable (F g) in
/-- The scene of attempt a. -/
def sceneOf (κ : Keys) (t : Task) (r : Record) (w : Conf F T N) (a : Attempt) (y : Rounded × Fin 8192 × Pick) (v' : Fin P4)
    (kept : Party → Kept E) (α : Streams) (view : Digest) : Scene E :=
  ⟨κ, t.signers, fun j => State.secrets (w.state j), kept, α, r.rid, view, F.hash (.values view r.values), a, y.1, y.2.1, y.2.2.2, v',
    fun j => g (.lockMatrix r.rid a y.2.2.1 (lockTag j v'))⟩
variable (F g) in
def Lucky (κ : Keys) (t : Task) (r : Record) (w : Conf F T N) (a : Attempt) : Prop :=
  ∃ y ∈ r.picks a, ∃ v' ∈ r.values a, ∃ kept α view, let s := sceneOf F g κ t r w a y v' kept α view
    (∀ j ∈ t.signers, (kept j).block = s.block ∧
      ∃ live, State.run (w.state j) 1 = .told t r.rid view live ∧ live a = some (kept j, y.2.2)) ∧ s.Accepted ∧ s.Quiet F ∧ s.Fits F
theorem sure_lucky (κ t r) (w : Conf F T N) (a) : Sure g (lucky F T N κ t r w a) (· ↔ Lucky F g κ t r w a) := by
  unfold lucky
  split
  · rename_i wt k ct c v' e e'
    refine Sure.next (sure_each_eq fun _ => sure_ask _) (sure_pure.2 ⟨fun u => ⟨_, e, _, e', u⟩, ?_⟩)
    rintro ⟨y, m, v, m', u⟩
    cases e.symm.trans m
    cases e'.symm.trans m'
    exact u
  · rename_i no
    exact ⟨False.elim, fun ⟨⟨wt, k, ct, c⟩, m, v, m', _⟩ => no wt k ct c v m m'⟩
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F T N} {view kept}
/-- After an honest run, the scene of a live attempt is well formed, and the coordinator's values come from it. -/
theorem Told.scene (h : Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) {a y v' α} {k : Party → Kept E} (pick : r.picks a = some y)
    (hk : ∀ j ∈ t.signers, kept j a = some (k j) ∧ (k j).block = E.eval κ.table α) :
    let s := sceneOf F g κ t r w a y v' k α view
    s.Formed F T N ∧ (∀ j ∈ s.S, s.p j = dealt F T N κ a₀ K j) ∧
      offsetOf g κ.table.A (digestOf g κ.table.pk msg) s.w = some (s.k, y.2.2.1, s.c) ∧
      ((∀ i, E.valueAt i = E.ctValue) → r.values a = some (Fin.ofNat P4 (((∑ j ∈ s.S, s.valueShare F j).val + 2 ^ 7) / 2 ^ 8))) := by
  intro s
  have p j (m : j ∈ t.signers) : s.p j = dealt F T N κ a₀ K j := h.secrets j m
  have p' j (m : j ∈ t.signers) : ((dealtBy F T N κ a₀ K).state E T N j).secrets = s.p j := (h.secrets j m).symm
  have table j (m : j ∈ t.signers) : (s.p j).table = s.κ.table := by rw [p j m]; rfl
  have id j (m : j ∈ t.signers) : (s.p j).id = j := by rw [p j m]; rfl
  have inside : a ∈ I := by_contra fun n => by rw [h.out a n] at pick; cases pick
  obtain ⟨b, u, -, -, made, picks⟩ := h.made a inside
  have ek j (m : j ∈ t.signers) : s.kept j = keptOf F (s.p j) s.S (u j) s.rid s.a b :=
    Option.some.inj ((hk j m).1.symm.trans ((made j m).trans (by rw [p' j m]; rfl)))
  have eb j (m : j ∈ t.signers) : b = s.block := (congrArg Kept.block (ek j m)).symm.trans (hk j m).2
  have string j (m : j ∈ t.signers) : (s.kept j).string = u j := congrArg Kept.string (ek j m)
  have wide j (m : j ∈ t.signers) : modq (nonceShare F (s.p j) s.S (u j) s.rid s.a b).1 = s.wide F j := by
    simp only [nonceShare, Scene.wide, ← string j m, coin_eq (id j m), eb j m]
  have narrow j (m : j ∈ t.signers) : modq (nonceShare F (s.p j) s.S (u j) s.rid s.a b).2 = s.narrow F j := by
    simp only [nonceShare, Scene.narrow, ← string j m, coin_eq (id j m), eb j m]
  have y1 j (m : j ∈ t.signers) : (s.kept j).y = s.wide F j := (congrArg Kept.y (ek j m)).trans (wide j m)
  rw [pick] at picks
  obtain ⟨z, found, ey⟩ := Option.map_eq_some_iff.1 picks.symm
  have ew : ∑ j ∈ t.signers, maskedW F ((dealtBy F T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a b = s.w :=
    congrArg Prod.fst ey
  refine ⟨⟨⟨a₀, K, p⟩, many, fun j m => (good j m).1, y1, ew.symm.trans (sum_congr rfl fun j m => ?_)⟩, p, ?_, ?_⟩
  · rw [p' j m, y1 j m, ← wide j m, ← narrow j m, ← table j m]; rfl
  · rw [← ew]; exact found.trans (congrArg some (congrArg Prod.snd ey))
  · intro same
    rw [h.values a, pick, Option.map_some]
    refine congrArg (fun v : ValueShare => some (Fin.ofNat P4 ((v.val + 2 ^ 7) / 2 ^ 8))) (sum_congr rfl fun j m => ?_)
    rw [(hk j m).1, Option.map_some, Option.getD_some, p' j m]
    exact valueOf_eq (s := s) (table j m) (id j m) (hk j m).2 same
theorem plays_last (h : Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (few : #C < T) (most : N ≤ 128)
    (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (exact : Proof.Two.Up.Setup.Exact (setup E T N C) κ.below)
    (alike : E.Alike) (key : κ.table.t = _root_.Common.image κ.table.A κ.s) {a} (luck : Lucky F g κ t r w a) :
    Plays g (lastRound F T N κ.table.pk t r) w fun z => Sure g (delivered F T N msg z.1 z.2) id := by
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
  unfold lastRound
  refine (round_message sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl, step_responses (h.run j m) (h.alive j m)
    fun b => ?_⟩).bind ?_
  · rw [h.values b]
    by_cases n : b ∈ I
    · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
      dsimp only
      rw [made j m]; cases r.picks b <;> simp
    · simp [h.out b n]
  rintro ⟨z, w'⟩ ⟨sh', yes, -, -⟩
  refine Sure.mono (plays_asks (sure_each_eq (v := fun b => (r.picks b).map fun c =>
    combined g κ.table.pk t.signers r.rid b c fun j => (responsesIn (z j) b).getD 0) fun b => ?_) w') ?_
  · cases r.picks b
    exacts [rfl, Sure.image (sure_combine ..)]
  rintro ⟨σ, _⟩ ⟨eσ, rfl⟩
  refine sure_map.2 ((sure_each (P := fun b (ok : Prop) => b = a → ok) fun b => ?_).mono fun ok u => ⟨a, u a rfl⟩)
  by_cases e : b = a
  swap
  · exact sure_all _ fun _ u => (e u).elim
  subst e
  dsimp only at eσ sh' yes ⊢
  rw [show σ b = _ from congrFun eσ b, show r.picks b = some y from pick, Option.map_some, Option.elim_some, sh'.pub]
  refine (scene_accepted (ct := y.2.2.1) formed sound key right acc quiet fits found fun j m => ?_).mono fun _ u _ => u
  obtain ⟨_, e', e, -⟩ := yes j m
  have table : ((sceneOf F g κ t r w b y v' k α view').p j).table = κ.table := by rw [p j m]; rfl
  have id : ((sceneOf F g κ t r w b y v' k α view').p j).id = j := by rw [p j m]; rfl
  have := responseOf_eq (F := F) (g := g) (ct := y.2.2.1) table id (live j m).1 alike rfl
  rw [show z j = _ from e', show _ = _ from e]
  dsimp only [responsesIn]
  rw [(told j m).2, show r.picks b = some y from pick, show r.values b = some v' from value]
  exact this
end Graupel.Live
