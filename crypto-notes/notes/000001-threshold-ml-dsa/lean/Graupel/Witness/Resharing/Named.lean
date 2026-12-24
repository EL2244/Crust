import Graupel.Proof.Top.LiveLast
import Graupel.Proof.TwoRowsLimbs
open Common
/-! # Graupel: the last round of an honest run, for a sharing under any name -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes} {hd : Digest}
/-- The primitives F, where the sharing has the name hd. No step hashes this input. -/
def named (F : Primitives E) (hd : Digest) : Primitives E := ⟨fun | .sharing .. => hd | x => F.hash x, F.prf⟩
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F T N} {view kept}
/-- After an honest run, the scene of a live attempt is well formed, and the coordinator's values come from it. -/
theorem Told.scene' (h : Told F T N g (C := C) (dealtBy (named F hd) T N κ a₀ K) t I msg r w view kept) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) {a y v' α} {k : Party → Kept E} (pick : r.picks a = some y)
    (hk : ∀ j ∈ t.signers, kept j a = some (k j) ∧ (k j).block = E.eval κ.table α) :
    let s := sceneOf F g κ t r w a y v' k α view
    s.Formed (named F hd) T N ∧ (∀ j ∈ s.S, s.p j = dealt (named F hd) T N κ a₀ K j) ∧
      offsetOf g κ.table.A (digestOf g κ.table.pk msg) s.w = some (s.k, y.2.2.1, s.c) ∧
      ((∀ i, E.valueAt i = E.ctValue) → r.values a = some (Fin.ofNat P4 (((∑ j ∈ s.S, s.valueShare F j).val + 2 ^ 7) / 2 ^ 8))) := by
  intro s
  have p j (m : j ∈ t.signers) : s.p j = dealt (named F hd) T N κ a₀ K j := h.secrets j m
  have p' j (m : j ∈ t.signers) : ((dealtBy (named F hd) T N κ a₀ K).state E T N j).secrets = s.p j := (h.secrets j m).symm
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
  have ew : ∑ j ∈ t.signers, maskedW F ((dealtBy (named F hd) T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a b = s.w :=
    congrArg Prod.fst ey
  refine ⟨⟨⟨a₀, K, p⟩, many, fun j m => (good j m).1, y1, ew.symm.trans (sum_congr rfl fun j m => ?_)⟩, p, ?_, ?_⟩
  · rw [show s.narrow (named F hd) j = s.narrow F j from rfl, p' j m, y1 j m, ← wide j m, ← narrow j m, ← table j m]; rfl
  · rw [← ew]; exact found.trans (congrArg some (congrArg Prod.snd ey))
  · intro same
    rw [h.values a, pick, Option.map_some]
    refine congrArg (fun v : ValueShare => some (Fin.ofNat P4 ((v.val + 2 ^ 7) / 2 ^ 8))) (sum_congr rfl fun j m => ?_)
    rw [(hk j m).1, Option.map_some, Option.getD_some, p' j m]
    exact valueOf_eq (s := s) (table j m) (id j m) (hk j m).2 same
theorem plays_last' (h : Told F T N g (C := C) (dealtBy (named F hd) T N κ a₀ K) t I msg r w view kept) (few : #C < T) (most : N ≤ 128)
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
  obtain ⟨formed, p, found, values⟩ := h.scene' (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made a (by_contra fun n => by rw [h.out a n] at pick; cases pick)
    have : b = E.eval κ.table α := (congrArg Kept.block (Option.some.inj ((made j₀ m₀).symm.trans (told j₀ m₀).2))).trans (live j₀ m₀).1
    exact this ▸ ok
  have sound : (sceneOf F g κ t r w a y v' k α view').Sound T N C := ⟨few, most, exact, passes, (offsetOf_spec found).1, alike⟩
  have right : v' = (sceneOf F g κ t r w a y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values alike.value))).trans (value_decodes (F := named F hd) formed sound quiet :)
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
  refine (scene_accepted (F := named F hd) (ct := y.2.2.1) formed sound key right acc quiet fits found fun j m => ?_).mono fun _ u _ => u
  obtain ⟨_, e', e, -⟩ := yes j m
  have table : ((sceneOf F g κ t r w b y v' k α view').p j).table = κ.table := by rw [p j m]; rfl
  have id : ((sceneOf F g κ t r w b y v' k α view').p j).id = j := by rw [p j m]; rfl
  have := responseOf_eq (F := F) (g := g) (ct := y.2.2.1) table id (live j m).1 alike rfl
  rw [show z j = _ from e', show _ = _ from e]
  dsimp only [responsesIn]
  rw [(told j m).2, show r.picks b = some y from pick, show r.values b = some v' from value]
  exact this
end Graupel.Live
