import Stateless.Held.Proof.Request
import Stateless.Proof.Completes
import Stateless.Proof.CanComplete
import Stateless.Witness.Play
/-! # Forgers that pin the real game

Under a constant hash each short response verifies, so these forgers show which runs the game counts. After one honest party has
started on the message, nothing is approved (`one`). After two have started, the message is approved (`both`). Some valid signature wins
with certainty after one start and not after two (`one_start_wins`), and one of two valid signatures still wins after two (`second_wins`).
The forgers meet the budget with requests made. -/
noncomputable section
namespace Stateless.Held.Witness
open Classical Function Common Stateless.Steps Stateless.Witness
open Stateless.Sessions (label IsSignature Pieces)
open Stateless.Sessions.Honest (nonceZ pieceZ passes_Z)
variable {P : Setup}

/-- A session for nonce 0 on the message `[1]`, with parties 0, 1 and 2 in the roles. -/
def nonces : Sess := ⟨.nonces, false, S0⟩
/-- The request that starts it at party `i`. -/
def starts (i : Party) : Prog (Asks P) (Asks.Reply P) Unit :=
  (fun _ => ()) <$> call (R := Asks.Reply P) (.inr ⟨i, nonces, [], []⟩)
/-- The named values: pieces that sign at attempt 0 of nonce 0 if the hidden piece is their fourth, and zero keys. -/
def named : Sessions.Named := ⟨0, fun _ _ => (nonceZ, fun _ _ => pieceZ), 0⟩
/-- A forger that sends the requests `p` and outputs `σ` on `[1]`. -/
def after (held : Steps.Held P) (p : Prog (Asks P) (Asks.Reply P) Unit) (σ : Sig) : Forger P :=
  ⟨Unit, fun _ => pure (named, held, ()), fun _ _ => (fun _ => ([1], σ)) <$> p⟩
/-- A second signature that the verifier accepts under the constant hash. -/
def sig1 : Sig := ⟨take 48 (H0 []), 1, fun _ => false⟩
theorem valid1 (x : Bytes) : (size (centred sig1.z) < 524288 - 196 ∧ sig1.ct = take 48 (H0 x)) ∧ weight sig1.h ≤ 55 := by
  refine ⟨⟨?_, congrArg (take 48) rfl⟩, by simp [weight, sig1]⟩
  have : centred sig1.z = 1 := by funext k; show (1 : Fq).valMinAbs = 1; decide
  rw [this]
  exact lt_of_le_of_lt (b := 1) (by simp [size]) (by norm_num)
theorem sig_ne : sig0 ≠ sig1 := fun h => by
  have := congrFun (congrArg Sig.z h) 0
  exact absurd this (by show (0 : Fq) ≠ 1; decide)
theorem valid : nonces.Valid := by
  have item (ν : Sessions.Index) (r) (hr : r ∈ S0.items ν) : ν = 0 ∧ r = (0, 1) := by
    simp only [S0] at hr
    split at hr <;> simp_all
  have mem (i : Sessions.Item) : i ∈ nonces.list ↔ S0.Lists i := by
    simp only [Sess.list, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
  have sub : nonces.list ⊆ [(0, 0)] := fun i hi => by
    obtain ⟨r, hr, -, lt⟩ := (mem i).1 hi
    obtain ⟨e, rfl⟩ := item _ _ hr
    exact List.mem_singleton.2 (Prod.ext e (Fin.ext (Nat.lt_one_iff.1 lt)))
  refine ⟨by simp [Sessions.Session.Distinct, nonces, S0], List.ne_nil_of_mem ((mem (0, 0)).2 ⟨(0, 1), by simp [S0], by simp⟩),
    fun ν r hr => (item ν r hr).2, ?_⟩
  exact (List.subperm_of_subset (((List.nodup_finRange _).product (List.nodup_finRange _)).filter _) sub).length_le.trans (by simp)

section Runs
variable {Z Memo α : Type} {V : Z → Type} (A : Mat) (pk : PK) (h : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Memo)
theorem notes (i : Party) (y : Place) (hy : (List.finRange 3).find? (fun y => nonces.party y = i) = some y) (hi : i ≠ 3) (z : Notes) :
    Leaves (·.2 = ⟨insert (i, label (muOf H0 pk [1])) z.took, z.started, insert [1] z.asked⟩)
      ((starts i).serve (host H0 A pk 3 h) z) := by
  have s (l) : (start h l ⟨i, nonces, [], []⟩).run = pure (some (y, 0)) := by
    simp only [start, need, if_pos valid, pure_bind, hy]
    rw [show (some' (some y) : OptionT _ Place) = pure y from rfl, pure_bind, if_pos (.inr rfl)]
    rfl
  simp only [starts, serve_map, serve_call, host, if_neg hi, s, pure_bind, _root_.map_bind, map_pure]
  exact leaves_bind _ _ (leaves_any _) fun _ _ => by simp [nonces, S0, Leaves, pure]
theorem leaves_aside {Z' : Type} {V' : Z' → Type} (ν) {φ : α → Prop} (p : Prog (Z ⊕ Z') (Two V V') α) (hp : Leaves φ p) :
    Leaves φ (aside ν p) := by
  unfold aside
  generalize (fun _ => none : (z : Z') → Option (V' z)) = T
  induction p generalizing T with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b) T
  | ask x k ih =>
    show Leaves φ (_ <$> (keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2))
    rw [_root_.map_bind]
    exact leaves_bind _ _ (leaves_any _) fun r _ => ih r.1 (hp _) r.2
/-- After the starts at parties 1 and 2 the message is approved, and an honest party was asked on it. -/
theorem both : Leaves (fun r => r.2.Approved (label (muOf H0 pk [1])) ∧ [1] ∈ r.2.asked)
    ((starts 1 >>= fun _ => starts 2).serve (host H0 A pk 3 h) ⟨∅, ∅, ∅⟩) := by
  rw [serve_seq]
  refine leaves_bind _ _ (notes A pk h 1 1 (by decide) (by decide) _) fun r hr => ?_
  have := leaves_bind (ψ := fun r : Unit × Notes => r.2.Approved (label (muOf H0 pk [1])) ∧ [1] ∈ r.2.asked) _ pure
    (notes A pk h 2 2 (by decide) (by decide) r.2) fun r' hr' => by
      show _ ∧ _
      rw [hr', hr]
      exact ⟨⟨1, 2, by decide, by simp, by simp⟩, by simp⟩
  rwa [bind_pure] at this
/-- After the start at party 1 alone no label is approved. -/
theorem one : Leaves (fun r => ∀ l, ¬ r.2.Approved l) ((starts 1).serve (host H0 A pk 3 h) ⟨∅, ∅, ∅⟩) := by
  have := leaves_bind (ψ := fun r : Unit × Notes => ∀ l, ¬ r.2.Approved l) _ pure
    (notes A pk h 1 1 (by decide) (by decide) ⟨∅, ∅, ∅⟩) fun r hr => by
      rintro l ⟨i, j, ne, hi, hj⟩
      rw [hr] at hi hj
      simp only [Set.mem_insert_iff, Prod.mk.injEq, Set.mem_empty_iff_false, or_false] at hi hj
      exact ne (hi.1.trans hj.1.symm)
  rwa [bind_pure] at this
end Runs

/-- After one honest start each valid signature wins. -/
theorem wins_after_one (held : Steps.Held P) (E : Rho → Mat) (σ : Sig)
    (hσ : ∀ x, (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H0 x)) ∧ weight σ.h ≤ 55) :
    (World.plain H0 E).Pr (uncapped H0 E 3 (after held (starts 1) σ)) = 1 := by
  refine pr_of_leaves_true _ _ _ fun rho s ⟨n, hd, x⟩ own κ => ?_
  refine leaves_bind (φ := fun r : (Bytes × Sig) × Notes => r.1 = ([1], σ) ∧ ∀ l, ¬ r.2.Approved l) _ _ (leaves_aside _ _ ?_) ?_
  · simp only [after, serve_map]
    exact leaves_bind _ _ (one _ _ _) fun r hr => ⟨rfl, hr⟩
  · rintro ⟨_, z⟩ ⟨rfl, hz⟩
    exact eq_true ⟨hσ _, .inl (hz _)⟩
/-- A draw of positive chance passes on a result of positive chance. -/
theorem mem_draw {α β : Type} {a : α} (p : PMF β) (k : β → Prog Empty (fun _ => Unit) α) (b : β) (hb : b ∈ p.support)
    (h : a ∈ (LowerBounds.Exact.law (k b)).support) : a ∈ (LowerBounds.Exact.law (.draw p k)).support := by
  rw [Gyre.Online.law_draw, PMF.mem_support_bind_iff]
  exact ⟨b, hb, h⟩
theorem pr_lt_one (H E) (p : (World.plain H E).Prog Prop) (h : False ∈ (LowerBounds.Exact.law p).support) :
    (World.plain H E).Pr p < 1 := by
  have ne : LowerBounds.Exact.law p True ≠ 1 := fun e => by
    rw [(PMF.apply_eq_one_iff _ _).1 e] at h
    exact (show False = True from h) ▸ trivial
  show (LowerBounds.Exact.law p True).toReal < 1
  exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using lt_of_le_of_ne (PMF.coe_le_one _ _) ne)
/-- For each matrix and short key, the named pieces sign `[1]`, and the verifier accepts the signature. -/
theorem named_signs (a : Rho × Mat) (s : Pair) (hs : Gyre.Online.Short s) : ∃ σ : Sig,
    IsSignature H0 a.2 s 3 named.pieces (muOf H0 (PK.of a (image a.2 s)) [1]) σ ∧
      ∀ x, (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H0 x)) ∧ weight σ.h ≤ 55 := by
  have pass := passes_Z a.2 H0 (muOf H0 (PK.of a (image a.2 s)) [1]) s hs
  have valid (σ : Sig) (acc : LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H0) 55 (PK.of a (image a.2 s)) [1] σ) True = 1)
      (x : Bytes) : (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H0 x)) ∧ weight σ.h ≤ 55 := by
    by_contra h
    rw [law_of_leaves False (accepts (LowerBounds.Exact.fixedHash H0) 55 _ [1] σ) (eq_false h)] at acc
    simp [PMF.pure_apply] at acc
  refine ⟨_, ?_, valid _ (Sessions.sound_of_passes [1] hs pass).2.2⟩
  refine ⟨(0, 0), ⟨fun x hx => absurd hx (Fin.not_lt_zero x), pass⟩, fun ν hν => absurd hν (Fin.not_lt_zero ν), ?_⟩
  unfold settle
  dsimp only
  rw [if_pos (by exact pass)]
  rfl
set_option synthInstance.maxSize 2048 in
/-- **The second honest start changes what wins.** Some valid signature wins with certainty after one honest start, and not after two.
By reading of the game, after two starts it loses only in the rare runs whose key and hidden pieces make it the signature of the
message. After one start it wins in these runs too, which only the clause on approval counts. -/
theorem one_start_wins (held : Steps.Held P) (E : Rho → Mat) : ∃ σ : Sig,
    (after held (starts 1) σ).Within 0 1 ∧ (World.plain H0 E).Pr (uncapped H0 E 3 (after held (starts 1) σ)) = 1 ∧
      (World.plain H0 E).Pr (uncapped H0 E 3 (after held (starts 1 >>= fun _ => starts 2) σ)) < 1 := by
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  obtain ⟨σ, sig, hσ⟩ := named_signs (0, E 0) s (Stock.key_short hs)
  refine ⟨σ, fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, wins_after_one held E σ hσ, pr_lt_one _ _ _ ?_⟩
  refine mem_draw _ _ 0 (PMF.mem_support_uniformOfFintype _) (mem_draw _ _ s hs (mem_draw _ _ (named, held, ()) ((PMF.mem_support_pure_iff _ _).2 rfl)
    (mem_draw _ _ (fun _ _ => (nonceZ 3, fun _ => pieceZ)) (PMF.mem_support_uniformOfFintype _)
      (mem_draw _ _ 0 (PMF.mem_support_uniformOfFintype _) ?_))))
  refine (law_of_leaves False _ ?_).symm ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  refine leaves_bind (φ := fun r : (Bytes × Sig) × Notes => r.1 = ([1], σ) ∧
    r.2.Approved (label (muOf H0 (PK.of (0, E 0) (image (E 0) s)) [1])) ∧ [1] ∈ r.2.asked) _ _ (leaves_aside _ _ ?_) ?_
  · simp only [after, serve_map]
    exact leaves_bind _ _ (both _ _ _) fun r hr => ⟨rfl, hr⟩
  · rintro ⟨_, z⟩ ⟨rfl, hz, hm⟩
    refine eq_false fun h => h.2.elim (· hz) fun h => h.elim (· hm) fun h => h ?_
    simpa only [named, update_eq_self] using sig

set_option synthInstance.maxSize 2048 in
/-- The run of the game up to the forger's output: the matrix, the key, the pieces and the notes. -/
def upTo (held : Steps.Held P) (E : Rho → Mat) (p : Prog (Asks P) (Asks.Reply P) Unit) :
    (World.plain H0 E).Prog ((Rho × Mat) × Pair × Pieces × Notes) := do
  let a ← (World.plain H0 E).matrix; let s ← sample Stock.key
  let t := image a.2 s; let pk := PK.of a t
  let (n, held, _) ← sample (pure (named, held, ()) : PMF (Sessions.Named × Steps.Held P × Unit))
  let key := update n.key 3 ((modq s.1, modq s.2) - ∑ j ∈ Finset.univ.erase 3, n.key j)
  let own ← sample (unif (Dig → Sessions.Index → Nunatak.NoncePiece × (Sessions.Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 3 (own l ν).1, fun i => update ((n.pieces l ν).2 i) 3 ((own l ν).2 i))
  let κ := update n.tagKey 3 (← sample (unif (Party → Sessions.TagKey)))
  let r ← aside (Own.law P) (p.serve (host H0 a.2 pk 3 (Hook.real H0 a.2 pk t 3 held key F κ)) ⟨∅, ∅, ∅⟩)
  pure (a, s, F, r.2)
/-- The output is new. -/
def New (σ : Sig) (r : (Rho × Mat) × Pair × Pieces × Notes) : Prop :=
  let mu := muOf H0 (PK.of r.1 (image r.1.2 r.2.1)) [1]
  ¬ r.2.2.2.Approved (label mu) ∨ [1] ∉ r.2.2.2.asked ∨ ¬ IsSignature H0 r.1.2 r.2.1 3 r.2.2.1 mu σ
theorem game_eq (held : Steps.Held P) (E : Rho → Mat) (p) (σ : Sig)
    (hσ : ∀ x, (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H0 x)) ∧ weight σ.h ≤ 55) :
    uncapped H0 E 3 (after held p σ) = New σ <$> upTo held E p := by
  unfold uncapped gameOn upTo
  simp only [_root_.map_bind, map_pure]
  refine bind_congr fun a => bind_congr fun s => bind_congr fun ⟨n, hd, x⟩ => bind_congr fun own => bind_congr fun κ => ?_
  simp only [after, aside, serve_map, Functor.map_map, bind_map_left]
  refine bind_congr fun r => ?_
  exact congrArg Prog.ret (propext ⟨And.right, fun h => And.intro (hσ _) h⟩)
/-- **On an approved message a second signature wins.** The two starts approve the message (`both`). -/
theorem second_wins (held : Steps.Held P) (E : Rho → Mat) :
    let B := after held (starts 1 >>= fun _ => starts 2)
    (∀ σ, (B σ).Within 0 2) ∧ 1 ≤ (World.plain H0 E).Pr (uncapped H0 E 3 (B sig0)) + (World.plain H0 E).Pr (uncapped H0 E 3 (B sig1)) := by
  intro B
  refine ⟨fun _ _ _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  rw [game_eq held E _ _ valid0, game_eq held E _ _ valid1]
  refine le_of_eq_of_le ?_ (Env.pr_le_add_of_imp _ _ (A := fun _ => True) fun r _ _ => ?_)
  · refine (pr_of_leaves_true H0 E _ ?_).symm
    rw [← bind_pure_comp]
    exact leaves_bind _ _ (leaves_any _) fun _ _ => rfl
  · by_contra h
    simp only [New, not_or, not_not] at h
    exact sig_ne (Sessions.oneSignature _ _ _ _ _ _ _ _ h.1.2.2 h.2.2.2)
end Stateless.Held.Witness
