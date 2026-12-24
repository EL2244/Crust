import Gyre.Party.Bridge.Proof.DeliverTestBytes
import Gyre.Party.Bridge.Proof.DeliverClaims
import Gyre.Party.Bridge.Proof.DeliverSteps
import Gyre.Keyed.Proof.TypedOpen
/-! # The test of a typed process, evaluated, and the public checks of the translator -/
noncomputable section
namespace Gyre.Party.Bridge.Test
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Head Parcel Hellos)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}
  {z : Seeds p.N (prims κ)} {H : Bytes → Out} {E : Rho → Mat} {sign : Seed → Seed32} {w : World p κ}
  {R : Book p.N (prims κ) → Bytes → Bytes} {bk : Book p.N (prims κ)} {t : TProc p κ} {B : TBatch p κ}
open Gyre.Keyed.Typed (Use Calm unmask signOn signed opened test coefficients rows calm_hash calm_ask calm_signed calm_opened calm_unmask)

/-! ## Signatures -/
theorem drop_enc (u : Use) (e : Digest) : (enc (u, e)).drop ((enc (u, e)).length - 64) = digestBytes e := by
  have : enc (u, e) = (0 :: byte (text (useText u)).length :: text (useText u)) ++ digestBytes e := rfl
  rw [this, List.length_append, length_digestBytes, Nat.add_sub_cancel, List.drop_left]
theorem sign_eq {id : Identity} (h : Owns z id t) {c i} {v : Drawn.Vault p} {wl} (u : Use) (e : Digest) :
    id.sign (Drawn.oracles κ (glued κ wd gt gp) c v i wl sign) (useText u) (digestBytes e) =
      κ.sign (z.id t.party).2 (enc (u, e)) (coinsOf sign (enc (u, e))) := by
  rw [coinsOf, drop_enc, ← h]
  exact if_pos (show (text (useText u)).length ≤ 255 by cases u <;> decide)
/-- A loop that signs some nodes. -/
theorem lawC_signs {j} (hj : j ∉ p.C) (u : Use) {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p (prims κ)) (b) :
    ∃ σ l, lawC gt z R (each n fun i => if P i then signOn enc j u (X i) else pure none) b = .pure (σ, { b with signed := l ++ b.signed }) ∧
      (∀ i, if P i then ∃ b', σ i = some (signWith z R b' j (enc (u, gt (.hash (X i))))) else σ i = none) ∧
      l.Perm (((List.finRange n).filter (P ·)).map fun i => (j, enc (u, gt (.hash (X i))))) := by
  induction n generalizing b with
  | zero => exact ⟨_, [], rfl, fun i => i.elim0, .nil⟩
  | succ n ih =>
    rw [each_succ, List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases h : P 0
    · obtain ⟨σ, l, e, k₁, k₂⟩ := ih (fun i => P i.succ) (fun i => X i.succ) { b with signed := (j, enc (u, gt (.hash (X 0)))) :: b.signed }
      refine ⟨Fin.cons (some (signWith z R b j (enc (u, gt (.hash (X 0)))))) σ, l ++ [(j, enc (u, gt (.hash (X 0))))], ?_,
        Fin.cases (by rw [if_pos h]; exact ⟨b, rfl⟩) k₁, ?_⟩
      · rw [if_pos h, lawC, lawWith_seq, signOn, ← lawC, lawC_step (o := false) (calm_hash _), evC_hash, lawC_sign hj, PMF.pure_bind,
          lawWith_seq, ← lawC, e, PMF.pure_bind, List.append_assoc]; rfl
      · rw [if_pos (decide_eq_true h), List.map_cons, List.map_map]
        exact List.perm_append_comm.trans (k₂.cons _)
    · obtain ⟨σ, l, e, k₁, k₂⟩ := ih (fun i => P i.succ) (fun i => X i.succ) b
      refine ⟨Fin.cons none σ, l, ?_, Fin.cases (by rw [if_neg h]; rfl) k₁, ?_⟩
      · rw [if_neg h, pure_bind, lawC, lawWith_seq, ← lawC, e, PMF.pure_bind]; rfl
      · rw [if_neg (by simpa using h), List.map_map]; exact k₂
/-- The desk after some texts have been noted. -/
theorem gives_notes (k : ℕ) (l : List Bytes) (nd : l.Nodup) (short : ∀ a ∈ l, a.length + 1 < 2 ^ 64) (new : ∀ e ∈ w.d.signed, ∀ a ∈ l, e.1 ≠ byte k :: a) :
    ∃ o tw, Gives gt gp z H E sign (l.mapM (noteSig κ wd k)) w o { w with d := { w.d with
        signed := (l.reverse.map fun a => (byte k :: a, (seen κ gt gp).digest k a)) ++ w.d.signed, twin := tw } } ∧ (w.d.twin → tw) ∧
      ((w.d.twin = false → (w.d.signed.map (·.2)).Nodup) → tw = false →
        (((l.reverse.map fun a => (byte k :: a, (seen κ gt gp).digest k a)) ++ w.d.signed).map (·.2)).Nodup) := by
  induction l generalizing w with
  | nil => exact ⟨_, _, .pure _, id, id⟩
  | cons a l ih =>
    obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨o, tw, g, k₁, k₂⟩ := ih (w := { w with d := { w.d with
        signed := (byte k :: a, (seen κ gt gp).digest k a) :: w.d.signed
        twin := w.d.twin || decide (∃ e ∈ w.d.signed, e.1 ≠ byte k :: a ∧ e.2 = (seen κ gt gp).digest k a) } }) nd
      (fun b hb => short b (List.mem_cons_of_mem _ hb)) fun e he b hb => by
        rcases List.mem_cons.1 he with rfl | he
        · exact fun q => ha ((List.cons.inj q).2 ▸ hb)
        · exact new e he b (List.mem_cons_of_mem _ hb)
    refine ⟨(seen κ gt gp).digest k a :: o, tw, ?_, fun q => k₁ (by simp [q]), fun old q => ?_⟩
    · rw [List.mapM_cons, List.reverse_cons, List.map_append, List.append_assoc]
      refine Gives.bind ((Gives.dig k a).bind ((Gives.modify _).bind ?_)) (g.bind (.pure _))
      dsimp only
      rw [if_pos (by simpa using short a List.mem_cons_self)]
      exact .pure _
    · rw [List.reverse_cons, List.map_append (l₁ := l.reverse), List.append_assoc]
      refine k₂ (fun h => ?_) q
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and] at h
      refine List.nodup_cons.2 ⟨fun m => ?_, old h.1⟩
      obtain ⟨e, he, q⟩ := List.mem_map.1 m
      exact h.2 e he (new e he a List.mem_cons_self) q

/-! ## The typed test -/
theorem evC_unmask (hj : t.party ∉ p.C) (i) (u : Parcel (prims κ)) (a) : evC gt z bk (unmask t B i u a) =
    let e := if i ∈ t.objected then a.getD (u.ct, u.c) else (u.ct, u.c)
    let spare : Bool := (t.party, i) ∈ B.objections ∨ (i ∈ t.objected ∧ a.isSome)
    keyIn gt spare (if spare then t.spare.2 else (z.kem t.party).2) B.sid i t.party e.1 e.2 u.kappa := by
  unfold unmask keyIn
  dsimp only
  generalize decide ((t.party, i) ∈ B.objections ∨ (i ∈ t.objected ∧ a.isSome = true)) = sp
  cases sp
  · exact congrArg (fun K => let k : Key := _ - gt (.mask false K _ B.sid i t.party u.kappa); if gt (.kappa k B.sid i t.party) = u.kappa then some k else none)
      (if_neg hj)
  · rfl
variable (gt z bk t B E) (D : Finset (Party p)) (h : Party p → Option (Head p)) (u : Party p → Option (Parcel (prims κ)))
  (a : Party p → Option ((prims κ).kem.CT × Key))
def keysOf (i : Party p) : Option Key := (u i).elim none fun v => evC gt z bk (unmask t B i v (a i))
def lateOf : Finset (Party p) :=
  {i | keysOf gt z bk t B u a i = none ∧ (u i).isSome ∧ (t.party, i) ∉ B.objections ∧ ¬ (i ∈ t.objected ∧ (a i).isSome)}
def pointsOf (i : Party p) : Rows p Fq := match keysOf gt z bk t B u a i, u i with
  | some k, some v => Gyre.Keyed.spread (rows t.job B.M) (gt (.stream k B.sid i t.party)) + Gyre.Keyed.Typed.embed (rows t.job B.M) v.item
  | _, _ => if i = t.party then t.mine else 0
def matrixOf : Option Digest := match t.job with | .keygen => none | .sign .. => some (gt (.hash (.matrix (mat E t.key.1 t.key.2.1))))
def Passes : Prop := ∀ i ∈ D, ((keysOf gt z bk t B u a i).isSome ∨ i = t.party) ∧ ∀ k ∈ h i,
  ∑ e, point t.party ^ e.val • coefficients (Gyre.Keyed.Typed.listed B.M) i k.sums e =
    Engine.total (gt (.coin (gt (.hash (.gamma B.sid i k.digests))))) (pointsOf gt z bk t B u a i)
/-- The process after a test with no objection. -/
def tested : TProc p κ := if Passes gt z bk t B D h u a then { t with
    keys := keysOf gt z bk t B u a, points := pointsOf gt z bk t B u a
    seen := some ⟨D, [], gt (.hash (.first B.sid D h (matrixOf gt E t)))⟩ }
  else { t with keys := keysOf gt z bk t B u a, halted := true }
variable {gt z bk t B E D h u a} {s : Gyre.Keyed.Sigs p (prims κ)} {c₀ : Record p (prims κ)}
theorem lawC_test (h₁ : evC gt z bk (signed enc B.sid h s)) (h₂ : (evC gt z bk (opened t.party (rows t.job B.M) B D h u)).1)
    (h₃ : h t.party = t.own.map (·.1)) : lawC gt z R (test enc (mat E) c₀ t B D h u s a) bk =
    if (lateOf gt z bk t B u a).Nonempty then lawC gt z R (do
      let σ ← each p.N fun i => if i ∈ lateOf gt z bk t B u a then signOn enc t.party .objection (.objection (c₀.keys t.party).2 (c₀.keys i).1)
        else pure none
      pure (({ sigs := σ } : Sent p (prims κ)), { t with objected := t.objected ∪ lateOf gt z bk t B u a })) bk
    else .pure (({}, tested gt z E bk t B D h u a), bk) := by
  have keys : evC gt z bk (each p.N fun i => (u i).elim (pure none) fun v => unmask t B i v (a i)) = keysOf gt z bk t B u a := by
    rw [evC_each]; funext i; unfold keysOf; cases u i <;> rfl
  unfold test
  rw [lawC_step (o := false) (calm_signed ..), if_neg (not_not.2 h₁), lawC_step (o := false) (calm_opened ..)]
  dsimp only
  rw [if_neg (not_not.2 ⟨h₂, h₃⟩), lawC_step (o := true) (.each fun _ => .elim (.pure _) fun _ => calm_unmask ..), keys]
  refine (apply_ite (lawC gt z R · bk) _ _ _).trans (if_congr Iff.rfl rfl ?_)
  rw [lawC_step (o := false) (.each fun i => by split; exacts [.map _ calm_ask, .pure _]),
    show evC gt z bk (each p.N _) = pointsOf gt z bk t B u a by
      rw [evC_each]; funext i; unfold pointsOf; cases keysOf gt z bk t B u a i <;> cases u i <;> rfl]
  unfold tested
  have same : (∀ i ∈ D, ((keysOf gt z bk t B u a i).isSome ∨ i = t.party) ∧ ∀ k ∈ h i,
      ∑ e, point t.party ^ e.val • coefficients (Gyre.Keyed.Typed.listed B.M) i k.sums e =
        Engine.total ((evC gt z bk (opened t.party (rows t.job B.M) B D h u)).2 i) (pointsOf gt z bk t B u a i)) ↔ Passes gt z bk t B D h u a :=
    forall₂_congr fun i _ => and_congr_right fun _ => forall₂_congr fun k hk => by
      simp only [opened, evC_bind, evC_each, evC_pure, Option.mem_def.1 hk, Option.elim_some]; rfl
  by_cases q : Passes gt z bk t B D h u a
  · rw [if_pos (same.2 q), if_pos q]
    unfold matrixOf
    cases t.job
    · exact lawC_calm (o := false) (.map _ (calm_hash _)) _
    · exact lawC_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => .map _ (calm_hash _)) _
  · rw [if_neg (mt same.1 q), if_neg q]; rfl

/-! ## The public checks -/
variable {x : Member} {y : Shade p} {c : Committee} {v : Drawn.Vault p} {wl : Drawn.Wallet p}
theorem gives_fits (B : Batch) (i l h b) : Gives gt gp z H E sign (fitsT κ wd B i l h b) w (B.Fits (ora κ gt gp c v x wl sign) i l h b) w :=
  (Gives.dig 16 b).bind (.pure _)
theorem gives_wellFormed (e₁ : y.batch = x.batch) (e₂ : y.me = x.me) (e₃ : y.task = x.task) (header b) :
    Gives gt gp z H E sign (wellFormedT κ wd y header b) w (x.wellFormed (ora κ gt gp c v x wl sign) header b) w := by
  unfold wellFormedT Member.wellFormed
  simp only [e₁, e₂, e₃]
  rcases parties b 0 x.batch.listed with _ | D
  · exact .pure _
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [show parcelAt x.batch x.me D D.length = x.parcelAt D D.length from rfl]
  rcases request b (x.parcelAt D D.length) D x.batch.f with _ | req
  · exact .pure _
  dsimp only [Option.bind_some]
  let O := ora κ gt gp c v x wl sign
  refine (Gives.mapM (v := fun k => let i := D.getD k 0; let h := (x.signedHeader D b k).take x.batch.headerLen
      (if i = x.me then h = header else x.batch.Fits O i x.me h (x.parcel D b k)) ∧
      x.task.who.signed O i "gyre/header" (x.batch.named O 14 i h) ((x.signedHeader D b k).drop x.batch.headerLen)) fun k _ => ?_).bind ?_
  · dsimp only
    split_ifs
    · exact (Gives.pure _).bind ((Gives.dig 14 _).bind (.pure _))
    · exact (gives_fits (c := c) (v := v) (x := x) (wl := wl) ..).bind ((Gives.dig 14 _).bind (.pure _))
  · rw [if_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]) rfl rfl]
    exact .pure _
end Gyre.Party.Bridge.Test
