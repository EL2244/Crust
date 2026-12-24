import Gyre.Party.Many.Proof.DeliverTestRead
import Gyre.Party.Many.Proof.DeliverLaws
/-! # The test of a typed process, evaluated, and the public checks of the translator -/
noncomputable section
namespace Gyre.Party.Many.Test
open Gyre.Party.Bridge (Seed32 digestBytes length_digestBytes)
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Node Sent Head Parcel Use Calm unmask signOn signed opened test calm_hash calm_ask calm_signedBy)
open Gyre.Party.Drawn (Wallet)
variable {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}
  {z : Ring p (primitives p κ K)} {H : Bytes → Out} {E : Rho → Mat} {sign : Seed → Seed32} {w : World p κ K}
  {R : Book p.N (primitives p κ K) → Bytes → Bytes} {bk : Book p.N (primitives p κ K)} {t : TProc p κ K} {B : TBatch p κ K}

/-! ## Signatures -/
theorem drop_enc (u : Use) (e : Digest) : (enc (u, e)).drop ((enc (u, e)).length - 64) = digestBytes e := by
  have : enc (u, e) = (0 :: byte (text (useText u)).length :: text (useText u)) ++ digestBytes e := rfl
  rw [this, List.length_append, length_digestBytes, Nat.add_sub_cancel, List.drop_left]
theorem sign_eq {id : Identity} (h : Owns z id t) {v c a wl} (u : Use) (e : Digest) :
    id.sign (ora κ gt gp v c a wl sign) (useText u) (digestBytes e) = κ.sign (z.id t.party).2 (enc (u, e)) (coinsOf sign (enc (u, e))) := by
  rw [coinsOf, drop_enc, ← h]
  exact if_pos (show (text (useText u)).length ≤ 255 by cases u <;> decide)
/-- A loop that signs some nodes. -/
theorem lawC_signs {j} (hj : j ∉ p.C) (u : Use) {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p (primitives p κ K)) (b) :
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
    ∃ o tw, Gives gt gp z H E sign (l.mapM (noteSig κ K wd k)) w o { w with d := { w.d with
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
theorem calm_unmask (i u a) : Calm true (unmask t B i u a) := by
  unfold unmask; dsimp only
  generalize decide ((t.party, i) ∈ B.objections ∨ (i ∈ t.objected ∧ a.isSome = true)) = sp
  cases sp
  · exact ⟨rfl, fun _ => ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩⟩
  · exact ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
variable {D : Finset (Party p)} {h : Party p → Option (Head p)} {u : Party p → Option (Parcel (primitives p κ K))}
  {a : Party p → Option ((primitives p κ K).kem.CT × Key)} {s : Records.Sigs p (primitives p κ K)}
theorem evC_keys : evC gt z bk (each p.N fun i => (u i).elim (pure none) fun v => unmask t B i v (a i)) = keysOf gt (z.kem t.slot).2 t B u a := by
  rw [evC_each]; funext i; unfold keysOf
  rcases u i with _ | v
  · rfl
  unfold unmask
  dsimp only [Option.elim_some]
  generalize decide ((t.party, i) ∈ B.objections ∨ (i ∈ t.objected ∧ (a i).isSome = true)) = sp
  cases sp <;> rfl
variable (gt E t B D h u a) in
/-- The process after a test with no objection. -/
def tested (dk : Bytes) : TProc p κ K := if Passes gt dk t B D h u a then
    { t with keys := keysOf gt dk t B u a, points := pointsOf gt dk t B u a, seen := some ⟨D, [], firstOf E gt t B D h⟩ }
  else { t with keys := keysOf gt dk t B u a, halted := true }
theorem lawC_test (ok : t.com.Ok) (sub : D ⊆ t.com.members) (h₁ : evC gt z bk (signed enc t.duty.who B.sid h s)) (h₂ : Opens gt t B D h u)
    (h₃ : h t.party = t.own.map (·.1)) : lawC gt z R (test enc (mat E) t B D h u s a) bk =
    if (lateOf gt (z.kem t.slot).2 t B u a).Nonempty then lawC gt z R (do
      let σ ← each p.N fun i => if i ∈ lateOf gt (z.kem t.slot).2 t B u a then
        signOn enc t.party .objection (.objection (t.duty.who.keys t.party) (t.duty.who.vk i)) else pure none
      pure (({ sigs := σ } : Sent p (primitives p κ K)), { t with objected := t.objected ∪ lateOf gt (z.kem t.slot).2 t B u a })) bk
    else .pure (({}, tested gt E t B D h u a (z.kem t.slot).2), bk) := by
  have o₁ : (evC gt z bk (opened t.com t.party (rows t B) B D h u)).1 := by simp only [opened, evC_bind, evC_each, evC_pure, evC_hash]; exact h₂
  unfold test
  rw [lawC_step (o := false) (c := signed ..) (.map _ (.each fun _ => .elim trivial fun _ => calm_signedBy ..)), if_neg (not_not.2 h₁),
    lawC_step (o := false) (c := opened ..) (Calm.bind (.each fun _ => calm_hash _) fun _ => Calm.bind (.each fun _ => .ite
      (.elim (.pure _) fun _ => (calm_hash _).bind fun _ => calm_ask) (.pure _)) fun _ => trivial)]
  dsimp only
  rw [if_neg (not_not.2 ⟨o₁, h₃⟩), lawC_step (o := true) (.each fun _ => .elim (.pure _) fun _ => calm_unmask ..), evC_keys]
  refine (apply_ite (lawC gt z R · bk) _ _ _).trans (if_congr Iff.rfl rfl ?_)
  rw [lawC_step (o := false) (.each fun i => by split; exacts [.map _ calm_ask, .pure _]),
    show evC gt z bk (each p.N _) = pointsOf gt (z.kem t.slot).2 t B u a by
      rw [evC_each]; funext i; unfold pointsOf; cases keysOf gt (z.kem t.slot).2 t B u a i <;> cases u i <;> rfl]
  unfold tested
  have same : (∀ i ∈ D, ((keysOf gt (z.kem t.slot).2 t B u a i).isSome ∨ i = t.party) ∧ ∀ k ∈ h i,
      ∑ e, t.com.point t.party ^ e.val • Records.Typed.coefficients t.com (names B) i k.sums e =
        Engine.total ((evC gt z bk (opened t.com t.party (rows t B) B D h u)).2 i) (pointsOf gt (z.kem t.slot).2 t B u a i)) ↔
      Passes gt (z.kem t.slot).2 t B D h u a :=
    forall₂_congr fun i hi => and_congr_right fun _ => forall₂_congr fun k hk => by
      simp only [opened, evC_bind, evC_each, evC_pure, Option.mem_def.1 hk, Option.elim_some, if_pos (And.intro ok (sub hi))]; rfl
  by_cases q : Passes gt (z.kem t.slot).2 t B D h u a
  · rw [if_pos (same.2 q), if_pos q]
    unfold firstOf matrixOf
    cases t.duty.job
    · exact lawC_calm (o := false) (.map _ (calm_hash _)) _
    all_goals exact lawC_calm (o := false) ((Calm.map _ (calm_hash _)).bind fun _ => .map _ (calm_hash _)) _
  · rw [if_neg (mt same.1 q), if_neg q]; rfl

/-! ## The public checks -/
variable {x : Member} {y : Shade p} {c : Committee} {v : Locks p K} {n : ℕ} {wl : Wallet p}
theorem ora_reads : Reads (ora κ gt gp v c n wl sign) gt :=
  ⟨seen_digest, seen_view, seen_challenge, fun k sid _ _ hi hl => seen_kappa k sid hi hl, fun f k sid _ _ hi hl y _ => seen_mask k sid hi hl f y,
    fun k sid _ _ hi hl => seen_points k sid hi hl, rfl⟩
theorem gives_fits (B : Batch) (i l h b) : Gives gt gp z H E sign (fitsT κ K wd B i l h b) w (B.Fits (ora κ gt gp v c n wl sign) i l h b) w :=
  (Gives.dig 16 b).bind (.pure _)
theorem gives_wellFormed (e₁ : y.batch = x.batch) (e₂ : y.me = x.me) (e₃ : y.task = x.task) (header b) :
    Gives gt gp z H E sign (wellFormedT κ K wd y header b) w (x.wellFormed (ora κ gt gp v c n wl sign) header b) w := by
  unfold wellFormedT Member.wellFormed
  simp only [e₁, e₂, e₃]
  rcases parties b 0 x.batch.listed with _ | D
  · exact .pure _
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [show parcelAt x.batch x.me D D.length = x.parcelAt D D.length from rfl]
  rcases request b (x.parcelAt D D.length) D x.batch.f with _ | req
  · exact .pure _
  dsimp only [Option.bind_some]
  let O := ora κ gt gp v c n wl sign
  refine (Gives.mapM (v := fun k => let i := D.getD k 0; let h := (x.signedHeader D b k).take x.batch.headerLen
      (if i = x.me then h = header else x.batch.Fits O i x.me h (x.parcel D b k)) ∧
      x.task.who.signed O i "gyre/header" (x.batch.named O 14 i h) ((x.signedHeader D b k).drop x.batch.headerLen)) fun k _ => ?_).bind ?_
  · dsimp only
    split_ifs
    · exact (Gives.pure _).bind ((Gives.dig 14 _).bind (.pure _))
    · exact (gives_fits (c := c) (v := v) (n := n) (wl := wl) ..).bind ((Gives.dig 14 _).bind (.pure _))
  · rw [if_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]) rfl rfl]
    exact .pure _
end Gyre.Party.Many.Test
