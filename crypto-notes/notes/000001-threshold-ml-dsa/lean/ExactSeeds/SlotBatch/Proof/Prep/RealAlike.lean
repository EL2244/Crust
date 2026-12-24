import ExactSeeds.SlotBatch.Proof.Prep.RealBase
import SeedEngine.Proof.Layouts
/-! # Two hands that give the adversary the same values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ}
  {L : Reading G N} {A : Mat}
/-- After `r` named rounds, the two hands agree in known streams, open places, public values, sums and the test of gaps. -/
structure Alike (P : G.Program) (h h' : G.Hand) (e : G.Replies) (r : ℕ) : Prop where
  known : known h.t = known h'.t
  truth : ∀ x x' p how, P.Opens p how → P.round p ≤ r + 1 → P.truth h x (P.run h x e r) p = P.truth h' x' (P.run h' x' e r) p
  pub : ∀ x x', P.pub (P.run h x e r) = P.pub (P.run h' x' e r)
  sums : ∀ x x' p S term ws cut fixed y, P.role p = .sum S term ws cut fixed →
    ∑ j ∈ S \ G.corrupt, P.privately j (P.own j h (x j)) (P.run h x e r) y p + P.summed h (P.run h x e r) p =
    ∑ j ∈ S \ G.corrupt, P.privately j (P.own j h' (x' j)) (P.run h' x' e r) y p + P.summed h' (P.run h' x' e r) p
  gap : P.depth ≤ r → ∀ x x', (P.Linked → P.gap h (P.run h x e r) = 0) ↔ (P.Linked → P.gap h' (P.run h' x' e r) = 0)
theorem alike_las (hs : P.Shape X) (hp : Tame P) (h : G.Hand) (l e r) : Alike P { h with las := l } h e r where
  known := rfl
  truth x x' p _ _ _ := by rw [run_las hs hp h l x x', truth_las hs hp h l x x']
  pub x x' := by rw [run_las hs hp h l x x']
  sums x x' p S term ws cut fixed y _ := by
    rw [run_las hs hp h l x x', summed_las hs]
    exact congrArg (· + _) (sum_congr rfl fun j _ => privately_eq hp j h ..)
  gap _ x x' := by rw [run_las hs hp h l x x', gap_las hs]
theorem gives_of (hB : B.Sound) {s : Start B} {ξ o} (h : openedBy s ξ = o) : Gives s ξ o :=
  (exists_true hB s ξ).imp fun _ t => ⟨t, (opened_eq hB t).trans h⟩
theorem ties_early (hp : Prepares K L A P) {t ε e o r r'} (h : Ties (K.note L A P t ε e r' o)) (a : r ≤ r') :
    Ties (K.note L A P t ε e r o) := fun F y c => by
  have b : K.enters P F ≤ r := by by_contra b; simp [Link.note, b] at c
  have := h F y (by simpa [Link.note, b, b.trans a] using c)
  by_cases f : F = .round
  · subst f
    have n := hp.rounds.2
    simp only [Link.note, if_true, upTo_diff o (has := (K.enters P · ≤ r)) (by omega),
      upTo_diff o (has := (K.enters P · ≤ r')) (by omega)] at this ⊢
    exact this
  · rw [if_neg f] at this ⊢; exact this
theorem note_named (hp : Prepares K L A P) (t ε o) {e e' r} (h : ∀ p, P.round p ≤ r → e p = e' p) :
    K.note L A P t ε e r o = K.note L A P t ε e' r o := by
  unfold Link.note
  congr 1
  funext F
  exact if_ctx_congr Iff.rfl (fun c => congrArg _ (hp.early t e e' F fun p a => h p (a.trans c))) fun _ => rfl
theorem note_fit (hp : Prepares K L A P) {t ε e o r} (h : Ties (K.note L A P t ε e r o)) :
    (K.note L A P t ε e r o).seen = o.upTo (K.note L A P t ε e r o).Has ∧ Fit (K.note L A P t ε e r o) o := by
  have has : (K.note L A P t ε e r o).Has = (K.enters P · ≤ r) := funext fun F => by simp [Note.Has, Link.note]
  refine ⟨by rw [has]; rfl, h, fun c => ?_⟩
  have n := hp.rounds.2
  rw [has] at c ⊢
  exact ⟨by omega, upTo_diff o (has := (K.enters P · ≤ r)) (by omega)⟩
/-- The hand has the hidden stream of residues that open `o`. -/
def From (K : Link G Δ) (L : Reading G N) (A : Mat) (P : G.Program) (h : G.Hand) (ε : K.Spare) (o : Opened) (ξ : Residues)
    (κ : Δ.Rest) : Prop := P.Values h ∧ h.t G.plus = K.build P (known h.t) ε ξ κ ∧
  openedBy ((K.note L A P (known h.t) ε 0 0 o).start (heldParts (L.start Δ.rule P h.car) (L.req P))) ξ = o
theorem alike_ties (hB : B.Sound) (hs : P.Shape X) (hp : Prepares K L A P) {h h' : G.Hand} {ε o ξ ξ' κ κ' e r}
    (k : known h.t = known h'.t) (a : From K L A P h ε o ξ κ) (b : From K L A P h' ε o ξ' κ')
    (t : Ties (K.note L A P (known h.t) ε e r o)) : Alike P h h' e r := by
  have va (x r) := hp.values h x e r ε ξ κ o a.1 a.2.1 (gives_of hB a.2.2)
  have vb (x r) := hp.values h' x e r ε ξ' κ' o b.1 b.2.1 (gives_of hB b.2.2)
  simp only [← k] at vb
  have truth (x x' p how r') (c : r' ≤ r) (ho : P.Opens p how) (hr : P.round p ≤ r' + 1) :
      P.truth h x (P.run h x e r') p = P.truth h' x' (P.run h' x' e r') p :=
    ((va x r').1 (ties_early hp t c) p how ho hr).trans ((vb x' r').1 (ties_early hp t c) p how ho hr).symm
  refine ⟨k, fun x x' p how => truth x x' p how r le_rfl, fun x x' => funext fun p => ?_,
    fun x x' p S term ws cut fixed y c => ((va x r).2.1 p S term ws cut fixed y c).trans
      ((vb x' r).2.1 p S term ws cut fixed y c).symm, fun d x x' => ((va x r).2.2 d).1.trans ((vb x' r).2.2 d).1.symm⟩
  unfold Setting.Program.pub
  split
  next S φ how c =>
    have f : P.Formed p := by simp only [Setting.Program.Formed, c]
    have one : 1 ≤ P.round p := by have := (hs.places p).1; rw [Setting.Program.Fitted, c] at this; exact this.1
    by_cases d : P.round p ≤ r
    · obtain ⟨ρ, e'⟩ : ∃ ρ, P.round p = ρ + 1 := ⟨P.round p - 1, by omega⟩
      rw [run_later h x e e'.le (e' ▸ d), run_later h' x' e e'.le (e' ▸ d)]
      exact ((if_pos e').trans (if_pos f)).trans
        ((truth x x' p how ρ (by omega) ⟨S, φ, c⟩ e'.le).trans ((if_pos e').trans (if_pos f)).symm)
    · rw [run_early h x e (.inl (by omega)), run_early h' x' e (.inl (by omega))]
  next c => exact run_named _ _ _ _ _ _ (by simp only [Setting.Program.Formed, c, not_false_eq_true])
  next c => exact run_named _ _ _ _ _ _ (by simp only [Setting.Program.Formed, c, not_false_eq_true])
  rfl

/-! ## Records -/

/-- The private terms on the streams `t`. -/
def reterm (R : G.Record) (t : G.Sets → G.Stream) (p : G.Place) (j : G.H) := (R.terms p j).bind fun d => (R.priv j).bind fun x =>
  if h : Nonempty G.Entry then some (R.req.prog.privately j (R.req.prog.own j (R.hand t) x) 0 h.some p, d.2) else none
/-- The record of the functionality, from that of the simulator, the true values in `R` and the true streams. -/
def truly (S R : G.Record) (t : G.Sets → G.Stream) : G.Record :=
  { S with car := R.car, las := R.las, priv := R.priv, terms := reterm { S with car := R.car, las := R.las, priv := R.priv } t }
/-- The terms of a record are those of its streams, and its own lists are of places that the adversary names. -/
structure Kept (S : G.Record) (t : G.Sets → G.Stream) : Prop where
  terms : ∀ p j d, S.terms p j = some d → (S.priv j).isSome ∧ ∃ x e y, d.1 = S.req.prog.privately j (S.req.prog.own j (S.hand t) x) e y p
  own : ∀ p v, S.own p = some v → ¬ S.req.prog.Formed p
section
variable {S R : G.Record} {t t' : G.Sets → G.Stream} (hp : Plain S.req.prog) (hk : Kept S t')
  (priv : ∀ j, (R.priv j).isSome = (S.priv j).isSome)
include hp hk priv
theorem truly_terms (p j x e y) : (truly S R t).terms p j = (S.terms p j).map fun d =>
    (S.req.prog.privately j (S.req.prog.own j ((truly S R t).hand t) x) e y p, d.2) := by
  show reterm _ t p j = _
  unfold reterm
  cases c : S.terms p j with
  | none => rfl
  | some d =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((priv j).trans (hk.terms p j d c).1)
    simp only [ha, Option.bind_some, dif_pos (show Nonempty G.Entry from ⟨y⟩), Option.map_some]
    exact congrArg (fun z => some (z, d.2)) (privately_eq hp j _ ..)
variable (al : Alike S.req.prog ((truly S R t).hand t) (S.hand t') S.named S.stage)
include al
omit hp priv in
theorem allows_iff (x x' e) (hp : Plain S.req.prog) : (truly S R t).Allows t x e ↔ S.Allows t' x' e := by
  have pub := al.pub ((truly S R t).privs x) (S.privs x')
  have before (r) : S.req.prog.pub (S.req.prog.before r ((truly S R t).run t x)) = S.req.prog.pub (S.req.prog.before r (S.run t' x')) :=
    funext fun p => by
      have := congrFun pub p
      unfold Setting.Program.pub Setting.Program.before at *
      split at this <;> first | rfl | exact if_ctx_congr Iff.rfl (fun _ => this) fun _ => rfl
  unfold Setting.Record.Allows
  refine and_congr Iff.rfl (and_congr_right fun d => and_congr (by rw [show (truly S R t).req = S.req from rfl]; exact pub ▸ Iff.rfl)
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr (al.gap (S.req.prog.depth_le_span.trans d) _ _) ?_)))))
  · exact forall₂_congr fun j _ => forall₂_congr fun _ r => forall₂_congr fun _ _ => exists_congr fun e' =>
      and_congr Iff.rfl (by rw [← before]; rfl)
  · exact forall₂_congr fun p v => imp_congr_right fun c => by
      rw [show (truly S R t).run t x p = S.run t' x' p from run_named _ _ _ _ _ _ (hk.own p v c)]
  · exact iff_of_true (fun c j φ e => by rw [show (truly S R t).req = S.req from rfl, hp.claims] at e; cases e)
      fun c j φ e => by rw [hp.claims] at e; cases e
  · exact iff_of_true (fun _ _ _ => hp.tests ..) fun _ _ _ => hp.tests ..
theorem shown_eq' {i : G.H} (hi : i ∉ G.corrupt) (x x' r e y y' off u) {p S' term ws cut fixed}
    (c : S.req.prog.role p = .sum S' term ws cut fixed) :
    (truly S R t).shownTerms t x i r (S.req.prog.privately i (S.req.prog.own i ((truly S R t).hand t) x) e y) off u p =
      S.shownTerms t' x' i r (S.req.prog.privately i (S.req.prog.own i (S.hand t') x') e y') off u p := by
  unfold Setting.Record.shownTerms
  have snd : S.req.prog.senders (.prog p) = S' := by simp only [Setting.Program.senders, c]
  simp only [show (truly S R t).req = S.req from rfl, snd]
  refine if_ctx_congr Iff.rfl (fun m => if_ctx_congr ?_ (fun all => ?_) fun _ => rfl) fun _ => rfl
  · simp only [truly_terms hp hk priv p _ x e y, Option.isSome_map]
  have mem : i ∈ S' \ G.corrupt := mem_sdiff.2 ⟨m.2, hi⟩
  have key := al.sums ((truly S R t).privs x) (S.privs x') p S' term ws cut fixed y c
  rw [← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem] at key
  have e₁ : ∑ l ∈ (S' \ G.corrupt).erase i, (((truly S R t).terms p l).map fun y => y.1 - y.2).getD 0 =
      ∑ l ∈ (S' \ G.corrupt).erase i, (S.req.prog.privately l (S.req.prog.own l ((truly S R t).hand t) ((truly S R t).privs x l))
        ((truly S R t).run t x) y p - ((S.terms p l).map (·.2)).getD 0) := sum_congr rfl fun l hl => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (all l hl)
    rw [truly_terms hp hk priv p l _ _ y, hd]; rfl
  have e₂ : ∑ l ∈ (S' \ G.corrupt).erase i, ((S.terms p l).map fun y => y.1 - y.2).getD 0 =
      ∑ l ∈ (S' \ G.corrupt).erase i, (S.req.prog.privately l (S.req.prog.own l (S.hand t') (S.privs x' l)) (S.run t' x') y p -
        ((S.terms p l).map (·.2)).getD 0) := sum_congr rfl fun l hl => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (all l hl)
    obtain ⟨a, b, z, q⟩ := (hk.terms p l d hd).2
    rw [hd, privately_eq hp l _ _ a _ b _ z, ← q]; rfl
  rw [e₁, e₂, sum_sub_distrib, sum_sub_distrib, privately_eq hp i _ x ((truly S R t).privs x i) e ((truly S R t).run t x) y y,
    privately_eq hp i _ x' (S.privs x' i) e (S.run t' x') y' y]
  unfold Setting.Record.run at *
  have move (a s o m D : (G.kind (G.sort p)).V) : a + s + o + (m - D) = a + m + s + (o - D) := by abel
  exact (move ..).trans ((congrArg (· + (off p - _)) key).trans (move ..).symm)
theorem enter_eq {i : G.H} (hi : i ∉ G.corrupt) {x x'} (hx' : S.priv i = some x') (r e y y' off u) :
    (truly S R t).enter t x i r e y off u = ((S.enter t' x' i r e y' off u).1, truly (S.enter t' x' i r e y' off u).2 R t) ∧
      Kept (S.enter t' x' i r e y' off u).2 t' := by
  have own : ((truly S R t).enter t x i r e y off u).2.own = (S.enter t' x' i r e y' off u).2.own ∧
      ((truly S R t).enter t x i r e y off u).1 = (S.enter t' x' i r e y' off u).1 := by
    have b := hp.roles
    constructor <;> funext p <;> have b := b p <;> simp only [Setting.Record.enter, show (truly S R t).req = S.req from rfl] <;>
      cases c : S.req.prog.role p <;> rw [c] at b <;> dsimp only
    any_goals rfl
    all_goals first | exact False.elim b | skip
    · exact congrArg (Option.or · _) (if_congr Iff.rfl
        (if_ctx_congr Iff.rfl (fun a => congrArg _ (input_eq hp c (a.1 ▸ a.2) al.known ..)) fun _ => rfl) rfl)
    · refine congrArg (Option.getD · 0) ?_
      exact if_congr Iff.rfl (if_ctx_congr Iff.rfl (fun a => congrArg _ (input_eq hp c (a.1 ▸ a.2) al.known ..)) fun _ => rfl) rfl
    · rw [shown_eq' hp hk priv al hi x x' r e y y' off u c]
  have kept : Kept (S.enter t' x' i r e y' off u).2 t' := by
    refine ⟨fun p j d c => ?_, fun p v c => ?_⟩
    · simp only [Setting.Record.enter] at c
      have : S.terms p j = some d ∨ j = i ∧ d.1 = S.req.prog.privately i (S.req.prog.own i (S.hand t') x') e y' p := by
        revert c
        cases S.req.prog.role p <;> dsimp only <;> intro c
        all_goals first | exact .inl c | skip
        split_ifs at c
        · by_cases a : j = i
          · subst a
            rw [update_self] at c
            exact .inr ⟨rfl, by rw [← Option.some.inj c]⟩
          · rw [update_of_ne a] at c; exact .inl c
        · exact .inl c
      rcases this with c | ⟨rfl, c⟩
      exacts [hk.terms p j d c, ⟨hx' ▸ rfl, x', e, y', c⟩]
    · simp only [Setting.Record.enter] at c
      rcases Option.or_eq_some_iff.1 c with c | ⟨-, c⟩
      · show ¬ S.req.prog.Formed p
        unfold Setting.Program.Formed
        split_ifs at c
        split at c
        next a => split_ifs at c with m; rw [a]; exact not_not.2 (m.1 ▸ m.2)
        next a => rw [a]; exact not_false
        cases c
      · exact hk.own p v c
  refine ⟨Prod.ext own.2 ?_, kept⟩
  have terms : ((truly S R t).enter t x i r e y off u).2.terms = (truly (S.enter t' x' i r e y' off u).2 R t).terms := by
    funext p j
    rw [truly_terms (S := (S.enter t' x' i r e y' off u).2) hp kept priv p j x e y]
    simp only [Setting.Record.enter, show (truly S R t).req = S.req from rfl]
    cases c : S.req.prog.role p <;> dsimp only
    all_goals first | exact truly_terms hp hk priv p j x e y | skip
    split_ifs
    · by_cases a : j = i
      · subst a
        rw [update_self, update_self, shown_eq' hp hk priv al hi x x' r e y y' off u c]; rfl
      · rw [update_of_ne a, update_of_ne a]; exact truly_terms hp hk priv p j x e y
    · exact truly_terms hp hk priv p j x e y
  show ({ truly S R t with given := _, own := _, terms := _ } : G.Record) = _
  exact congrArg₂ (fun a b => ({ truly S R t with given := Setting.put S.given i r (some e), own := a, terms := b } : G.Record)) own.1 terms
end
end ExactSeeds.SlotBatch.Prep.Proof.Sim
