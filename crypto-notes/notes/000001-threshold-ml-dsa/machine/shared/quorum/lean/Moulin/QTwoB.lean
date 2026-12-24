import Moulin.QTwoA
import Model.S2.Emb
/-! The store over the oracle on Pt and the store of the game with two oracles, step by step. -/
namespace Threshold.Moulin.Two
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Classical
open E2E.S2.Emb (run2 run2_some run2_none run2_kem via_mapP)
attribute [local irreducible] unifT

abbrev CT := Table RCall Big
/-- The store with other tables. -/
def mir (s : BK) (τ : Table Bytes Y) (r : CT) : BSt K := { s.1 with τ := τ, ro := r }
/-- The table t on Pt holds the table τ of H, the table L of the model, hedges and keys. The calls noted in s lie in L. -/
structure Both (s : BK) (t : Table Pt Big) (τ : Table Bytes Y) (L : CT) : Prop where
  h : ∀ x, look τ x = (look t (.h x)).map Big.y
  tab : ∀ c, look L c = look t (.ro c)
  sub : ∀ c b, look s.1.ro c = some b → look L c = some b
  hedge : ∀ p, look s.1.hedges p = (look t (.hedge p)).map Big.y
  key : ∀ p, s.2.keys p = (look t (.key p)).map keysOf
  made : s.2.made = []
section
variable (nk : Nat) (f : (BA K × BK) × Table Pt Big → Rat) (f' : (((BA K × BSt K) × CT) × KSt K.toKem) × CT → Rat)
def Sm2 (x : PP (BA K × BK)) (t : Table Pt Big) (y : S2.OK K (BA K × BSt K)) (r : CT) (k : KSt K.toKem) (L : CT) : Prop :=
  (x.run (lazy (univ Big)) t).E f = ((run2 (kstep nk) y r k).run (lazy (univ Big)) L).E f'
variable {nk f f'} {s : BK} {t : Table Pt Big} {τ : Table Bytes Y} {L : CT}
theorem ro2 (h : Both s t τ L) (c : RCall) {F : BK → Big → PP (BA K × BK)} {G : Big → S2.OK K (BA K × BSt K)}
    (hF : ∀ (r : CT) b t' L', Both ({ s.1 with ro := r }, s.2) t' τ L' → Sm2 nk f f' (F ({ s.1 with ro := r }, s.2) b) t' (G b) r s.2 L') :
    Sm2 nk f f' (roP s c F) t (S2.rd c G) s.1.ro s.2 L := by
  unfold Sm2 roP S2.rd
  cases m : look s.1.ro c with
  | some b =>
    rw [run2_some _ _ m]
    simp only [Prog.run, E_bind]
    rw [E_lazy_some (show look t (.ro c) = some b from (h.tab c).symm.trans (h.sub c b m))]
    dsimp only
    rw [keep_some m]
    exact hF s.1.ro b t L h
  | none =>
    rw [run2_none _ _ m]
    simp only [Prog.run, E_bind]
    refine lazy_pair (φ := id) (fun _ => rfl) ((h.tab c).trans (Option.map_id_apply ..).symm) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_none m]
      refine hF _ a t L ⟨h.h, h.tab, fun x z y => ?_, h.hedge, h.key, h.made⟩
      by_cases q : c = x
      · subst q; simp only [look, if_true] at y; cases y; exact e
      · simp only [look, q, if_false] at y; exact h.sub x z y
    · dsimp only; rw [keep_none m]
      refine hF _ a _ _ ⟨fun x => by simpa [look] using h.h x, fun x => by simp only [look, Pt.ro.injEq, h.tab, id], fun x z y => ?_,
        fun x => by simpa [look] using h.hedge x, fun x => by simpa [look] using h.key x, h.made⟩
      by_cases q : c = x
      · subst q; simp only [look, if_true] at y ⊢; exact y
      · simp only [look, q, if_false] at y ⊢; exact h.sub x z y
theorem key2 (h : Both s t τ L) (p : Party) {β : Type} {F : BK → Bytes × Bytes → PP (BA K × BK)}
    {D : KSt K.toKem → Bytes × Bytes → Dist β} {g : β → Rat}
    (hF : ∀ (k : KSt K.toKem) x t', Both (s.1, k) t' τ L → ((F (s.1, k) x).run (lazy (univ Big)) t').E f = (D k x).E g) :
    ((keyP nk s p F).run (lazy (univ Big)) t).E f = (withKey K.toKem nk s.2 p D).E g := by
  unfold keyP withKey
  cases e : s.2.keys p with
  | some x => exact hF s.2 x t h
  | none =>
    dsimp only
    split
    · rw [E_run_fail, E_zero_dist]
    · have n : look t (.key p) = none := by have := h.key p; rw [e] at this; exact Option.map_eq_none_iff.1 this.symm
      simp only [Prog.run, E_bind, E_map]
      rw [E_lazy_none n]
      refine Eq.trans (E_congr _ fun b => hF _ (keysOf b) _ ⟨fun x => by simpa [look] using h.h x, fun x => by simpa [look] using h.tab x,
        h.sub, fun x => by simpa [look] using h.hedge x, fun x => ?_, h.made⟩) ?_
      · by_cases c : x = p
        · subst c; simp [look, E2E.upd]
        · have c' : ¬ p = x := fun z => c z.symm
          simpa [look, E2E.upd, c, c'] using h.key x
      · refine (E_bigY fun y => (D { s.2 with keys := E2E.upd s.2.keys p (some (Kem.keyGen (bytesOf y))), nk := s.2.nk + 1 }
          (Kem.keyGen (bytesOf y))).E g).trans ?_
        rw [← y_unif]
        exact Orc.unifT_bytes 64 fun z => (D { s.2 with keys := E2E.upd s.2.keys p (some (Kem.keyGen z)), nk := s.2.nk + 1 }
          (Kem.keyGen z)).E g
theorem kem_run (q : KemQ K.toKem) (F : Big ⊕ KemA K.toKem → S2.OK K (BA K × BSt K)) (r : CT) (k : KSt K.toKem) :
    ((run2 (kstep nk) (.ask (.inr q) F) r k).run (lazy (univ Big)) L).E f' =
      (kstep nk k q).E fun z => ((run2 (kstep nk) (F (.inr z.1)) r z.2).run (lazy (univ Big)) L).E f' := E_bind ..
theorem up_run (q : KemQ K.toKem) (F : KemA K.toKem → KP K (BA K × BSt K)) (r : CT) (k : KSt K.toKem) :
    ((run2 (kstep nk) (S2.upK (.ask q F)) r k).run (lazy (univ Big)) L).E f' =
      (kstep nk k q).E fun z => ((run2 (kstep nk) (S2.upK (F z.1)) r z.2).run (lazy (univ Big)) L).E f' := by
  rw [S2.upK]; exact kem_run ..
theorem coin_run {β : Type} (d : Dist β) (F : β → S2.OK K (BA K × BSt K)) (r : CT) (k : KSt K.toKem) :
    ((run2 (kstep nk) (.coin d F) r k).run (lazy (univ Big)) L).E f' =
      d.E fun z => ((run2 (kstep nk) (F z) r k).run (lazy (univ Big)) L).E f' := E_bind ..
theorem fail_run (r : CT) (k : KSt K.toKem) : ((run2 (kstep nk) Prog.fail r k).run (lazy (univ Big)) L).E f' = 0 :=
  (coin_run ..).trans (E_zero_dist _)
variable (hf : ∀ a s t τ r L, Both s t τ L → f ((a, s), t) = f' ((((a, mir s τ r), s.1.ro), s.2), L))
include hf
theorem ret2 (h : Both s t τ L) (a : BA K) (r : CT) : Sm2 nk f f' (.ret (a, s)) t (.ret (a, mir s τ r)) s.1.ro s.2 L :=
  (E_pure ..).trans ((hf a s t τ r L h).trans (E_pure ..).symm)
theorem give2 (h : Both s t τ L) (v : Bytes) (r : CT) : Sm2 nk f f' (giveP s v) t (S2.upK ((mir s τ r).give v)) s.1.ro s.2 L :=
  ret2 (s := ({ s.1 with vals := s.1.vals ++ [v] }, s.2)) hf ⟨h.h, h.tab, h.sub, h.hedge, h.key, h.made⟩ _ r
theorem enc2 (h : Both s t τ L) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) (r : CT) :
    Sm2 nk f f' (encP' s sv tk i j e) t (S2.encP (mir s τ r) sv tk i j e) s.1.ro s.2 L :=
  ro2 h _ fun r' b _ _ h => ret2 (s := ({ s.1 with ro := r', vals := s.1.vals ++ [bytesOf (encI e (coinsOf b)).2] }, s.2)) hf
    ⟨h.h, h.tab, h.sub, h.hedge, h.key, h.made⟩ _ r
omit hf in
theorem tags2 (th : Y) (i : Place) (w : Wt) (l : List (Place × Nat)) {r : CT} (h : Both ({ s.1 with ro := r }, s.2) t τ L)
    {F : BK → List Bytes → PP (BA K × BK)} {G : List Bytes → S2.OK K (BA K × BSt K)}
    (hF : ∀ (r : CT) b t' L', Both ({ s.1 with ro := r }, s.2) t' τ L' → Sm2 nk f f' (F ({ s.1 with ro := r }, s.2) b) t' (G b) r s.2 L') :
    Sm2 nk f f' (tagsP th i w l ({ s.1 with ro := r }, s.2) F) t (S2.tagsP s.1.val th i w l G) r s.2 L := by
  induction l generalizing r t L F G with
  | nil => exact hF r [] t L h
  | cons x l ih => exact ro2 (s := ({ s.1 with ro := r }, s.2)) h _ fun r a t L h => ih h fun r z t L h => hF r _ t L h
theorem box2 (cd : Codec) (cm : Nat) (h : Both s t τ L) (q : BQ K) :
    Sm2 nk f f' (boxP cd nk cm s q) t (S2.boxP cd cm (mir s τ s.1.ro) q) s.1.ro s.2 L := by
  cases q with
  | hash x =>
    refine Eq.trans ?_ (coin_run (lazy (univ Y) τ x) (fun z => .ret (.y z.1, mir s z.2 s.1.ro)) ..).symm
    simp only [boxP, Prog.run, E_bind]
    refine lazy_pair E_bigY (h.h x) (fun a _ _ => ?_) fun _ a => ?_
    · exact ret2 (nk := nk) (s := ({ s.1 with τ := keep s.1.τ x a.y }, s.2)) hf ⟨h.h, h.tab, h.sub, h.hedge, h.key, h.made⟩ _ _
    · refine ret2 (nk := nk) (s := ({ s.1 with τ := keep s.1.τ x a.y }, s.2)) hf ⟨fun z => ?_, fun z => by simpa [look] using h.tab z, h.sub,
        fun z => by simpa [look] using h.hedge z, fun z => by simpa [look] using h.key z, h.made⟩ _ _
      by_cases c : x = z
      · subst c; simp [look]
      · simpa [look, c] using h.h z
  | hedge p =>
    refine Eq.trans ?_ (coin_run (lazy (univ Y) s.1.hedges p)
      (fun z => S2.upK ((mir ({ s.1 with hedges := z.2 }, s.2) τ s.1.ro).give (bytesOf z.1))) ..).symm
    simp only [boxP, Prog.run, E_bind]
    refine lazy_pair E_bigY (h.hedge p) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact give2 (nk := nk) hf h _ _
    · dsimp only; rw [keep_none e]
      refine give2 (nk := nk) (s := ({ s.1 with hedges := (p, a.y) :: s.1.hedges }, s.2)) hf ⟨fun z => by simpa [look] using h.h z,
        fun z => by simpa [look] using h.tab z, h.sub, fun z => ?_, fun z => by simpa [look] using h.key z, h.made⟩ _ _
      by_cases c : p = z
      · subst c; simp [look]
      · simpa [look, c] using h.hedge z
  | ek p =>
    show Sm2 nk f f' _ t (S2.upK (box cd cm (mir s τ s.1.ro) (.ek p))) s.1.ro s.2 L
    unfold Sm2
    simp only [boxP, box]
    rw [up_run, kstep_ek]
    refine key2 h p fun k x t h => ?_
    rw [E_pure]; exact ret2 (nk := nk) hf h _ _
  | dec p ct =>
    show Sm2 nk f f' _ t (S2.upK (box cd cm (mir s τ s.1.ro) (.dec p ct))) s.1.ro s.2 L
    unfold Sm2
    simp only [boxP, box]
    rw [up_run, kstep_dec nk h.made]
    refine key2 h p fun k x t h => ?_
    rw [E_pure]; exact give2 (nk := nk) hf h _ _
  | enc sv tk i j p =>
    refine Eq.trans ?_ (kem_run (.ek p) _ ..).symm
    rw [kstep_ek]
    simp only [boxP]
    refine key2 h p fun k x t h => ?_
    rw [E_pure]
    show Sm2 nk f f' (if (look s.1.ro (.key (s.1.val sv) (.coins tk i j x.1))).isSome then _ else if cm ≤ s.1.cnt p then _ else _) t
      (if (look s.1.ro (.key (s.1.val sv) (.coins tk i j x.1))).isSome then _ else if cm ≤ s.1.cnt p then _ else _) s.1.ro k L
    split
    · exact enc2 (nk := nk) hf h ..
    · split
      · exact (E_run_fail ..).trans (fail_run ..).symm
      · exact enc2 (nk := nk) (s := ({ s.1 with cnt := E2E.upd s.1.cnt p (s.1.cnt p + 1) }, k)) hf
          ⟨h.h, h.tab, h.sub, h.hedge, h.key, h.made⟩ ..
  | ro c => unfold boxP S2.boxP; refine ro2 h _ fun r _ _ _ h => ?_; exact ret2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | derive x c => unfold boxP S2.boxP; refine ro2 h _ fun r _ _ _ h => ?_; exact give2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | encTo sv tk i j e => exact enc2 hf h ..
  | pair a b i j cx lo hi =>
    unfold boxP S2.boxP; refine ro2 h _ fun r _ _ _ h => ?_
    refine ro2 (s := ({ s.1 with ro := r }, s.2)) h _ fun r _ _ _ h => ?_
    exact give2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | eval x c => unfold boxP S2.boxP; refine ro2 h _ fun r _ _ _ h => ?_; exact ret2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | check x c n tag => unfold boxP S2.boxP; refine ro2 h _ fun r _ _ _ h => ?_; exact ret2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | vkey th i w l =>
    unfold boxP S2.boxP; refine tags2 th i w l (r := s.1.ro) h fun r _ _ _ h => ?_
    exact give2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | «seal» sk th i w m hs =>
    unfold boxP S2.boxP; refine ro2 h _ fun r _ _ _ h => ?_; exact ret2 (s := ({ s.1 with ro := r }, s.2)) hf h _ _
  | sum sk b => exact ret2 hf h _ _
  | mention y => exact ret2 hf h _ _
  | tell y => exact ret2 hf h _ _
end

theorem via2 (cd : Codec) (nk cm : Nat) {α : Type} (f : (α × BK) × Table Pt Big → Rat) (f' : ((α × BSt K) × KSt K.toKem) × CT → Rat)
    (hf : ∀ a s t τ L, Both s t τ L → f ((a, s), t) = f' (((a, mir s τ s.1.ro), s.2), L)) (T : BP K α) :
    ∀ s t τ L, Both s t τ L → ((T.via (boxP cd nk cm) s).run (lazy (univ Big)) t).E f =
      (((T.via (S2.realE (fun _ => True) cd cm) (mir s τ s.1.ro)).via (S2.kemIn (kstep nk)) s.2).run (lazy (univ Big)) L).E f' := by
  induction T with
  | ret a => intro s t τ L h; exact (E_pure ..).trans ((hf a s t τ L h).trans (E_pure ..).symm)
  | coin d k ih => intro s t τ L h; exact (E_bind ..).trans ((E_congr _ fun b => ih b s t τ L h).trans (E_bind ..).symm)
  | ask q k ih =>
    intro s t τ L h
    rw [Prog.via, Prog.via, via_bind, E_run_bind, E_run_bind, S2.realE, via_mapP, E_run_map]
    exact box2 (fun a s t τ r L h => ih a s t τ L h) cd cm h q
end Threshold.Moulin.Two
