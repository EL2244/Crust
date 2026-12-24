import Frm.PubMain
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb L X O A C A' C' : Type} {Z : Par X O} {B : BoxPar Pt X O} {S : Src Pt Pb X A C}
abbrev OA (Pt L X O A : Type) := (Pt × Act Pt) ⊕ (BN Pt (L ⊕ Nat) X O ⊕ A)
abbrev OC (Pt L X O C : Type) := Unit ⊕ (BD Pt (L ⊕ Nat) X O ⊕ C)
abbrev MS (S : Src Pt Pb X A C) (L O : Type) := BO Pt Pb L X O × (PSt Pt Pb X × S.σ)
noncomputable def puN (Z : Par X O) (B : BoxPar Pt X O) : Got Pt O → Pt × Act Pt → LP Pt Pb L X O (Unit × Got Pt O) := (publish Z B).net
noncomputable def inN (B : BoxPar Pt X O) : BI Pt Pb L X O → BN Pt (L ⊕ Nat) X O → SP Pt Pb X (BD Pt (L ⊕ Nat) X O × BI Pt Pb L X O) := (box B).net
noncomputable def ouN (B : BoxPar Pt X O) : BO Pt Pb L X O → BN Pt L X O → SP Pt (Pb × Option O) X (BD Pt L X O × BO Pt Pb L X O) := (box B).net
noncomputable def inA (B : BoxPar Pt X O) : Step (BI Pt Pb L X O × S.σ) (BN Pt (L ⊕ Nat) X O ⊕ A) (BD Pt (L ⊕ Nat) X O ⊕ C) := ((box B).on S).adv
noncomputable def lowA (Z : Par X O) (x0 : X) : Step (PSt Pt Pb X × S.σ) (PN Pt ⊕ A) (Option O ⊕ C) := ((shown Z x0).on S).adv
noncomputable def mA (Z : Par X O) (B : BoxPar Pt X O) : Step (MS S L O) (IA Pt L X O A) (IC Pt L X O C) := ((box B).on ((shown Z B.x0).on S)).adv
noncomputable def lA (Z : Par X O) (B : BoxPar Pt X O) : Step (LS S L O) (OA Pt L X O A) (OC Pt L X O C) := ((publish Z B).on ((box B).on S)).adv
noncomputable def rA (Z : Par X O) (B : BoxPar Pt X O) : Step (RS S L O) (OA Pt L X O A) (OC Pt L X O C) :=
  ((sim Z B A C).on ((box B).on ((shown Z B.x0).on S))).adv
theorem lA_act (g b s q) (G : _ × LS S L O → Rat) : (lA Z B (g, (b, s)) (.inl q)).E G =
    ((puN Z B g q).run (wrap (inH B) S.hon) (b, s)).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem lA_low (g x q) (G : _ × LS S L O → Rat) : (lA Z B (g, x) (.inr q)).E G = (inA B x q).E fun r => G (.inr r.1, (g, r.2)) := E_map _ _ _
theorem inA_net (b s q) (G : _ × (BI Pt Pb L X O × S.σ) → Rat) : (inA B (b, s) (.inl q)).E G =
    ((inN B b q).run S.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem inA_src (b s a) (G : _ × (BI Pt Pb L X O × S.σ) → Rat) : (inA B (b, s) (.inr a)).E G =
    (S.adv s a).E fun r => G (.inr r.1, (b, r.2)) := E_map _ _ _
theorem rA_eq (t x q) (G : _ × RS S L O → Rat) : (rA Z B (t, x) q).E G =
    ((step Z B A C t q).run (mA Z B) x).E fun r => G (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
theorem mA_net (b x q) (G : _ × MS S L O → Rat) : (mA Z B (b, x) (.inl q)).E G =
    ((ouN B b q).run (wrap (shH Z B.x0) S.hon) x).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem mA_low (b x q) (G : _ × MS S L O → Rat) : (mA Z B (b, x) (.inr q)).E G = (lowA Z B.x0 x q).E fun r => G (.inr r.1, (b, r.2)) := E_map _ _ _
theorem low_net (x0 : X) (p s q) (G : _ × (PSt Pt Pb X × S.σ) → Rat) : (lowA Z x0 (p, s) (.inl q)).E G =
    ((shN Z x0 p q).run S.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem low_src (x0 : X) (p s a) (G : _ × (PSt Pt Pb X × S.σ) → Rat) : (lowA Z x0 (p, s) (.inr a)).E G =
    (S.adv s a).E fun r => G (.inr r.1, (p, r.2)) := E_map _ _ _
theorem E_withLog {α : Type} (b x) (k : _ → Prog (IA Pt L X O A) (IC Pt L X O C) α) (G : _ × MS S L O → Rat) :
    ((withLog k).run (mA Z B) (b, x)).E G = ((k b.log).run (mA Z B) (b, x)).E G := by
  have o : ouN B b .log = .ret (.log b.log, b) := rfl
  unfold withLog; rw [E_ask, mA_net, o, E_ret]
theorem readAll_supp {σ : Type} (st : Step σ (Pt × Nat) (Option (Pb × X))) (i : Pt) (l : List Nat) (c : Cache Pb X) (s : σ) {F F' : _ → Rat}
    (h : ∀ b d t, CExt c d → (b = true → ∀ g ∈ l, (d g).isSome = true) → F ((b, d), t) ≤ F' ((b, d), t)) :
    ((readAll i l c).run st s).E F ≤ ((readAll i l c).run st s).E F' := by
  induction l generalizing c s with
  | nil => unfold readAll; rw [E_ret, E_ret]; exact h _ _ _ (CExt.refl _) fun _ _ x => nomatch x
  | cons g l ih =>
    unfold readAll; rw [E_run_bind, E_run_bind, E_read1, E_read1]
    refine E_mono _ fun r => ?_
    obtain ⟨_ | x, s'⟩ := r
    · simp only [rd, Option.isSome_none, Bool.false_eq_true, if_false, E_ret]; exact h _ _ _ (CExt.refl _) nofun
    · have k := keep_some c g x
      simp only [rd, Option.isSome_map, k, if_true]
      refine ih _ _ fun b d t e a => h b d t ((keep_ext c g x).trans e) fun hb g' m => ?_
      rcases List.mem_cons.1 m with rfl | m
      · exact CExt.some e k
      · exact a hb g' m

theorem adv_le (hB : B.Reads) {a : LS S L O} {b : RS S L O} (q) (e : Top Z B a b) (f : _ × LS S L O → Rat) (f' : _ × RS S L O → Rat)
    (hf : ∀ x y y', Top Z B y y' → f (x, y) ≤ f' (x, y')) : (lA Z B a q).E f ≤ (rA Z B b q).E f' := by
  obtain ⟨got, bi, s⟩ := a; obtain ⟨t, bo, p, s'⟩ := b
  obtain ⟨st, h⟩ := e; dsimp only at st h; subst st
  rw [rA_eq]
  rcases q with ⟨i, ⟨g, W⟩ | ⟨g, W⟩⟩ | (_ | ⟨i, r⟩) | a
  · rw [lA_act]
    cases x : Z.ψ g with
    | none => simp only [puN, publish, step, x, E_ret]; exact hf _ _ _ ⟨rfl, h⟩
    | some φ =>
      have u : puN (Pb := Pb) (L := L) Z B got (i, .ask g W) = (call (.opn i (rq Z g W φ))).map fun _ => ((), got) := by simp only [puN, publish, x]
      rw [u, E_run_map, E_call, E_wrap, in_opn]; simp only [step, x]
      by_cases c : B.cor i = false ∧ i ∈ W ∧ B.Q W ∧ B.adm (Z.D g) φ
      · have v : shN Z B.x0 p (.look i g) = (readAll i (Z.D g) p.c).map fun r =>
            (if r.1 then some (φ (r.2.val B.x0)) else none, { p with c := r.2, seen := if r.1 then g :: p.seen else p.seen }) := by
          simp only [shN, shown, x]
        rw [if_pos c, if_pos (show B.cor i = false ∧ i ∈ (rq Z g W φ).W ∧ B.Q (rq Z g W φ).W ∧ B.adm (rq (L := L) Z g W φ).G (rq (L := L) Z g W φ).fn from c),
          E_run_map, E_ask, mA_low, low_net, v, E_run_map, h.c]
        refine readAll_supp _ i (Z.D g) p.c s fun y d s' e al => ?_
        have k := h.grow e (CExt.refl _) (h.cr.ext hB e)
        cases y
        · simp only [Bool.false_eq_true, if_false, E_ret]; exact hf _ _ _ ⟨rfl, k⟩
        · simp only [if_true, E_withLog, E_ret]
          refine hf _ _ (_, (bo, (_, s'))) ⟨rfl, { k with
            log := ?_, len := Nat.le_refl _, askL := fun j r v => ?_, askR := fun j r v g' y => ?_, seen := fun j g' W' φ' y z => ?_ }⟩
          · show _ :: bi.log = SS.cur _ _
            unfold SS.cur; rw [h.log, Nat.sub_self]; rfl
          · rw [List.mem_cons, ← h.askL]; exact ⟨fun y => y.resolve_left nofun, Or.inr⟩
          · show _ ∈ _ :: bi.log ↔ _ ∈ _ :: t.cur bo.log
            rw [h.log]; exact Iff.rfl
          · by_cases n : g' = g
            · subst n; exact ⟨List.mem_cons_self, fun φ'' w => by rw [x] at w; cases w; exact ⟨c.2.2.2, al rfl⟩⟩
            · have := k.seen j g' W' φ' (y.imp_right fun ⟨v, m⟩ => ⟨v, (h.askR _ _ _ g' rfl).1 (h.log ▸
                (List.mem_cons.1 m).resolve_left fun w => n (by cases w; rfl))⟩) z
              exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
      · rw [if_neg c, if_neg (show ¬ (B.cor i = false ∧ i ∈ (rq Z g W φ).W ∧ B.Q (rq Z g W φ).W ∧ B.adm (rq (L := L) Z g W φ).G (rq (L := L) Z g W φ).fn) from c),
          E_ret, E_ret]
        exact hf _ _ _ ⟨rfl, h⟩
  · rw [lA_act]
    cases x : Z.ψ g with
    | none => simp only [puN, publish, step, x, E_ret]; exact hf _ _ _ ⟨rfl, h⟩
    | some φ =>
      have u : puN (Pb := Pb) (L := L) Z B got (i, .take g W) = (call (.get i (rq Z g W φ))).map fun a => match a with
          | .val (some v) => ((), put got i (put (got i) g (some v))) | _ => ((), got) := by simp only [puN, publish, x]; rfl
      rw [u, E_run_map, E_call, E_wrap, in_get, E_ret]; simp only [step, x]
      by_cases m : (i, rq Z g W φ) ∈ t.al
      · obtain ⟨sn, fm⟩ := h.seen i g W φ (.inl m) x
        have v : shN Z B.x0 p (.take i g) = .ret (none, { p with taken := (i, g) :: p.taken }) := by simp only [shN, shown, if_pos sn]
        rw [if_pos m, if_pos ((h.alR i _ g rfl).2 m), E_ask, mA_low, low_net, v, E_ret]; dsimp only; rw [E_ret]
        have pt : ∀ j g', put got i (put (got i) g (some (φ (bi.c.val B.x0)))) j g' =
            if (j, g') = (i, g) then some (φ (p.c.val B.x0)) else got j g' := fun j g' => by
          by_cases y : j = i <;> by_cases z : g' = g <;> simp [put, y, z, h.c]
        refine hf _ _ (t, (bo, (_, s))) ⟨rfl, { h with cr := ⟨fun j g' => ?_, fun j g' y => ?_, h.cr.co⟩ }⟩
        · show (put got i (put (got i) g (some (φ (bi.c.val B.x0)))) j g').isSome = true ↔ _ ∧ _ ∈ _ :: _
          rw [pt, List.mem_cons]; split
          · next y => cases y; simp [x]
          · next y => rw [h.cr.tk]; simp [y]
        · show put got i (put (got i) g (some (φ (bi.c.val B.x0)))) j g' = _ ∧ _
          change (put got i (put (got i) g (some (φ (bi.c.val B.x0)))) j g').isSome = true at y
          rw [pt] at y ⊢; split
          · next z => cases z; exact ⟨by rw [x]; rfl, fm⟩
          · next z => rw [if_neg z] at y; exact h.cr.gv j g' y
      · rw [if_neg m, if_neg fun y => m ((h.alR i _ g rfl).1 y), E_ret]; exact hf _ _ _ ⟨rfl, h⟩
  · have u : inN B bi .log = .ret (.log bi.log, bi) := rfl
    rw [lA_low, inA_net, u, E_ret]; simp only [step, E_withLog, E_ret, ← h.log]; exact hf _ _ _ ⟨rfl, h⟩
  · have u : inN B bi (.allow i r) = if bi.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → bi.Asked j r then
        .ret (.bit true, { bi with allowed := (i, r) :: bi.allowed }) else .ret (.bit false, bi) := rfl
    rw [lA_low, inA_net, u]
    obtain ⟨x | g, W, G, φ⟩ := r
    · have o : ouN B bo (.allow i ⟨x, W, G, φ⟩) = if bo.Asked i ⟨x, W, G, φ⟩ ∧ ∀ j ∈ W, B.cor j = false → bo.Asked j ⟨x, W, G, φ⟩ then
          .ret (.bit true, { bo with allowed := (i, ⟨x, W, G, φ⟩) :: bo.allowed }) else .ret (.bit false, bo) := rfl
      have a : ∀ j, bi.Asked j ⟨.inl x, W, G, φ⟩ ↔ bo.Asked j ⟨x, W, G, φ⟩ := fun j => exists_congr fun v => h.askL j ⟨x, W, G, φ⟩ v
      simp only [step, E_ask, mA_net, o, a]
      by_cases c : bo.Asked i ⟨x, W, G, φ⟩ ∧ ∀ j ∈ W, B.cor j = false → bo.Asked j ⟨x, W, G, φ⟩
      · simp only [if_pos c, E_ret]
        refine hf _ _ (t, (_, (p, s))) ⟨rfl, { h with alL := fun j r => ?_, alR := fun j r g y => ?_, ol := fun j r y => ?_ }⟩
        · simp only [List.mem_cons, h.alL, Prod.mk.injEq]
          exact or_congr_left (and_congr_right fun _ => ⟨fun y => tr_inj (r' := ⟨x, W, G, φ⟩) y, fun y => y ▸ rfl⟩)
        · rw [List.mem_cons, h.alR j r g y]; exact ⟨fun z => z.resolve_left fun w => (by cases w; cases y), Or.inr⟩
        · rcases y with y | y
          · rcases List.mem_cons.1 y with y | y
            · cases y; exact h.ol i _ (.inr c.1)
            · exact h.ol j r (.inl y)
          · exact h.ol j r (.inr y)
      · simp only [if_neg c, E_ret]; exact hf _ _ _ ⟨rfl, h⟩
    · have a : ∀ j, bi.Asked j ⟨.inr g, W, G, φ⟩ ↔ ∃ v, (j, (⟨.inr g, W, G, φ⟩ : Req Pt (L ⊕ Nat) X O), v) ∈ t.log :=
        fun j => exists_congr fun v => h.askR j _ v g rfl
      simp only [step, a]
      by_cases c : (∃ v, (i, (⟨.inr g, W, G, φ⟩ : Req Pt (L ⊕ Nat) X O), v) ∈ t.log) ∧
          ∀ j ∈ W, B.cor j = false → ∃ v, (j, (⟨.inr g, W, G, φ⟩ : Req Pt (L ⊕ Nat) X O), v) ∈ t.log
      · simp only [if_pos c, E_ret]
        refine hf _ _ (_, (bo, (p, s))) ⟨rfl, { h with alL := fun j r => ?_, alR := fun j r g' y => ?_, seen := fun j g' W' φ' y z => ?_ }⟩
        · rw [List.mem_cons, h.alL]; exact ⟨fun z => z.resolve_left nofun, Or.inr⟩
        · show _ ∈ _ :: _ ↔ _ ∈ _ :: _
          rw [List.mem_cons, List.mem_cons, h.alR j r g' y]
        · refine h.seen j g' W' φ' ?_ z
          rcases y with y | y
          · rcases List.mem_cons.1 y with y | y
            · cases y; exact .inr c.1
            · exact .inl y
          · exact .inr y
      · simp only [if_neg c, E_ret]; exact hf _ _ _ ⟨rfl, h⟩
  · rw [lA_low, inA_src]; simp only [step, E_ask, mA_low, low_src, E_ret]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, h⟩

/-- **An opening that reads no input moves into the source**, for every source, with no error. -/
theorem publish_realizes (Z : Par X O) (B : BoxPar Pt X O) (hB : B.Reads) (S : Src Pt Pb X A C) :
    Realizes 0 ((publish (L := L) Z B).on ((box B).on S)) (sim Z B A C) ((box B).on ((shown Z B.x0).on S)) :=
  Le.of_sim (Top Z B) (fun _ _ hf _ => Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_map _ _ _)))
      (Rat.le_trans (E_mono _ fun s => hf (fun _ _ => none, (⟨fun _ => none, [], []⟩, s)) ({}, (⟨fun _ => none, [], []⟩, ({}, s))) ⟨rfl, ⟨rfl, ⟨by simp, nofun, nofun⟩, rfl, Nat.le_refl _,
          by simp, by simp, by simp, by simp, by simp, by simp [BSt.Asked]⟩⟩)
        (le_of_eq' ((E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _))).symm)))
    (fun _ _ q e f f' hf _ => hon_le hB q e f f' hf) fun _ _ q e f f' hf _ => adv_le hB q e f f' hf
/-- Publishing over any layer `R` that realizes `(box B).on S` with error `δ` realizes the shown source with the same error `δ`. -/
theorem publish_of {δ : Rat} (Z : Par X O) (B : BoxPar Pt X O) (hB : B.Reads) {S : Src Pt Pb X A C}
    {R : Res (BH Pt (L ⊕ Nat) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box B).on S)) :
    Realizes δ ((publish Z B).on R) ((σ.right _ _).comp (sim Z B A C)) ((box B).on ((shown Z B.x0).on S)) := by
  have := h.serial (publish Z B) (publish_realizes Z B hB S)
  rwa [Rat.add_zero] at this

end Frm.Pub
