import Frm.PubInv
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb L X O A C : Type} {Z : Par X O} {B : BoxPar Pt X O} {S : Src Pt Pb X A C}

abbrev Got (Pt O : Type) := Pt → Nat → Option O
abbrev BI (Pt Pb L X O : Type) := BSt Pt Pb (L ⊕ Nat) X O
abbrev BO (Pt Pb L X O : Type) := BSt Pt (Pb × Option O) L X O
structure Rel (Z : Par X O) (B : BoxPar Pt X O) (got : Got Pt O) (bi : BI Pt Pb L X O) (t : SS Pt L X O) (bo : BO Pt Pb L X O)
    (p : PSt Pt Pb X) : Prop where
  c : bi.c = p.c
  cr : CR Z B got p.c p.taken bo.c
  log : bi.log = t.cur bo.log
  len : t.seen ≤ bo.log.length
  askL : ∀ j r v, (j, tr r, v) ∈ bi.log ↔ (j, r, v) ∈ bo.log
  askR : ∀ j r v g, r.lab = .inr g → ((j, r, v) ∈ bi.log ↔ (j, r, v) ∈ t.log)
  alL : ∀ i r, (i, tr r) ∈ bi.allowed ↔ (i, r) ∈ bo.allowed
  alR : ∀ i r g, r.lab = .inr g → ((i, r) ∈ bi.allowed ↔ (i, r) ∈ t.al)
  seen : ∀ j g W φ, (j, rq Z g W φ) ∈ t.al ∨ (∃ v, (j, rq Z g W φ, v) ∈ t.log) → Z.ψ g = some φ → g ∈ p.seen ∧ Firm Z B g p.c
  ol : ∀ j r, (j, r) ∈ bo.allowed ∨ bo.Asked j r → B.adm r.G r.fn ∧ ∀ g ∈ r.G, (bo.c g).isSome = true
variable {got : Got Pt O} {bi : BI Pt Pb L X O} {t : SS Pt L X O} {bo : BO Pt Pb L X O} {p : PSt Pt Pb X}
theorem tr_inj {r r' : Req Pt L X O} (h : tr r = tr r') : r = r' := by
  obtain ⟨_, _, _, _⟩ := r; obtain ⟨_, _, _, _⟩ := r'; cases h; rfl
theorem Rel.grow (h : Rel Z B got bi t bo p) {d d'} (e : CExt p.c d) (e' : CExt bo.c d') (k : CR Z B got d p.taken d') :
    Rel Z B got { bi with c := d } t { bo with c := d' } { p with c := d } :=
  { h with c := rfl, cr := k, seen := fun j g W φ a b => ⟨(h.seen j g W φ a b).1, (h.seen j g W φ a b).2.ext e⟩
           ol := fun j r a => ⟨(h.ol j r a).1, fun g m => CExt.some e' ((h.ol j r a).2 g m)⟩ }
theorem Rel.fn (hB : B.Reads) (h : Rel Z B got bi t bo p) {r : Req Pt L X O} (a : B.adm r.G r.fn) (b : ∀ g ∈ r.G, (bo.c g).isSome = true) :
    r.fn (bi.c.val B.x0) = r.fn (bo.c.val B.x0) := hB _ _ a _ _ fun g m => by rw [h.c, h.cr.val (b g m)]
theorem Rel.push (h : Rel Z B got bi t bo p) (i) {r : Req Pt L X O} (v) (a : B.adm r.G r.fn) (b : ∀ g ∈ r.G, (bo.c g).isSome = true) :
    Rel Z B got { bi with log := (i, tr r, v) :: bi.log } t { bo with log := (i, r, v) :: bo.log } p :=
  { h with
    log := by
      have := h.len
      show _ :: bi.log = _
      unfold SS.cur; rw [h.log, List.length_cons, show bo.log.length + 1 - t.seen = (bo.log.length - t.seen) + 1 by omega]; rfl
    len := Nat.le_succ_of_le h.len
    askL := fun j r' v' => by
      simp only [List.mem_cons, h.askL, Prod.mk.injEq]
      exact or_congr_left ⟨fun ⟨x, y, z⟩ => ⟨x, tr_inj y, z⟩, fun ⟨x, y, z⟩ => ⟨x, congrArg tr y, z⟩⟩
    askR := fun j r' v' g e => by
      rw [List.mem_cons, h.askR j r' v' g e]
      exact ⟨fun x => x.resolve_left fun y => (by cases y; cases e), Or.inr⟩
    ol := fun j r' x => by
      rcases x with x | ⟨v', x⟩
      · exact h.ol j r' (.inl x)
      · rcases List.mem_cons.1 x with x | x
        · cases x; exact ⟨a, b⟩
        · exact h.ol j r' (.inr ⟨v', x⟩) }

abbrev LS (S : Src Pt Pb X A C) (L O : Type) := Got Pt O × (BI Pt Pb L X O × S.σ)
abbrev RS (S : Src Pt Pb X A C) (L O : Type) := SS Pt L X O × (BO Pt Pb L X O × (PSt Pt Pb X × S.σ))
def Top (Z : Par X O) (B : BoxPar Pt X O) (a : LS S L O) (b : RS S L O) : Prop := a.2.2 = b.2.2.2 ∧ Rel Z B a.1 a.2.1 b.1 b.2.1 b.2.2.1
noncomputable def puH (Z : Par X O) (B : BoxPar Pt X O) : Got Pt O → BH Pt L X O → LP Pt Pb L X O (BB (Pb × Option O) O × Got Pt O) := (publish Z B).hon
noncomputable def ouH (B : BoxPar Pt X O) : BO Pt Pb L X O → BH Pt L X O → SP Pt (Pb × Option O) X (BB (Pb × Option O) O × BO Pt Pb L X O) := (box B).hon
noncomputable def lH (Z : Par X O) (B : BoxPar Pt X O) : Step (LS S L O) (BH Pt L X O) (BB (Pb × Option O) O) := ((publish Z B).on ((box B).on S)).hon
noncomputable def rH (Z : Par X O) (B : BoxPar Pt X O) : Step (RS S L O) (BH Pt L X O) (BB (Pb × Option O) O) :=
  ((sim Z B A C).on ((box B).on ((shown Z B.x0).on S))).hon
theorem lH_eq (g b s q) (G : _ × LS S L O → Rat) : (lH Z B (g, (b, s)) q).E G =
    ((puH Z B g q).run (wrap (inH B) S.hon) (b, s)).E fun r => G (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
theorem rH_eq (t b x q) (G : _ × RS S L O → Rat) : (rH Z B (t, (b, x)) q).E G =
    ((ouH B b q).run (wrap (shH Z B.x0) S.hon) x).E fun r => G (r.1.1, (t, (r.1.2, r.2))) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem in_opn (b : BI Pt Pb L X O) (i r) : inH B b (.opn i r) = if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then
    (readAll i r.G b.c).map fun x => (.bit x.1, { b with c := x.2, log := if x.1 then (i, r, r.fn (x.2.val B.x0)) :: b.log else b.log })
    else .ret (.bit false, b) := rfl
theorem in_get (b : BI Pt Pb L X O) (i r) :
    inH B b (.get i r) = .ret (.val (if (i, r) ∈ b.allowed then some (r.fn (b.c.val B.x0)) else none), b) := rfl

theorem hon_le (hB : B.Reads) {a : LS S L O} {b : RS S L O} (q) (e : Top Z B a b) (f : _ × LS S L O → Rat) (f' : _ × RS S L O → Rat)
    (hf : ∀ x y y', Top Z B y y' → f (x, y) ≤ f' (x, y')) : (lH Z B a q).E f ≤ (rH Z B b q).E f' := by
  obtain ⟨got, bi, s⟩ := a; obtain ⟨t, bo, p, s'⟩ := b
  obtain ⟨st, h⟩ := e; dsimp only at st h; subst st
  rw [lH_eq, rH_eq]
  cases q with
  | info i g =>
    have o : ouH B bo (.info i g) = (read1 bo.c i g).map fun x => (.pub x.1, { bo with c := x.2 }) := rfl
    rw [o, E_run_map]
    by_cases k : clear Z (got i) g = true
    · have u : puH (Pb := Pb) (L := L) Z B got (.info i g) = _ := if_pos k
      rw [u, E_run_map, E_call, in_info, read_open _ p s ((h.cr.clear i g).1 k), h.c]
      refine E_mono _ fun r => ?_
      obtain ⟨x, y, _⟩ := h.cr.read hB k r.1
      dsimp only at x y ⊢
      rw [x]; exact hf _ _ _ ⟨rfl, h.grow (rd_ext _ _ _) (rd_ext _ _ _) y⟩
    · have u : puH (Pb := Pb) (L := L) Z B got (.info i g) = _ := if_neg k
      rw [u, E_ret, read_shut _ p s (Classical.not_not.1 fun y => k ((h.cr.clear i g).2 y))]
      exact hf _ _ _ ⟨rfl, h⟩
  | opn i r =>
    by_cases c : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn
    · have o : ouH B bo (.opn i r) = _ := if_pos c
      rw [o, E_run_map]
      by_cases k : r.G.all (clear Z (got i)) = true
      · have u : puH (Pb := Pb) Z B got (.opn i r) = _ := if_pos k
        rw [u, E_run_map, E_call, E_wrap, in_opn, if_pos (show B.cor i = false ∧ i ∈ (tr r).W ∧ B.Q (tr r).W ∧ B.adm (tr r).G (tr r).fn from c),
          E_run_map, h.c]
        refine readAll_le hB _ i r.G (List.all_eq_true.1 k) p s h.cr fun x d d' y e e' cr al => hf _ _ _ ⟨rfl, ?_⟩
        have g := h.grow e e' cr
        cases x
        · exact g
        · have := g.push i (r.fn (d.val B.x0)) c.2.2.2 (al rfl)
          rw [← g.fn hB c.2.2.2 (al rfl)]; exact this
      · have u : puH (Pb := Pb) Z B got (.opn i r) = _ := (if_neg k).trans (if_pos c)
        rw [u, E_run_map]
        exact load_le hB _ i r.G (by simpa using k) bi p s h.c h.cr fun d d' y e e' cr => hf _ _ _ ⟨rfl, h.grow e e' cr⟩
    · have o : ouH B bo (.opn i r) = _ := if_neg c
      rw [o, E_ret]
      by_cases k : r.G.all (clear Z (got i)) = true
      · have u : puH (Pb := Pb) Z B got (.opn i r) = _ := if_pos k
        rw [u, E_run_map, E_call, E_wrap, in_opn, if_neg (show ¬ (B.cor i = false ∧ i ∈ (tr r).W ∧ B.Q (tr r).W ∧ B.adm (tr r).G (tr r).fn) from c), E_ret]
        exact hf _ _ _ ⟨rfl, h⟩
      · have u : puH (Pb := Pb) Z B got (.opn i r) = _ := (if_neg k).trans (if_neg c)
        rw [u, E_ret]; exact hf _ _ _ ⟨rfl, h⟩
  | get i r =>
    have o : ouH B bo (.get i r) = .ret (.val (if (i, r) ∈ bo.allowed then some (r.fn (bo.c.val B.x0)) else none), bo) := rfl
    have u : puH (Pb := Pb) Z B got (.get i r) = (call (.get i (tr r))).map fun a => (up a none, got) := rfl
    rw [o, u, E_run_map, E_call, E_wrap, in_get, E_ret, E_ret]
    by_cases m : (i, r) ∈ bo.allowed
    · rw [if_pos m, if_pos ((h.alL i r).2 m), ← h.fn hB (h.ol i r (.inl m)).1 (h.ol i r (.inl m)).2]; exact hf _ _ _ ⟨rfl, h⟩
    · rw [if_neg m, if_neg fun x => m ((h.alL i r).1 x)]; exact hf _ _ _ ⟨rfl, h⟩

end Frm.Pub
