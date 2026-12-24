import Frm.SumTex
namespace Frm.Sum
open Skel Classical
variable {Pt Pb In Sl X O HX HY : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (B : BoxPar Pt X O)

def Chain (τ : Table HX HY) (a : Sl) (p : List Pb) (m : In) (cl : List (Claim X O)) : Prop :=
  ∀ j c, cl[j]? = some c → det τ (Γ.next a p m (vals (cl.take j))) = some (some c.1)
structure Ctx (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (i : Pt) (a : Sl) (p : List Pb) (W : List Pt) (m : In)
    (cl : List (Claim X O)) (φ : (Nat → X) → O) : Prop where
  pb : pubs e.c (Γ.G a) = some p
  hW : Γ.W a p = some W
  ok : P.ok W
  mem : i ∈ W
  hon : P.cor i = false
  appr : Approved e.appr i W m
  held : ∀ g ∈ Γ.G a, (i, g) ∈ e.held
  chain : Chain Γ τ a p m cl
  cur : det τ (Γ.next a p m (vals cl)) = some (some φ)
def Entry (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (x : Pt × GReq Pt (Lab Sl In) X O) : Prop :=
  ∃ a p W m cl φ, x.2 = req Γ kind a W m cl φ ∧ Ctx Γ P e τ x.1 a p W m cl φ ∧ kind (cl.length + 1) ≠ .silent ∧ x.2.Ok B
def PhOk (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (l : GLog Pt In Sl X O) (i : Pt) (a : Sl) : Ph Pt Pb In X O → Prop
  | .idle => ∀ x, (i, x) ∈ l → x.r.lab.1 ≠ a
  | .at p W m cl φ => Ctx Γ P e τ i a p W m cl φ ∧ ∀ x, (i, x) ∈ l → x.r.lab.1 = a → x.r.lab.2.1 = m ∧ x.chk <+: cl
  | .done => True
noncomputable def out (v : Nat → X) (cl : List (Claim X O)) (φ : (Nat → X) → O) : Option O :=
  if decide (kind (cl.length + 1) = .gated) = true → Holds cl v then some (φ v) else none
structure LineA (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (res : Nat → Option O) (a : Sl) (p : List Pb) (l : Line In X O) : Prop where
  ok : l.ok = true ↔ Holds l.cl (e.c.val B.x0)
  rd : ∀ c ∈ l.cl, Rd (Γ.G a) c.1
  cur : det τ (Γ.next a p l.m (vals l.cl)) = some l.cur
  seen : ∀ y, l.seen = some y → ∃ φ, l.cur = some φ ∧ Rd (Γ.G a) φ ∧ y = φ (e.c.val B.x0)
  res : ∀ j c, l.cl[j]? = some c → kind (j + 1) ≠ .silent → res j = out kind (e.c.val B.x0) (l.cl.take j) c.1
def LineI (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (log : GLog Pt In Sl X O) (len : Option Nat) (res : Nat → Option O) (a : Sl) :
    Option (Line In X O) → Prop
  | none => len = none
  | some l => len = some l.cl.length ∧ ∃ p x, pubs e.c (Γ.G a) = some p ∧ AllAsked P.cor log x ∧ x.r.lab.1 = a ∧ x.r.lab.2.1 = l.m ∧
      l.cl <+: x.chk ∧ LineA Γ kind B e τ res a p l
structure Core (u : TSt Pt Pb In Sl X O) (τ : Table HX HY) (log : GLog Pt In Sl X O) (len : Sl → Option Nat) (res : Sl → Nat → Option O) :
    Prop where
  entry : ∀ x ∈ log, Entry Γ kind P B u.e τ x
  one : ∀ i x y, (i, x) ∈ log → (i, y) ∈ log → x.r.lab.1 = y.r.lab.1 → x.r.lab.2.1 = y.r.lab.2.1 ∧ (x.chk <+: y.chk ∨ y.chk <+: x.chk)
  line : ∀ a, LineI Γ kind P B u.e τ log (len a) (res a) a (u.ln a)
structure Grow (e e' : ESt Pt Pb In Sl X O) : Prop where
  c : CExt e.c e'.c
  appr : ∀ x ∈ e.appr, x ∈ e'.appr
  held : ∀ x ∈ e.held, x ∈ e'.held
variable {Γ kind P B} {e e' e'' : ESt Pt Pb In Sl X O} {τ τ' : Table HX HY}
theorem Grow.refl : Grow e e := ⟨CExt.refl _, fun _ h => h, fun _ h => h⟩
theorem Grow.trans (g : Grow e e') (g' : Grow e' e'') : Grow e e'' :=
  ⟨g.c.trans g'.c, fun _ h => g'.appr _ (g.appr _ h), fun _ h => g'.held _ (g.held _ h)⟩
theorem grow_held (i : Pt) (g : Nat) (o) : Grow e (heldE e i g o) :=
  ⟨after_ext _ _ _, fun _ h => h, fun x h => by simp only [heldE]; split; exact List.mem_cons_of_mem _ h; exact h⟩
theorem Ctx.mono (g : Grow e e') (x : TExt τ τ') {i a p W m cl φ} (h : Ctx Γ P e τ i a p W m cl φ) : Ctx Γ P e' τ' i a p W m cl φ :=
  ⟨Run.pubs_mono g.c h.pb, h.hW, h.ok, h.mem, h.hon, h.appr.imp (g.appr _) (g.appr _), fun y hy => g.held _ (h.held y hy),
   fun j c z => Run.det_mono x (h.chain j c z), Run.det_mono x h.cur⟩
theorem PhOk.mono (g : Grow e e') (x : TExt τ τ') {l l' : GLog Pt In Sl X O} {i a} (n : ∀ y, (i, y) ∈ l' → y.r.lab.1 = a → (i, y) ∈ l) :
    ∀ {y}, PhOk Γ P e τ l i a y → PhOk Γ P e' τ' l' i a y
  | .idle, h => fun y m q => h y (n y m q) q
  | .at .., h => ⟨h.1.mono g x, fun y m q => h.2 y (n y m q) q⟩
  | .done, _ => trivial
theorem holds_ext {c c' : Cache Pb X} (x : CExt c c') {G p} (h : pubs c G = some p) {cl : List (Claim X O)} (r : ∀ y ∈ cl, Rd G y.1) (x0 : X) :
    Holds cl (c'.val x0) ↔ Holds cl (c.val x0) :=
  ⟨fun z y hy => (rd_ext x x0 h (r y hy)).symm.trans (z y hy), fun z y hy => (rd_ext x x0 h (r y hy)).trans (z y hy)⟩
theorem out_ext {c c' : Cache Pb X} (x : CExt c c') {G p} (h : pubs c G = some p) {cl : List (Claim X O)} (r : ∀ y ∈ cl, Rd G y.1) {φ}
    (rφ : Rd G φ) (x0 : X) : out kind (c'.val x0) cl φ = out kind (c.val x0) cl φ := by
  simp only [out, holds_ext x h r, rd_ext x x0 h rφ]
theorem LineA.mono (g : Grow e e') (x : TExt τ τ') {res a p l} (hp : pubs e.c (Γ.G a) = some p) (h : LineA Γ kind B e τ res a p l) :
    LineA Γ kind B e' τ' res a p l :=
  ⟨h.ok.trans (holds_ext g.c hp h.rd _).symm, h.rd, Run.det_mono x h.cur,
   fun y z => let ⟨φ, a1, a2, a3⟩ := h.seen y z; ⟨φ, a1, a2, a3.trans (rd_ext g.c _ hp a2).symm⟩,
   fun j c z k => (h.res j c z k).trans (out_ext g.c hp (fun y hy => h.rd y (List.mem_of_mem_take hy))
     (h.rd c (List.mem_of_getElem? z)) _).symm⟩
theorem Core.mono {u u' : TSt Pt Pb In Sl X O} (g : Grow u.e u'.e) (x : TExt τ τ') (hl : u'.ln = u.ln) {log len res}
    (h : Core Γ kind P B u τ log len res) : Core Γ kind P B u' τ' log len res :=
  ⟨fun y hy => let ⟨a, p, W, m, cl, φ, a1, a2, a3⟩ := h.entry y hy; ⟨a, p, W, m, cl, φ, a1, a2.mono g x, a3⟩, h.one, fun a => by
    have := h.line a; rw [hl]
    cases y : u.ln a with
    | none => rw [y] at this; exact this
    | some l =>
      rw [y] at this; obtain ⟨a1, p, z, a2, a3, a4, a5, a6, a7⟩ := this
      exact ⟨a1, p, z, Run.pubs_mono g.c a2, a3, a4, a5, a6, a7.mono g x a2⟩⟩
theorem Core.add {u : TSt Pt Pb In Sl X O} {log len res} (h : Core Γ kind P B u τ log len res) {i x} (en : Entry Γ kind P B u.e τ (i, x))
    (up : ∀ y, (i, y) ∈ log → y.r.lab.1 = x.r.lab.1 → y.r.lab.2.1 = x.r.lab.2.1 ∧ y.chk <+: x.chk) :
    Core Γ kind P B u τ ((i, x) :: log) len res :=
  ⟨fun y hy => (List.mem_cons.1 hy).elim (fun z => z ▸ en) (h.entry y), fun j y z hy hz q => by
    rcases List.mem_cons.1 hy with hy | hy <;> rcases List.mem_cons.1 hz with hz | hz
    · cases hy; cases hz; exact ⟨rfl, .inl (List.prefix_refl _)⟩
    · cases hy; exact ⟨(up z hz q.symm).1.symm, .inr (up z hz q.symm).2⟩
    · cases hz; exact ⟨(up y hy q).1, .inl (up y hy q).2⟩
    · exact h.one j y z hy hz q, fun a => by
    have := h.line a
    cases y : u.ln a with
    | none => rw [y] at this; exact this
    | some l =>
      rw [y] at this; obtain ⟨a1, p, z, a2, ⟨⟨j, a3⟩, a3'⟩, a4⟩ := this
      exact ⟨a1, p, z, a2, ⟨⟨j, List.mem_cons_of_mem _ a3⟩, fun k hk c => List.mem_cons_of_mem _ (a3' k hk c)⟩, a4⟩⟩
theorem Chain.snoc {a p m cl φ} (h : Chain Γ τ a p m cl) (c : det τ (Γ.next a p m (vals cl)) = some (some φ)) (v : O) :
    Chain Γ τ a p m (cl ++ [(φ, v)]) := fun j y z => by
  by_cases k : j < cl.length
  · rw [List.getElem?_append_left k] at z; rw [List.take_append_of_le_length (Nat.le_of_lt k)]; exact h j y z
  · have : j = cl.length := by
      have := (List.getElem?_eq_some_iff.1 z).1; simp only [List.length_append, List.length_singleton] at this; omega
    subst this; simp only [List.getElem?_concat_length, Option.some.injEq] at z; subst z
    rw [List.take_left']; exact c; rfl
theorem LineA.shown {res a p l φ} (h : LineA Γ kind B e τ res a p l) (hφ : l.cur = some φ) :
    ∃ o, shown kind none l (φ (e.c.val B.x0)) = .pure o ∧ (∀ y, o = some y → y = φ (e.c.val B.x0)) ∧
      (kind (l.cl.length + 1) ≠ .silent → o = out kind (e.c.val B.x0) l.cl φ) := by
  unfold Sum.shown out
  cases k : kind (l.cl.length + 1) with
  | silent => exact ⟨none, rfl, fun _ z => (nomatch z), fun z => absurd rfl z⟩
  | gated =>
    refine ⟨_, rfl, fun y z => ?_, fun _ => by simp only [h.ok, decide_true, true_imp_iff]⟩
    split at z
    · exact (Option.some.inj z).symm
    · cases z
  | sum =>
    refine ⟨some (φ (e.c.val B.x0)), ?_, fun y z => (Option.some.inj z).symm, fun _ => by simp⟩
    cases s : l.seen with
    | none => rfl
    | some y => obtain ⟨ψ, a1, _, a3⟩ := h.seen y s; rw [hφ] at a1; cases a1; rw [a3]

end Frm.Sum
