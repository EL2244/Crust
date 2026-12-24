import Frm.RunLiveDef
import Frm.RunParty
import Frm.StdGen
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb In Sl X O HX HY A C Q Y σ α β γ : Type}

def Sure (st : Step σ Q Y) (P : Prog Q Y α) (s : σ) (R : α → σ → Prop) : Prop :=
  ∀ F k, (∀ a t, R a t → F (a, t) = k) → (P.run st s).E F = k
def Leads (st : Step σ Q Y) (P : Prog Q Y α) (s : σ) (D : Dist β) (R : β → α → σ → Prop) : Prop :=
  ∀ F K, (∀ b a t, D.Supp b → R b a t → F (a, t) = K b) → (P.run st s).E F = D.E K
section
variable {st : Step σ Q Y} {P : Prog Q Y α} {s : σ} {R : α → σ → Prop}
theorem Sure.ret {x : α} (h : R x s) : Sure st (.ret x) s R := fun F k e => (E_ret _ _ _ _).trans (e _ _ h)
theorem Sure.bind (h : Sure st P s R) {f : α → Prog Q Y β} {R'} (hf : ∀ a t, R a t → Sure st (f a) t R') :
    Sure st (P.bind f) s R' := fun F k e => (E_run_bind _ _ _ _ _).trans (h _ k fun a t r => hf a t r F k e)
theorem Sure.map {f : α → β} {R' : β → σ → Prop} (h : Sure st P s fun a => R' (f a)) : Sure st (P.map f) s R' :=
  h.bind fun _ _ r => .ret r
theorem Sure.imp (h : Sure st P s R) {R'} (i : ∀ a t, R a t → R' a t) : Sure st P s R' := fun F k e => h F k fun a t r => e a t (i a t r)
theorem Sure.leads (h : Sure st P s R) {f : α → Prog Q Y β} {D : Dist γ} {R'} (hf : ∀ a t, R a t → Leads st (f a) t D R') :
    Leads st (P.bind f) s D R' := fun F K e => (E_run_bind _ _ _ _ _).trans (h _ _ fun a t r => hf a t r F K e)
theorem Leads.sure {D : Dist γ} {R} (h : Leads st P s D R) {f : α → Prog Q Y β} {R' : γ → β → σ → Prop}
    (hf : ∀ b a t, D.Supp b → R b a t → Sure st (f a) t (R' b)) : Leads st (P.bind f) s D R' :=
  fun F K e => (E_run_bind _ _ _ _ _).trans (h _ _ fun b a t u r => hf b a t u r F _ fun a t => e b a t u)
theorem Leads.imp {D : Dist γ} {R R'} (h : Leads st P s D R) (i : ∀ b a t, D.Supp b → R b a t → R' b a t) : Leads st P s D R' :=
  fun F K e => h F K fun b a t u r => e b a t u (i b a t u r)
end

variable {Γ : Prg Pt Pb In Sl X O HX HY} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C} {V : List Pt} {G : List Nat}
  {rec : Nat → Pb × X} {I : S.σ → Prop}
def Agree (G : List Nat) (rec : Nat → Pb × X) (c : Cache Pb X) : Prop := ∀ g ∈ G, ∀ x, c g = some x → x = rec g
theorem sure_read (h : Holds S V G rec I) {i g} (hi : i ∈ V) (hg : g ∈ G) {c : Cache Pb X} (a : Agree G rec c) {s} (k : I s) :
    Sure S.hon (read1 c i g) s fun x t => x.1 = some (rec g).1 ∧ x.2 g = some (rec g) ∧ CExt c x.2 ∧ Agree G rec x.2 ∧ I t :=
  fun F q e => by
  obtain ⟨m, u⟩ := h s k i hi g hg
  have n : c.keep g (rec g) g = some (rec g) := by
    unfold Cache.keep; split
    · next w => obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 w; rw [hy, a g hg y hy]
    · exact put_self _ _ _
  rw [E_read1, E_congr_supp (g := fun _ => q) fun r hr => by
    rw [(u r hr).1]
    refine e _ _ ⟨by simp only [rd, n]; rfl, n, keep_ext _ _ _, fun g' hg' x hx => ?_, (u r hr).2⟩
    by_cases w : g' = g
    · subst w; exact Option.some.inj (hx.symm.trans n)
    · refine a g' hg' x ?_
      simp only [rd, Cache.keep] at hx; split at hx
      · exact hx
      · rwa [put_ne _ _ w] at hx]
  rw [E_const, m, Rat.one_mul]
theorem sure_all (h : Holds S V G rec I) {i} (hi : i ∈ V) : ∀ (l : List Nat), l ⊆ G → ∀ {c : Cache Pb X}, Agree G rec c → ∀ {s}, I s →
    Sure S.hon (readAll i l c) s fun x t => x.1 = true ∧ CExt c x.2 ∧ Agree G rec x.2 ∧ I t
  | [], _, _, a, _, k => .ret ⟨rfl, CExt.refl _, a, k⟩
  | g :: l, hl, _, a, _, k => (sure_read h hi (hl List.mem_cons_self) a k).bind fun x t ⟨x1, _, x3, x4, x5⟩ => by
    rw [x1]
    exact (sure_all h hi l (fun _ m => hl (List.mem_cons_of_mem _ m)) x4 x5).imp fun _ _ y => ⟨y.1, x3.trans y.2.1, y.2.2⟩

/-- The invariant holds at the end, the cache agrees with the records and only grows, and the deliveries do not change. -/
structure Keep (G : List Nat) (rec : Nat → Pb × X) (I : S.σ → Prop) (z z' : RS Γ S) : Prop where
  i : I z'.1.2
  a : Agree G rec z'.1.1.c
  c : CExt z.1.1.c z'.1.1.c
  al : z'.1.1.allowed = z.1.1.allowed
theorem Keep.trans {x y z : RS Γ S} (h : Keep G rec I x y) (k : Keep G rec I y z) : Keep G rec I x z :=
  ⟨k.i, k.a, h.c.trans k.c, k.al.trans h.al⟩
theorem ask_hon (b : BSt Pt Pb (Lab Sl In) X O) (s : S.σ) (τ : Table HX HY) (q) (k : _ → RP Pt Pb In Sl X O HX HY α) (F) :
    ((Prog.ask (.inl q) k).run (stR Γ B uY S) ((b, s), τ)).E F =
      ((bHon B b q).run S.hon s).E fun r => ((k (.inl r.1.1)).run (stR Γ B uY S) ((r.1.2, r.2), τ)).E F :=
  (E_ask _ _ _ _ _).trans ((E_call _ _ _ _).symm.trans (E_hon b s τ q _))
theorem sure_infos (h : Holds S V G rec I) {i} (hi : i ∈ V) : ∀ (l : List Nat), l ⊆ G → ∀ {z : RS Γ S}, Keep G rec I z z →
    Sure (stR Γ B uY S) (infos i l) z fun o z' => o = some (l.map fun g => (rec g).1) ∧ Keep G rec I z z' ∧ z'.2 = z.2 ∧
      z'.1.1.log = z.1.1.log ∧ ∀ g ∈ l, z'.1.1.c g = some (rec g)
  | [], _, _, k => .ret ⟨rfl, k, rfl, rfl, fun _ h => nomatch h⟩
  | g :: l, hl, ((b, s), τ), k => fun F q e => by
    rw [infos, ask_hon]
    simp only [bHon, box, E_run_map]
    refine sure_read h hi (hl List.mem_cons_self) k.a k.i _ q fun x t ⟨x1, x2, x3, x4, x5⟩ => ?_
    simp only [x1]
    refine Sure.map ((sure_infos h hi l (fun _ m => hl (List.mem_cons_of_mem _ m)) (z := (({ b with c := x.2 }, t), τ))
      ⟨x5, x4, CExt.refl _, rfl⟩).imp fun o z' ⟨y1, y2, y3, y4, y5⟩ => ?_) F q e
    refine ⟨by rw [y1]; rfl, ⟨y2.i, y2.a, x3.trans y2.c, y2.al⟩, y3, y4, fun g' m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact y2.c _ _ x2
    · exact y5 _ m
theorem sure_opn (h : Holds S V G rec I) {i} (hi : i ∈ V) {r : Rq Pt In Sl X O} (hl : r.G ⊆ G)
    (hr : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn) {z : RS Γ S} (k : Keep G rec I z z) :
    Sure (stR Γ B uY S) (opn i r) z fun _ z' => Keep G rec I z z' ∧ z'.2 = z.2 ∧ ∃ v, z'.1.1.log = (i, r, v) :: z.1.1.log :=
  fun F q e => by
  obtain ⟨⟨b, s⟩, τ⟩ := z
  rw [opn, ask_hon]
  simp only [bHon, box, if_pos hr, E_run_map, E_ret]
  refine sure_all h hi r.G hl k.a k.i _ q fun x t ⟨x1, x2, x3, x4⟩ => e _ _ ⟨⟨x4, x3, x2, rfl⟩, rfl, ?_⟩
  simp only [x1, if_true]; exact ⟨_, rfl⟩

def phase (p : List Pb) (m : In) (vs : List O) : Option (Rq Pt In Sl X O) → Phase Pt Pb In Sl X O
  | some r => .wait p m vs r
  | none => .done
/-- Compute a map by h, then ask for it or end the session. -/
def go (i : Pt) (p : List Pb) (m : In) (vs : List O) (mk : ((Nat → X) → O) → Rq Pt In Sl X O) (h : HP HX HY (Option ((Nat → X) → O))) :
    RP Pt Pb In Sl X O HX HY (Phase Pt Pb In Sl X O) :=
  (inR h.prog).bind fun o => match o with
    | some φ => (opn i (mk φ)).map fun _ => .wait p m vs (mk φ)
    | none => .ret .done
def Went (G : List Nat) (rec : Nat → Pb × X) (I : S.σ → Prop) (i : Pt) (o : Option (Rq Pt In Sl X O)) (z z' : RS Γ S) : Prop :=
  Keep G rec I z z' ∧ ∀ j r, z'.1.1.Asked j r ↔ z.1.1.Asked j r ∨ (j = i ∧ o = some r)
theorem leads_go (h : Holds S V G rec I) {i} (hi : i ∈ V) {p m vs mk} {f : HP HX HY (Option ((Nat → X) → O))}
    (hf : Std.All (fun o => ∀ φ, o = some φ → (mk φ).G ⊆ G ∧ B.cor i = false ∧ i ∈ (mk φ).W ∧ B.Q (mk φ).W ∧ B.adm (mk φ).G (mk φ).fn) f)
    {z : RS Γ S} (k : Keep G rec I z z) :
    Leads (stR Γ B uY S) (go i p m vs mk f) z (f.prog.run (lazy uY) z.2) fun x y z' =>
      y = phase p m vs (x.1.map mk) ∧ z'.2 = x.2 ∧ Went G rec I i (x.1.map mk) z z' := fun F K e => by
  obtain ⟨w, τ⟩ := z
  rw [go, E_run_bind, E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => (w, τ)) (fun s q G => E_map _ _ _) f.prog τ]
  refine E_congr_supp fun ⟨o, τ'⟩ u => ?_
  cases o with
  | none => exact (E_ret _ _ _ _).trans (e _ _ _ u ⟨rfl, rfl, ⟨k.i, k.a, k.c, rfl⟩, fun j r => by simp⟩)
  | some φ =>
    have a := Std.ev_all hf (Std.ev_supp f u) φ rfl
    refine Sure.map ((sure_opn h hi a.1 a.2 (z := (w, τ')) ⟨k.i, k.a, k.c, rfl⟩).imp fun _ z' ⟨y1, y2, v, y3⟩ => ?_) F _
      fun y t => e (some φ, τ') y t u
    refine ⟨rfl, y2, ⟨y1.i, y1.a, y1.c, y1.al⟩, fun j r => ?_⟩
    simp only [BSt.Asked, y3, List.mem_cons, Prod.mk.injEq, Option.map_some, Option.some.injEq]
    exact ⟨fun ⟨u, x⟩ => x.elim (fun x => .inr ⟨x.1, x.2.1.symm⟩) fun x => .inl ⟨u, x⟩,
      fun x => x.elim (fun ⟨u, x⟩ => ⟨u, .inr x⟩) fun x => ⟨v, .inl ⟨x.1, x.2.symm, rfl⟩⟩⟩

end Frm.Live
