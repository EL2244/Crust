import Frm.SumFresh
import Frm.SumInv
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type} (S : Src Pt Pb X A C) (uY : List HY) (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind)
  (P : Pol Pt) (B : BoxPar Pt X O) (Q' : GReq Pt (Lab Sl In) X O → Prop)

abbrev GS (Pt Pb In Sl X O : Type) := BSt Pt Pb (Lab Sl In) X O × GLog Pt In Sl X O
abbrev RS (Pt Pb In Sl X O HX HY σ : Type) := (GS Pt Pb In Sl X O × σ) × Table HX HY
noncomputable def gH : Step (GS Pt Pb In Sl X O × S.σ) (GH Pt (Lab Sl In) X O) (BB Pb O) := ((gbox B Q').on S).hon
noncomputable def rH : Step (RS Pt Pb In Sl X O HX HY S.σ) (SH' Pt In Sl X O HX) (BB Pb O ⊕ HY) := (((gbox B Q').on S).par (oracle uY)).hon
noncomputable def iH : Step (GLog Pt In Sl X O × TS Pt Pb In Sl X O HX HY S.σ) (SH' Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  wrap (impl B Q') (texA S uY Γ kind none P B.x0)
def bx (c : Cache Pb X) (log : GLog Pt In Sl X O) : GS Pt Pb In Sl X O := (⟨c, [], []⟩, log)
theorem rH_box (z τ q G) : (rH S uY B Q' (z, (τ : Table HX HY)) (.inl q)).E G = (gH S B Q' z q).E fun r => G (.inl r.1, (r.2, τ)) := E_map _ _ _
theorem gH_info (c : Cache Pb X) (log : GLog Pt In Sl X O) (s i g G) : (gH S B Q' (bx c log, s) (.inl (.info i g))).E G =
    (S.hon s (i, g)).E fun r => G (.pub (after c g r.1).1, (bx (after c g r.1).2 log, r.2)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_read1 S ..).trans
    (E_congr _ fun r => by obtain ⟨_ | x, s'⟩ := r <;> rfl))))
theorem gH_ask (c : Cache Pb X) (log : GLog Pt In Sl X O) (s i x G) : (gH S B Q' (bx c log, s) (.inr (i, x))).E G =
    if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then ((readAll i x.r.G c).run S.hon s).E fun r =>
      G (.bit r.1.1, (bx r.1.2 (if r.1.1 then (i, x) :: log else log), r.2)) else G (.bit false, (bx c log, s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [gbox]; split
  · exact E_run_map _ _ _ _ _
  · exact E_ret _ _ _ _
theorem rH_hash (Q : Prog HX HY α) (z τ G) : ((inR Q).run (rH S uY B Q') (z, τ)).E G = (Q.run (lazy uY) τ).E fun r => G (r.1, (z, r.2)) :=
  E_inR (st := rH S uY B Q') (fun τ => (z, τ)) (fun _ _ _ => E_map _ _ _) Q τ G
theorem tex_hash (fr x0) (Q : Prog HX HY α) (u s τ G) : ((inR (inR Q)).run (texA S uY Γ kind fr P x0) (u, (s, τ))).E G =
    (Q.run (lazy uY) τ).E fun r => G (r.1, (u, (s, r.2))) :=
  (E_inR (st := texA S uY Γ kind fr P x0) (s1 := lowA S uY) (fun z => (u, z)) (fun _ _ _ => E_map _ _ _) _ (s, τ) G).trans
    (E_inR (st := lowA S uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) Q τ _)
theorem iH_hash (Q : Prog HX HY α) (log u s τ G) : ((inR Q).run (iH S uY Γ kind P B Q') (log, (u, (s, τ)))).E G =
    (Q.run (lazy uY) τ).E fun r => G (r.1, (log, (u, (s, r.2)))) :=
  E_inR (st := iH S uY Γ kind P B Q') (fun τ => (log, (u, (s, τ)))) (fun _ _ _ => (E_wrap _ _ _ _ _ _).trans
    ((E_run_map _ _ _ _ _).trans ((tex_hash ..).trans (E_call _ _ _ _)))) Q τ G
theorem E_hold (u s τ i g G) : ((hold i g).run (texA S uY Γ kind none P B.x0) (u, (s, τ))).E G = (S.hon s (i, g)).E fun r =>
    G ((after u.e.c g r.1).1, ({ u with e := heldE u.e i g r.1 }, (r.2, τ))) := by
  simp only [hold, E_ask, tex_hold, E_ret]
theorem iH_info (log u s τ i g G) : (iH S uY Γ kind P B Q' (log, (u, (s, τ))) (.inl (.inl (.info i g)))).E G = (S.hon s (i, g)).E fun r =>
    G (.inl (.pub (after u.e.c g r.1).1), (log, ({ u with e := heldE u.e i g r.1 }, (r.2, τ)))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_hold ..))
theorem iH_ask (log z i x G) : (iH S uY Γ kind P B Q' (log, z) (.inl (.inr (i, x)))).E G =
    if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then ((holdAll i x.r.G).run (texA S uY Γ kind none P B.x0) z).E fun r =>
      G (.inl (.bit r.1), (if r.1 then (i, x) :: log else log, r.2)) else G (.inl (.bit false), (log, z)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [impl]; split
  · exact E_run_map _ _ _ _ _
  · exact E_ret _ _ _ _
structure Rds (u u' : TSt Pt Pb In Sl X O) : Prop where
  g : Grow u.e u'.e
  ln : u'.ln = u.ln
  appr : u'.e.appr = u.e.appr
theorem Rds.refl (u : TSt Pt Pb In Sl X O) : Rds u u := ⟨Grow.refl, rfl, rfl⟩
theorem Rds.trans {u u' u'' : TSt Pt Pb In Sl X O} (h : Rds u u') (k : Rds u' u'') : Rds u u'' :=
  ⟨h.g.trans k.g, k.ln.trans h.ln, k.appr.trans h.appr⟩
theorem rds_held (u : TSt Pt Pb In Sl X O) (i g o) : Rds u { u with e := heldE u.e i g o } := ⟨grow_held i g o, rfl, rfl⟩
theorem E_rdS (c : Cache Pb X) (i : Pt) (g : Nat) (s : S.σ) (G) :
    ((read1 c i g).run S.hon s).E G = (S.hon s (i, g)).E fun r => G (after c g r.1, r.2) :=
  (E_read1 S ..).trans (E_congr _ fun r => by obtain ⟨_ | x, s'⟩ := r <;> rfl)
theorem rd_hold (i : Pt) (τ : Table HX HY) {F F'} : ∀ (G : List Nat) (u : TSt Pt Pb In Sl X O) (s : S.σ),
    (∀ b u' s', Rds u u' → F ((b, u'.e.c), s') ≤ F' (b, (u', (s', τ)))) →
    ((readAll i G u.e.c).run S.hon s).E F ≤ ((holdAll i G).run (texA S uY Γ kind none P B.x0) (u, (s, τ))).E F'
  | [], u, s, h => by simp only [readAll, holdAll, E_ret]; exact h _ _ _ (Rds.refl u)
  | g :: l, u, s, h => by
    simp only [readAll, holdAll, E_run_bind, E_hold, E_rdS S]
    refine E_mono _ fun r => ?_
    have k := rds_held u i g r.1
    split
    · exact rd_hold i τ l { u with e := heldE u.e i g r.1 } r.2 fun b u' s'' z => h b u' s'' (k.trans z)
    · rw [E_ret, E_ret]; exact h false { u with e := heldE u.e i g r.1 } r.2 k
theorem infos_le (i : Pt) (τ : Table HX HY) (log : GLog Pt In Sl X O) : ∀ (G : List Nat) (u : TSt Pt Pb In Sl X O) (s : S.σ) {F F'},
    (∀ o u' s', Rds u u' → (∀ p, o = some p → pubs u'.e.c G = some p ∧ ∀ g ∈ G, (i, g) ∈ u'.e.held) →
      F (o, ((bx u'.e.c log, s'), τ)) ≤ F' (o, (log, (u', (s', τ))))) →
    ((infos i G).run (rH S uY B Q') ((bx u.e.c log, s), τ)).E F ≤ ((infos i G).run (iH S uY Γ kind P B Q') (log, (u, (s, τ)))).E F'
  | [], u, s, F, F', h => by
    simp only [infos, E_ret]; exact h _ _ _ (Rds.refl u) fun p z => by cases z; exact ⟨rfl, fun _ y => nomatch y⟩
  | g :: l, u, s, F, F', h => by
    simp only [infos, E_ask, rH_box, gH_info, iH_info]
    refine E_mono _ fun r => ?_
    have k := rds_held u i g r.1
    cases y : (after u.e.c g r.1).1 with
    | none => simp only [E_ret]; exact h _ _ _ k fun _ z => nomatch z
    | some q =>
      simp only [E_run_map]
      refine infos_le i τ log l { u with e := heldE u.e i g r.1 } r.2 fun o u' s' z w => h _ u' s' (k.trans z) fun p e => ?_
      cases o with
      | none => cases e
      | some p' =>
        cases e
        have a := Sum.map_ext z.g.c (after_pub y)
        refine ⟨?_, fun x hx => (List.mem_cons.1 hx).elim (fun e => z.g.held _ (by simp [heldE, y, e])) ((w p' rfl).2 x)⟩
        simp only [pubs, (w p' rfl).1]
        cases b : u'.e.c g with
        | none => rw [b] at a; cases a
        | some v => rw [b] at a; cases a; rfl
variable {Γ kind P B}
theorem advance_le {i a p W m cl u τ log len res} (s : S.σ) (co : Core Γ kind P B u τ log len res)
    (pre : ∀ τ' φ, TExt τ τ' → det τ' (Γ.next a p m (vals cl)) = some (some φ) → Ctx Γ P u.e τ' i a p W m cl φ)
    (up : ∀ y, (i, y) ∈ log → y.r.lab.1 = a → y.r.lab.2.1 = m ∧ y.chk <+: cl) {F F'}
    (h : ∀ x u' s' τ' log', Rds u u' → TExt τ τ' → Core Γ kind P B u' τ' log' len res → PhOk Γ P u'.e τ' log' i a x →
      (∀ j y, (j, y) ∈ log' → (j, y) ∈ log ∨ (j = i ∧ y.r.lab.1 = a)) →
      F (x, ((bx u'.e.c log', s'), τ')) ≤ F' (x, (log', (u', (s', τ'))))) :
    ((advance Γ kind i a p W m cl).run (rH S uY B Q') ((bx u.e.c log, s), τ)).E F ≤
      ((advance Γ kind i a p W m cl).run (iH S uY Γ kind P B Q') (log, (u, (s, τ)))).E F' := by
  simp only [advance, E_run_bind, rH_hash, iH_hash]
  refine Run.E_hp _ _ fun o τ' z x => ?_
  have co' := co.mono Grow.refl x rfl
  cases o with
  | none => simp only [E_ret]; exact h _ _ _ _ _ (Rds.refl u) x co' trivial fun _ _ w => .inl w
  | some φ =>
    have c := pre τ' φ x z
    dsimp only; split
    · simp only [E_ret]; exact h _ _ _ _ _ (Rds.refl u) x co' ⟨c, up⟩ fun _ _ w => .inl w
    · next k =>
      simp only [E_ask, E_ret, rH_box, gH_ask, iH_ask]; split
      · next t =>
        refine rd_hold S uY Γ kind P B i τ' _ u s fun b u' s' r => ?_
        have co'' := co'.mono r.g (TExt.refl _) r.ln
        have c' := c.mono r.g (TExt.refl _)
        cases b with
        | false => exact h _ _ _ _ _ r x co'' ⟨c', up⟩ fun _ _ w => .inl w
        | true =>
          refine h _ _ _ _ _ r x (co''.add ⟨a, p, W, m, cl, φ, rfl, c', k, t.2.2.2⟩ up) ⟨c', fun y w e => ?_⟩ fun j y w => ?_
          · rcases List.mem_cons.1 w with w | w
            · cases w; exact ⟨rfl, List.prefix_refl _⟩
            · exact up y w e
          · rcases List.mem_cons.1 w with w | w
            · cases w; exact .inr ⟨rfl, rfl⟩
            · exact .inl w
      · exact h _ _ _ _ _ (Rds.refl u) x co' ⟨c, up⟩ fun _ _ w => .inl w

end Frm.Sum
