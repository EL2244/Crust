import Frm.ArrRunSumDef
import Frm.SumBase
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Sum
variable {Pt Pb In Sl X O HX HY A C α σ : Type}

section reads
variable (rd : Pt × Nat → Option (Pb × X))
/-- readAll and loadAll on a source whose reads are given by rd. -/
noncomputable def rdAll (i : Pt) : List Nat → Cache Pb X → Bool × Cache Pb X
  | [], c => (true, c)
  | g :: l, c => match rd (i, g) with | some x => rdAll i l (c.keep g x) | none => (false, c)
noncomputable def ldAll (G : List Nat) : List Pt → Cache Pb X → Bool × Cache Pb X
  | [], c => (true, c)
  | i :: l, c => if (rdAll rd i G c).1 then ldAll G l (rdAll rd i G c).2 else (false, (rdAll rd i G c).2)
variable {rd} {st : Step σ (Pt × Nat) (Option (Pb × X))} {s : σ} (h : ∀ q, st s q = .pure (rd q, s))
include h
theorem E_rd1 (c : Cache Pb X) (i g F) : ((read1 c i g).run st s).E F = F (match rd (i, g) with
    | some x => ((c.keep g x g).map (·.1), c.keep g x) | none => (none, c), s) := by
  unfold read1; rw [E_ask, h, E_pure]; dsimp only
  cases rd (i, g) <;> exact E_ret _ _ _ _
theorem E_rdAll (i : Pt) : ∀ (G : List Nat) (c : Cache Pb X) (F), ((readAll i G c).run st s).E F = F (rdAll rd i G c, s)
  | [], c, F => E_ret _ _ _ _
  | g :: l, c, F => by
    rw [readAll, E_run_bind, E_rd1 h, rdAll]
    cases rd (i, g) with
    | none => exact E_ret _ _ _ _
    | some x =>
      dsimp only; rw [if_pos (by rw [Option.isSome_map]; exact keep_some c g x)]; exact E_rdAll i l _ F
theorem E_ldAll (G : List Nat) : ∀ (l : List Pt) (c : Cache Pb X) (F), ((loadAll G l c).run st s).E F = F (ldAll rd G l c, s)
  | [], c, F => E_ret _ _ _ _
  | i :: l, c, F => by
    rw [loadAll, E_run_bind, E_rdAll h, ldAll]; dsimp only; split
    · exact E_ldAll G l _ F
    · exact E_ret _ _ _ _
omit h
theorem rdAll_ext (i : Pt) : ∀ (G : List Nat) (c : Cache Pb X), CExt c (rdAll rd i G c).2
  | [], c => CExt.refl c
  | g :: l, c => by
    rw [rdAll]
    cases rd (i, g) with
    | none => exact CExt.refl c
    | some x => exact (Run.keep_ext c g x).trans (rdAll_ext i l _)
theorem rdAll_held (i : Pt) : ∀ (G : List Nat) (c : Cache Pb X), (rdAll rd i G c).1 = true → ∀ g ∈ G, ((rdAll rd i G c).2 g).isSome
  | g :: l, c, e, g', m => by
    rw [rdAll] at e ⊢
    cases y : rd (i, g) with
    | none => rw [y] at e; cases e
    | some x =>
      rw [y] at e; dsimp only at e ⊢
      rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (keep_some c g' x)
        rw [rdAll_ext i l _ _ _ hz]; rfl
      · exact rdAll_held i l _ e g' m
theorem rdAll_same (i : Pt) : ∀ (G : List Nat) (c c' : Cache Pb X), (∀ g ∈ G, (c' g).isSome) → rdAll rd i G c' = ((rdAll rd i G c).1, c')
  | [], _, _, _ => rfl
  | g :: l, c, c', k => by
    rw [rdAll, rdAll]
    cases rd (i, g) with
    | none => rfl
    | some x =>
      dsimp only
      rw [show c'.keep g x = c' from if_pos (k g List.mem_cons_self)]
      exact rdAll_same i l _ _ fun g' m => k g' (List.mem_cons_of_mem _ m)
theorem ldAll_same {G : List Nat} {c c' : Cache Pb X} (k : ∀ g ∈ G, (c g).isSome) :
    ∀ {l : List Pt}, ldAll rd G l c = (true, c') → c' = c ∧ ∀ j ∈ l, rdAll rd j G c = (true, c)
  | [], e => ⟨(Prod.mk.inj e).2.symm, nofun⟩
  | i :: l, e => by
    rw [ldAll] at e; split at e
    · next b =>
      have r := rdAll_same (rd := rd) i G c c k
      rw [b] at r; rw [r] at e
      exact ⟨(ldAll_same k e).1, fun j m => (List.mem_cons.1 m).elim (fun z => z ▸ r) ((ldAll_same k e).2 j)⟩
    · cases e
theorem ldAll_true {G : List Nat} {c c' : Cache Pb X} {i : Pt} {l : List Pt} (e : ldAll rd G (i :: l) c = (true, c')) :
    rdAll rd i G c = (true, c') ∧ ∀ j ∈ i :: l, rdAll rd j G c' = (true, c') := by
  rw [ldAll] at e; split at e
  · next b =>
    have k := rdAll_held i G c b
    obtain ⟨rfl, r⟩ := ldAll_same k e
    exact ⟨Prod.ext b rfl, fun j m => (List.mem_cons.1 m).elim (fun z => by rw [z, rdAll_same i G c _ k, b]) (r j)⟩
  · cases e
end reads

variable (S : Src Pt Pb X A C) (uY : List HY) (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (B : BoxPar Pt X O)
  (Q' : GReq Pt (Lab Sl In) X O → Prop) (γ : GReq Pt (Lab Sl In) X O → Nat)
abbrev FS (Pt Pb In Sl X O : Type) := (BSt Pt Pb (Lab Sl In) X O × GLog Pt In Sl X O) × List (GReq Pt (Lab Sl In) X O)
abbrev LoS (Pt Pb In Sl X O HX HY σ : Type) := (FS Pt Pb In Sl X O × σ) × Table HX HY
abbrev ReS (Pt Pb In Sl X O HX HY σ : Type) := (Pt → PS Pt Pb In Sl X O) × LoS Pt Pb In Sl X O HX HY σ
def lo (c : Cache Pb X) (log : GLog Pt In Sl X O) (seen : List (GReq Pt (Lab Sl In) X O)) (s : σ) (τ : Table HX HY) :
    LoS Pt Pb In Sl X O HX HY σ := ((((⟨c, [], []⟩, log), seen), s), τ)
noncomputable def loH : Step (LoS Pt Pb In Sl X O HX HY S.σ) (SH' Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  (((fairSum B Q' γ).on S).par (oracle uY)).hon
noncomputable def reA : Step (ReS Pt Pb In Sl X O HX HY S.σ) (SumA Pt In Sl X O HX A) (Arr.Echo.NC O HY C) :=
  (schemeS Γ kind P uY ((fairSum B Q' γ).on S)).adv
noncomputable def reH : Step (ReS Pt Pb In Sl X O HX HY S.σ) (SH Pt In HX) (SB Pb HY) :=
  (schemeS Γ kind P uY ((fairSum B Q' γ).on S)).hon
noncomputable def fA : Step (FS Pt Pb In Sl X O × S.σ) (GReq Pt (Lab Sl In) X O ⊕ A) (O ⊕ C) := ((fairSum B Q' γ).on S).adv
noncomputable def fN : FS Pt Pb In Sl X O → GReq Pt (Lab Sl In) X O → SP Pt Pb X (O × FS Pt Pb In Sl X O) := (fairSum B Q' γ).net
noncomputable def loA : Step (LoS Pt Pb In Sl X O HX HY S.σ) ((GReq Pt (Lab Sl In) X O ⊕ A) ⊕ HX) ((O ⊕ C) ⊕ HY) :=
  (((fairSum B Q' γ).on S).par (oracle uY)).adv
variable {S uY Γ kind P B Q' γ} {c c' : Cache Pb X} {log : GLog Pt In Sl X O} {seen : List (GReq Pt (Lab Sl In) X O)} {s : S.σ}
  {τ : Table HX HY} {ps : Pt → PS Pt Pb In Sl X O}
theorem lo_info (i g G) : (loH S uY B Q' γ (lo c log seen s τ) (.inl (.inl (.info i g)))).E G =
    ((read1 c i g).run S.hon s).E fun r => G (.inl (.pub r.1.1), lo r.1.2 log seen r.2 τ) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_run_map _ _ _ _ _))))
theorem lo_ask (i x G) (h : B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B) : (loH S uY B Q' γ (lo c log seen s τ) (.inl (.inr (i, x)))).E G =
    ((readAll i x.r.G c).run S.hon s).E fun r => G (.inl (.bit r.1.1), lo r.1.2 (if r.1.1 then (i, x) :: log else log) seen r.2 τ) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ?_))
  simp only [gbox, if_pos h]; exact E_run_map _ _ _ _ _
theorem lo_hash (Q : Prog HX HY α) (G) : ((inR Q).run (loH S uY B Q' γ) (lo c log seen s τ)).E G =
    (Q.run (lazy uY) τ).E fun r => G (r.1, lo c log seen s r.2) :=
  E_inR (st := loH S uY B Q' γ) (fun τ => lo c log seen s τ) (fun _ _ _ => E_map _ _ _) Q τ G
theorem re_act {i} (hi : P.cor i = false) (z x G) : (reA S uY Γ kind P B Q' γ (ps, z) (.inl (i, x))).E G =
    ((Sum.party Γ kind P.ok i (ps i) x).run (loH S uY B Q' γ) z).E fun r => G (.inl (), (put ps i r.1, r.2)) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  simp only [runS, hi, Bool.false_eq_true, if_false]; exact E_run_map _ _ _ _ _
theorem re_hash (Q : Prog HX HY α) (G) : ((inR (inR Q)).run (reA S uY Γ kind P B Q' γ) (ps, lo c log seen s τ)).E G =
    (Q.run (lazy uY) τ).E fun r => G (r.1, (ps, lo c log seen s r.2)) :=
  (E_inR (st := reA S uY Γ kind P B Q' γ) (s1 := (((fairSum B Q' γ).on S).par (oracle uY)).adv) (fun z => (ps, z))
    (fun _ _ _ => E_map _ _ _) _ (lo c log seen s τ) G).trans
    (E_inR (st := (((fairSum B Q' γ).on S).par (oracle uY)).adv) (fun τ => lo c log seen s τ) (fun _ _ _ => E_map _ _ _) Q τ _)
theorem re_low (z q G) : (reA S uY Γ kind P B Q' γ (ps, z) (.inr q)).E G = (loA S uY B Q' γ z q).E fun r => G (.inr r.1, (ps, r.2)) :=
  E_map _ _ _
theorem lo_l (z q G) : (loA S uY B Q' γ (z, τ) (.inl q)).E G = (fA S B Q' γ z q).E fun r => G (.inl r.1, (r.2, τ)) := E_map _ _ _
theorem fA_l (g q G) : (fA S B Q' γ ((g : FS Pt Pb In Sl X O), s) (.inl q)).E G =
    ((fN B Q' γ g q).run S.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem fA_r (g a G) : (fA S B Q' γ ((g : FS Pt Pb In Sl X O), s) (.inr a)).E G = (S.adv s a).E fun r => G (.inr r.1, (g, r.2)) := E_map _ _ _
theorem re_src (a G) : ((inR (inL (inR (call a)))).run (reA S uY Γ kind P B Q' γ) (ps, lo c log seen s τ)).E G =
    (S.adv s a).E fun r => G (r.1, (ps, lo c log seen r.2 τ)) := by
  have e : ∀ G, (reA S uY Γ kind P B Q' γ (ps, lo c log seen s τ) (.inr (.inl (.inr a)))).E G =
      (S.adv s a).E fun r => G (.inr (.inl (.inr r.1)), (ps, lo c log seen r.2 τ)) := fun G => by
    rw [re_low, lo, lo_l, fA_r]; rfl
  simp only [call, inR, inL, E_ask, e, E_ret]
theorem re_look {x} (h : x ∉ seen ∧ AllAsked B.cor log x ∧ (x.gate = true → Holds x.chk (c.val B.x0)) ∧ Sole γ log x) (G) :
    ((inR (inL (inL (call x)))).run (reA S uY Γ kind P B Q' γ) (ps, lo c log seen s τ)).E G =
      G (x.r.fn (c.val B.x0), (ps, lo c log (x :: seen) s τ)) := by
  suffices e : ∀ G, (reA S uY Γ kind P B Q' γ (ps, lo c log seen s τ) (.inr (.inl (.inl x)))).E G =
      G (.inr (.inl (.inl (x.r.fn (c.val B.x0)))), (ps, lo c log (x :: seen) s τ)) by simp only [call, inR, inL, E_ask, e, E_ret]
  intro G
  have e : fN (Pb := Pb) B Q' γ ((⟨c, [], []⟩, log), seen) x = .ret (x.r.fn (c.val B.x0), ((⟨c, [], []⟩, log), x :: seen)) :=
    if_pos h
  rw [re_low, lo, lo_l, fA_l, e, E_ret]; rfl

variable {rd : Pt × Nat → Option (Pb × X)} (h : ∀ q, S.hon s q = .pure (rd q, s))
include h
theorem E_infos (i : Pt) : ∀ (G : List Nat) (c : Cache Pb X) (p F), rdAll rd i G c = (true, c') → pubs c' G = some p →
    ((Sum.infos i G).run (loH S uY B Q' γ) (lo c log seen s τ)).E F = F (some p, lo c' log seen s τ)
  | [], c, p, F, e, k => by cases e; cases k; exact E_ret _ _ _ _
  | g :: l, c, p, F, e, k => by
    rw [Sum.infos, E_ask, lo_info, E_rd1 h]
    rw [rdAll] at e
    cases y : rd (i, g) with
    | none => rw [y] at e; cases e
    | some x =>
      rw [y] at e; dsimp only at e ⊢
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (keep_some c g x)
      have z' : c' g = some z := by have := rdAll_ext (rd := rd) i l _ _ _ hz; rwa [e] at this
      rw [pubs, z', Option.bind_some] at k
      obtain ⟨p', k', rfl⟩ := Option.map_eq_some_iff.1 k
      rw [hz, Option.map_some]; dsimp only
      rw [E_run_map, E_infos i l _ p' _ e k']; rfl
/-- The phase after a step whose map is o: at with φ when o is some φ, done otherwise. -/
def phase (p : List Pb) (W : List Pt) (m : In) (cl : List (Claim X O)) : Option ((Nat → X) → O) → Ph Pt Pb In X O
  | some φ => .at p W m cl φ
  | none => .done
def Sends (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (a : Sl) (W : List Pt) (m : In) (cl : List (Claim X O))
    (o : Option ((Nat → X) → O)) (x : GReq Pt (Lab Sl In) X O) : Prop :=
  ∃ φ, o = some φ ∧ kind (cl.length + 1) ≠ .silent ∧ x = req Γ kind a W m cl φ
theorem E_advance {i a p W m cl o} (d : det τ (Γ.next a p m (vals cl)) = some o) (r : rdAll rd i (Γ.G a) c = (true, c))
    (hi : B.cor i = false ∧ i ∈ W) (ok : ∀ x, Sends Γ kind a W m cl o x → Q' x ∧ x.Ok B) :
    ∃ log', (∀ y, y ∈ log' ↔ y ∈ log ∨ (y.1 = i ∧ Sends Γ kind a W m cl o y.2)) ∧ ∀ F,
      ((Sum.advance Γ kind i a p W m cl).run (loH S uY B Q' γ) (lo c log seen s τ)).E F = F (phase p W m cl o, lo c log' seen s τ) := by
  cases o with
  | none => exact ⟨log, fun y => ⟨.inl, fun z => z.elim id fun ⟨_, _, z, _⟩ => nomatch z⟩, fun F => by
      rw [Sum.advance, E_run_bind, lo_hash, Run.E_det d]; exact E_ret _ _ _ _⟩
  | some φ =>
    by_cases k : kind (cl.length + 1) = .silent
    · exact ⟨log, fun y => ⟨.inl, fun z => z.elim id fun ⟨_, _, _, z, _⟩ => absurd k z⟩, fun F => by
        rw [Sum.advance, E_run_bind, lo_hash, Run.E_det d]; dsimp only; rw [if_pos k]; exact E_ret _ _ _ _⟩
    · refine ⟨(i, req Γ kind a W m cl φ) :: log, fun y => ?_, fun F => ?_⟩
      · rw [List.mem_cons, or_comm]
        exact or_congr_right ⟨fun e => by rw [e]; exact ⟨rfl, φ, rfl, k, rfl⟩, fun ⟨e, _, z, _, e'⟩ => by cases z; exact Prod.ext e e'⟩
      · rw [Sum.advance, E_run_bind, lo_hash, Run.E_det d]; dsimp only
        rw [if_neg k, E_ask, lo_ask _ _ _ ⟨hi.1, hi.2, ok _ ⟨φ, rfl, k, rfl⟩⟩, E_rdAll h]
        rw [show (req Γ kind a W m cl φ).r.G = Γ.G a from rfl, r]; exact E_ret _ _ _ _

end Frm.Arr
