import Frm.ArrRunEchoDef
import Frm.KeyAff
import Frm.LateCor
namespace Frm.Arr.Echo
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type}

abbrev Rd (Pt Pb X : Type) := Pt × Nat → Option (Pb × X)
noncomputable def ld (rd : Rd Pt Pb X) (i : Pt) : List Nat → Cache Pb X → Cache Pb X
  | [], c => c
  | g :: l, c => ld rd i l (match rd (i, g) with | some x => c.keep g x | none => c)
def Has (rd : Rd Pt Pb X) (i : Pt) (G : List Nat) : Prop := ∀ g ∈ G, (rd (i, g)).isSome
variable {rd : Rd Pt Pb X} {i : Pt}
theorem ld_ext : ∀ (l : List Nat) (c : Cache Pb X), CExt c (ld rd i l c)
  | [], c => CExt.refl c
  | g :: l, c => by
    refine CExt.trans ?_ (ld_ext l _)
    split
    · exact Run.keep_ext _ _ _
    · exact CExt.refl c
theorem ld_full : ∀ {l : List Nat} (c : Cache Pb X), Has rd i l → ∀ g ∈ l, (ld rd i l c g).isSome
  | g :: l, c, h, k, m => by
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h k m)
      obtain ⟨y, e'⟩ := Option.isSome_iff_exists.1 (keep_some c k x)
      simp only [ld, e]; rw [ld_ext l _ _ _ e']; rfl
    · exact ld_full _ (fun _ z => h _ (List.mem_cons_of_mem _ z)) k m
theorem ld_same : ∀ {l : List Nat} {c : Cache Pb X}, (∀ g ∈ l, (c g).isSome) → ld rd i l c = c
  | [], _, _ => rfl
  | g :: l, c, h => by
    have : (match rd (i, g) with | some x => c.keep g x | none => c) = c := by
      split
      · exact if_pos (h g List.mem_cons_self)
      · rfl
    rw [ld, this]; exact ld_same fun _ z => h _ (List.mem_cons_of_mem _ z)
section
variable {σ : Type} {st : Step σ (Pt × Nat) (Option (Pb × X))} {s : σ} (hs : ∀ q, st s q = .pure (rd q, s))
include hs
theorem E_readAll : ∀ (l : List Nat) (c : Cache Pb X), (Has rd i l ∧ ∀ G, ((readAll i l c).run st s).E G = G ((true, ld rd i l c), s)) ∨
    (¬ Has rd i l ∧ ∃ c', ∀ G, ((readAll i l c).run st s).E G = G ((false, c'), s))
  | [], c => .inl ⟨nofun, fun G => E_ret _ _ _ _⟩
  | g :: l, c => by
    cases e : rd (i, g) with
    | none => exact .inr ⟨fun h => (by have := h g List.mem_cons_self; rw [e] at this; cases this), c, fun G => by
        simp only [readAll, read1, E_run_bind, E_ask, hs, e, E_pure, E_ret, Option.isSome_none, Bool.false_eq_true, if_false]⟩
    | some x =>
      have k : ((c.keep g x g).map (·.1)).isSome = true := by rw [Option.isSome_map]; exact keep_some c g x
      rcases E_readAll l (c.keep g x) with ⟨h, r⟩ | ⟨h, c', r⟩
      · exact .inl ⟨List.forall_mem_cons.2 ⟨by rw [e]; rfl, h⟩, fun G => by
          simp only [readAll, read1, E_run_bind, E_ask, hs, e, E_pure, E_ret, k, if_true, r, ld]⟩
      · exact .inr ⟨fun z => h fun _ m => z _ (List.mem_cons_of_mem _ m), c', fun G => by
          simp only [readAll, read1, E_run_bind, E_ask, hs, e, E_pure, E_ret, k, if_true, r]⟩
theorem E_loadAll (G : List Nat) : ∀ (l : List Pt) (c : Cache Pb X), ∃ b c', (∀ F, ((loadAll G l c).run st s).E F = F ((b, c'), s)) ∧
    (b = true → (∀ i ∈ l, Has rd i G) ∧ ((∀ g ∈ G, (c g).isSome) → c' = c) ∧ ∀ i l', l = i :: l' → c' = ld rd i G c)
  | [], c => ⟨true, c, fun _ => E_ret _ _ _ _, fun _ => ⟨nofun, fun _ => rfl, nofun⟩⟩
  | i :: l, c => by
    rcases E_readAll (i := i) hs G c with ⟨h, r⟩ | ⟨h, c', r⟩
    · obtain ⟨b, c', e, k⟩ := E_loadAll G l (ld rd i G c)
      refine ⟨b, c', fun F => by simp only [loadAll, E_run_bind, r, if_true, e], fun z => ?_⟩
      have u := (k z).2.1 (ld_full c h)
      exact ⟨List.forall_mem_cons.2 ⟨h, (k z).1⟩, fun f => u.trans (ld_same f), fun _ _ y => by cases y; exact u⟩
    · exact ⟨false, c', fun F => by simp only [loadAll, E_run_bind, r, Bool.false_eq_true, if_false, E_ret], nofun⟩
end

theorem all_det {p : α → Prop} {h : HP HX HY α} {τ o} (d : det τ h = some o) (k : Key.HP.All p h) : p o := by
  have y := Sum.det_yields d
  clear d
  induction y with
  | ret a => exact k
  | ask z _ ih => exact ih (k z)

section low
variable (B : BoxPar Pt X O) (cap : Option Nat) (uY : List HY) (S : Src Pt Pb X A C)
abbrev Bx (Pt Pb In Sl X O : Type) := BSt Pt Pb (Lab Sl In) X O
abbrev Lo (In Sl O HX HY : Type) (S : Src Pt Pb X A C) := ((Bx Pt Pb In Sl X O × Nat) × S.σ) × Table HX HY
noncomputable def lo : Step (Lo In Sl O HX HY S) (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  (((fair B Late.whole cap).on S).par (oracle uY)).hon
theorem lo_box (b : Bx Pt Pb In Sl X O) (n s) (τ : Table HX HY) (q G) : (lo B cap uY S (((b, n), s), τ) (.inl q)).E G =
    (((box B).hon b q).run S.hon s).E fun r => G (.inl r.1.1, (((r.1.2, n), r.2), τ)) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _))
theorem lo_hash (Q : Prog HX HY α) (z) (τ : Table HX HY) (G) :
    ((inR Q).run (lo (In := In) (Sl := Sl) B cap uY S) (z, τ)).E G = (Q.run (lazy uY) τ).E fun r => G (r.1, (z, r.2)) :=
  E_inR (st := lo B cap uY S) (fun τ => (z, τ)) (fun _ _ _ => E_map _ _ _) Q τ G
variable {B S} {s : S.σ} (hs : ∀ q, S.hon s q = .pure (rd q, s))
include hs
theorem lo_infos (lg al n) (τ : Table HX HY) : ∀ (l : List Nat) (c : Cache Pb X), Has rd i l → ∀ G,
    ((infos i l).run (lo (In := In) (Sl := Sl) B cap uY S) (((⟨c, lg, al⟩, n), s), τ)).E G =
      G (pubs (ld rd i l c) l, (((⟨ld rd i l c, lg, al⟩, n), s), τ))
  | [], c, _, G => E_ret _ _ _ _
  | g :: l, c, h, G => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h g List.mem_cons_self)
    obtain ⟨y, e'⟩ := Option.isSome_iff_exists.1 (keep_some c g x)
    simp only [infos, E_ask, lo_box, box, E_run_map, read1, hs, e, E_pure, E_ret, e', Option.map_some,
      lo_infos lg al n τ l _ fun _ z => h _ (List.mem_cons_of_mem _ z), ld, pubs, ld_ext l _ _ _ e', Option.bind_some]
theorem lo_opn {c lg al n} {τ : Table HX HY} {r : Req Pt (Lab Sl In) X O} (ok : B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn)
    (h : Has rd i r.G) (f : ∀ g ∈ r.G, (c g).isSome) (G) :
    ((opn i r).run (lo B cap uY S) (((⟨c, lg, al⟩, n), s), τ)).E G =
      G ((), (((⟨c, (i, r, r.fn (c.val B.x0)) :: lg, al⟩, n), s), τ)) := by
  rcases E_readAll (i := i) hs r.G c with ⟨-, e⟩ | ⟨k, -⟩
  · simp only [opn, E_ask, lo_box, box, if_pos ok, E_run_map, e, ld_same f, if_true, E_ret]
  · exact absurd h k
end low

end Frm.Arr.Echo
