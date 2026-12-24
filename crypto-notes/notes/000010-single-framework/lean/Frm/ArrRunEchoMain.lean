import Frm.ArrRunEcho
namespace Frm.Arr.Echo
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Sum (low E_lowL E_lowR)
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {ρ : Rule Pt Pb In Sl O} {uY : List HY} {S : Src Pt Pb X A C}

abbrev U (In Sl HX HY : Type) (S : Src Pt Pb X A C) := ASt Pt Pb In Sl X × (S.σ × Table HX HY)
abbrev V (In Sl O HX HY : Type) (S : Src Pt Pb X A C) := Unit × (Ps Pt Pb In Sl X O × Lo In Sl O HX HY S)
structure Rel (I : S.σ → Prop) (u : U In Sl HX HY S) (v : V In Sl O HX HY S) : Prop where
  c : v.2.2.1.1.1.c = u.1.c
  s : v.2.2.1.2 = u.2.1
  τ : v.2.2.2 = u.2.2
  ok : I u.2.1
  appr : ∀ a ∈ u.1.appr, a ∈ (v.2.1 a.1).appr
  idle : ∀ k, k ∉ u.1.used → ∀ i, (v.2.1 i).ph k = .idle
  n : v.2.2.1.1.2 ≤ u.1.spent

abbrev AP (Pt Pb X HX HY α : Type) := Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) α
noncomputable def aH (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (ρ : Rule Pt Pb In Sl O) (x0 : X) :
    ASt Pt Pb In Sl X → SH Pt In HX →
    AP Pt Pb X HX HY (SB Pb HY × ASt Pt Pb In Sl X) := (auto Γ cor ρ x0).hon
noncomputable def aN (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (ρ : Rule Pt Pb In Sl O) (x0 : X) :
    ASt Pt Pb In Sl X → Call Pt Pb In Sl O →
    AP Pt Pb X HX HY (List O × ASt Pt Pb In Sl X) := (auto Γ cor ρ x0).net
noncomputable def rH (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) : Ps Pt Pb In Sl X O → SH Pt In HX →
    RP Pt Pb In Sl X O HX HY (SB Pb HY × Ps Pt Pb In Sl X O) := (Frm.run Γ P).hon
variable {I : S.σ → Prop} (iH : ∀ s q, I s → ∃ o, S.hon s q = .pure (o, s)) {t : ASt Pt Pb In Sl X} {s' : S.σ} {τ' : Table HX HY}
  {ps : Ps Pt Pb In Sl X O} {lg al n} (h : Rel I (t, s', τ') ((), ps, (((⟨t.c, lg, al⟩, n), s'), τ')))
include iH h
theorem rel_hon (q) (f : SB Pb HY × U In Sl HX HY S → Rat) (f' : SB Pb HY × V In Sl O HX HY S → Rat)
    (hf : ∀ a t t', Rel I t t' → f (a, t) ≤ f' (a, t')) :
    (((aH Γ P.cor ρ B.x0 t q).run (low S uY) (s', τ')).E fun r => f (r.1.1, r.1.2, r.2)) ≤
      ((rH Γ P ps q).run (lo B ρ.cap uY S) (((⟨t.c, lg, al⟩, n), s'), τ')).E fun r => f' (r.1.1, (), r.1.2, r.2) := by
  cases q with
  | hash x =>
    simp only [aH, rH, auto, Frm.run, E_run_map, E_lowR, lo_hash]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, h.ok, h.appr, h.idle, h.n⟩
  | approve a =>
    simp only [aH, rH, auto, Frm.run, E_ret]
    refine hf _ _ _ ⟨rfl, rfl, rfl, h.ok, fun b m => ?_, fun k m i => ?_, h.n⟩
    · dsimp only at m ⊢
      by_cases e : b.1 = a.1
      · rw [e, put_self]; exact (List.mem_cons.1 m).elim (fun z => z ▸ List.mem_cons_self) fun z =>
          List.mem_cons_of_mem _ (e ▸ h.appr b z)
      · rw [put_ne _ _ e]; exact h.appr b ((List.mem_cons.1 m).resolve_left fun z => e (z ▸ rfl))
    · dsimp only
      by_cases e : i = a.1
      · rw [e, put_self]; exact h.idle k m _
      · rw [put_ne _ _ e]; exact h.idle k m _
  | key i =>
    obtain ⟨o, e⟩ := iH s' (i, 0) h.ok
    simp only [aH, rH, auto, Frm.run, E_run_map, E_lowL, E_ask, lo_box, box, read1, e, E_pure]
    cases o <;> simp only [E_ret] <;> exact hf _ _ _ ⟨rfl, rfl, rfl, h.ok, h.appr, h.idle, h.n⟩
theorem rel_call (hc : B.cor = P.cor) (hm : Key.Maps Γ B.adm) (he : B.adm [] fun _ => Γ.o0) (hρ : ∀ q l, ρ.may q l → May Γ P B.Q q l)
    (q) (f : List O × U In Sl HX HY S → Rat) (f' : List O × V In Sl O HX HY S → Rat)
    (hf : ∀ a t t', Rel I t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (((aN Γ P.cor ρ B.x0 t q).run (low S uY) (s', τ')).E fun r => f (r.1.1, r.1.2, r.2)) ≤
      ((session Γ P.cor q).run (up Γ P B ρ.cap uY S) (ps, (((⟨t.c, lg, al⟩, n), s'), τ'))).E fun r => f' (r.1, (), r.2) := by
  simp only [aN, auto]
  split
  · next y =>
    obtain ⟨y1, y2, y3, y4⟩ := y
    have M := hρ q _ y3
    have hs : ∀ z, S.hon s' z = .pure ((fun z => choose (iH s' z h.ok)) z, s') := fun z => choose_spec (iH s' z h.ok)
    obtain ⟨b, c', e, k⟩ := E_loadAll hs (Γ.G q.a) (honest P.cor q.V) t.c
    rw [M.all] at y2 y4 e k
    simp only [E_run_bind, E_lowL, M.all, e]
    split
    · next z =>
      obtain ⟨i, l, hl⟩ := List.exists_cons_of_ne_nil y2
      have k := k z.1
      have cx : Ctx Γ P B S q s' _ c' := ⟨hc, hm, he, hs, k.1, by
        rw [k.2.2 i l hl]; exact ld_full _ (k.1 i (hl ▸ List.mem_cons_self)), z.2, M.set, M.nodup, M.ok, M.opens, y2⟩
      simp only [E_run_bind, E_lowR]
      refine session_ok cx y4 (Nat.add_le_add_right h.n _) M.pos (h.idle _ y1) (fun j m =>
        (M.appr j (mem_honest.1 m).1 (mem_honest.1 m).2).imp (h.appr _) (h.appr _)) k.2.2 _ _ fun vs τ ps' lg al n fr le => ?_
      dsimp only
      split
      · rw [E_ret]
        refine hf _ _ _ ⟨rfl, rfl, rfl, h.ok, fun a m => ?_, fun k m i => ?_, le⟩
        · exact (fr a.1).1 ▸ h.appr a m
        · exact ((fr i).2 k fun z => m (z ▸ List.mem_cons_self)).trans (h.idle k (fun z => m (List.mem_cons_of_mem _ z)) i)
      · rw [E_run_fail]; exact h0 _
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
omit iH h

/-- **Sessions of the parties' protocol complete.** Over openings behind a network that delivers, the network net obtains the
values of every session that the one machine runs. -/
theorem echo_complete (hc : B.cor = P.cor) (hm : Key.Maps Γ B.adm) (he : B.adm [] fun _ => Γ.o0) (hS : Still S)
    (hρ : ∀ q l, ρ.may q l → May Γ P B.Q q l) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S) (net Γ P.cor A C) (scheme Γ P uY ((fair B Late.whole ρ.cap).on S)) := by
  obtain ⟨I, i0, iA, iH⟩ := hS
  refine Le.of_sim (R := sessions Γ P.cor ρ B.x0 uY S) (R' := (net Γ P.cor A C).on (scheme Γ P uY ((fair B Late.whole ρ.cap).on S)))
    (Rel I) (fun f f' hf _ => ?_) (fun u v q h f f' hf _ => ?_) fun u v q h f f' hf h0 => ?_
  · exact Rat.le_trans (le_of_eq' ((Late.on_init _ (auto Γ P.cor ρ B.x0) f).trans (ora_init S uY _))) (Rat.le_trans
      (E_mono_supp fun s hs => hf _ _ ⟨rfl, rfl, rfl, i0 s hs, nofun, fun _ _ _ => rfl, Nat.le_refl _⟩)
      (le_of_eq' ((Late.simu_init _ (net Γ P.cor A C) f').trans ((Late.on_init _ (Frm.run Γ P) _).trans ((ora_init _ uY _).trans
        (Late.on_init S (fair B Late.whole ρ.cap) _)))).symm))
  · obtain ⟨t, s, τ⟩ := u
    obtain ⟨⟨⟩, ps, ⟨⟨⟨c, lg, al⟩, n⟩, s'⟩, τ'⟩ := v
    obtain rfl : c = t.c := h.c
    obtain rfl : s' = s := h.s
    obtain rfl : τ' = τ := h.τ
    exact Rat.le_trans (le_of_eq' (on_hon (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') q f)) (Rat.le_trans (rel_hon iH h q f f' hf)
      (le_of_eq' ((sim_hon _ (net Γ P.cor A C) () _ q f').trans (on_hon _ (Frm.run Γ P) ps _ q _)).symm))
  · obtain ⟨t, s, τ⟩ := u
    obtain ⟨⟨⟩, ps, ⟨⟨⟨c, lg, al⟩, n⟩, s'⟩, τ'⟩ := v
    obtain rfl : c = t.c := h.c
    obtain rfl : s' = s := h.s
    obtain rfl : τ' = τ := h.τ
    refine Rat.le_trans ?_ (le_of_eq' (sim_adv _ (net Γ P.cor A C) () _ q f').symm)
    rcases q with q | a | x
    · exact Rat.le_trans (le_of_eq' (Late.on_advL (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') q f))
        (Rat.le_trans (rel_call iH h hc hm he hρ q (fun r => f (.inl r.1, r.2)) (fun r => f' (.inl r.1, r.2))
          (fun a => hf (.inl a)) fun _ => h0 _) (le_of_eq' (E_run_map (up Γ P B ρ.cap uY S) (session Γ P.cor q)
            (fun vs => (Sum.inl vs, ())) _ fun r => f' (r.1.1, r.1.2, r.2)).symm))
    · refine Rat.le_trans (le_of_eq' ((Late.on_advR (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') _ f).trans (padv_l S _ _ _ _ _))) (Rat.le_trans ?_
        (le_of_eq' ((E_run_map (up Γ P B ρ.cap uY S) (inR (inL (inR (call a)))) (fun c => (Sum.inr (Sum.inl c), ())) _
          fun r => f' (r.1.1, r.1.2, r.2)).trans (up_src ..)).symm))
      exact E_mono_supp fun r hr => hf (.inr (.inl r.1)) _ _ ⟨rfl, rfl, rfl, iA _ _ r h.ok hr, h.appr, h.idle, h.n⟩
    · refine Rat.le_trans (le_of_eq' ((Late.on_advR (S.par (oracle (HX := HX) uY)) (auto Γ P.cor ρ B.x0) t (s', τ') _ f).trans (padv_r S _ _ _ _ _))) (Rat.le_trans ?_
        (le_of_eq' ((E_run_map (up Γ P B ρ.cap uY S) (inR (inR (call x))) (fun c => (Sum.inr (Sum.inr c), ())) _
          fun r => f' (r.1.1, r.1.2, r.2)).trans ((up_hash ..).trans (E_call ..))).symm))
      exact E_mono _ fun r => hf (.inr (.inr r.1)) _ _ ⟨rfl, rfl, rfl, h.ok, h.appr, h.idle, h.n⟩

end Frm.Arr.Echo
