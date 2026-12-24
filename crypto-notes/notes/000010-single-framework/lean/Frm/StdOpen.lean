import Frm.StdOpn
namespace Frm.Std
open Skel Skel.Prog Skel.Dist
variable {Pt Pb In Sl X O Out HX HY : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {P : Pol Pt} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d n : Nat} {uY : List HY} {ε : Rat} {x0 : X}
  {m : Gh Pt In Sl X O HX HY} {f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat}
  {f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat}

theorem trace_prefix {a p x v} {τ : Table HX HY} : ∀ (j : Nat) (vs l : List O), ev τ (trace Γ a p x v j vs) = some l → ∃ t, l = vs ++ t
  | 0, vs, l, h => ⟨[], by cases h; simp⟩
  | j + 1, vs, l, h => by
    simp only [trace, ev_bind] at h
    cases c : ev τ (Γ.next a p x vs) with
    | none => rw [c] at h; cases h
    | some o =>
      rw [c] at h
      cases o with
      | none => cases h; exact ⟨[], by simp⟩
      | some φ => obtain ⟨t, e⟩ := trace_prefix j _ l h; exact ⟨φ v :: t, by rw [e]; simp⟩
theorem trace_step (hs : Shape Γ idx d) {a p x v} {τ : Table HX HY} {vs l : List O}
    (h : ev τ (trace Γ a p x v (d - vs.length) vs) = some l) :
    (ev τ (Γ.next a p x vs) = some none ∧ l[vs.length]? = none) ∨ ∃ φ, ev τ (Γ.next a p x vs) = some (some φ) ∧
      l[vs.length]? = some (φ v) ∧ ev τ (trace Γ a p x v (d - (vs ++ [φ v]).length) (vs ++ [φ v])) = some l := by
  cases e : d - vs.length with
  | zero => rw [e] at h; cases h; exact .inl ⟨by rw [hs.depth a p x vs (by omega)]; rfl, by simp⟩
  | succ j =>
    rw [e] at h
    simp only [trace, ev_bind] at h
    cases c : ev τ (Γ.next a p x vs) with
    | none => rw [c] at h; cases h
    | some o =>
      rw [c] at h
      cases o with
      | none => cases h; exact .inl ⟨rfl, by simp⟩
      | some φ =>
        obtain ⟨t, e'⟩ := trace_prefix j _ l h
        refine .inr ⟨φ, rfl, by rw [e']; simp, ?_⟩
        have : d - (vs ++ [φ v]).length = j := by simp; omega
        rw [this]; exact h

theorem replay_put (s : MSt Pt In Sl O) (nm x vs l) : (replay { s with tr := put s.tr nm (some l) } nm x vs l : EC Pt Pb In O × _) =
    replay s nm x vs l := by
  have e : put (put s.tr nm (some l)) nm (some l) = put s.tr nm (some l) := by funext z; unfold put; split <;> simp_all
  unfold replay; split <;> simp only [e]

theorem replay_le (hs : Shape Γ idx d) (hf : Next Γ F P D mk idx d n ε x0 f f') (ok : Okay Γ F P D mk idx d n m) (a : Sl) (x : In)
    {x' vs l} (hp : m.s.ph (Γ.name a x) = some (x', vs)) (ht : m.s.tr (Γ.name a x) = some l) :
    (hid n x0 m).E (fun es => (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inr (.inl (.opn a x)))).E f) ≤
      f' (.inr (.inl (replay m.s (Γ.name a x) x' vs l).1), idl { m with s := (replay (Pb := Pb) m.s (Γ.name a x) x' vs l).2 }) +
        pot n ε m.op := by
  obtain ⟨x1, vs1, y, e1, hl, hk, ht'⟩ := ok.tr _ l ht
  cases hp.symm.trans e1
  obtain ⟨sg, cs, _⟩ := ok.bound _ _ _ hp
  have pe : ∀ es, pubs (cacheOf F.pub mk m es) (Γ.G a) = some (pubsOf mk idx m.s.ws (F.pub m.k) a) := fun es => by
    have cs' : ∀ g ∈ Γ.G a, m.cs g = true := cs
    rw [hs.groups] at cs' ⊢; exact pubs_eq F.pub mk m es cs'
  have hr : ∀ es o, ev m.τ (Γ.next a (pubsOf mk idx m.s.ws (F.pub m.k) a) x' vs) = some o →
      (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inr (.inl (.opn a x)))).E f = match o with
        | some φ => f (.inr (.inl (.val (some (φ ((cacheOf F.pub mk m es).val x0))))), (⟨cacheOf F.pub mk m es, m.appr, m.s.held,
            put m.s.ph (Γ.name a x) (some (x', vs ++ [φ ((cacheOf F.pub mk m es).val x0)]))⟩, (srcOf m es, m.τ)))
        | none => f (.inr (.inl (.val none)), real F.pub mk m es) := fun es o h => by
    refine (r_net ..).trans ?_
    simp only [exec, hp, pe es]
    refine (E_run_map _ _ _ _ _).trans ((E_H F.gen F.pub D mk n uY _ _ _ _).trans ((run_ev h _).trans ?_))
    cases o <;> rfl
  have same : put m.s.tr (Γ.name a x) (some l) = m.s.tr := by
    funext z; unfold put; split
    · next c => rw [c, ht]
    · rfl
  rcases trace_step hs ht' with ⟨h1, h2⟩ | ⟨φ, h1, h2, h3⟩
  · simp only [replay, h2, same]
    exact Rat.le_trans (le_of_eq' (E_congr _ fun es => hr es _ h1)) (hf _ m ok)
  · simp only [replay, h2, same]
    have val : ∀ es, (hid n x0 m).Supp es → φ ((cacheOf F.pub mk m es).val x0) = φ (two m.k y) := fun es h => by
      refine ev_all (hs.reads a _ x' vs) h1 φ rfl _ _ fun g hg => ?_
      have c : m.cs g = true := cs g hg
      simp only [Cache.val, cacheOf, c, if_true]
      cases g with
      | zero => rfl
      | succ g =>
        have i : idx a = some g := by
          rw [hs.groups] at hg; cases e : idx a <;> simp [e] at hg; rw [hg]
        have := prodF_supp h g (List.mem_range.2 (ok.lt g (ok.cached g c)))
        rw [(hl g i).1] at this
        exact supp_pure this
    refine Rat.le_trans (le_of_eq' (E_congr_supp fun es h => (hr es _ h1).trans ?_))
      (hf _ { m with s := { m.s with ph := put m.s.ph (Γ.name a x) (some (x', vs ++ [φ (two m.k y)])) } } ?_)
    · dsimp only; rw [val es h]; rfl
    · refine { ok with bound := fun nm z w t => ?_, tr := fun nm l' t => ?_ }
      · by_cases q : nm = Γ.name a x
        · subst q; cases (put_self m.s.ph _ _).symm.trans t; exact ⟨sg, cs, fun e => by rw [ht] at e; cases e⟩
        · exact ok.bound nm z w ((put_ne m.s.ph _ q).symm.trans t)
      · by_cases q : nm = Γ.name a x
        · subst q; cases ht.symm.trans t; exact ⟨x', _, y, put_self _ _ _, hl, hk, h3⟩
        · obtain ⟨z, w, u, b, r⟩ := ok.tr nm l' t; exact ⟨z, w, u, (put_ne m.s.ph _ q).trans b, r⟩

end Frm.Std
