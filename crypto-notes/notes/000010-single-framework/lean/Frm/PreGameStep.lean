import Frm.PreGameDef
import Frm.CmaStep
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb Pp In X Out HX HY α : Type}
variable (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY)

noncomputable def sS : Step (GSt Pt Pp In X HX HY) (TQ Pt In HX) (TA Pt Pb Pp In Out HY) := (preRes F P uY).sys.step
section
variable (s : GSt Pt Pp In X HX HY) (G : TA Pt Pb Pp In Out HY × GSt Pt Pp In X HX HY → Rat)
theorem s_hashL (x : HX) : (sS F P uY s (.inl (.hash x))).E G = (lazy uY s.τ x).E fun r => G (.inl (.y r.1), { s with τ := r.2 }) :=
  (sys_inl (preRes F P uY) s (.hash x) G).trans
    (E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), ({ s with τ := r.2 } : GSt Pt Pp In X HX HY))) (lazy uY s.τ x) _)
theorem s_hashR (x : HX) : (sS F P uY s (.inr (.hash x))).E G = (lazy uY s.τ x).E fun r => G (.inr (.y r.1), { s with τ := r.2 }) :=
  (sys_inr (preRes F P uY) s (.hash x) G).trans (E_map (fun r : HY × Table HX HY =>
    ((.y r.1 : QC Pt Pb Pp In Out HY), ({ s with τ := r.2 } : GSt Pt Pp In X HX HY))) (lazy uY s.τ x) _)
theorem s_approve (a) : (sS F P uY s (.inl (.approve a))).E G = G (.inl .unit, { s with appr := a :: s.appr }) :=
  (sys_inl (preRes F P uY) s (.approve a) G).trans
    (E_pure ((.unit : SB Pb HY), ({ s with appr := a :: s.appr } : GSt Pt Pp In X HX HY)) _)
theorem s_key (i) : (sS F P uY s (.inl (.key i))).E G = G (.inl (.key (if i ∈ s.given then some (F.pub s.k) else none)), s) :=
  (sys_inl (preRes F P uY) s (.key i) G).trans (E_pure ((.key (if i ∈ s.given then some (F.pub s.k) else none) : SB Pb HY), s) _)
theorem s_appr : (sS F P uY s (.inr .appr)).E G = G (.inr (.appr s.appr), s) :=
  (sys_inr (preRes F P uY) s .appr G).trans (E_pure ((.appr s.appr : QC Pt Pb Pp In Out HY), s) _)
theorem s_pub : (sS F P uY s (.inr .pub)).E G = G (.inr (.pub (F.pub s.k)), s) :=
  (sys_inr (preRes F P uY) s .pub G).trans (E_pure ((.pub (F.pub s.k) : QC Pt Pb Pp In Out HY), s) _)
theorem s_give (i) : (sS F P uY s (.inr (.give i))).E G = G (.inr .unit, { s with given := i :: s.given }) :=
  (sys_inr (preRes F P uY) s (.give i) G).trans
    (E_pure ((.unit : QC Pt Pb Pp In Out HY), ({ s with given := i :: s.given } : GSt Pt Pp In X HX HY)) _)
theorem s_pre (j) : (sS F P uY s (.inr (.pre j))).E G = if s.slot j = none then
    (F.pre (F.leaf j s.k)).E fun z => G (.inr (.part z.1), { s with slot := put s.slot j (some z) }) else 0 := by
  refine (sys_inr (preRes F P uY) s (.pre j) G).trans ?_
  show (if s.slot j = none then (F.pre (F.leaf j s.k)).map (fun z => ((.part z.1 : QC Pt Pb Pp In Out HY),
    ({ s with slot := put s.slot j (some z) } : GSt Pt Pp In X HX HY))) else .zero).E _ = _
  split
  · exact E_map _ _ _
  · exact E_zero_dist _
theorem s_fin (j m) {z} (h : s.slot j = some z) : (sS F P uY s (.inr (.fin j m))).E G = if j ∉ s.used ∧ P.Signed true s.appr m then
    ((F.fin s.k z.1 z.2 m).run (lazy uY) s.τ).E fun r => G (.inr (.out r.1), { s with τ := r.2, used := j :: s.used }) else 0 := by
  refine (sys_inr (preRes F P uY) s (.fin j m) G).trans ?_
  show (match s.slot j with
    | some z => if j ∉ s.used ∧ P.Signed true s.appr m then ((F.fin s.k z.1 z.2 m).run (lazy uY) s.τ).map (fun r : Out × Table HX HY =>
        ((.out r.1 : QC Pt Pb Pp In Out HY), ({ s with τ := r.2, used := j :: s.used } : GSt Pt Pp In X HX HY))) else .zero
    | none => .zero).E _ = _
  rw [h]; dsimp only
  split
  · exact E_map _ _ _
  · exact E_zero_dist _
theorem s_fin0 (j m) (h : s.slot j = none) : (sS F P uY s (.inr (.fin j m))).E G = 0 := by
  refine (sys_inr (preRes F P uY) s (.fin j m) G).trans ?_
  show (match s.slot j with
    | some z => if j ∉ s.used ∧ P.Signed true s.appr m then ((F.fin s.k z.1 z.2 m).run (lazy uY) s.τ).map (fun r : Out × Table HX HY =>
        ((.out r.1 : QC Pt Pb Pp In Out HY), ({ s with τ := r.2, used := j :: s.used } : GSt Pt Pp In X HX HY))) else .zero
    | none => .zero).E _ = _
  rw [h]; exact E_zero_dist _
end

theorem E_viaHash (U : Prog HX HY α) (s : GSt Pt Pp In X HX HY) (G : α → Rat) :
    ((viaHash U).run (sS F P uY) s).E (fun r => G r.1) = (U.run (lazy uY) s.τ).E fun r => G r.1 := by
  induction U generalizing s with
  | ret x => simp only [viaHash, Prog.run, E_pure]
  | ask x c ih => simp only [viaHash, Prog.run, E_bind]; rw [s_hashL]; exact E_congr _ fun r => ih r.1 { s with τ := r.2 }
  | coin d c ih => simp only [viaHash, Prog.run, E_bind]; exact E_congr _ fun b => ih b s

abbrev OS (Pp In X : Type) := (Nat → Option (Pp × X)) × List Nat × List In
noncomputable def lo (k : X) : Step (OS Pp In X × Table HX HY) (GQ In HX) (GA Pp Out HY) := wrap (oracles F k) (lazy uY)
section
variable (k : X) (o : OS Pp In X) (τ : Table HX HY) (G : GA Pp Out HY × (OS Pp In X × Table HX HY) → Rat)
theorem lo_hash (x : HX) : (lo F uY k (o, τ) (.inl x)).E G = (lazy uY τ x).E fun r => G (.inl r.1, (o, r.2)) :=
  (E_wrap (oracles F k) (lazy uY) o τ (.inl x) G).trans ((E_run_map (lazy uY) (call x) _ τ _).trans (E_call _ _ _ _))
theorem lo_pre (j : Nat) (h : o.1 j = none) : (lo F uY k (o, τ) (.inr (.inl j))).E G =
    (F.pre (F.leaf j k)).E fun z => G (.inr (.inl (some z.1)), ((put o.1 j (some z), o.2), τ)) := by
  refine (E_wrap (oracles F k) (lazy uY) o τ (.inr (.inl j)) G).trans ?_
  simp only [oracles]; rw [if_pos h, E_coin]; simp only [E_ret]
theorem lo_fin (j : Nat) (m : In) {z} (h : o.1 j = some z) (hu : j ∉ o.2.1) : (lo F uY k (o, τ) (.inr (.inr (j, m)))).E G =
    ((F.fin k z.1 z.2 m).run (lazy uY) τ).E fun r => G (.inr (.inr (some r.1)), ((o.1, j :: o.2.1, m :: o.2.2), r.2)) := by
  refine (E_wrap (oracles F k) (lazy uY) o τ (.inr (.inr (j, m))) G).trans ?_
  simp only [oracles]; rw [h]; dsimp only; rw [if_pos hu, E_run_map]
end

theorem signed_more {l : List (Appr Pt In)} {m : In} (h : P.Signed true l m) (a) : P.Signed true (a :: l) m :=
  let ⟨W, o, g⟩ := h
  ⟨W, o, fun i hi c => (g i hi c).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
structure Link (k : X) (a : List (Appr Pt In) × GSt Pt Pp In X HX HY)
    (b : (List (Appr Pt In) × List Pt) × (OS Pp In X × Table HX HY)) : Prop where
  k : a.2.k = k
  l : a.1 = b.1.1
  appr : a.2.appr = b.1.1
  given : a.2.given = b.1.2
  slot : a.2.slot = b.2.1.1
  used : a.2.used = b.2.1.2.1
  τ : a.2.τ = b.2.2
  sg : ∀ m ∈ b.2.1.2.2, P.Signed true b.1.1 m

theorem link_step (k : X) (a b) (q) (h : Link P k a b) (f f') (hf : ∀ x t t', Link P k t t' → f (x, t) ≤ f' (x, t'))
    (h0 : ∀ r, 0 ≤ f' r) : (wrap note (sS F P uY) a q).E f ≤ (wrap (toImpl (F.pub k)) (lo F uY k) b q).E f' := by
  obtain ⟨l0, k', τ, ap, gv0, sl0, us0⟩ := a
  obtain ⟨⟨l, gv⟩, ⟨sl, us, sg⟩, τ'⟩ := b
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7
  rw [Ev.E_note, E_wrap]
  rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
  · rw [s_hashL]; simp only [toImpl, E_ask]; rw [lo_hash]; simp only [E_ret]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
  · rw [s_approve]; simp only [toImpl, E_ret]
    exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun m hm => signed_more P (h8 m hm) a⟩
  · rw [s_key]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
  · rw [s_hashR]; simp only [toImpl, E_ask]; rw [lo_hash]; simp only [E_ret]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
  · rw [s_appr]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
  · rw [s_pub]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
  · rw [s_give]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
  · rw [s_pre]; simp only [toImpl, E_ask]
    split
    · next c =>
      rw [lo_pre F uY k' (sl0, us0, sg) τ _ j c]; simp only [E_ret]
      exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩
    · exact E_nonneg _ fun _ => E_nonneg _ fun _ => h0 _
  · simp only [toImpl, E_ask]
    cases c : sl0 j with
    | none => rw [s_fin0 F P uY _ _ j m c]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => h0 _
    | some z =>
      rw [s_fin F P uY _ _ j m c]
      split
      · next e =>
        rw [lo_fin F uY k' (sl0, us0, sg) τ _ j m c e.1]; simp only [E_ret]
        exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun m' hm => (List.mem_cons.1 hm).elim (fun z => z ▸ e.2) (h8 m')⟩
      · exact E_nonneg _ fun _ => E_nonneg _ fun _ => h0 _

end Frm.Pre
