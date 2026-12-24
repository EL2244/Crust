import Frm.CmaLevel
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb In Rq Sl X O K Out HX HY A C A' C' : Type} {δ ε : Rat}

/-- The program and the algorithm on requests, which name an input π x and anything else, such as a session. -/
def _root_.Frm.Prg.on (Γ : Prg Pt Pb In Sl X O HX HY) (π : Rq → In) : Prg Pt Pb Rq Sl X O HX HY :=
  { Γ with next := fun a p x => Γ.next a p (π x) }
def _root_.Frm.Alg.on (F : Alg K Pb In Out HX HY) (π : Rq → In) : Alg K Pb Rq Out HX HY := { F with eval := fun k x => F.eval k (π x) }
/-- A forgery on the input of x is trivial if some request for this input is accepted. -/
def Asked (π : Rq → In) (P : Pol Pt) (once : Bool) (l : List (Appr Pt Rq)) (x : Rq) : Prop := ∃ y, π y = π x ∧ P.Signed once l y
/-- The EUF-CMA adversary passes on the input of each request. -/
noncomputable def onCma (π : Rq → In) (T : Prog (TQ Pt Rq HX) (TA Pt Pb Rq Out HY) (Pt × Rq × Out)) (p : Pb) :
    Prog (HX ⊕ In) (HY ⊕ Out) (In × Out) :=
  ((toCma T p).via (fun (_ : Unit) q => (call (q.map id π)).map (·, ())) ()).map fun r => (π r.1.1, r.1.2)

noncomputable def lastTf (tf : List (Appr Pt In) → In → Prop) (vf : Pb → In → Out → Prog HX HY Bool)
    (r : (Pt × In × Out) × List (Appr Pt In)) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool :=
  .ask (.inl (.key r.1.1)) fun a => match a with
    | .inl (.key (some k)) => if tf r.2 r.1.2.1 then .ret false else viaHash (vf k r.1.2.1 r.1.2.2)
    | _ => .ret false
section
variable (tf : List (Appr Pt In) → In → Prop) (vf : Pb → In → Out → Prog HX HY Bool)
theorem forgeTf_eq (R : Res (SH Pt In HX) (SB Pb HY) A C) (T) : forgeTf tf vf R T = R.init.E fun s =>
    (T.run (wrap note R.sys.step) ([], s)).E fun r => ((lastTf tf vf (r.1, r.2.1)).run R.sys.step r.2.2).E fun x => ind x.1 :=
  (E_out ((T.via note []).bind (lastTf tf vf)) R.sys fun b => ind b).trans (E_congr _ fun s => (E_run_bind _ _ _ _ _).trans
    (E_run_via note R.sys.step T [] s fun r => ((lastTf tf vf (r.1, r.2.1)).run R.sys.step r.2.2).E fun x => ind x.1))
theorem forgeTf_absorb (S : Simu A' C' A C) (I : Res (SH Pt In HX) (SB Pb HY) A C) (T) :
    forgeTf tf vf (S.on I) T = forgeTf tf vf I (S.absorb T) := by
  rw [forgeTf_eq, forgeTf_eq, absorb_eq]
  refine (E_map _ _ _).trans (E_congr _ fun s => ?_)
  rw [E_run_map, ← E_note_abs S I T [] S.t0 s fun o L _ s' => ((lastTf tf vf (o, L)).run I.sys.step s').E fun x => ind x.1]
  refine E_congr _ fun ⟨o, L, t, s⟩ => ?_
  simp only [lastTf, Prog.run, E_bind, E_map]
  refine E_congr _ fun ⟨y, s'⟩ => ?_
  rcases y with y | _ | (_ | k) <;> try simp only [Prog.run, E_pure]
  split
  · simp only [Prog.run, E_pure]
  · exact E_hash_on S I _ t s' ind
end

variable (π : Rq → In) (F : Alg K Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (vf : Pb → In → Out → Prog HX HY Bool)
theorem asked_le_cma (T) : forgeTf (Asked π P once) (fun k x => vf k (π x)) ((F.on π).res P once uY) T ≤ cma F vf uY (onCma π T) := by
  rw [forgeTf_eq, cma_eq]
  refine leL (E_map (fun k => ((k, [], [], []) : FS K Pt Rq HX HY)) F.gen _) (E_mono _ fun k => ?_)
  let g : (Rq × Out) × (List Rq × Table HX HY) → Rat := fun r => lastR F uY vf k ((π r.1.1, r.1.2), (r.2.1.map π, r.2.2))
  have nn : ∀ r, 0 ≤ lastR F uY vf k r := fun _ => E_nonneg _ fun _ => ind_nonneg _
  have b : ((toCma T (F.pub k)).run (lo (F.on π) uY k) ([], [])).E g ≤ ((onCma π T (F.pub k)).run (lo F uY k) ([], [])).E (lastR F uY vf k) := by
    rw [onCma, E_run_map]
    refine Run.leR (E_run_via _ (lo F uY k) (toCma T (F.pub k)) () ([], []) fun r => lastR F uY vf k ((π r.1.1, r.1.2), r.2.2)).symm ?_
    refine run_sim (fun s s' => s'.2 = (s.1.map π, s.2)) (fun ⟨sg, τ⟩ ⟨_, _⟩ q h f f' hf _ => ?_) _ _ _ rfl _ _
      (fun o t t' h => by rw [h]; exact Rat.le_refl) fun _ => nn _
    cases h
    rw [E_wrap, E_run_map, E_call]
    cases q with
    | inl x => exact le2 (lo_l ..) (lo_l ..) (E_mono _ fun _ => hf _ _ _ rfl)
    | inr x => exact le2 (lo_r ..) (lo_r ..) (E_mono _ fun _ => hf _ _ _ rfl)
  refine Rat.le_trans ?_ b
  unfold toCma
  rw [E_run_map]
  refine Run.leR (E_run_via (toImpl (F.pub k)) (lo (F.on π) uY k) T ([], []) ([], []) fun r => g (r.1.2, r.2.2)).symm ?_
  refine run_sim (Link P once k) (fun s s' q h f f' => link_step (F.on π) P once uY k s s' q h f f') T _ _
    ⟨rfl, rfl, rfl, rfl, fun _ h => (by cases h)⟩ _ _ (fun o ⟨l0, k', τ, l1, gv1⟩ ⟨⟨l, gv⟩, sg, τ'⟩ ⟨h1, h2, h3, h4, h5⟩ => ?_) fun _ => nn _
  dsimp only at h1 h2 h3 h4 h5
  cases h3
  subst h1 h2 h4
  refine leL ((E_ask _ _ _ _ _).trans (s_key (F.on π) P once uY ..)) ?_
  by_cases c1 : o.1 ∈ gv1
  · rw [if_pos c1]
    dsimp only
    split
    · exact leL (E_ret _ _ _ _) (nn _)
    · next c =>
      simp only [g, lastR]
      rw [if_neg fun e => let ⟨y, a, b⟩ := List.mem_map.1 e; c ⟨y, b, h5 _ a⟩]
      exact le_of_eq' (E_viaHash (F.on π) P once uY _ k' τ _ _ fun b => ind b)
  · rw [if_neg c1]; exact leL (E_ret _ _ _ _) (nn _)

theorem forgeTf_mono {tf tf' : List (Appr Pt In) → In → Prop} (h : ∀ l m, tf' l m → tf l m) (R : Res (SH Pt In HX) (SB Pb HY) A C) (T) :
    forgeTf tf vf R T ≤ forgeTf tf' vf R T := by
  rw [forgeTf_eq, forgeTf_eq]
  refine E_mono _ fun s => E_mono _ fun r => ?_
  rw [lastTf, lastTf, E_ask, E_ask]
  refine E_mono _ fun a => ?_
  rcases a with ⟨(_ | _ | (_ | k)) | _, s⟩ <;> try exact Rat.le_refl
  dsimp only
  split
  · rw [E_ret]; exact E_nonneg _ fun _ => ind_nonneg _
  · next c => rw [if_neg fun x => c (h _ _ x)]; exact Rat.le_refl

theorem realizes_asked {R : Res (SH Pt Rq HX) (SB Pb HY) A C} {σ} (h : Realizes δ R σ ((F.on π).res P once uY)) (T) :
    forgeTf (Asked π P once) (fun k x => vf k (π x)) R T ≤ cma F vf uY (onCma π (σ.absorb T)) + δ :=
  ar_le (b := forgeTf (Asked π P once) (fun k x => vf k (π x)) (σ.on ((F.on π).res P once uY)) T) (h _ _ _ test_id)
    (leL (forgeTf_absorb _ _ _ _ T) (asked_le_cma π F P once uY vf _))
theorem trace_on (Γ : Prg Pt Pb In Sl X O HX HY) (a p x v) : ∀ j vs, trace (Γ.on π) a p x v j vs = trace Γ a p (π x) v j vs
  | 0, _ => rfl
  | j + 1, vs => by simp only [trace, trace_on Γ a p x v j]; rfl

/-- **TS-UF-4 by requests.** Approvals name a request x and a set. A forgery on the input π x counts unless, for one request y
with this input and one set, all honest members, at least T − |Cs|, approved y for this set. Approvals of the input in different
requests do not add up. On one-time slots the forgery probability is at most that of EUF-CMA plus δ + nε. -/
theorem level4_requests {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim}
    (Cs : List Pt) (T : Nat) (B : BoxPar Pt X O) (hc : B.cor = (thr Cs T).cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    (ho : Γ.once = true) (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε)
    {R : Res (BH Pt (Lab Sl Rq) X O) (BB Pb O) A C} {σ} (hR : Realizes δ R σ ((box B).on (stdSrc F.gen F.pub D mk n))) (Z) :
    forgeTf (fun l x => Named l → ∃ y, π y = π x ∧ tf4 Cs T l y) (fun k x => vf k (π x)) (scheme (Γ.on π) (thr Cs T) uY R) Z ≤
      cma F vf uY (onCma π (((((σ.left HX HY).right _ _).comp (simRun (Γ.on π) (thr Cs T) B _ _)).comp
        (simStd (Γ.on π) (thr Cs T) mk idx n fun a p x => sim a p (π x))).absorb Z)) + (δ + n * ε) := by
  have r := master (Γ.on π) (thr Cs T) B hc hB uY hR (sim_realizes (F := F.on π) (Γ := Γ.on π) (d := d) (idx := idx)
    (sim := fun a p x => sim a p (π x)) (thr Cs T) B.x0 n hY hε
    ⟨hs.groups, hs.fresh, fun a p x => hs.depth a p _, fun a p x => hs.reads a p _⟩
    ⟨fun k a x τ u e => by simp only [trace_on]; exact h.key k a (π x) τ u e, fun k a g W x τ u e => by
      simp only [trace_on]; exact h.slot k a g W (π x) τ u e⟩)
  refine Rat.le_trans (forgeTf_mono _ (tf' := Asked π (thr Cs T) Γ.once) (fun l x ⟨y, e, s⟩ n => ⟨y, e, signed_tf4 n (ho ▸ s)⟩) _ Z) ?_
  exact realizes_asked π F _ _ uY vf r Z

/-- Two approvals of one input for one set, in two requests, are trivial by input and not by request. -/
theorem requests_differ : tf4 [2] 3 [(0, (), some [0, 1, 2]), (1, (), some [0, 1, 2])] () ∧
    ¬ ∃ y, tf4 [2] 3 [(0, false, some [0, 1, 2]), (1, true, some [0, 1, 2])] y := by
  refine ⟨⟨[0, 1, 2], by simp, by simp, by simp⟩, fun ⟨y, W, _, c, s⟩ => ?_⟩
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide) c)
  have ⟨x, z⟩ := List.mem_filter.1 hi
  have := s i x (by simpa using z)
  simp at this
  rcases this with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · simpa using s 1 (by simp) (by simp)
  · simpa using s 0 (by simp) (by simp)

end Frm.Ev
