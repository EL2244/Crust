import Frm.GatMutBase
import Frm.DlGen
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Dl
set_option linter.unusedSectionVars false
variable {Pt R K L O : Type}

/-- Record 0 holds a value x, uniform on u, which is also its public data. The adversary's only call creates the record. -/
noncomputable def late (Pt : Type) (u : List K) : Src Pt K K Unit Unit where
  σ := K × Bool
  init := (unif u).map fun x => (x, false)
  hon s q := .pure (if s.2 = true ∧ q.2 = 0 then some (s.1, s.1) else none, s)
  adv s _ := .pure ((), (s.1, true))
noncomputable def lateBorn (Pt : Type) (u : List K) : Born (late Pt u).init (late Pt u).hon (late Pt u).adv where
  entry (s : K × Bool) _ := some (s.1, s.1)
  val (s : K × Bool) _ := some s.1
  Live (s : K × Bool) g := s.2 = true ∧ g = 0
  born _ _ := some 0
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by obtain ⟨x, _, rfl⟩ := supp_map h; exact fun x => nomatch x.1
  read s i g _ := ⟨_, rfl, fun z e => by split at e; exact ⟨e, ‹_›⟩; cases e⟩
  keep s a r g z h e := by cases supp_pure h; exact e
  live s a r g h e := .inr (congrArg some e.2.symm)
  link s g z e := by cases e; rfl
  stay s a r g z h e := by cases supp_pure h; exact e
  fixed _ _ _ _ _ _ := rfl
/-- Party i reads the public data of record 0. -/
def info0 (i : Pt) : Prog (BH Pt L K O) (BB K O) (Option K) :=
  .ask (.info i 0) fun a => .ret (match a with | .pub o => o | _ => none)

noncomputable def lH : Step (K × Bool) (Pt × Nat) (Option (K × K)) := fun s q => .pure (if s.2 = true ∧ q.2 = 0 then some (s.1, s.1) else none, s)
def lA : Step (K × Bool) Unit Unit := fun s _ => .pure ((), (s.1, true))
def idle (f : Bool) : BN Pt L K O ⊕ Unit → (BD Pt L K O ⊕ Unit) × Bool
  | .inl .log => (.inl (.log []), f)
  | .inl (.allow ..) => (.inl (.bit false), f)
  | .inr _ => (.inr (), true)
theorem idle_adv (B : BoxPar Pt K O) (x : K) (f : Bool) (a : BN Pt L K O ⊕ Unit) (G) :
    (onAdv (bxN B) lH lA (⟨fun _ => none, [], []⟩, (x, f)) a).E G = G ((idle f a).1, (⟨fun _ => none, [], []⟩, (x, (idle f a).2))) := by
  rcases a with (_ | ⟨j, r⟩) | _
  · simp only [onAdv, E_map, E_wrap, bxN_log, E_ret, idle]
  · simp only [onAdv, E_map, E_wrap, bxN_allow, idle]
    rw [if_neg fun ⟨⟨_, m⟩, _⟩ => (nomatch m), E_ret]
  · simp only [onAdv, E_map, lA, E_pure, idle]
theorem idle_info (B : BoxPar Pt K O) (x y : K) (f : Bool) (i : Pt) :
    ((info0 (L := L) i).run (wrap (bxH B) lH) (⟨fun _ => none, [], []⟩, (x, f))).E (fun o => ind (decide (o.1 = some y))) ≤ ind (decide (x = y)) := by
  cases f
  · simp only [info0, E_ask, E_wrap, bxH_info, E_run_map, read1, lH, E_pure, Bool.false_eq_true, false_and, if_false, E_ret]
    exact Mac.ind_imp nofun
  · simp only [info0, E_ask, E_wrap, bxH_info, E_run_map, read1, lH, E_pure, and_self, if_true, E_ret, keep0, Option.map_some]
    exact Mac.ind_imp Option.some.inj
/-- **F_open hides the value** before any request: no simulator guesses it with probability above 1/|u|. -/
theorem box_hides (B : BoxPar Pt K O) {A' C' : Type} (σ : Simu A' C' _ _) {u : List K} (hn : u.Nodup) (P : Prog A' C' K) (i : Pt) :
    ((guessIn (.ret ()) P (info0 i)).out (σ.on ((box (L := L) B).on (late Pt u))).sys).E ind ≤ (u.length : Rat)⁻¹ := by
  refine unguessed σ ((box B).on (late Pt u)) hn (fun x f z => z = (⟨fun _ => none, [], []⟩, (x, f))) idle false
    (fun F g h => ?_) (fun x f z a h => ⟨_, rfl, fun G => ?_⟩) (fun x f z y h => ?_) P
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_map (fun x => (x, false)) (unif u) _))) (E_mono _ fun x => ?_)
    exact Rat.le_trans (le_of_eq' (E_ret _ _ _ _)) (h x _ rfl)
  · rw [h, on_adv]; exact idle_adv B x f a G
  · rw [h]; exact idle_info B x y f i

variable [CommRing K] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt K O}
/-- Read the listed rows of record 0 from corrupt parties and combine them with the coefficients a. -/
noncomputable def combine (a : Pt × R → K) : List (Pt × R) →
    Prog (Lss.EA Pt R L K O ((Nat × Pt) ⊕ Unit)) (Lss.EC Pt R L K O (Option (R → K) ⊕ Unit)) K
  | [] => .ret 0
  | b :: l => .ask (.inr (.inl (.inl (0, b.1)))) fun c => (combine a l).map fun y =>
      (match c with | .inr (.inl (.inl (some e))) => a b * e b.2 | _ => 0) + y
section
variable {U : Dist (Nat → K)} {u : List K} (a : Pt × R → K) (x : K) (ρ : Nat → K)
noncomputable def dlA (S : Par Pt R K) (cor : Pt → Bool) (U : Dist (Nat → K)) (u : List K) :
    Step ((K × Bool) × Co K) ((Nat × Pt) ⊕ Unit) (Option (R → K) ⊕ Unit) := gA S cor (fun _ => U) (lateBorn Pt u)
theorem dlA_peek {j : Pt} (h : B.cor j = true) (f) : dlA S B.cor U u ((x, f), put (fun _ => none) 0 (some ρ)) (.inl (0, j)) =
    .pure (.inl (some (plain S x ρ j)), ((x, f), put (fun _ => none) 0 (some ρ))) := by
  simp only [dlA, gA, h, if_true, put_self, Option.bind_some]; rfl
theorem dlA_new (G) : (dlA S B.cor U u ((x, false), fun _ => none) (.inr ())).E G =
    U.E fun ρ => G (.inr (), ((x, true), put (fun _ => none) 0 (some ρ))) :=
  (E_bind (Dist.pure ((), (x, true))) _ _).trans ((E_pure _ _).trans ((E_map _ (ensure U (fun _ => none) 0) _).trans (by
    rw [ensure, if_pos rfl, E_map])))
theorem E_combine (lo ps T) : ∀ l : List (Pt × R), (∀ b ∈ l, B.cor b.1 = true ∧ b.2 ∈ S.rows b.1) → ∀ G,
    ((combine (L := L) a l).run (onAdv (paN (Pb := K) S B) lo (both (dlA S B.cor U u) tgA))
      (ps, (((x, true), put (fun _ => none) 0 (some ρ)), T))).E G =
      G (msum K l fun b => a b * S.row 0 x ρ b.2, (ps, (((x, true), put (fun _ => none) 0 (some ρ)), T)))
  | [], _, _ => E_ret _ _ _ _
  | b :: l, h, G => by
    have hb := h b (List.mem_cons_self ..)
    rw [combine, E_ask]
    refine (E_map _ _ _).trans ((E_map _ _ _).trans ?_)
    rw [dlA_peek x ρ hb.1, E_pure, E_run_map, E_combine lo ps T l fun c m => h c (List.mem_cons_of_mem _ m)]
    simp only [plain, hb.2, if_true]; rfl
theorem dealer_run (hU : U.mass = 1) {Bs : List (Pt × R)} (hB : ∀ b ∈ Bs, B.cor b.1 = true ∧ b.2 ∈ S.rows b.1) (ha : S.Recovers 0 Bs a) (i : Pt) :
    let lo := both (gH S (lH (K := K))) (tgH (Z := Msg Pt R L K O) B.cor)
    ((Prog.ask (.inr (.inl (.inr ()))) fun _ => combine a Bs).run (onAdv (paN S B) lo (both (dlA S B.cor U u) tgA))
      (fun _ => {}, (((x, false), fun _ => none), []))).E (fun y =>
        ((info0 i).run (wrap (paH S B) lo) y.2).E fun o => ind (decide (o.1 = some y.1))) = 1 := by
  intro lo
  rw [E_ask]
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ((dlA_new x _).trans ((E_congr _ fun ρ => ?_).trans hU)))
  rw [E_combine a x ρ lo _ _ Bs hB, show msum K Bs (fun b => a b * S.row 0 x ρ b.2) = x from ha.row x ρ]
  simp only [lo, info0, E_ask, E_wrap, paH, onCall, E_run_map, E_bothL, read1, gH, lH, E_map, E_pure, and_self, if_true, Option.map_some,
    E_ret, keep0, decide_true, ind_true]
end
/-- **Privacy of the sharing is needed.** If rows of corrupt parties recover the secret, openings on the ordinary dealer reveal a value that nobody asked for: every simulator errs by at least 1 − 1/|u|. -/
theorem hides_needed {U : Dist (Nat → K)} (hU : U.mass = 1) {Bs : List (Pt × R)} {a : Pt × R → K}
    (hB : ∀ b ∈ Bs, B.cor b.1 = true ∧ b.2 ∈ S.rows b.1) (ha : S.Recovers 0 Bs a) (i : Pt) {u : List K} (hn : u.Nodup) (hu : u ≠ [])
    {δ : Rat} (σ) (h : Realizes δ (engine (L := L) S B (dealerG S B.cor U (lateBorn Pt u))) σ ((box B).on (late Pt u))) :
    1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine leak h (T := guessIn (.ret ()) (.ask (.inr (.inl (.inr ()))) fun _ => combine a Bs) (info0 i)) ?_ (box_hides B σ hn _ i)
  rw [E_guess]
  unfold engine
  rw [on_init, par_init]
  refine (E_map (fun s => (s, fun _ => none)) (late Pt u).init _).trans ((E_map (fun x => (x, false)) (unif u) _).trans ((E_congr _ fun x => ?_).trans (mass_unif hu)))
  refine (E_pure _ _).trans ((E_ret _ _ _ _).trans ?_)
  rw [on_adv, par_adv]
  exact dealer_run a x hU hB ha i
/-- **Shamir's dealer of degree f with f + 1 corrupt parties** reveals the value. -/
theorem shamir_few_needed {f : Nat} {pt inv : Pt → K} {bad : Nat → List Pt} {C : List Pt} (hC : C.Nodup) (hl : f + 1 ≤ C.length)
    (hc : ∀ j ∈ C, B.cor j = true) (hd : ∀ i j, i ≠ j → ∃ w, w * (pt i - pt j) = 1) {U : Dist (Nat → K)} (hU : U.mass = 1) (i : Pt)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (σ) :
    let S := shamir (fun _ => 0) (fun _ => f) pt inv bad
    Realizes δ (engine (L := L) S B (dealerG S B.cor U (lateBorn Pt u))) σ ((box B).on (late Pt u)) → 1 - (u.length : Rat)⁻¹ ≤ δ := by
  intro S h
  obtain ⟨a, ha⟩ := shamir_recovers (com := fun _ => 0) (deg := fun _ => f) (pt := pt) (inv := inv) (bad := bad) 0 hC
    (fun i _ j _ e => hd i j e) hl
  refine hides_needed (S := S) hU (fun b m => ?_) ha i hn hu σ h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
  exact ⟨hc j hj, List.mem_singleton.2 rfl⟩

end Frm.Mut
