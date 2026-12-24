import Model.PM.Stmt
/-! One phase: fresh values in one table against values that are copied. -/
namespace E2E.PM.Ap
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS Vq PS Nonce Phase Two ysLaw plant takeAll)
open Lighter.Layer (hashAll chooseP stepP)
open Lighter.Layer.Low (Has has_plant)
open Lighter.Layer.SimA (plant_some plant_new)
variable {M : Mat} {sb : Lighter.Ball} {k : Lighter.Key}
abbrev Tb := Table Bytes Y
theorem ys_len {ys : List Y} (h : ysLaw.Supp ys) : ys.length = 32 := iid_length _ _ h
theorem ys_mass : ysLaw.mass = 1 := Lighter.Layer.Pl.iid_mass Lighter.Layer.Pl.uY_mass 32
attribute [local irreducible] unifNat draws prodF unif ysLaw Lighter.Layer.pointsAt Lighter.Layer.select

def Sub (ρ τ : Tb) : Prop := ∀ x, look τ x = none → look ρ x = none
theorem has_ext {τ τ' : Tb} (e : ∀ x y, look τ x = some y → look τ' x = some y) : ∀ {l ys}, Has τ l ys → Has τ' l ys
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => ⟨e _ _ h.1, has_ext e h.2⟩
theorem has_mem {τ : Tb} {x : Bytes} : ∀ {l ys}, Has τ l ys → x ∈ l → look τ x ≠ none
  | [], _, _, m => nomatch m
  | _ :: _, [], h, _ => h.elim
  | _ :: _, _ :: _, h, m => by
    rcases List.mem_cons.1 m with rfl | m
    · rw [h.1]; nofun
    · exact has_mem h.2 m
theorem sub_plant {ρ τ : Tb} {l : List Bytes} {ys : List Y} (h : Sub ρ τ) (a : Has (plant l ys τ) l ys) (ys' : List Y) :
    Sub (plant l ys' ρ) (plant l ys τ) := fun x e => Classical.byContradiction fun c => by
  rcases plant_new l ys' ρ c with g | g
  · refine g (h x ?_)
    cases z : look τ x with
    | none => rfl
    | some y => rw [plant_some l ys τ z] at e; cases e
  · exact has_mem a g e
theorem new_of {τ : Tb} {l : List Bytes} (e : (l.any fun x => (look τ x).isSome) = false) : ∀ x ∈ l, look τ x = none := fun z hz => by
  have := List.any_eq_false.1 e z hz
  cases g : look τ z with
  | none => rfl
  | some _ => rw [g] at this; simp at this
theorem choose_ext (μ : Y) : ∀ (ws : List Vq) (τ : Tb) {r}, (KL.chooseP sb M μ ws τ).Supp r → ∀ x y, look τ x = some y → look r.2 x = some y
  | [], _, _, h, _, _, e => by rw [supp_pure h]; exact e
  | w :: l, τ, _, h, x, y, e => by
    obtain ⟨d, -, h⟩ := supp_bind h
    split at h
    · exact (Bk.supp_zero h).elim
    · obtain ⟨ys, -, h⟩ := supp_bind h
      obtain ⟨u, hu, rfl⟩ := supp_map h
      exact choose_ext μ l _ hu x y (plant_some _ _ _ e)
theorem read_known (σ : PS Nonce Phase) : ∀ (l : List Bytes) (ys : List Y) {β : Type} (f : List Y → β) (G : β × PS Nonce Phase → Rat),
    Has σ.low.tbl l ys → ((upH ((hashAll l).map f)).run (KL.stepP sb M k true) σ).E G = G (f ys, σ)
  | [], [], _, _, G, _ => by simp only [hashAll, Prog.map, Prog.bind, upH, run, E_pure]
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim
  | x :: l, y :: ys, _, f, G, h => by
    have e : ∀ {γ δ ε : Type} (T : Prog Bytes Y γ) (a : γ → δ) (b : δ → ε), (T.map a).map b = T.map fun z => b (a z) := fun T a b => by
      induction T with
      | ret z => rfl
      | ask q c ih => exact congrArg (Prog.ask q) (funext ih)
      | coin d c ih => exact congrArg (Prog.coin d) (funext ih)
    show ((upH (.ask x fun y => ((hashAll l).map (y :: ·)).map f)).run _ σ).E G = _
    simp only [upH, run, E_bind, stepP, Lighter.Layer.step, E_map, E_lazy_some h.1, e]
    exact read_known σ l ys _ G h.2
theorem read_all (σ : PS Nonce Phase) {l : List Bytes} {ys : List Y} (G : List Y × PS Nonce Phase → Rat) (h : Has σ.low.tbl l ys) :
    ((upH (hashAll l)).run (KL.stepP sb M k true) σ).E G = G (ys, σ) := by
  have e : ∀ T : Prog Bytes Y (List Y), T.map id = T := fun T => by
    induction T with
    | ret z => rfl
    | ask q c ih => exact congrArg (Prog.ask q) (funext ih)
    | coin d c ih => exact congrArg (Prog.coin d) (funext ih)
  have := read_known (sb := sb) (M := M) (k := k) σ l ys id G h
  rwa [e] at this
abbrev Ch := List (Y × Option Two) × Tb
theorem copy_le (hA : KL.Apart M) (μ : Y) : ∀ (ws : List Vq) (cp : Bool) (τ ρ : Tb), Sub ρ τ → ∀ (S : Ch → PS Nonce Phase),
    (∀ r, (S r).low.tbl = r.2) → ∀ (G : Ch → Rat) (G' : Ch → Tb × PS Nonce Phase → Rat), (∀ r u, 0 ≤ G' r u) →
    (∀ r r' : Ch, r.1.map (·.1) = r'.1.map (·.1) → (cp = true → r.1.mapM (·.2) = r'.1.mapM (·.2)) → Sub r'.2 r.2 → G r ≤ G' r' (r.2, S r')) →
    (KL.chooseP sb M μ ws τ).E G ≤ (KL.chooseP sb M μ ws ρ).E fun r' =>
      ((copyM sb M μ cp (ws.zip (r'.1.map (·.1))) τ).run (KL.stepP sb M k true) (S r')).E (G' r')
  | [], cp, τ, ρ, h, S, _, G, G', _, H => by
    simp only [chooseP, E_pure, List.zip_nil_left, copyM, run]
    exact H _ _ rfl (fun _ => rfl) h
  | w :: l, cp, τ, ρ, h, S, hS, G, G', g0, H => by
    simp only [chooseP, E_bind]
    refine E_mono _ fun d => ?_
    obtain ⟨hn, h32⟩ : (KL.pointsAt M μ w d).Nodup ∧ (KL.pointsAt M μ w d).length = 32 := by
      unfold Lighter.Layer.pointsAt; exact Lighter.Layer.Sp.points_ok LF.KL_fit LF.KL_full LF.KL_ok hA μ _
    cases e : (KL.pointsAt M μ w d).any fun x => (look τ x).isSome with
    | true => simp only [if_true, E_zero_dist]; exact E_nonneg _ fun _ => E_nonneg _ (g0 _)
    | false =>
      have n1 := new_of e
      have n2 : ∀ x ∈ KL.pointsAt M μ w d, look ρ x = none := fun x m => h x (n1 x m)
      have e' : ((KL.pointsAt M μ w d).any fun x => (look ρ x).isSome) = false := List.any_eq_false.2 fun x m => by rw [n2 x m]; nofun
      have ih := fun (ys ys' : List Y) (hy : ysLaw.Supp ys) (c : cp = true → ys = ys') =>
        copy_le hA μ l (cp && (KL.select sb ys).isSome) (plant (KL.pointsAt M μ w d) ys τ) (plant (KL.pointsAt M μ w d) ys' ρ)
          (sub_plant h (has_plant _ _ _ (h32.trans (ys_len hy).symm) hn n1) ys') (fun r => S ((d, KL.select sb ys') :: r.1, r.2)) (fun _ => hS _)
          (fun r => G ((d, KL.select sb ys) :: r.1, r.2)) (fun r => G' ((d, KL.select sb ys') :: r.1, r.2)) (fun _ => g0 _) fun r r' a b s =>
          H ((d, KL.select sb ys) :: r.1, r.2) ((d, KL.select sb ys') :: r'.1, r'.2) (congrArg (d :: ·) a) (fun z => by
            rw [← c z]
            simp only [List.mapM_cons]
            cases q : KL.select sb ys with
            | none => rfl
            | some _ => rw [b (by rw [z, q]; rfl)]) s
      simp only [e', Bool.false_eq_true, if_false, E_bind, E_map, List.map_cons, List.zip_cons_cons, copyM, e, E_run_bind]
      cases cp with
      | true =>
        refine E_mono_supp fun ys hy => Rat.le_trans (ih ys ys hy fun _ => rfl) (le_of_eq' (E_congr_supp fun r hr => ?_))
        rw [if_pos rfl, read_all (ys := ys)]
        rw [hS]
        exact has_ext (choose_ext μ l _ hr) (has_plant _ _ _ (h32.trans (ys_len hy).symm) hn n2)
      | false =>
        refine Rat.le_trans (le_of_eq' (PF.E_one ys_mass _).symm) (E_mono _ fun ys' => ?_)
        simp only [Bool.false_eq_true, if_false, run, E_bind, E_pure]
        rw [E_comm _ ysLaw]
        exact E_mono_supp fun ys hy => ih ys ys' hy nofun
theorem take_ok {P : (Nat × Nat) × Nonce → Prop} {ws : Nat → Nat → Vq} (hw : ∀ e, P e → ws e.1.1 e.1.2 = KL.abar M e.2.y) :
    ∀ (l : List Lighter.Pos) (p : Lighter.Pool Nonce) {ns p'}, takeAll (l.map fun x => (x.1, x.2.1)) p = some (ns, p') → (∀ e ∈ p, P e) →
    (∀ e ∈ p', P e) ∧ (∀ cs : List Two, ∀ e ∈ (l.map fun x => (x.1, x.2.1)).zip (ns.zip cs), P (e.1, e.2.1)) ∧ ∀ ds : List Y,
      ((l.zip ds).map fun p => ((fun i => ws p.1.1 p.1.2.1 i + p.1.2.2 i : Vq), p.2)) =
        ((l.zip ns).map fun p i => KL.abar M p.2.y i + p.1.2.2 i).zip ds
  | [], p, _, _, h, a => by cases h; exact ⟨a, fun _ _ m => (nomatch m), fun _ => rfl⟩
  | x :: l, p, ns, p', h, a => by
    simp only [List.map_cons, takeAll, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨N, h1, ⟨ns', q⟩, h2, rfl, rfl⟩ := h
    obtain ⟨i1, i2, i3⟩ := take_ok hw l _ h2 fun e m => a e (List.mem_filter.1 m).1
    have pN : P ((x.1, x.2.1), N) := by
      obtain ⟨u, v, rfl, -⟩ := List.lookup_eq_some_iff.1 h1
      exact a _ (by simp)
    refine ⟨i1, fun cs e m => ?_, fun ds => ?_⟩
    · cases cs with
      | nil => simp at m
      | cons c cs =>
        rcases List.mem_cons.1 m with rfl | m
        · exact pN
        · exact i2 cs e m
    · cases ds with
      | nil => simp
      | cons d ds =>
        have e : ws x.1 x.2.1 = KL.abar M N.y := hw _ pN
        simp only [List.zip_cons_cons, List.map_cons, i3 ds, e]

end E2E.PM.Ap
