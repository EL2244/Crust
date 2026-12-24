import HashSignerSecurity.SeededKeyGames
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive
open QuantumForgery OracleWorlds
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (D × Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd

noncomputable def gen (f : G.F) (m : D → S0) (rel : D → Prop) (h : S0 → Sl) (T : D → Sl) : Q' → A'
  | .use d x => .inl (.inl (G.use f ((T d).1 x.1) x.2, (T d).2))
  | .corrupt d => .inr (m d)
  | .ev (.inl y) => .inl (.inr (.inl (G.ev f y)))
  | .ev (.inr s) => .inl (.inr (.inr (ovr (fun d s => rel d ∧ m d = s) T h s)))
def Evt (r : ℕ) (f : G.F) (T : D → Sl) (o : D × Lab × G.O) (θ : Hs Q' A') : Prop :=
  (G.win f ((T o.1).1 o.2.1) o.2.2 {x | asked θ (.use o.1 (o.2.1, x))} ∧ ∃ x, asked θ (.use o.1 (o.2.1, x))) ∧
  ¬ asked θ (.corrupt o.1) ∧
  (∀ d, Set.ncard {l | ∃ x, asked θ (.use d (l, x))} ≤ r ∧ ∀ l, G.lim {x | asked θ (.use d (l, x))}) ∧ Ord θ
noncomputable def TL (T : D → Sl) (sd : D × Fin r → G.Sd) (l : D → List Lab) (d : D) : Sl :=
  (ovr (fun (i : Fin r) y => (l d)[i.1]? = some y) (fun i => sd (d, i)) (T d).1, (T d).2)
noncomputable def ansL (f : G.F) (m : D → S0) (h : S0 → Sl) (T : D → Sl) (sd : D × Fin r → G.Sd)
    (θ : Hs Q' A') (q : Q') : A' :=
  gen G f m (fun d => asked θ (.corrupt d)) h (TL G T sd fun d => stp θ d (lab θ d) q) q
theorem TL_at (T : D → Sl) (sd : D × Fin r → G.Sd) {l d} (nd : (l d).Nodup) {i : Fin r} {y}
    (h : (l d)[i.1]? = some y) : (TL G T sd l d).1 y = sd (d, i) :=
  ovr_at (Rel := fun (i : Fin r) y => (l d)[i.1]? = some y) (val := fun i => sd (d, i)) h fun _ k => Fin.ext (get_inj nd k h)

variable (R' : Reg (Qy D (Lab × G.X) (G.Y ⊕ S0)) (((G.A × Sib) ⊕ G.A ⊕ (Lab → G.Sd) × Sib) ⊕ S0))
  (m : D → S0) (h : S0 → (Lab → G.Sd) × Sib) (T : D → (Lab → G.Sd) × Sib) [Nonempty (D × Fin r)]
noncomputable def wrap (a : Ab) : A' := match a with
  | .inl a => .inl (.inr (.inl a))
  | .inr _ => .inl (.inr (.inr (h (Classical.arbitrary _))))
def wrapU (d : D) (a : Ab) : A' := match a with
  | .inl a => .inl (.inl (a, (T d).2))
  | .inr _ => .inl (.inr (.inr (T d)))
variable (r) in
noncomputable def RB : Reg Qb Ab where
  X := R'.X
  Z := R'.Z
  pt x := match R'.pt x with
    | .ev (.inl y) => .ev y
    | _ => .ev (Classical.arbitrary _)
  act x a := match R'.pt x with
    | .ev (.inl _) => R'.act x (wrap G h a)
    | _ => 1
def R2 : Reg Q' A' where
  X := R'.X
  Z := R'.Z
  pt := R'.pt
  act x a := match R'.pt x with
    | .ev (.inl _) => 1
    | _ => R'.act x a
noncomputable def askAll {R : Reg Qb Ab} {O : Type} (d : D) :
    List (Fin r) → (D × Fin r → G.Sd) → ((D × Fin r → G.Sd) → Prog R O) → Prog R O
  | [], kn, k => k kn
  | i :: l, kn, k => .ask (.corrupt (d, i)) fun a =>
      askAll d l (update kn (d, i) (a.getRight?.getD (kn (d, i)))) k
variable {R'}
noncomputable def sim : Prog R' (D × Lab × G.O) → Hs Q' A' → (D × Fin r → G.Sd) →
    Prog (RB G r R' h) ((D × Fin r) × G.O)
  | .done o, η, _ => .done (Classical.epsilon fun u => u.1 = o.1 ∧ (lab η o.1)[u.2.1]? = some o.2.1, o.2.2)
  | .meas n K hK nx, η, kn => .meas n K hK fun i => sim (nx i) η kn
  | .qry p, η, kn => .qry (.meas 1 (fun _ => orcL (R2 G R') (ansL G (Classical.arbitrary _) m h T kn η))
      (fun ψ => by rw [Fin.sum_univ_one]; exact (norm_orc (R := R2 G R') _ ψ).le) fun _ => sim p η kn)
  | .ask (.use d x) nx, η, kn =>
      if k : ¬ asked η (.corrupt d) ∧ ∃ i : Fin r, (ins (lab η d) x.1)[i.1]? = some x.1 then
        .ask (.use (d, k.2.choose) x.2) fun a => sim (nx (wrapU G T d a)) ((.use d x, wrapU G T d a) :: η) kn
      else .done (Classical.arbitrary _)
  | .ask (.corrupt d) nx, η, kn =>
      askAll G d (List.finRange r) kn fun kn' => sim (nx (.inr (m d))) ((.corrupt d, .inr (m d)) :: η) kn'
  | .ask (.ev (.inl y)) nx, η, kn =>
      .ask (.ev y) fun a => sim (nx (wrap G h a)) ((.ev (.inl y), wrap G h a) :: η) kn
  | .ask (.ev (.inr s)) nx, η, kn =>
      sim (nx (ansL G (Classical.arbitrary _) m h T kn η (.ev (.inr s))))
        ((.ev (.inr s), ansL G (Classical.arbitrary _) m h T kn η (.ev (.inr s))) :: η) kn
theorem askAll_n {R : Reg Qb Ab} {O : Type} (d : D) (l kn) (k : _ → Prog R O) (q c) :
    ((∀ kn, nq (k kn) q) → nq (askAll G d l kn k) q) ∧
    ((∀ kn, nc Qy.isEv (k kn) c) → nc Qy.isEv (askAll G d l kn k) c) := by
  induction l generalizing kn with
  | nil => exact ⟨fun a => a _, fun a => a _⟩
  | cons i l ih => exact ⟨fun a _ => (ih _).1 a, fun a => ⟨c, by simp [Qy.isEv], fun _ => (ih _).2 a⟩⟩
theorem nq_sim (p : Prog R' (D × Lab × G.O)) (η) (kn : D × Fin r → G.Sd) (q) (hq : nq p q) :
    nq (sim G m h T p η kn) q := by
  induction p generalizing η kn q with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (hq i)
  | qry p ih => obtain ⟨q', e, k⟩ := hq; exact ⟨q', e, fun _ => ih _ _ _ k⟩
  | ask y nx ih =>
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [sim]
    · split_ifs
      · exact fun a => ih _ _ _ _ (hq _)
      · trivial
    · exact (askAll_n G d _ _ _ q 0).1 fun _ => ih _ _ _ _ (hq _)
    · exact fun a => ih _ _ _ _ (hq _)
    · exact ih _ _ _ _ (hq _)
theorem nc_sim (p : Prog R' (D × Lab × G.O)) (η) (kn : D × Fin r → G.Sd) (c) (hc : nc Qy.isEv p c) :
    nc Qy.isEv (sim G m h T p η kn) c := by
  induction p generalizing η kn c with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (hc i)
  | qry p ih => exact fun _ => ih _ _ _ hc
  | ask y nx ih =>
    obtain ⟨c', e, k⟩ := hc
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [sim] <;>
      (first | rw [if_pos (by exact True.intro)] at e | rw [if_neg (by exact id), add_zero] at e) <;> subst e
    · split_ifs
      · exact ⟨_, by simp [Qy.isEv], fun a => ih _ _ _ _ (k _)⟩
      · trivial
    · exact (askAll_n G d _ _ _ 0 _).2 fun _ => ih _ _ _ _ (k _)
    · exact ⟨c', by simp [Qy.isEv], fun a => ih _ _ _ _ (k _)⟩
    · exact nc_succ _ _ (ih _ _ _ _ (k _))

variable (f : G.F) (sd : D × Fin r → G.Sd)
theorem askAll_p {R : Reg Qb Ab} {O : Type} (d : D) (l kn) (k : _ → Prog R O) (E θ ψ) :
    ∃ kn' θ', prob (fun _ => G.ans f sd) E (askAll G d l kn k) θ ψ = prob (fun _ => G.ans f sd) E (k kn') θ' ψ ∧
      (∀ u, kn u = sd u ∨ (u.1 = d ∧ u.2 ∈ l) → kn' u = sd u) ∧ (Ord θ → Ord θ') ∧
      (∀ u x, asked θ' (.use u x) ↔ asked θ (.use u x)) ∧
      ∀ u, asked θ' (.corrupt u) → u.1 = d ∨ asked θ (.corrupt u) := by
  induction l generalizing kn θ with
  | nil => exact ⟨kn, θ, rfl, by simp, id, fun _ _ => Iff.rfl, fun _ => .inr⟩
  | cons i l ih =>
    obtain ⟨kn', θ', a, b, c, e, g⟩ := ih (update kn (d, i) (sd (d, i))) ((.corrupt (d, i), .inr (sd (d, i))) :: θ)
    refine ⟨kn', θ', ?_, fun u hu => b u ?_, fun o => c (ord_cons.2 ⟨by simp, o⟩), fun u x => ?_, fun u hu => ?_⟩
    · rw [← a]; simp [prob, askAll, tot, Game.ans]
    · by_cases z : u = (d, i)
      · left; simp [z]
      · rw [update_of_ne z]
        refine hu.imp id fun w => ⟨w.1, (List.mem_cons.1 w.2).resolve_left fun v => z (Prod.ext w.1 v)⟩
    · rw [e, asked_cons]; simp
    · rcases g u hu with w | w
      · exact .inl w
      · rcases (asked_cons _ _ _).1 w with w | w
        · injection w with w; exact .inl (w ▸ rfl)
        · exact .inr w
structure Inv (η : Hs Q' A') (θ : Hs Qb Ab) (kn : D × Fin r → G.Sd) : Prop where
  i1 : ∀ u, asked η (.corrupt u.1) → kn u = sd u
  i2 : ∀ u, asked θ (.corrupt u) → asked η (.corrupt u.1)
  i3 : ∀ u x, asked θ (.use u x) ↔ ∃ l, (lab η u.1)[u.2.1]? = some l ∧ asked η (.use u.1 (l, x))
  i4 : Ord θ
  i5 : Ord η
theorem ansL_kn {η : Hs Q' A'} {kn : D × Fin r → G.Sd} (i : ∀ u, asked η (.corrupt u.1) → kn u = sd u) (f' s) :
    ansL G f' m h T kn η (.ev (.inr s)) = ansL G f m h T sd η (.ev (.inr s)) := by
  simp only [ansL, gen]; congr 3
  refine ovr_congr (fun _ => Iff.rfl) (fun d k => ?_) rfl
  simp only [TL, fun j => i (d, j) k.1]
theorem Inv.skip {η θ kn} (I : Inv G (S0 := S0) (Lab := Lab) (Sib := Sib) sd η θ kn) (y a) : Inv G sd ((.ev y, a) :: η) θ kn :=
  ⟨by simpa [asked_cons] using I.i1, by simpa [asked_cons] using I.i2, by simpa [asked_cons, lab, stp] using I.i3,
    I.i4, ord_cons.2 ⟨by simp, I.i5⟩⟩
theorem prob_sim (hR : ∀ x, (R'.pt x).isEv) (p : Prog R' (D × Lab × G.O)) (η θ kn) (ψ : R'.St)
    (I : Inv G sd η θ kn) :
    prob (ansL G f m h T sd) (fun o η => Evt G r f (TL G T sd (lab η)) o η) p η ψ ≤
      prob (R := RB G r R' h) (fun _ => G.ans f sd) (G.Wins f sd) (sim G m h T p η kn) θ ψ := by
  induction p generalizing η θ kn ψ with
  | done o =>
    refine mul_le_mul_of_nonneg_right (ind_mono ?_) (by positivity)
    rintro ⟨⟨w, x, a⟩, nc, lim, od⟩
    obtain ⟨i, b⟩ := List.getElem?_of_mem (asked_mem_lab (.inl nc) a)
    have hi : i < r := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 ((lab_length_le η _).trans (lim _).1)
    have sp := Classical.epsilon_spec (p := fun u : D × Fin r => u.1 = o.1 ∧ (lab η o.1)[u.2.1]? = some o.2.1)
      ⟨(o.1, ⟨i, hi⟩), rfl, b⟩
    generalize Classical.epsilon (α := D × Fin r) _ = u at sp
    have st : ∀ (u : D × Fin r) l, (lab η u.1)[u.2.1]? = some l →
        {x | asked θ (.use u x)} = {x | asked η (.use u.1 (l, x))} := fun u l k => by
      ext x; simp [I.i3, k]
    obtain ⟨d, j⟩ := u
    obtain ⟨rfl, sp⟩ := sp
    refine ⟨?_, fun k => nc (I.i2 _ k), fun u => ?_, I.i4⟩
    · rw [TL_at G T sd (lab_nodup η _) sp] at w
      rwa [st _ _ sp]
    · cases k : (lab η u.1)[u.2.1]? with
      | none =>
        have : {x | asked θ (.use u x)} = ∅ := by ext x; simp [I.i3, k]
        rw [this]; exact G.lim0
      | some l => rw [st u l k]; exact (lim _).2 l
  | meas n K hK nx ih => exact sum_le_sum (s := univ) fun i _ => ih i _ _ _ (K i ψ) I
  | qry p ih =>
    have := ih η θ kn (orc (ansL G f m h T sd η) ψ) I
    have e : orc (ansL G f m h T sd η) ψ = orcL (R2 G R') (ansL G (Classical.arbitrary _) m h T kn η)
        (orc (R := RB G r R' h) (G.ans f sd) ψ) := by
      ext ⟨x, z⟩
      have := hR x
      show ψ (x, R'.act x (ansL G f m h T sd η (R'.pt x)) z) = ψ (x, (RB G r R' h).act x
        (G.ans f sd ((RB G r R' h).pt x)) ((R2 G R').act x (ansL G (Classical.arbitrary _) m h T kn η (R'.pt x)) z))
      simp only [RB, R2]
      rcases k : R'.pt x with _ | _ | y | s
      · simp [k, Qy.isEv] at this
      · simp [k, Qy.isEv] at this
      · rfl
      · rw [ansL_kn G m h T f sd I.i1]; rfl
    simp only [prob, sim, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Fin.sum_univ_one] at this ⊢
    exact this.trans (le_of_eq (congrArg _ e))
  | ask y nx ih =>
    rcases y with ⟨d, x⟩ | d | y | s <;> rw [sim]
    · split_ifs with k
      · have lb : ∀ a : A', lab ((.use d x, a) :: η) d = ins (lab η d) x.1 := fun a => by simp [lab, stp, k.1]
        have sp := k.2.choose_spec
        generalize k.2.choose = j at sp
        have e : ansL G f m h T sd η (.use d x) = wrapU G T d (G.ans f sd (.use (d, j) x.2)) := by
          simp only [ansL, gen, wrapU, Game.ans]
          rw [TL_at G T sd (i := j) (by simpa [stp, k.1] using ins_nodup _ (lab_nodup η d)) (by simpa [stp, k.1] using sp)]
          rfl
        have := ih (wrapU G T d (G.ans f sd (.use (d, j) x.2))) ((.use d x, wrapU G T d (G.ans f sd (.use (d, j) x.2))) :: η)
          ((.use (d, j) x.2, G.ans f sd (.use (d, j) x.2)) :: θ) kn ψ
          ⟨by simpa [asked_cons] using I.i1, by simpa [asked_cons] using I.i2, fun u y => ?_,
            ord_cons.2 ⟨fun u y e c => k.1 (by injection e with e; subst e; exact I.i2 _ c), I.i4⟩,
            ord_cons.2 ⟨fun u y e c => k.1 (by injection e with e; subst e; exact c), I.i5⟩⟩
        · simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add, e] at this ⊢
          exact this
        · simp only [asked_cons, I.i3]
          constructor
          · rintro (a | ⟨l, a, b⟩)
            · injection a with a b; subst a b; exact ⟨x.1, (lb _).symm ▸ sp, .inl rfl⟩
            · exact ⟨l, pre_get (lab_prefix_mono (List.suffix_cons _ _) _).1 a, .inr b⟩
          · rintro ⟨l, a, b | b⟩
            · obtain ⟨d', j'⟩ := u
              injection b with b c; subst b c
              rw [lb] at a
              left; rw [show j = j' from Fin.ext (get_inj (ins_nodup _ (lab_nodup η _)) sp a)]
            · exact .inr ⟨l, (same_idx (List.suffix_cons _ _) (asked_mem_lab (.inr I.i5) b) _).1 a, b⟩
      · refine le_trans (le_of_eq ?_) (prob_nonneg _ _ _ _)
        simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add]
        refine tot_zero (fun η => Ord η ∧ ∀ d, (lab η d).length ≤ r) (fun e η w => ⟨(ord_cons.1 w.1).2,
          fun d => (lab_prefix_mono (List.suffix_cons _ _) d).1.length_le.trans (w.2 d)⟩)
          (fun o η w => ind_neg fun v => w ⟨v.2.2.2, fun d => (lab_length_le η d).trans (v.2.2.1 d).1⟩) (by simp) (by simp)
          _ _ _ fun w => k ?_
        have c := (ord_cons.1 w.1).1 d x rfl
        have w2 := w.2 d
        simp only [lab, stp, c, not_false_iff, and_self, if_true] at w2
        obtain ⟨i, b⟩ := List.getElem?_of_mem ((mem_ins (lab η d) x.1 _).2 (.inr rfl))
        exact ⟨c, ⟨i, lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 w2⟩, b⟩
    · obtain ⟨kn', θ', a, b, c, e, g⟩ := askAll_p G f sd (R := RB G r R' h) d (List.finRange r) kn
        (fun kn' => sim G m h T (nx (.inr (m d))) ((.corrupt d, .inr (m d)) :: η) kn') (G.Wins f sd) θ ψ
      rw [a]
      have := ih (.inr (m d)) ((.corrupt d, .inr (m d)) :: η) θ' kn' ψ
        ⟨fun u k => b u ?_, fun u k => ?_, fun u x => by simpa [e, asked_cons, lab, stp] using I.i3 u x, c I.i4,
          ord_cons.2 ⟨by simp, I.i5⟩⟩
      · simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
        exact this
      · rcases (asked_cons _ _ _).1 k with k | k
        · injection k with k; exact .inr ⟨k.symm, List.mem_finRange _⟩
        · exact .inl (I.i1 u k)
      · exact (asked_cons _ _ _).2 ((g u k).imp (fun z => by rw [z]) (I.i2 u))
    · have J := I.skip G sd (.inl y) (wrap G h (G.ans f sd (.ev y)))
      have := ih (wrap G h (G.ans f sd (.ev y))) _ ((.ev y, G.ans f sd (.ev y)) :: θ) kn ψ
        ⟨J.i1, by simpa [asked_cons] using J.i2, by simpa [asked_cons] using J.i3, ord_cons.2 ⟨by simp, J.i4⟩, J.i5⟩
      simp only [prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
      exact this
    · rw [ansL_kn G m h T f sd I.i1]
      simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using ih _ _ θ kn ψ (I.skip G sd _ _)
end HashSigs.SeedDerive
