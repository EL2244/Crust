import Gyre.Party.Proof.NamingDefs
import Gyre.Party.Bridge.Proof.DeliverClaimsNeat
/-! # Naming: the program on pairs -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

section Gram
open Gyre.Circuit Gyre.Engine Bridge
variable {S S' α : Type} {x : Task}
theorem tag_map (φ : S → S') (P : Plan S) : tagOf (P.map φ) = tagOf P := by cases P <;> rfl
theorem gram_map (φ : S → S') (P : Plan S) : ∀ b, Gram x b (P.map φ) ↔ Gram x b P := by
  induction P with
  | sum v k ih => intro b; simp only [Plan.map, Gram, tag_map, ih]
  | coin k ih => intro b; simp only [Plan.map, Gram, tag_map, ih]
  | echo k ih => intro b; simp only [Plan.map, Gram, tag_map, ih]
  | «show» v n k ih => intro b; simp only [Plan.map, Gram, tag_map, ih, List.length_map]
  | tell v k ih => intro b; simp only [Plan.map, Gram, tag_map, ih, List.length_map]
  | lock k ih => intro b; simp only [Plan.map, Gram, tag_map, ih]
  | ask k ih => intro b; simp only [Plan.map, Gram, tag_map, ih]
  | store => intro b; rfl
  | stop => intro b; rfl
/-- The node has one of the tags, and the order holds from it on. -/
def From (x : Task) (b : Bool) (l : List ℕ) (P : Plan Fq) : Prop := tagOf P ∈ l ∧ Gram x b P
theorem from_ite {b l} {p : Prop} {_ : Decidable p} {P Q} (h : From x b l P) (h' : From x b l Q) : From x b l (if p then P else Q) := by
  split <;> assumption
/-- Each result meets `P`. -/
def Yields (P : α → Prop) : Circ Fq α → Prop
  | .ret a => P a
  | .ask _ k => ∀ o, Yields P (k o)
theorem yields_true (c : Circ Fq α) : Yields (fun _ => True) c := by
  induction c with
  | ret => trivial
  | ask _ _ ih => exact ih
theorem yields_together (g : Bool) (n) (cs : List (Circ Fq α)) : Yields (·.length = cs.length) (together g n cs) := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
    rw [together]
    split
    · rfl
    · intro o
      have := ih (feed cs o)
      rwa [show (feed cs o).length = cs.length from List.length_mapIdx] at this
theorem from_bySums {k : α → List (Engine.Claim Fq) → Plan Fq} {P} (hk : ∀ a cs, P a → From x false [0, 1, 8] (k a cs)) {c : Circ Fq α}
    (h : Yields P c) (cs) : From x false [0, 1, 8] (bySums k c cs) := by
  induction c generalizing cs with
  | ret a => exact hk a cs h
  | ask r c ih => exact ⟨by simp [bySums, tagOf], rfl, fun o => ih o (h o) _⟩
theorem from_byShows {k : α → Plan Fq} {P} (hk : ∀ a, P a → From x true [3, 4, 7, 8] (k a)) {c : Circ Fq α} (h : Narrow (2 ^ 24) P c) (note) :
    From x true [3, 4, 7, 8] (byShows k c note) := by
  induction c generalizing note with
  | ret a => exact hk a h
  | ask r c ih => exact ⟨by simp [byShows, tagOf], (le_of_add_le_right h.1).trans_lt (by norm_num), fun o => ih o (h.2 o) _⟩
theorem from_fold {n m w} {l X Y : ℕ → Ext Fq} {Z k} (h : ∀ r X Y Z, From x false [0, 2, 8] (k r X Y Z)) :
    From x false [0, 2, 8] (Engine.fold n m w l X Y Z k) :=
  ⟨List.mem_cons_self .., rfl, fun _ => ⟨by simp [tagOf], rfl, fun _ => h ..⟩⟩
theorem from_ends {v : List Fq} {ok : List Fq → Prop} {_ : ∀ o, Decidable (ok o)} {k : Plan Fq} (short : v.length < 2 ^ 31)
    (h : Gram x false (.lock k)) : From x false [0, 2, 8] (.echo (.show v [] fun o => if ok o then .lock k else .stop)) :=
  ⟨by simp [tagOf], by simp [tagOf], short, fun _ => from_ite (l := [5, 8]) ⟨by simp [tagOf], h⟩ ⟨by simp [tagOf], trivial⟩⟩
theorem from_folds (τ : ℕ → Fq) {k : Plan Fq} (h : Gram x false (.lock k)) (i m w X Y Z) : From x false [0, 2, 8] (folds τ k i m w X Y Z) := by
  have last : ∀ (X Y : ℕ → Ext Fq) (Z : Ext Fq), From x false [0, 2, 8] (Engine.fold 2 1 0 (fun u => Ext.read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop) := by
    intro X Y Z
    refine from_fold fun r F G E => ?_
    with_reducible refine from_ite ?_ (from_ends ?_ h)
    · exact ⟨by simp [tagOf], trivial⟩
    · simp only [List.length_append, List.length_ofFn]; norm_num
  induction i generalizing m w X Y Z with
  | zero => rw [folds]; exact last X Y Z; intro _ _ h; cases h
  | succ i ih =>
    match m with
    | m + 2 => rw [folds]; exact from_fold fun r X Y Z => ih _ _ _ _ _
    | 0 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
    | 1 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
theorem from_check (τ : ℕ → Fq) (cs) {k : Plan Fq} (h : Gram x false (.lock k)) : From x false [0, 1, 8] (check τ cs k) := by
  unfold check
  split
  · exact ⟨by simp [tagOf], trivial⟩
  · exact ⟨by simp [tagOf], rfl, fun _ => from_folds τ h ..⟩
theorem from_spend {Γ : Suite} (G : Bridge.Thin Γ) (G' : Γ.Good) (hx : x.kind = .sign) (H pk t) (s1 : Vec 5 Fq) {w} (hw : w < 8) (n) :
    ∀ rs, (2 * rs.length ≤ n → From x true [6, 8] (spend Γ H pk t s1 w n none rs)) ∧ ∀ m, 2 * rs.length ≤ n + 1 →
      From x true [3, 4, 7, 8] (spend Γ H pk t s1 w n (some m) rs) ∧ (rs ≠ [] → tagOf (spend Γ H pk t s1 w n (some m) rs) = 3) := by
  induction n with
  | zero =>
    intro rs
    refine ⟨fun _ => by rw [spend] <;> simp [From, tagOf, Gram], fun m h => ?_⟩
    obtain rfl : rs = [] := List.length_eq_zero_iff.1 (by omega)
    rw [spend] <;> simp [From, tagOf, Gram]
  | succ n ih =>
    rintro (_ | ⟨r, rs⟩)
    · exact ⟨fun _ => by rw [spend] <;> simp [From, tagOf, Gram], fun _ _ => by rw [spend] <;> simp [From, tagOf, Gram]⟩
    have short : ((r :: rs).drop (w + 1)).length ≤ rs.length := by simp
    refine ⟨fun h => ?_, fun m h => ?_⟩
    · rw [spend]
      refine ⟨by simp [tagOf], rfl, hx, fun m => ⟨rfl, ?_, ((ih _).2 m (by omega)).1.2⟩⟩
      rw [((ih (r :: rs)).2 m (by omega)).2 nofun]; simp
    rw [spend]
    simp only [List.length_cons] at h
    refine ⟨from_byShows (fun left all => ?_) (narrow_together (N := 2 ^ 18) (L := 2 ^ 6) false _ (by simp; omega) fun c hc => ?_) _, fun _ => ?_⟩
    · split
      · next last _ e =>
        exact ⟨by simp [tagOf], rfl, fun _ => (le_of_add_le_right (all _ (List.mem_of_find?_eq_some e)).1).trans_lt (by norm_num),
          (ih _).1 (by omega)⟩
      · exact ((ih _).2 m (by omega)).1
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; exact G.finish ..
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero G'.joint_pos.ne'
      rw [hj, together_succ]
      · rfl
      intro e
      obtain ⟨a, ha⟩ := e _ (List.mem_map_of_mem (a := r) (by simp))
      have := G'.plain Fq H pk.A t s1 r (take 64 (H (take 64 (H pk.encode) ++ m)))
      rw [ha] at this
      exact G'.joint_pos.ne' this
theorem gram_keygen (hx : x.kind = .keygen) (E) (τ : ℕ → Fq) : Gram x false (keygen E τ) := by
  have tail (k : Option (Material Fq)) : Gram x false (.lock (k.elim .stop fun k => .echo <|
      byShows (fun y => .store y.1 y.2 k.s1) (keyFinish E k))) := by
    refine ⟨rfl, by rw [hx]; cases k <;> simp [tagOf], ?_⟩
    rcases k with _ | k
    · trivial
    exact ⟨List.mem_cons_self .., (from_byShows (k := fun y : Rho × Vec 6 Fq => .store y.1 y.2 k.s1)
      (fun _ _ => ⟨by simp [tagOf], (rfl : true = true)⟩) (narrow_keyFinish E k) []).2⟩
  exact (from_bySums (fun k cs _ => from_check τ cs (tail k)) (yields_true _) []).2
theorem gram_sign (hx : x.kind = .sign) (H a t) (s1 : Vec 5 Fq) {w} (hw : w < 8) (B) (τ : ℕ → Fq) :
    Gram x false (Engine.sign x.suite H a t s1 w B τ) := by
  have G : Bridge.Thin x.suite := suite_ind x (fun _ => thin_band) fun _ => thin_gyre
  refine (from_bySums (fun left cs h => from_check τ cs ?_) (yields_together ..) []).2
  have key (f : Circ Fq (Option (x.suite.Ready Fq)) → Option (x.suite.Ready Fq)) :
      Gram x false (.lock (spend x.suite H (.of a t) t s1 w (2 * B) none (left.filterMap f))) := by
    have := (from_spend G x.good hx H (.of a t) t s1 hw (2 * B) (left.filterMap f)).1 (by
      have := List.length_filterMap_le f left
      simp only [List.length_map, List.length_range] at h
      omega)
    exact ⟨rfl, by rw [if_pos hx]; exact this.1, this.2⟩
  exact key _
end Gram
theorem pair_program (hv : w.x.Valid w.O) {f : ℕ} (hP : ∀ t, (w.P t).natDegree ≤ f) (T : ℕ → Fq[X]) (hT : ∀ t, (T t).natDegree ≤ f) (n : ℕ)
    (fit : w.x.kind = .sign → w.x.fit n ≠ 0) : ∃ M : Plan Two, M.map Prod.snd = w.x.program w.H w.E n 0 0 ∧
      (∀ (i : ℕ) s1, (w.x.sharing.isSome → ∀ t, s1 t = (w.P t).eval (i : Fq)) →
        M.map (pt i) = w.x.program w.H w.E n s1 fun t => (T t).eval (i : Fq)) ∧
      (M.map Prod.fst).Low f ∧ Gram w.x false M ∧ tagOf M ∈ [0, 2] := by
  obtain ⟨-, ht, -, hs, -, -, hb⟩ := hv
  unfold Task.program
  cases hk : w.x.kind
  · obtain ⟨⟨v, k, e⟩, h1, h2, h3⟩ := pair_keygen (E := w.E) T hT
    exact ⟨_, h1, fun i _ _ => h2 i, h3, (gram_map Prod.snd _ _).1 (by rw [h1]; exact gram_keygen hk _ _), by rw [e]; simp [tagOf]⟩
  · obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 (hs.2 (by rw [hk]; nofun))
    obtain ⟨⟨v, k, e⟩, h1, h2, h3⟩ := pair_sign (H := w.H) w.x (s.rho, w.E s.rho) s.t (w.x.atOnce - 1) (Nat.pos_of_ne_zero (fit hk)) T w.P hT hP
    rw [es]
    refine ⟨_, h1, fun i s1 h => ?_, h3, (gram_map Prod.snd _ _).1 (by
      rw [h1]; exact gram_sign hk _ _ _ _ (by have := hb hk; omega) _ _), by rw [e]; simp [tagOf]⟩
    rw [h2 i, show s1 = _ from funext (h rfl)]
  · obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 (hs.2 (by rw [hk]; nofun))
    obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (ht.2 hk)
    let g (j : ℕ) : List Two := List.ofFn fun i : Fin (5 * 256) =>
      (w.P i + ∑ k ∈ Finset.range c.f, C ((j : Fq) ^ (k + 1)) * T (1280 * k + i), 0)
    have tell (φ : Two → Fq) (s1 τ) (h : ∀ j, (g j).map φ = gift c.f s1 τ j) : (Plan.echo (.lock (.echo (.tell (c.all.flatMap g) .stop)))).map φ =
        .echo (.lock (.echo (.tell (c.all.flatMap (gift c.f s1 τ)) .stop))) := by
      simp only [Plan.map, List.map_flatMap, h]
    rw [es, ec]
    refine ⟨.echo (.lock (.echo (.tell (c.all.flatMap g) .stop))), ?_, fun i s1 h => ?_, ⟨fun p hp => ?_, trivial⟩,
      ⟨by simp [tagOf], rfl, by simp [tagOf, hk], by simp [tagOf], rfl, fun h => absurd hk h, by simp [tagOf], trivial⟩, by simp [tagOf]⟩
    · refine tell Prod.snd 0 0 fun j => ?_
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => by simp)
    · refine tell (pt i) _ _ fun j => ?_
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun t => by simp [pt, h rfl t, eval_finset_sum])
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hy
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hj
      exact (natDegree_add_le _ _).trans (max_le (hP t) (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le ..).trans (hT _)))
end Gyre.Party.Naming
