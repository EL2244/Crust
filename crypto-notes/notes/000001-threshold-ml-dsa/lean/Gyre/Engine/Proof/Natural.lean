import Gyre.Engine.Proof.Maps
import Gyre.Engine.Proof.Inv
/-! # Degrees, and the four images of one program -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S α β : Type} {f : ℕ}

/-- Every held value of the circuit meets P, and its result meets Q. -/
def Wires (P : S → Prop) (Q : α → Prop) : Circ S α → Prop
  | .ret a => Q a
  | .ask r k => (∀ g ∈ r.gates, P g.1 ∧ P g.2.1 ∧ P g.2.2) ∧ (∀ v ∈ r.plain, P v) ∧ ∀ o, Wires P Q (k o)
abbrev Deg (f : ℕ) (x : Fq[X]) : Prop := x.natDegree ≤ f
/-- The polynomials of degree at most f. -/
def lowSub (f : ℕ) : Submodule Fq Fq[X] where
  carrier := {x | Deg f x}
  add_mem' ha hb := (natDegree_add_le _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := (natDegree_smul_le c x).trans hx
instance : One (lowSub f) := ⟨⟨1, by simp [lowSub]⟩⟩
theorem wires_image {S₀ α₀ : Type} (χ : S₀ → S) (ψ : α₀ → α) (P : S → Prop) (h : ∀ x, P (χ x)) (c : Circ S₀ α₀) :
    Wires P (fun b => ∃ a, b = ψ a) (c.image χ ψ) := by
  induction c with
  | ret a => exact ⟨a, rfl⟩
  | ask r k ih =>
    refine ⟨fun g hg => ?_, fun v hv => ?_, ih⟩
    · obtain ⟨g, _, rfl⟩ := List.mem_map.1 hg; exact ⟨h _, h _, h _⟩
    · obtain ⟨g, _, rfl⟩ := List.mem_map.1 hv; exact h _
theorem Wires.mono {P : S → Prop} {Q Q' : α → Prop} (h : ∀ a, Q a → Q' a) {c : Circ S α} (hc : Wires P Q c) : Wires P Q' c := by
  induction c with
  | ret a => exact h a hc
  | ask r k ih => exact ⟨hc.1, hc.2.1, fun o => ih o (hc.2.2 o)⟩
def LowClaim (f : ℕ) (g : Claim Fq[X]) : Prop := Deg f g.1 ∧ Deg f g.2.1 ∧ Deg f g.2.2
theorem deg_mem {x : Fq[X]} : Deg f x ↔ x ∈ lowSub f := Iff.rfl
theorem low_gatesOf {r : Round Fq[X]} (h1 : ∀ g ∈ r.gates, Deg f g.1 ∧ Deg f g.2.1 ∧ Deg f g.2.2) (h2 : ∀ v ∈ r.plain, Deg f v) :
    ∀ g ∈ gatesOf r, LowClaim f g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h1 g hg
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
    exact ⟨by simp, by simp, by simpa using h2 v hv⟩
theorem wires_together {Q : α → Prop} (gates : Bool) (n : ℕ) (cs : List (Circ Fq[X] α)) (h : ∀ c ∈ cs, Wires (Deg f) Q c) :
    Wires (Deg f) (fun left => ∀ c ∈ left, Wires (Deg f) Q c) (together gates n cs) := by
  induction n generalizing cs with
  | zero => exact h
  | succ n ih =>
    by_cases he : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ he]; exact h
    · rw [together_succ _ _ he]
      have hg : ∀ g ∈ cs.flatMap nextGates, LowClaim f g := by
        intro g hg
        obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
        cases c with
        | ret => simp [nextGates] at hg
        | ask r k => exact low_gatesOf (h _ hc).1 (h _ hc).2.1 g hg
      refine ⟨?_, ?_, fun o => ih _ fun c hc => ?_⟩
      · cases gates
        · simp [jointRound]
        · exact hg
      · cases gates
        · intro v hv
          obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hv
          simpa using (hg g hg').2.2
        · simp [jointRound]
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
        have := h _ (List.getElem_mem hi)
        generalize cs[i] = c at this
        cases c with
        | ret => exact this
        | ask r k => exact this.2.2 _
theorem deg_held (g : Fq) {l : Fq[X]} (h : Deg f l) : Deg f (held g l) :=
  deg_mem.2 (add_mem (Submodule.smul_mem _ _ (by simp [lowSub])) h)
theorem low_bySums {Q : α → Prop} {k : α → List (Claim Fq[X]) → Plan Fq[X]}
    (hk : ∀ a cs, Q a → (∀ g ∈ cs, LowClaim f g) → (k a cs).Low f) (c : Circ Fq[X] α) (hc : Wires (Deg f) Q c)
    (cs : List (Claim Fq[X])) (hcs : ∀ g ∈ cs, LowClaim f g) : (bySums k c cs).Low f := by
  induction c generalizing cs with
  | ret a => exact hk a cs hc hcs
  | ask r c ih =>
    have hg := low_gatesOf hc.1 hc.2.1
    refine ⟨fun x hx => ?_, fun o => ih o (hc.2.2 o) _ fun g hg' => ?_⟩
    · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2, h3⟩ := hg g hg'
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_) <;> simp only [Deg] at * <;> omega
    · rcases List.mem_append.1 hg' with h | h
      · exact hcs g h
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
        obtain ⟨h1, h2, h3⟩ := hg _ (List.getElem_mem hi)
        exact ⟨h1, h2, deg_held _ h3⟩
theorem low_byShows {Q : α → Prop} {k : α → Plan Fq[X]} (hk : ∀ a, Q a → (k a).Low f) (c : Circ Fq[X] α)
    (hc : Wires (Deg f) Q c) (note : Note) : (byShows k c note).Low f := by
  induction c generalizing note with
  | ret a => exact hk a hc
  | ask r c ih => exact ⟨hc.2.1, fun o => ih o (hc.2.2 o) _⟩

/-! ## The check -/
def LowExt (f : ℕ) (x : Ext Fq[X]) : Prop := ∀ k, Deg f (x k)
theorem low_mul {a b : ℕ} {x y : Ext Fq[X]} (hx : LowExt a x) (hy : LowExt b y) : LowExt (a + b) (x.mul y) := by
  intro k
  refine deg_mem.2 (sum_mem fun i _ => deg_mem.1 ?_)
  have h1 : (x i * y (k - i)).natDegree ≤ a + b := natDegree_mul_le.trans (add_le_add (hx i) (hy _))
  refine natDegree_mul_le.trans ?_
  have h2 : (if i ≤ k then (1 : Fq[X]) else 10).natDegree = 0 := by split_ifs <;> simp
  omega
theorem low_act (r : Ext Fq) {x : Ext Fq[X]} (hx : LowExt f x) : LowExt f (r.act x) := by
  have := low_mul (a := 0) (x := fun k => algebraMap Fq Fq[X] (r k)) (fun k => by simp) hx
  rwa [zero_add] at this
theorem low_sum {ι : Type} (s : Finset ι) {g : ι → Ext Fq[X]} (h : ∀ i, LowExt f (g i)) : LowExt f (∑ i ∈ s, g i) := fun k => by
  rw [Finset.sum_apply]; exact deg_mem.2 (sum_mem fun i _ => h i k)
theorem low_sub {x y : Ext Fq[X]} (hx : LowExt f x) (hy : LowExt f y) : LowExt f (x - y) := fun k =>
  deg_mem.2 (sub_mem (hx k) (hy k))
theorem low_interpolate (n : ℕ) {v : ℕ → Ext Fq[X]} (h : ∀ j, LowExt f (v j)) (r : Ext Fq) : LowExt f (interpolate n v r) :=
  low_sum _ fun j => low_act _ (h j)
theorem low_of {x : Fq[X]} (h : Deg f x) : LowExt f (.of x) := fun k => by unfold Ext.of; split_ifs; exacts [h, by simp]
theorem low_fold (n m : ℕ) (w : ℕ → Ext Fq) {l X Y : ℕ → Ext Fq[X]} {Z : Ext Fq[X]} (hl : ∀ j, LowExt f (l j))
    (hX : ∀ j, LowExt f (X j)) (hY : ∀ j, LowExt f (Y j)) (hZ : LowExt f Z)
    {k : Ext Fq → (ℕ → Ext Fq[X]) → (ℕ → Ext Fq[X]) → Ext Fq[X] → Plan Fq[X]}
    (hk : ∀ r X Y Z, (∀ j, LowExt f (X j)) → (∀ j, LowExt f (Y j)) → LowExt f Z → (k r X Y Z).Low f) :
    (fold n m w l X Y Z k).Low f := by
  refine ⟨fun x hx => ?_, fun o r => hk _ _ _ _ (fun s => low_interpolate _ (fun _ => hX _) _)
    (fun s => low_interpolate _ (fun _ => hY _) _) (low_interpolate _ (fun u => ?_) _)⟩
  · obtain ⟨u, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
    refine low_sub (f := 2 * f) (low_sum _ fun s => ?_) (fun c => (hl u c).trans (by omega)) c
    rw [two_mul]
    exact low_mul (low_interpolate _ (fun _ => hX _) _) (low_interpolate _ (fun _ => hY _) _)
  · split_ifs
    · exact low_sub hZ (low_sum _ fun j => low_act _ fun c => deg_held _ (hl _ c))
    · exact fun c => deg_held _ (hl _ c)
theorem low_lockIf {k : Plan Fq[X]} (hk : k.Low f) (o : List Fq) : (lockIf k o).Low f := by
  rcases Classical.em (endsMeet o) with h' | h'
  · rw [lockIf_pos _ h', Plan.Low]; exact hk
  · rw [lockIf_neg _ h']; exact True.intro
theorem low_ends {k : Plan Fq[X]} (hk : k.Low f) (r : Ext Fq) {F G : ℕ → Ext Fq[X]} {E : Ext Fq[X]} (hF : ∀ j, LowExt f (F j))
    (hG : ∀ j, LowExt f (G j)) (hE : LowExt f E) : (ends k r F G E).Low f := by
  unfold ends
  by_cases h : r = 0
  · rw [if_pos h]; trivial
  · rw [if_neg h]
    rw [Plan.Low, Plan.Low]
    refine ⟨fun x hx => ?_, low_lockIf hk⟩
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with (⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩
    exacts [hF 0 c, hG 0 c, hE c]
theorem low_folds {τ : ℕ → Fq[X]} (hτ : ∀ x, Deg f (τ x)) {k : Plan Fq[X]} (hk : k.Low f) (i m : ℕ) (w : ℕ → Ext Fq)
    {X Y : ℕ → Ext Fq[X]} {Z : Ext Fq[X]} (hX : ∀ j, LowExt f (X j)) (hY : ∀ j, LowExt f (Y j)) (hZ : LowExt f Z) :
    (folds τ k i m w X Y Z).Low f := by
  have last : ∀ {X Y : ℕ → Ext Fq[X]} {Z : Ext Fq[X]}, (∀ j, LowExt f (X j)) → (∀ j, LowExt f (Y j)) → LowExt f Z →
      (lastFold τ k X Y Z).Low f := fun hX hY hZ =>
    low_fold _ _ _ (fun _ _ => hτ _) (fun j => by split_ifs; exacts [hX 0, fun _ => hτ _])
      (fun j => by split_ifs; exacts [hY 0, fun _ => hτ _]) hZ fun r _ _ _ => low_ends hk r
  induction i generalizing m w X Y Z with
  | zero => rw [folds_last _ _ _ _ (.inl rfl)]; exact last hX hY hZ
  | succ i ih =>
    match m with
    | 0 => rw [folds_last _ _ _ _ (.inr (by omega))]; exact last hX hY hZ
    | 1 => rw [folds_last _ _ _ _ (.inr (by omega))]; exact last hX hY hZ
    | m + 2 => rw [folds_succ]; exact low_fold _ _ _ (fun _ _ => hτ _) hX hY hZ fun _ _ _ _ hX hY hZ => ih _ _ hX hY hZ
theorem low_check {τ : ℕ → Fq[X]} (hτ : ∀ x, Deg f (τ x)) {k : Plan Fq[X]} (hk : k.Low f) {cs : List (Claim Fq[X])}
    (hcs : ∀ g ∈ cs, LowClaim f g) : (check τ cs k).Low f := by
  have hg : ∀ s, LowClaim f (cs.getD s 0) := fun s => by
    rw [List.getD_eq_getElem?_getD]
    cases h : cs[s]? with
    | none => exact ⟨by simp, by simp, by simp⟩
    | some g => exact hcs g (List.mem_of_getElem? h)
  unfold check
  split_ifs
  · trivial
  · exact fun γ => low_folds hτ hk _ _ _ (fun s => low_act _ (low_of (hg s).1)) (fun s => low_of (hg s).2.1)
      (low_sum _ fun s => low_act _ (low_of (hg s).2.2))
theorem low_batch {τ : ℕ → Fq[X]} (hτ : ∀ x, Deg f (τ x)) {Q : α → Prop} {c : Circ Fq[X] α} (hc : Wires (Deg f) Q c)
    {k : α → Plan Fq[X]} (hk : ∀ a, Q a → (k a).Low f) : (batch τ c k).Low f :=
  low_bySums (fun a _ ha hcs => low_check hτ (hk a ha) hcs) c hc [] (by simp)

/-! ## The tasks -/
theorem low_afterSet {Q : α → Prop} {yes no : Plan Fq[X]} (hy : yes.Low f) (hn : no.Low f) {left : List (Circ Fq[X] α)}
    (h : ∀ c ∈ left, Wires (Deg f) Q c) : (afterSet yes no left).Low f := by
  unfold afterSet
  cases e : left.find? running with
  | none => exact hn
  | some c => cases c with
    | ret => exact hn
    | ask r k => exact ⟨(h _ (List.mem_of_find?_eq_some e)).2.1, hy⟩
theorem low_spend {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 (lowSub f)) (w n : ℕ)
    (m : Option Bytes) (rs : List (Γ.Ready Fq[X])) (h : ∀ r ∈ rs, ∃ r₀, r = G.map (lowSub f).subtype r₀) :
    (spend Γ H pk t ((lowSub f).subtype ∘ s1) w n m rs).Low f := by
  induction n generalizing m rs with
  | zero => rw [spend_zero]; trivial
  | succ n ih =>
    by_cases he : rs = []
    · subst he; rw [spend_nil]; trivial
    · cases m with
      | none => rw [spend_none _ _ _ _ _ _ _ he]; exact fun m => ih _ _ h
      | some m =>
        rw [spend_some _ _ _ _ _ _ _ _ he]
        have hd := fun m => ih m (rs.drop (w + 1)) fun r hr => h r (List.mem_of_mem_drop hr)
        refine low_byShows (fun left hl => low_afterSet (hd _) (hd _) hl) _
          (wires_together (Q := fun _ => True) _ _ _ fun c hc => ?_) _
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
        obtain ⟨r₀, rfl⟩ := h r (List.mem_of_mem_take hr)
        rw [G.finish_map _ _ (lowSub f).subtype rfl]
        exact (wires_image _ _ _ (fun x => x.2) _).mono fun _ _ => trivial
theorem low_programIn {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (n : ℕ) (task : Task p) (s1 : Vec 5 Fq[X])
    (τ : ℕ → Fq[X]) (hs : ∀ i, Deg f (s1 i)) (hτ : ∀ x, Deg f (τ x)) : (programIn Γ H E n s1 τ task).Low f := by
  cases task with
  | keygen =>
    simp only [programIn]; split_ifs
    · rw [keygen_eq]
      have N := Main.natural (lowSub f) Fq[X] (lowSub f).subtype rfl
      have e : (fun i : Fin 11544 => τ (2944 + i)) = (lowSub f).subtype ∘ fun i : Fin 11544 => ⟨τ (2944 + i), hτ _⟩ := rfl
      rw [e, N.1]
      refine low_batch hτ (wires_image _ _ _ (fun x => x.2) _) ?_
      rintro _ ⟨_ | k, rfl⟩
      · trivial
      · have h2 := N.2.1 E k
        simp only [keyRest, Option.map, Option.elim]
        rw [h2]
        refine low_byShows (fun a _ => ?_) _ (wires_image _ _ _ (fun x => x.2) _) _
        exact fun i => (k.s1 i).2
    · trivial
  | sign name w B =>
    simp only [programIn]; split_ifs
    · rw [sign_eq]
      refine low_batch hτ (wires_together (Q := fun b => ∃ a, b = Option.map (G.map (lowSub f).subtype) a) _ _ _ fun c hc => ?_)
        fun left hl => low_spend G H _ _ (fun i => ⟨s1 i, hs i⟩) _ _ _ _ fun r hr => ?_
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
        have e : (fun i : Fin Γ.len => τ (2944 + Γ.len * b + i)) =
          (lowSub f).subtype ∘ fun i : Fin Γ.len => ⟨τ (2944 + Γ.len * b + i), hτ _⟩ := rfl
        rw [e, G.prepare_map _ _ (lowSub f).subtype rfl]
        exact wires_image _ _ _ (fun x => x.2) _
      · obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hr
        have := hl c hc
        cases c with
        | ask => simp at e
        | ret a =>
          obtain ⟨_ | a, rfl⟩ := this
          · simp at e
          · exact ⟨a, (Option.some.inj e).symm⟩
    · trivial
theorem natural : Natural := fun _ _ G H E n task =>
  ⟨fun _ _ _ _ _ _ φ s1 τ => programIn_map φ G H E n s1 τ task,
    fun _ s1 τ hs hτ => low_programIn G H E n task s1 τ hs hτ, fun _ _ φ c V => c.run_map φ V⟩

/-! ## Node, skeleton, clear program and sharing -/
variable {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
theorem program_eq (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (task : Task p) :
    program Γ H E n s1 τ task = programIn Γ H E n s1 τ task := by cases task <;> rfl
/-- The map that forgets all values. -/
def forget (S : Type) [CommRing S] [Algebra Fq S] : S →ₐ[Fq] PUnit where
  toFun _ := ⟨⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
include G in
/-- The skeleton is the image of the program on any values. -/
theorem skeleton_eq [CommRing S] [Algebra Fq S] (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p))
    (s1 : Vec 5 S) (τ : ℕ → S) (V : View p) :
    let c := (programIn Γ H E (size sid D) s1 τ sid.1).run V
    skeleton Γ H E sid (.dealt D h :: V) = (c.1.map fun _ => ⟨⟩, c.2) := by
  have := programIn_map (forget S) G H E (size sid D) s1 τ sid.1
  exact (congrArg (·.run V) this).trans (Plan.run_map _ _ _)
include G in
theorem skeleton_sharing (ω : Coins p) (sid : Sid p) (V : View p) :
    skeleton Γ H E sid V = ((sharing Γ H E ω sid V).1.map fun _ => ⟨⟩, (sharing Γ H E ω sid V).2) := by
  match V with
  | .dealt D h :: V => exact skeleton_eq G H E sid D h _ _ V
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => rfl
include G in
theorem skeleton_node (ω : Coins p) (s : State p) (sid : Sid p) (j : Party p) (V : View p) :
    skeleton Γ H E sid V = ((node Γ H E ω s sid j V).1.map fun _ => ⟨⟩, (node Γ H E ω s sid j V).2) := by
  match V with
  | .dealt D h :: V => simp only [node, program_eq]; exact skeleton_eq G H E sid D h _ _ V
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => rfl
include G in
theorem skeleton_clear (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s1 : Vec 5 Fq)
    (V : View p) : skeleton Γ H E sid (.dealt D h :: V) =
      (((clear Γ H E ω sid D h s1).run V).1.map fun _ => ⟨⟩, ((clear Γ H E ω sid D h s1).run V).2) :=
  skeleton_eq G H E sid D h _ _ V
include G in
/-- The program on sharings, at a point. -/
theorem programIn_eval (n : ℕ) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (task : Task p) (x : Fq) :
    programIn Γ H E n (fun i => (s1 i).eval x) (fun y => (τ y).eval x) task = (programIn Γ H E n s1 τ task).map (eval x) := by
  have := programIn_map (aeval x : Fq[X] →ₐ[Fq] Fq) G H E n s1 τ task
  simp only [coe_aeval_eq_eval] at this
  exact this
include G in
theorem clear_run (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (V : View p) :
    (clear Γ H E ω sid D h fun i => (sid.1.keyPoly Γ H E ω i).eval 0).run V =
      ((sharing Γ H E ω sid (.dealt D h :: V)).1.map (eval 0), (sharing Γ H E ω sid (.dealt D h :: V)).2) :=
  (congrArg (·.run V) (programIn_eval G H E _ _ (tapePoly ω sid.2 D h) sid.1 0)).trans (Plan.run_map _ _ _)
end Gyre.Engine
