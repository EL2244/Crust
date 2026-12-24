import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsStep
/-! # The counts of the machines over the service, their gains, and the outer layer -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Gear G}

theorem via_twice {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog Q R α) (h : (x : Q) → Prog Q' R' (R x))
    (h' : (x : Q') → Prog Q'' R'' (R' x)) : (p.via h).via h' = p.via fun x => (h x).via h' := by
  induction p with
  | ret => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext ih))
variable {ω : Type} {fin : ω → Seats W → X Bool}
def seating (W : Gear G) : Start W × Seats W := ((([], ()), fun _ => none), ⟨⟨([], ()), []⟩, fun _ => {}⟩)
def sideways (p : X α) : Served G α := p.via fun z => .ask (.side z) .ret
theorem world_play (A) : (worldBy W fin).run A () = Hop.play (pure (seating W)) moving' (fun f s => sideways (fin f s)) A := by
  rw [← alone_aside (worldBy W fin).ν (Hop.play ..), alone, via_play]
  simp only [sideways, via_twice]; rfl
/-- Each desk is fit. -/
def Seats.Fit (K : Party G → Known G) (s : Seats W) : Prop := ∀ i, (s.desk i).Fit (K i) i
theorem Seats.Fit.step {K} {s : Seats W} (h : s.Fit K) {i l q} (hq : Desk.Fit (K i) i q) : Seats.Fit (W := W) K ⟨l, update s.desk i q⟩ := fun j => by
  by_cases v : j = i
  exacts [by subst v; simpa only [update_self] using hq, by simpa only [update_of_ne v] using h j]
theorem opening_fit (K) : (seating W).2.Fit K := fun _ => ⟨fun _ _ m => (by cases m), fun _ m => by cases m⟩
variable {w : Svc G → ℕ} {o a p d k t c s u e y z : ℕ} {f : Party G → Party G → ℕ}
theorem pay_side (h₀ : ∀ z, w (.side z) = 0) (q : X α) : Pay w (sideways q) 0 fun _ => True :=
  (Pay.free q).via fun z => .ask (Svc.side z) id (h₀ z).le fun _ => trivial
theorem pay_moving (hG : G.Fit) {n} (h₁ : ∀ i, w (.fall i) ≤ n) (h₂ : ∀ j, w (.pk j) ≤ n) (h : ∀ i, Prices (fun x => w (.wish i x)) (anyName G) True o a p d k t c s u e y z (f i))
    (l : ∀ i, price G o a p d k t c s u e y z (∑ j, f i j) + a ≤ n) (x r) (nx : ¬ Threshold.Move.isOracle x) (hr : r.Fit fun _ => anyName G) :
    Pay w (moving' (W := W) x r) n fun r => r.2.Fit fun _ => anyName G := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt i => exact pay_ite (fun _ => .ret hr) fun _ => .ask (Svc.fall i) _ (h₁ i) fun _ => hr
  | ideal c j => exact pay_ite (fun _ => .ask (Svc.pk j) _ (h₂ j) fun _ => hr) fun _ => .ret hr
  | step i run x =>
    exact pay_ite (fun v => Pay.map _ (((pay_desk_fit (h i) hG trivial (hr i) x).via fun y => .ask (Svc.wish i y) id le_rfl fun _ => trivial).mono (l i)
      fun y hy => hr.step hy)) fun _ => .ret hr
theorem world_calls (hG : G.Fit) (g : Svc G → Bool) (h₀ : ∀ x, ¬ (x matches .wish ..) → g x = false) {j}
    (h : ∀ i, Prices (fun x => (g (.wish i x)).toNat) (anyName G) True o a p d k t c s u e y z (f i)) (l : ∀ i, price G o a p d k t c s u e y z (∑ j, f i j) + a ≤ j)
    {A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (l' : j * M ≤ n) : Law.Calls g ((worldBy W fin).run A ()) n := by
  rw [world_play]
  refine Law.calls_mono (Pay.play (a := 0) (k := j) (j := 0) (q := 0) (o := Threshold.Move.isOracle) (Inv := (·.Fit fun _ => anyName G))
    (.ret (opening_fit _)) (fun m r hr => ?_) (fun _ _ _ => pay_side (by simp [h₀]) _) hM (.inl rfl)).calls (by omega)
  by_cases v : m.isOracle
  · rw [if_pos v]
    rcases m with ((m | m) | m) | _ | _ | _
    exacts [.ask _ _ (by simp [h₀]) fun _ => hr, .ask _ _ (by simp [h₀]) fun _ => hr, .ask _ _ (by simp [h₀]) fun _ => hr, (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact pay_moving hG (by simp [h₀]) (by simp [h₀]) h l m r v hr
theorem one_mate (i : Party G) (p : Party G × Party G) : ∑ j, (decide (pairOf i j = p)).toNat ≤ 1 := by
  rw [sum_congr rfl (g := fun j => if pairOf i j = p then 1 else 0) fun j _ => by split_ifs with v <;> simp [v], ← card_filter]
  refine card_le_one.2 fun a ha b hb => ?_
  have e := (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  simp only [pairOf, Prod.mk.injEq, Fin.ext_iff, Fin.coe_min, Fin.coe_max] at e ⊢
  omega
theorem world_tame (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Tame ((worldBy W fin).run A) M where
  wishes := world_calls (o := 0) (a := 1) (p := 1) (d := 1) (k := 1) (t := 1) (c := 1) (s := 1) (u := 1) (e := 1) (y := 1) (z := 1) (f := fun _ _ => 1) (j := 6 * G.n + 2 ^ 10) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM le_rfl
  checks := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 1) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) (j := G.n) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM (Nat.mul_comm ..).le
  closes := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 1) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) (j := 1) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM (by omega)
  dues := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 1) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) (j := 1) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM (by omega)
  expects := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 1) (y := 0) (z := 0) (f := fun _ _ => 0) (j := 128) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM le_rfl
  draws := world_calls (o := 0) (a := 0) (p := 0) (d := 1) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) (j := 2) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM le_rfl
  sends := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 1) (f := fun _ _ => 0) (j := 256) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM le_rfl
  cts := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 1) (z := 0) (f := fun _ _ => 0) (j := 1) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM (by omega)
  flows := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 1) (j := 2 * G.n) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM le_rfl
  pairs p := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun i j => (decide (pairOf i j = p)).toNat) (j := 2) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun i => by have := one_mate i p; unfold price rate; omega) hM le_rfl
  narrow := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) (j := 0) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | simp [*] | (constructor <;> intros <;> simp [*] <;> omega))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM (by omega)
  short := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) (j := 0) hG _ (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (simp; omega) | (constructor <;> intros <;> first | exact le_rfl | (simp; omega)))
    (fun _ => by rw [sum_flat]; unfold price rate; omega) hM (by omega)
theorem world_profile : (worldBy W fin).Profile Threshold.Move.isOracle Svc.marked id := fun m s u => by
  rcases m with ((m | m) | m) | _ | _ | _
  exacts [⟨.ask (.inl (.ora m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, ⟨.ask (.inl (.ask m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨.ask (.inl (.more m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u)]
/-- The machines pay n for a step or a fall. -/
theorem world_saves (hG : G.Fit) {w : Svc G ⊕ Empty → ℕ} {n} (h₀ : ∀ z, w (.inl (.side z)) = 0) (h₁ : ∀ i, w (.inl (.fall i)) ≤ n) (h₂ : ∀ j, w (.inl (.pk j)) ≤ n)
    (h : ∀ i, Prices (fun x => w (.inl (.wish i x))) (anyName G) True o a p d k t c s u e y z (f i)) (l : ∀ i, price G o a p d k t c s u e y z (∑ j, f i j) + a ≤ n) :
    Saves (worldBy W fin) Threshold.Move.isOracle w (fun s _ => s.Fit fun _ => anyName G) 0 n 0 :=
  ⟨fun _ => opening_fit _, fun x r _ nx hr => ((pay_moving (w := fun x => w (.inl x)) hG h₁ h₂ h l x r nx hr).via fun x => .ask (Sum.inl x) id le_rfl fun _ => trivial).owe
    (Nat.le_add_left ..) fun _ _ v _ => v, fun _ _ _ _ => ((Pay.free _).via fun z => .ask (Sum.inl (Svc.side z)) id (h₀ z).le fun _ => trivial).up (Nat.zero_le _), fun _ _ _ v _ => v⟩
theorem world_quiet (hG : G.Fit) : Saves (worldBy W fin) Threshold.Move.isOracle (fun x => (onBelow Svc.marked x).toNat) (fun s _ => s.Fit fun _ => anyName G) 0 0 0 :=
  world_saves (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := fun _ _ => 0) hG (fun _ => rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl)) fun _ => by simp [price, rate]
theorem world_gains (hG : G.Fit) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    v.Bounds Svc.marked ((worldBy W fin).run A) := by
  rw [← under_id v]
  exact (tools.passes _ _ _ _ _ _ _ _ (worldBy W fin) _ Svc.marked id world_profile).1 ⟨(seating W).2⟩ A v _ ((world_quiet hG).own hM (by simp)) hv
theorem world_marked (hG : G.Fit) {A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (hA : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) :
    Law.Calls Svc.marked ((worldBy W fin).run A ()) n := by
  refine (((world_quiet hG).run (j := 1) (fun x s u => ?_) hM (.inr hA) ()).up (by omega)).calls
  rcases x with ((m | m) | m) | _ | _ | _
  exacts [.ask _ _ le_rfl fun _ => rfl, .ask _ _ le_rfl fun _ => rfl, .ask _ _ le_rfl fun _ => rfl, (nomatch u), (nomatch u), (nomatch u)]

/-! ## The outer layer -/
/-- The calls of oracles behind each request of a process, at the weight j. -/
def wishFee (i : Party G) (j : ℕ) : Wish G → ℕ
  | .old _ x => (peers i x).length * (2 * j) + realFee j x | .cts _ | .context .. => j | .send .. => 3 * j | .flow .. | .wide .. => 5 * j
theorem pay_wished (j : ℕ) (i : Party G) (spare hedge) (x : Wish G) :
    Pay (Sum.elim (fun _ => j) fun _ => 0) (x.real i spare hedge) (wishFee i j x) fun _ => True := by
  have one (x : Spot G) : Pay (Sum.elim (fun _ => j) fun _ => 0) (point x) j fun _ => True := .ask (Sum.inl (Sum.inl (Sum.inr x))) id le_rfl fun _ => trivial
  have two (x : More G) : Pay (Sum.elim (fun _ => j) fun _ => 0) (more x) j fun _ => True := .ask (Sum.inl (Sum.inr x)) id le_rfl fun _ => trivial
  have no (x : Kem G) : Pay (Sum.elim (fun _ => j) fun _ => 0) (kem x) 0 fun _ => True := .ask (Sum.inr x) id le_rfl fun _ => trivial
  have key (k h) : Pay (Sum.elim (fun _ => j) fun _ => 0) (keyOf i spare k h) (2 * j) fun _ => True := by
    cases h
    exacts [.ret trivial, Pay.up (n := 0 + (j + (0 + (j + 0)))) ((no _).bind fun _ _ => (two _).bind fun _ _ => (no _).bind fun _ _ => (two _).bind fun _ _ => .ret trivial) (by omega)]
  have sec (s) : Pay (Sum.elim (fun _ => j) fun _ => 0) (secretOf i hedge s) (j + j) fun _ => True := (one _).bind fun _ _ => one _
  cases x with
  | old κ x => exact Pay.bind (.mapM _ fun _ _ => .map _ (key ..)) fun _ _ => (pay_real j i _ _ x).via fun
      | .inl z => .ask (Sum.inl (Sum.inl (Sum.inl z))) id le_rfl fun _ => trivial | .inr _ => .map _ (one _)
  | cts => exact one _
  | context => exact two _
  | send => exact Pay.up (n := j + j + (j + 0)) ((sec _).bind fun _ _ => (two _).bind fun _ _ => no _) (by simp only [wishFee]; omega)
  | flow => exact Pay.up (n := 2 * j + (j + (j + (j + 0)))) ((key ..).bind fun _ _ => (one _).bind fun _ _ => (one _).bind fun _ _ => (two _).bind fun _ _ => .ret trivial) (by simp only [wishFee]; omega)
  | wide => exact Pay.up (n := j + j + (j + (j + j))) ((sec _).bind fun _ _ => (one _).bind fun _ _ => (two _).bind fun _ _ => .map _ (two _)) (by simp only [wishFee]; omega)
/-- The weight of a step that runs again. -/
def again (G : Setup) (j : ℕ) : ℕ := (16 * G.n + 4816) * j
theorem pay_running (hG : G.Fit) (j : ℕ) (i : Party G) {s : Store G × Desk G} (hs : s.2.Fit (anyName G) i) (x) :
    Pay (fun _ => j) (running W i s x) (again G j) fun y => y.2.2.Fit (anyName G) i := by
  have few (S : Finset (Party G)) (l : #S ≤ 256) : (others S i).length * (2 * j) ≤ 256 * (2 * j) ∧ #S * j ≤ 256 * j :=
    ⟨Nat.mul_le_mul_right _ ((others_card ..).trans l), Nat.mul_le_mul_right _ l⟩
  have r : Prices (wishFee i j) (anyName G) True j j j (5 * j) (3 * j) (3 * j) (3 * j) (1281 * j) (768 * j) (3 * j) j (3 * j) fun _ => 5 * j := by
    refine ⟨fun _ => trivial, fun κ _ => ?_, fun _ _ _ _ S _ _ l _ => ?_, fun _ _ _ S _ l => ?_, fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl,
      fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => trivial⟩
    · constructor <;> intros <;> simp only [wishFee, realFee, peers, List.length_nil, List.length_singleton] <;>
        first | omega | (have := few _ (le_trans ‹_ ≤ 128› (by omega)); omega)
    all_goals have := few S l; simp only [wishFee, realFee, peers]; omega
  refine Pay.map _ ((((pay_desk_fit r hG trivial hs x).via (pay_wished j i _ _)).serve (fun z b => ?_) _).up ?_)
  · rcases z with z | _ | _
    exacts [.ask z _ le_rfl fun _ => trivial, .ret trivial, .ret trivial]
  · rw [sum_flat]; unfold price rate again; ring_nf; omega
theorem pay_redo (hG : G.Fit) {w : Threshold.Move (layered W) ⊕ Empty → ℕ} {j} (h : ∀ z, w (.inl (.oracle z)) ≤ j) (i s) (l : List (Command (types G Unit) ⊕ Order G)) :
    Pay w (redo W i s l) (l.length * again G j) fun d => d.2.Fit (anyName G) i := by
  induction l with
  | nil => exact .ret ⟨fun _ _ m => (by cases m), fun _ m => by cases m⟩
  | cons x l ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact Pay.bind ih fun d hd => .map _ ((pay_running hG j i hd x).via fun z => .ask (Sum.inl (Threshold.Move.oracle z)) id (h z) fun _ => trivial)
theorem replayer_saves (hG : G.Fit) {w : Threshold.Move (layered W) ⊕ Empty → ℕ} {j k} (h : ∀ z, w (.inl (.oracle z)) ≤ j) (h' : ∀ x, ¬ x.isOracle → w (.inl x) ≤ k) :
    Saves (replayer W α) Threshold.Move.isOracle w (fun s m => s.length * again G j ≤ m) 0 (k + again G j) 0 := by
  refine ⟨fun _ => by simp [replayer, Owe, pure], fun x s m u v => ?_, fun _ _ _ _ => trivial, fun _ _ _ => le_trans⟩
  have := h' _ u
  cases x with
  | oracle => exact (u rfl).elim
  | ideal => exact ⟨by omega, fun y => show List.length s * _ ≤ _ by omega⟩
  | step i run x =>
    refine ⟨by omega, fun y => ?_⟩
    cases y with
    | none => show List.length s * _ ≤ _; omega
    | some => show (List.length s + 1) * _ ≤ _; rw [Nat.succ_mul]; omega
  | corrupt i =>
    refine ⟨by omega, fun y => ?_⟩
    cases y with
    | none => show List.length s * _ ≤ _; omega
    | some y =>
      have e : (s.filter (·.1 = i)).length + (s.filter (·.1 ≠ i)).length = s.length := by
        simpa using (List.length_eq_length_filter_add (l := s) (·.1 = i)).symm
      rw [← e, Nat.add_mul] at v
      exact Owe.map _ ((pay_redo hG h i y.1 _).owe (by rw [List.length_map]; omega) fun _ _ _ l => by rw [List.length_map] at l; dsimp only; omega)
theorem replayer_oracle (x s) (u : Threshold.Move.isOracle x) : (replayer W α).host x s = .ask (.inl x) fun y => .ret (y, s) := by
  cases x <;> first | rfl | cases u
theorem replayer_profile : (replayer W α).Profile Threshold.Move.isOracle Threshold.Move.isOracle id := fun x s u =>
  ⟨.ask (.inl x) .ret, replayer_oracle x s u, fun _ => And.intro u ⟨le_rfl, fun _ => trivial⟩⟩
theorem again_le (G : Setup) (M : ℕ) : again G 1 * M ≤ inside G M := by unfold again inside; exact Nat.mul_le_mul (by omega) (by omega)
theorem replayer_passes (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under id (inside G M)).Bounds Threshold.Move.isOracle ((replayer W α).run A)) ∧
      Common.Sends Threshold.Move.isOracle ((replayer W α).run A) M ∧
      ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((replayer W α).run A i) (n + inside G M) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (replayer W α) _ _ _ replayer_profile
  have h := replayer_saves (W := W) (α := α) (w := fun x => (onBelow Threshold.Move.isOracle x).toNat) (j := 1) (k := 0) hG (fun _ => le_rfl)
    fun x u => show x.isOracle.toNat ≤ 0 by simpa using u
  have l := again_le G M
  exact ⟨fun v => p.1 ⟨[]⟩ A v _ (h.own hM (by simpa using l)), p.2.1 A _ ((replayer_saves (j := 0) (k := 1) hG (fun _ => le_rfl) fun _ _ => Bool.toNat_le _).own hM (by simp [again])),
    fun n hA i => ((h.run (j := 1) (fun x s u => replayer_oracle x s u ▸ .ask _ _ (Bool.toNat_le _) fun _ => rfl) hM (.inr hA) i).up (by rw [Nat.zero_add (again ..)]; omega)).calls⟩
/-- The machines around the outer layer make one marked call for each call of the adversary, beside those of the outer layer. -/
theorem served_calls (hG : G.Fit) {A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (hA : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) :
    Law.Calls Svc.marked ((worldBy W fin).run ((replayer W ω).run A) ()) (n + inside G M) :=
  world_marked hG (replayer_passes hG hM).2.1 ((replayer_passes hG hM).2.2 n hA)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
