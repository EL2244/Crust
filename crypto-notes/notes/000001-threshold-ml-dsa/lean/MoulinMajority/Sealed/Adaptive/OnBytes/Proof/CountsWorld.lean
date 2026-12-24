import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsStep
import Common.Hops.Proof.ToolsHold
/-! # The counts of the machines over the service, and their gains -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β Q : Type} {R : Q → Type} {D : Form G V}

theorem alone_aside (ν) (p : Prog Q R α) : aside ν (alone p) = p := by
  have : ∀ t, Prod.fst <$> (alone p).serve (Common.keeps ν) t = p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _
variable {fin : α → Seats D → X Bool} {pick : Pick D α β}
theorem world_play (A) : (worldBy D fin).run A () = Hop.play (opening' D) moving' (fun f s => aside' (fin f s)) A := by
  rw [← alone_aside (worldBy D fin).ν (Hop.play ..), alone, via_play]; rfl
theorem books_play (A) : (booksBy D pick).run A () = Hop.play (first D) front (lastBy pick) A := by
  rw [← alone_aside (booksBy D pick).ν (Hop.play ..), alone, via_play]; rfl
theorem pay_alone {c : Q → Bool} {p : Prog Q R α} {n P} (h : Pay (fun x => (c x).toNat) p n P) :
    Pay (fun x => (onBelow (Z := Empty) c x).toNat) (alone p) n P := h.via fun x => .ask (Sum.inl x) id le_rfl fun _ => trivial
theorem some_value (D : Form G V) : Nonempty V := by
  obtain ⟨y, -⟩ := (fixed (fun z => (Ora.law z).support_nonempty.some) (D.driver.serve Stand.answer .init)).support_nonempty
  exact ⟨y.1.1⟩

/-- Each process is fit. -/
def Seats.Fit (s : Seats D) : Prop := ∀ i p, ∀ a ∈ (s.desk i).procs p, a.Fit
variable {w : Svc G → ℕ} {o a p d k t c s u e : ℕ}
theorem world_pays (hG : G.Fit) (h₀ : ∀ z, w (.side z) = 0) (h₁ : ∀ i, w (.fall i) = 0) (h : ∀ i, Rates (fun x => w (.want i x)) o a p d k t c s u e) :
    Pay w (opening' D) 0 (fun y => y.2.Fit) ∧ (∀ x z, ¬ x.isOracle → z.Fit → Pay w (moving' (D := D) x z) (rate G o a p d k t c s u e + a) fun y => y.2.Fit) ∧
      ∀ {α} (q : X α), Pay w (aside' q) 0 fun _ => True := by
  have side {α} (q : X α) : Pay w (aside' q) 0 fun _ => True := (Pay.free q).via fun z => .ask _ id (h₀ z).le fun _ => trivial
  refine ⟨Pay.bind (m := 0) (side _) fun _ _ => Pay.up (n := _ * 0 + 0) (Pay.bind (.mapM _ fun q _ => .ask (Svc.fall q) _ (h₁ q).le fun _ => trivial) fun _ _ =>
    .ret fun _ _ _ m => by cases m) (by simp), fun x z nx hz => ?_, side⟩
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt i =>
    rw [moving']; split_ifs
    exacts [.ret hz, .ask (Svc.fall i) _ ((h₁ i).trans_le (Nat.zero_le _)) fun _ => hz]
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [moving']; split_ifs with v
    swap; · exact .ret hz
    refine Pay.map _ (((pay_desk_fit (h i) hG (hz i) x).via fun y => .ask (Svc.want i y) id le_rfl fun _ => trivial).mono le_rfl fun y hy j q b m => ?_)
    by_cases v : j = i
    · subst v; simp only [update_self] at m; exact hy q b m
    · simp only [update_of_ne v] at m; exact hz j q b m
theorem world_calls (hG : G.Fit) (f : Svc G → Bool) (h₀ : ∀ z, f (.side z) = false) (h₁ : ∀ i, f (.fall i) = false)
    (h₃ : ∀ z, f (.ora z) = false) (h₄ : ∀ x, f (.ask x) = false) (h : ∀ i, Rates (fun x => (f (.want i x)).toNat) o a p d k t c s u e)
    {A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (l : (rate G o a p d k t c s u e + a) * M ≤ n) : Law.Calls f ((worldBy D fin).run A ()) n := by
  obtain ⟨x, y, z⟩ := world_pays (D := D) (w := fun x => (f x).toNat) hG (by simp [h₀]) (by simp [h₁]) h
  rw [world_play]
  refine Law.calls_mono (Pay.play (k := rate G o a p d k t c s u e + a) (j := 0) (q := 0) (o := Threshold.Move.isOracle) x (fun m s hs => ?_) (fun _ _ _ => z _) hM (.inl rfl)).calls (by omega)
  by_cases v : m.isOracle
  · rw [if_pos v]
    rcases m with (m | m) | _ | _ | _
    exacts [.ask _ _ (by simp [h₃]) fun _ => hs, .ask _ _ (by simp [h₄]) fun _ => hs, (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact y m s v hs
theorem world_tame (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Tame ((worldBy D fin).run A) M where
  wants := world_calls (o := 0) (a := 1) (p := 1) (d := 1) (k := 1) (t := 1) (c := 1) (s := 1) (u := 1) (e := 1) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> exact le_rfl) hM (Nat.mul_le_mul_right _ (by unfold rate; omega))
  checks := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 1) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate, Nat.mul_comm])
  closes := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 1) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  dues := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 1) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  expects := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 1) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  draws := world_calls (o := 0) (a := 0) (p := 0) (d := 1) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  narrow := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> simp [*]) hM (by simp [rate])
  short := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by constructor <;> intros <;> first | exact le_rfl | (simp; omega)) hM (by simp [rate])
theorem under_id (v : Gains) : v.under id 0 = v := by simp [Gains.under]
theorem world_gains' (hG : G.Fit) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    v.Bounds Svc.marked ((worldBy D fin).run A) := by
  obtain ⟨x, y, z⟩ := world_pays (D := D) (w := fun x => x.marked.toNat) (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) hG
    (fun _ => rfl) (fun _ => rfl) fun _ => by constructor <;> intros <;> exact le_rfl
  rw [← under_id v]
  refine (tools.passes _ _ _ _ _ _ _ _ (worldBy D fin) _ Svc.marked id fun m s u => ?_).1 ⟨⟨⟨([], (some_value D).some), []⟩, [], fun _ => {}⟩⟩ A v _
    ((Nat.zero_mul (M + 2)) ▸ ((tools.owns _ _ _ _ _ _ _ _ (worldBy D fin) _ _ A M hM).1 Seats.Fit 0 ⟨fun _ => (pay_alone x).spends le_rfl fun _ _ u _ => u,
      fun m s u hs => (pay_alone ((y m s u hs).up (by simp [rate]))).spends le_rfl fun _ _ u _ => u, fun f s _ => (pay_alone (z _)).calls⟩)) hv
  rcases m with (m | m) | _ | _ | _
  exacts [⟨.ask (.inl (.ora m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨.ask (.inl (.ask m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u)]

/-! ## The outer layer -/
/-- The calls of oracles behind each request of a process, at the weight j. -/
def realFee (j : ℕ) : Want G → ℕ
  | .nonce _ => 2 * j | .seeds .. => 3 * j | .close _ _ S .. => 3 * (#S * j) + j | .due _ S _ => #S * j | _ => j
theorem pay_real (j : ℕ) (i : Party G) (keys hedge) (x : Want G) : Pay (fun _ => j) (x.real i keys hedge) (realFee j x) fun _ => True := by
  have one (x : Point G) : Pay (fun _ => j) (at' x) j fun _ => True := .ask (Sum.inr x) id le_rfl fun _ => trivial
  cases x with
  | ora z => exact .ask (Sum.inl z) id le_rfl fun _ => trivial
  | nonce => exact Pay.up (n := j + j) (Pay.bind (one _) fun _ _ => one _) (by show j + j ≤ 2 * j; omega)
  | seeds => exact Pay.up (n := j + (j + j)) (Pay.bind (one _) fun _ _ => Pay.bind (one _) fun _ _ => one _) (by show j + (j + j) ≤ 3 * j; omega)
  | close l v S last m =>
    refine Pay.up (n := #S * j + (#S * j + (#S * j + (j + 0)))) (Pay.bind (.mapM' _ (others_card ..) fun _ _ => one _) fun _ _ =>
      Pay.bind (.mapM' _ (others_card ..) fun _ _ => one _) fun due _ => ?_) (by simp only [realFee]; omega)
    have tail (y give) : Pay (fun _ => j) (do pure (give, y, under (← at' (G := G) (.cover l (total due) v i)) (List.replicate 48 0 ++ m)) :
      Prog _ _ Closed) (j + 0) fun _ => True := Pay.bind (one _) fun _ _ => .ret trivial
    split
    exacts [Pay.bind (.mapM' _ (List.length_zip.trans_le ((min_le_left ..).trans (others_card ..))) fun _ _ => one _) fun _ _ => tail .., (tail ..).up (by omega)]
  | due v S => exact .map _ (Pay.mono (Pay.mapM' (n := j) (f := fun k => at' (.keyed (keys k) (.mark .view k i v))) _ (others_card S i) fun _ _ => one _) le_rfl fun _ _ => trivial)
  | check | expects => exact .map _ (one _)
  | _ => exact one _
/-- The weight of a step that runs again. -/
def again (G : Setup) (j : ℕ) : ℕ := (6 * G.n + 1995) * j
theorem pay_redo (hG : G.Fit) {w : Threshold.Move (layered D) ⊕ Empty → ℕ} {j} (h : ∀ z, w (.inl (.oracle z)) ≤ j) (i s) (l : List (Command (types G V) ⊕ Order G V)) :
    Pay w (redo D i s l) (l.length * again G j) fun d => ∀ p, ∀ a ∈ d.procs p, a.Fit := by
  induction l with
  | nil => exact .ret fun _ _ m => by cases m
  | cons x l ih =>
    have r : Rates (realFee (G := G) j) j j j (3 * j) j j j (385 * j) (128 * j) j := by
      constructor <;> intros <;> simp only [realFee] <;> first | omega | (have := Nat.mul_le_mul_right j ‹_ ≤ 128›; omega)
    refine (Pay.bind ih fun d hd => .map _ ((((pay_desk_fit r hG hd x).via (pay_real j i _ _)).via
      fun z => .ask (Sum.inl (Threshold.Move.oracle z)) id (h z) fun _ => trivial).mono le_rfl fun y v => v)).up ?_
    rw [List.length_cons, Nat.succ_mul]; unfold rate again; ring_nf; omega
theorem replayer_saves (hG : G.Fit) {w : Threshold.Move (layered D) ⊕ Empty → ℕ} {j k} (h : ∀ z, w (.inl (.oracle z)) ≤ j) (h' : ∀ x, ¬ x.isOracle → w (.inl x) ≤ k) :
    Saves (replayer D α) Threshold.Move.isOracle w (fun s m => s.length * again G j ≤ m) 0 (k + again G j) 0 := by
  refine ⟨fun _ => by simp [replayer, Owe, pure], fun x s m u v => ?_, fun _ _ _ _ => trivial, fun _ _ _ => le_trans⟩
  cases x with
  | oracle => exact (u rfl).elim
  | ideal _ x => exact x.elim
  | step i run x =>
    have := h' _ u
    refine ⟨by omega, fun y => ?_⟩
    cases y with
    | none => show List.length s * _ ≤ _; omega
    | some => show (List.length s + 1) * _ ≤ _; rw [Nat.succ_mul]; omega
  | corrupt i =>
    have := h' _ u
    refine ⟨by omega, fun y => ?_⟩
    cases y with
    | none => show List.length s * _ ≤ _; omega
    | some y =>
      have e : (s.filter (·.1 = i)).length + (s.filter (·.1 ≠ i)).length = s.length := by
        simpa using (List.length_eq_length_filter_add (l := s) (·.1 = i)).symm
      rw [← e, Nat.add_mul] at v
      exact Owe.map _ ((pay_redo hG h i y.1 _).owe (by rw [List.length_map]; omega) fun _ _ _ l => by rw [List.length_map] at l; dsimp only; omega)
theorem replayer_oracle (x s) (u : Threshold.Move.isOracle x) : (replayer D α).host x s = .ask (.inl x) fun y => .ret (y, s) := by
  cases x <;> first | rfl | cases u
theorem replayer_profile : (replayer D α).Profile Threshold.Move.isOracle Threshold.Move.isOracle id := fun x s u =>
  ⟨.ask (.inl x) .ret, replayer_oracle x s u, fun _ => And.intro u ⟨le_rfl, fun _ => trivial⟩⟩
theorem again_le (G : Setup) (M : ℕ) : again G 1 * M ≤ inside G M := by unfold again inside; exact Nat.mul_le_mul (by omega) (by omega)
theorem replayer_passes (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under id (inside G M)).Bounds Threshold.Move.isOracle ((replayer D α).run A)) ∧
      Common.Sends Threshold.Move.isOracle ((replayer D α).run A) M := by
  have p := tools.passes _ _ _ _ _ _ _ _ (replayer D α) _ _ _ replayer_profile
  exact ⟨fun v => p.1 ⟨[]⟩ A v _ ((replayer_saves (j := 1) (k := 0) hG (fun _ => le_rfl) fun x u => show x.isOracle.toNat ≤ 0 by simpa using u).own hM (by have := again_le G M; simpa using this)),
    p.2.1 A _ ((replayer_saves (j := 0) (k := 1) hG (fun _ => le_rfl) fun _ _ => Bool.toNat_le _).own hM (by simp [again]))⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
