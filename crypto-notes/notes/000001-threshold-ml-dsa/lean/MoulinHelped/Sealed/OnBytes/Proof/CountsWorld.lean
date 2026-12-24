import MoulinHelped.Sealed.OnBytes.Proof.CountsStep
/-! # The counts of the machines over the service, and their gains -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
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
  obtain ⟨y, -⟩ := (fixed (fun z => (Ora.law z).support_nonempty.some) (D.driver.serve Sessions.core GameState.init)).support_nonempty
  exact ⟨y.1.1⟩

/-- Corrupt parties stand in the log, and each process is fit. -/
def Seats.Fit (s : Seats D) : Prop := (∀ i ∈ G.corrupt, s.log.Corrupt i) ∧ ∀ i p, ∀ a ∈ (s.desk i).procs p, a.Fit i
variable {w : Svc G → ℕ} {o a p d k t c s u e f g : ℕ}
theorem world_pays (hG : G.Ok) (h₀ : ∀ z, w (.side z) = 0) (h₁ : ∀ p, w (.key p) = 0) (h₂ : ∀ i, w (.hedge i) = 0)
    (h : ∀ i ∉ G.corrupt, Rates i (fun x => w (.want i x)) o a p d k t c s u e f g) :
    Pay w (opening' D) 0 (fun y => y.2.Fit) ∧ (∀ x z, ¬ x.isOracle → z.Fit → Pay w (moving' (D := D) x z) (rate G o a p d k t c s u e f g + a) fun y => y.2.Fit) ∧
      ∀ {α} (q : X α), Pay w (aside' q) 0 fun _ => True := by
  have side {α} (q : X α) : Pay w (aside' q) 0 fun _ => True := (Pay.free q).via fun z => .ask _ id (h₀ z).le fun _ => trivial
  refine ⟨Pay.bind (m := 0) (side _) fun _ _ => Pay.up (n := _ * 0 + (G.n * 0 + 0)) (Pay.bind (.mapM _ fun q _ => .ask _ _ (h₁ q).le fun _ => trivial) fun _ _ =>
    Pay.bind (.each fun i => .ask _ id (h₂ i).le fun _ => trivial) fun _ _ => .ret ⟨fun i m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩, fun _ _ _ m => by cases m⟩)
    (by simp), fun x z nx hz => ?_, side⟩
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt => exact .ret hz
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [moving']; split_ifs with v
    swap; · exact .ret hz
    refine Pay.map _ (((pay_desk_fit (h i fun m => v.1 (hz.1 i m)) hG (hz.2 i) x).via fun y => .ask (Svc.want i y) id le_rfl fun _ => trivial).mono le_rfl
      fun y hy => ⟨fun j m => .tail _ (hz.1 j m), fun j q b m => ?_⟩)
    by_cases v : j = i
    · subst v; simp only [update_self] at m; exact hy q b m
    · simp only [update_of_ne v] at m; exact hz.2 j q b m
theorem world_calls {f' : ℕ} (hG : G.Ok) (f : Svc G → Bool) (h₀ : ∀ z, f (.side z) = false) (h₁ : ∀ p, f (.key p) = false) (h₂ : ∀ i, f (.hedge i) = false)
    (h₃ : ∀ z, f (.ora z) = false) (h₄ : ∀ x, f (.ask x) = false) (h : ∀ i ∉ G.corrupt, Rates i (fun x => (f (.want i x)).toNat) o a p d k t c s u e f' g)
    {A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (l : (rate G o a p d k t c s u e f' g + a) * M ≤ n) : Law.Calls f ((worldBy D fin).run A ()) n := by
  obtain ⟨x, y, z⟩ := world_pays (D := D) (w := fun x => (f x).toNat) hG (by simp [h₀]) (by simp [h₁]) (by simp [h₂]) h
  rw [world_play]
  refine Law.calls_mono (Pay.play (k := rate G o a p d k t c s u e f' g + a) (j := 0) (q := 0) (o := Threshold.Move.isOracle) x (fun m s hs => ?_) (fun _ _ _ => z _) hM (.inl rfl)).calls (by omega)
  by_cases v : m.isOracle
  · rw [if_pos v]
    rcases m with (m | m) | _ | _ | _
    exacts [.ask _ _ (by simp [h₃]) fun _ => hs, .ask _ _ (by simp [h₄]) fun _ => hs, (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact y m s v hs
theorem world_tame (hG : G.Ok) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Tame ((worldBy D fin).run A) M where
  wants := world_calls (o := 0) (a := 1) (p := 1) (d := 1) (k := 1) (t := 1) (c := 1) (s := 1) (u := 1) (e := 1) (f' := 1) (g := 1) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (Nat.mul_le_mul_right _ (by unfold rate; omega))
  checks := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 1) (s := 0) (u := 0) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate, Nat.mul_comm])
  closes := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 1) (u := 0) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  dues := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 1) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  expects := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 1) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  pads := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f' := 1) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  verdicts := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f' := 0) (g := 1) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  sized := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> first | exact le_rfl | (simp [*]; done) | (simp [*]; omega)) hM (by simp [rate])
  draws := world_calls (o := 0) (a := 0) (p := 0) (d := 1) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) hM (by simp [rate])
  narrow := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> simp [*]) hM (by simp [rate])
  short := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f' := 0) (g := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> first | exact le_rfl | (simp; omega)) hM (by simp [rate])
theorem under_id (v : Gains) : v.under id 0 = v := by simp [Gains.under]
theorem world_gains' (hG : G.Ok) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    v.Bounds Svc.marked ((worldBy D fin).run A) := by
  obtain ⟨x, y, z⟩ := world_pays (D := D) (w := fun x => x.marked.toNat) (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (f := 0) (g := 0) hG
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => by constructor <;> intros <;> exact le_rfl
  rw [← under_id v]
  refine (tools.passes _ _ _ _ _ _ _ _ (worldBy D fin) _ Svc.marked id fun m s u => ?_).1 ⟨⟨⟨([], (some_value D).some), []⟩, [], fun _ => {}⟩⟩ A v _
    ((Nat.zero_mul (M + 2)) ▸ ((tools.owns _ _ _ _ _ _ _ _ (worldBy D fin) _ _ A M hM).1 Seats.Fit 0 ⟨fun _ => (pay_alone x).spends le_rfl fun _ _ u _ => u,
      fun m s u hs => (pay_alone ((y m s u hs).up (by simp [rate]))).spends le_rfl fun _ _ u _ => u, fun f s _ => (pay_alone (z _)).calls⟩)) hv
  rcases m with (m | m) | _ | _ | _
  exacts [⟨.ask (.inl (.ora m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨.ask (.inl (.ask m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u)]
end MoulinHelped.Sealed.OnBytes
