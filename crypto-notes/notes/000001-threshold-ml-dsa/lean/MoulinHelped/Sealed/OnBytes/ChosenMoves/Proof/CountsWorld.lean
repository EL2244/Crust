import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsStep
/-! # The counts of the machines over the service, the names that they use, and their gains -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Wire G}

variable {ω : Type} {fin : ω → Seats W → X Bool}
theorem world_play (A) : (worldBy W fin).run A () = Hop.play (opening' W) moving' (fun f s => (fin f s).via fun z => .ask (.side z) .ret) A := by
  rw [← alone_aside (worldBy W fin).ν (Hop.play ..), alone, via_play]; rfl
/-- Corrupt parties stand in the log, and each desk is fit. -/
def Seats.Fit (K : Party G → Party G → Option (Handle G) → Prop) (s : Seats W) : Prop := (∀ i, s.log.Corrupt i ↔ i ∈ G.corrupt) ∧ ∀ i, (s.desk i).Fit (K i) i
theorem Seats.Fit.step {K} {s : Seats W} (h : s.Fit K) {i run x y n q} (hq : Desk.Fit (K i) i q) : Seats.Fit K ⟨s.log.add (.step i run x y n), update s.desk i q⟩ :=
  ⟨fun j => ⟨fun m => (h.1 j).1 ((List.mem_cons.1 m).resolve_left nofun), fun m => .tail _ ((h.1 j).2 m)⟩, fun j => by
    by_cases v : j = i
    exacts [by subst v; simpa only [update_self] using hq, by simpa only [update_of_ne v] using h.2 j]⟩
variable {w : Svc G → ℕ} {o a p d k t c s u e y z f pd vd : ℕ}
theorem pay_opening {K} (h₁ : ∀ p, w (.key p) = 0) (h₂ : ∀ i, w (.hedge i) = 0) : Pay w (opening' W) 0 fun r => r.2.Fit K :=
  Pay.up (n := _ * 0 + (G.n * 0 + 0)) (Pay.bind (.mapM _ fun q _ => .ask _ _ (h₁ q).le fun _ => trivial) fun _ _ =>
    Pay.bind (.each fun i => .ask _ id (h₂ i).le fun _ => trivial) fun _ _ => .ret ⟨fun i => ⟨fun m => by
      obtain ⟨j, m, e⟩ := List.mem_map.1 m; cases e; exact mem_toList.1 m, fun m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩⟩,
      fun _ => ⟨fun _ _ m => (by cases m), fun _ m => by cases m⟩⟩) (by simp)
theorem pay_side (h₀ : ∀ z, w (.side z) = 0) (q : X α) : Pay w (q.via fun z => (.ask (.side z) .ret : Served G _)) 0 fun _ => True :=
  (Pay.free q).via fun z => .ask (Svc.side z) id (h₀ z).le fun _ => trivial
theorem pay_moving (hG : G.Ok) {n} (h : ∀ i ∉ G.corrupt, Prices i (fun x => w (.wish i x)) (fun _ _ => True) o a p d k t c s u e y z f pd vd)
    (h₃ : ∀ c x, (∀ i ∈ c, i ∈ G.corrupt) → w (.kem c x) ≤ n) (l : price G o a p d k t c s u e y z f pd vd + a ≤ n) (x r) (nx : ¬ Threshold.Move.isOracle x) (hr : r.Fit fun _ _ _ => True) :
    Pay w (moving' (W := W) x r) n fun r => r.2.Fit fun _ _ _ => True := by
  cases x with
  | oracle => exact (nx rfl).elim
  | corrupt => exact .ret hr
  | ideal c x => exact pay_ite (fun v => .ask (Svc.kem c x) _ (h₃ c x fun i m => (hr.1 i).1 (v i m)) fun _ => hr) fun _ => .ret hr
  | step i run x =>
    exact pay_ite (fun v => Pay.map _ (((pay_desk_fit (h i fun m => v.1 ((hr.1 i).2 m)) hG (hr.2 i) x).via fun y => .ask (Svc.wish i y) id le_rfl fun _ => trivial).mono l
      fun y hy => hr.step (hy (.inr fun _ _ => trivial)))) fun _ => .ret hr
theorem world_calls (hG : G.Ok) (g : Svc G → Bool) (h₀ : ∀ x, ¬ (x matches .wish .. | .kem ..) → g x = false) {j}
    (h : ∀ i ∉ G.corrupt, Prices i (fun x => (g (.wish i x)).toNat) (fun _ _ => True) o a p d k t c s u e y z f pd vd)
    (h₃ : ∀ c x, (∀ i ∈ c, i ∈ G.corrupt) → (g (.kem c x)).toNat ≤ j) (l : price G o a p d k t c s u e y z f pd vd + a ≤ j)
    {A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (l' : j * M ≤ n) : Law.Calls g ((worldBy W fin).run A ()) n := by
  rw [world_play]
  refine Law.calls_mono (Pay.play (k := j) (j := 0) (q := 0) (o := Threshold.Move.isOracle) (Inv := (·.Fit fun _ _ _ => True))
    (pay_opening (by simp [h₀]) (by simp [h₀])) (fun m r hr => ?_) (fun _ _ _ => pay_side (by simp [h₀]) _) hM (.inl rfl)).calls (by omega)
  by_cases v : m.isOracle
  · rw [if_pos v]
    rcases m with ((m | m) | m) | _ | _ | _
    exacts [.ask _ _ (by simp [h₀]) fun _ => hr, .ask _ _ (by simp [h₀]) fun _ => hr, .ask _ _ (by simp [h₀]) fun _ => hr, (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact pay_moving hG h h₃ l m r v hr
theorem world_tame (hG : G.Ok) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Tame ((worldBy W fin).run A) M where
  wishes := world_calls (o := 0) (a := 1) (p := 1) (d := 1) (k := 1) (t := 1) (c := 1) (s := 1) (u := 1) (e := 1) (y := 1) (z := 1) (f := 1) (pd := 1) (vd := 1) (j := 6 * G.n + 2 ^ 10) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM le_rfl
  checks := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 1) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := G.n) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM (Nat.mul_comm ..).le
  closes := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 1) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 1) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM (by omega)
  dues := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 1) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 1) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM (by omega)
  expects := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 1) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 128) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM le_rfl
  pads := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 1) (vd := 0) (j := 1) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM (by omega)
  verdicts := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 1) (j := 1) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM (by omega)
  sized := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 0) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> first | exact le_rfl | (simp [*]; done) | (simp [*]; omega)))
    (fun _ _ _ => le_rfl) (by unfold price rate; omega) hM (by omega)
  draws := world_calls (o := 0) (a := 0) (p := 0) (d := 1) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 2) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM le_rfl
  sends := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 1) (f := 0) (pd := 0) (vd := 0) (j := 256) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM le_rfl
  cts := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 1) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 1) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => Nat.zero_le _) (by unfold price rate; omega) hM (by omega)
  kems := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 1) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl))
    (fun _ _ _ => le_rfl) (by unfold price rate; omega) hM (by omega)
  narrow := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 0) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ _ => by constructor <;> intros <;> first | trivial | (simp [*]; done) | (constructor <;> intros <;> simp [*] <;> omega))
    (fun c _ v => by simpa using v) (by unfold price rate; omega) hM (by omega)
  short := world_calls (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) (j := 0) hG _
    (fun x n => by cases x <;> first | rfl | exact (n rfl).elim)
    (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (simp; omega) | (constructor <;> intros <;> first | exact le_rfl | (simp; omega)))
    (fun _ _ _ => le_rfl) (by unfold price rate; omega) hM (by omega)
theorem world_gains (hG : G.Ok) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    v.Bounds Svc.marked ((worldBy W fin).run A) := by
  rw [← under_id v]
  refine (tools.passes _ _ _ _ _ _ _ _ (worldBy W fin) _ Svc.marked id fun m s u => ?_).1 ⟨⟨⟨([], ()), []⟩, fun _ => {}⟩⟩ A v _
    (own_of (L := worldBy W fin) (a := 0) (k := 0) (z := 0) (Inv := fun r : Seats W => r.Fit fun _ _ _ => True) (fun _ => pay_alone (pay_opening (fun _ => rfl) fun _ => rfl))
      (fun m r u hr => pay_alone (pay_moving (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) (pd := 0) (vd := 0) hG
        (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl)) (fun _ _ _ => le_rfl)
        (by unfold price rate; omega) m r u hr)) (fun f s => pay_alone (pay_side (fun _ => rfl) _)) hM (by omega)) hv
  rcases m with ((m | m) | m) | _ | _ | _
  exacts [⟨.ask (.inl (.ora m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, ⟨.ask (.inl (.ask m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨.ask (.inl (.more m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u)]

/-! ## Names hold ciphertexts that their holders sent -/
abbrev Sent (G : Setup) := List (Party G × Party G × Ct)
def Sender (l : Sent G) (i j : Party G) (h : Option (Handle G)) : Prop := ∀ x ∈ h, j ≠ i ∧ (j ∈ G.corrupt ∨ (i, j, x.from i j) ∈ l)
/-- The call uses names that meet l. -/
def Svc.Keeps (l : Sent G) : Svc G → Prop
  | .wish i (.old κ x) => ∀ j ∈ peers i x, Sender l i j (κ j) | .wish i (.flow j h ..) => Sender l i j h | _ => True
def Svc.adds (l : Sent G) : (x : Svc G) → x.Ans → Sent G | .wish i (.send _ _ j), c => (i, j, c) :: l | _, _ => l
/-- Owned, with a condition on the result and the ciphertexts sent. -/
def Holds : Served G α → Sent G → (α → Sent G → Prop) → Prop
  | .ret a, l, U => U a l
  | .draw p k, l, U => ∀ b ∈ p.support, Holds (k b) l U
  | .ask x k, l, U => x.Keeps l ∧ ∀ r, Holds (k r) (x.adds l r) U
variable {l l' : Sent G} {U U' : α → Sent G → Prop}
theorem Holds.owned {p : Served G α} (h : Holds p l U) : Owned p l := by
  induction p generalizing l with
  | ret => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _ | _⟩ <;> first | exact fun r => ih r (h.2 r) | exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Holds.bind {p : Served G α} {g : α → Served G β} {U' : β → Sent G → Prop} (h : Holds p l U) (h' : ∀ a l, U a l → Holds (g a) l U') : Holds (p >>= g) l U' := by
  show Holds (p.bind g) _ _
  induction p generalizing l with
  | ret a => exact h' a l h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Holds.mono {p : Served G α} (h : Holds p l U) (u : ∀ a l, U a l → U' a l) : Holds p l U' := by
  induction p generalizing l with
  | ret a => exact u a l h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Sender.mono {i j : Party G} {h} (m : Sender l i j h) (s : l ⊆ l') : Sender l' i j h := fun x v => ⟨(m x v).1, (m x v).2.imp_right (s ·)⟩
theorem Svc.Keeps.mono {x : Svc G} (h : x.Keeps l) (s : l ⊆ l') : x.Keeps l' := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _ | _⟩ <;> first | trivial | exact Sender.mono h s | exact fun j m => Sender.mono (h j m) s
theorem sub_adds (x : Svc G) (r) : l ⊆ x.adds l r := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _ | _⟩ <;> first | exact List.Subset.refl _ | exact List.subset_cons_self ..
/-- The weight of a call that uses another name. -/
def strange (l : Sent G) (x : Svc G) : ℕ := if x.Keeps l then 0 else 1
theorem holds_of {p : Served G α} {P} (h : Pay (strange l) p 0 P) (s : l ⊆ l') : Holds p l' fun a l'' => P a ∧ l' ⊆ l'' := by
  induction p generalizing l' with
  | ret a => exact ⟨h, List.Subset.refl _⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih =>
    have : x.Keeps l := by_contra fun u => by have := h.1; rw [strange, if_neg u] at this; omega
    exact ⟨this.mono s, fun r => (ih r ((h.2 r).up (Nat.sub_le ..)) (List.Subset.trans s (sub_adds x r))).mono fun _ _ v => ⟨v.1, List.Subset.trans (sub_adds x r) v.2⟩⟩
theorem Desk.Fit.mono {i : Party G} {q : Desk G} (h : q.Fit (Sender l i) i) (s : l ⊆ l') : q.Fit (Sender l' i) i :=
  ⟨fun p a m => ⟨(h.1 p a m).1, fun j => ((h.1 p a m).2.1 j).mono s, fun j v n c x e => ((h.1 p a m).2.2 j v n c x e).mono s⟩, fun r m j => (h.2 r m j).mono s⟩
theorem Seats.Fit.mono {r : Seats W} (h : r.Fit (Sender l)) (s : l ⊆ l') : r.Fit (Sender l') := ⟨h.1, fun i => (h.2 i).mono s⟩
theorem strange_prices (i : Party G) : Prices i (fun x => strange l (.wish i x)) (Sender l i) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
  have k {x : Svc G} (h : x.Keeps l) : strange l x ≤ 0 := (if_pos h).le
  exact ⟨fun _ => nofun, fun κ h => by constructor <;> intros <;> exact k fun j _ => h j, fun κ h _ _ _ _ _ _ _ => k fun j _ => h j, fun κ h _ _ _ _ => k fun j _ => h j,
    fun _ => k trivial, fun _ _ _ => k trivial, fun _ _ _ _ _ h => k h, fun _ _ => k trivial, fun _ _ _ => k trivial, fun _ _ => k trivial⟩
theorem holds_sends (i : Party G) (x) (τ : Party G → Deal G) (L : List (Party G)) : ∀ l, Holds ((L.mapM fun j => wish (.send x (τ j) j)).via fun w => (.ask (.wish i w) .ret : Served G _)) l
    fun c l' => l ⊆ l' ∧ ∀ j ∈ L, (i, j, ((L.zip c).lookup j).getD 0) ∈ l' := by
  induction L with
  | nil => exact fun l => ⟨List.Subset.refl _, nofun⟩
  | cons j L ih =>
    intro l
    rw [List.mapM_cons]
    refine ⟨trivial, fun c => ?_⟩
    show Holds (Prog.via _ (L.mapM _ >>= fun cs => pure (c :: cs))) _ _
    rw [Hop.via_bind]
    refine (ih _).bind fun cs l' v => ⟨List.Subset.trans (List.subset_cons_self ..) v.1, fun j' m => ?_⟩
    rw [List.zip_cons_cons, List.lookup_cons]
    cases e : j' == j
    · exact v.2 j' ((List.mem_cons.1 m).resolve_left (by simpa using e))
    · cases eq_of_beq e; exact v.1 (.head _)
theorem not_mate {i j : Party G} {τ : Task G} (ht : τ.Ok) (hi : i ∈ everyone τ) (m : j ∈ mates i τ) : j ≠ i := by
  unfold mates at m; split at m
  · cases m
  · exact ne_of_mem_erase m
  · split_ifs at m with v
    exacts [ne_of_mem_erase m, fun e => v (e ▸ m)]
theorem holds_moving (hG : G.Ok) (x) {r : Seats W} (hr : r.Fit (Sender l)) : Holds (moving' x r) l fun y l' => y.2.Fit (Sender l') := by
  rcases x with ((m | m) | m) | ⟨i, run, x⟩ | _ | ⟨c, x⟩
  iterate 3 exact ⟨trivial, fun _ => hr⟩
  · rw [moving']; split_ifs
    swap; · exact hr
    rw [map_eq_pure_bind]
    by_cases st : ∀ p τ s q n, x ≠ .inr (.start p τ s q n)
    · refine (holds_of (l := l) (((pay_desk_fit (strange_prices i) hG (hr.2 i) x).via fun y => .ask (Svc.wish i y) id le_rfl fun _ => trivial).up
        (by simp [price, rate])) (List.Subset.refl _)).bind fun y l' v => (hr.mono v.2).step ((v.1 (.inl st)).mono v.2)
    obtain ⟨p, τ, s, q, about, rfl⟩ : ∃ p τ s q n, x = .inr (.start p τ s q n) := by simpa using st
    unfold Desk.step; dsimp only; split
    swap; · exact hr.step (hr.2 i)
    rename_i x hx
    by_cases m : (r.desk i).procs p = none ∧ τ.Ok ∧ i ∈ everyone τ
    swap; · rw [if_neg m]; exact hr.step (hr.2 i)
    rw [if_pos m, Hop.via_bind, LawfulMonad.bind_assoc]
    refine (holds_of (l := l) (((pay_admits (strange_prices i) τ about q).via fun y => .ask (Svc.wish i y) id le_rfl fun _ => trivial).up
      (by simp)) (List.Subset.refl _)).bind fun b l v => ?_
    replace hr := hr.mono v.2
    cases b
    · exact hr.step (hr.2 i)
    refine ⟨nofun, fun u => ?_⟩
    show Holds (Prog.via _ (List.mapM _ _ >>= _) >>= _) l _
    rw [Hop.via_bind, LawfulMonad.bind_assoc]
    refine (holds_sends i s (fun j => ⟨bare τ, q, W.keyIn (listing τ about j) j⟩) _ l).bind fun cs l' v => (hr.mono v.1).step ?_
    simpa using ((hr.2 i).mono v.1).put p (l := []) (fun a n => by
      cases n
      refine ⟨⟨m.2.1, nofun, fun v => ⟨v, nofun⟩⟩, fun j => ((hr.2 i).holds (fun _ => nofun) hx j).mono v.1, fun j n _ c y w z e => ⟨not_mate m.2.1 m.2.2 n, w.imp_right fun w => ?_⟩⟩
      cases e; subst w
      have := v.2 j (mem_placed.2 n)
      unfold Handle.from; split_ifs <;> exact this) nofun
  · exact hr
  · rw [moving']; split_ifs
    exacts [⟨trivial, fun _ => hr⟩, hr]
theorem world_named (hG : G.Ok) (A) : Named ((worldBy W fin).run A) := by
  unfold Named; rw [world_play]
  have k {x : Svc G} {l} (h : x.Keeps l) : strange l x = 0 := if_pos h
  refine Holds.owned (U := fun _ _ => True) ((holds_of (l := []) (pay_opening (K := Sender []) (fun _ => k trivial) fun _ => k trivial) (List.Subset.refl _)).bind fun y l v => ?_)
  refine Holds.bind (U := fun _ _ => True) ?_ fun r l _ => (holds_of (l := l) (pay_side (fun _ => k trivial) _) (List.Subset.refl _)).mono fun _ _ _ => trivial
  replace v := v.1.mono v.2
  generalize A y.1 = p; generalize y.2 = r at v
  induction p generalizing r l with
  | ret => trivial
  | draw d g ih => exact fun b _ => ih b l r v
  | ask x g ih => exact Holds.bind (p := moving' x r) (holds_moving hG x v) fun y l' v => ih y.1 l' y.2 v
end MoulinHelped.Sealed.OnBytes.ChosenMoves
