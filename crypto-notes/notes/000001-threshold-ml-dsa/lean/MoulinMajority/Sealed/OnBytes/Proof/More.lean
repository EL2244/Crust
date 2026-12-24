import MoulinMajority.Sealed.OnBytes.Proof.Top
import MoulinMajority.Sealed.OnBytes.Proof.World
/-! # Few forks in the game, the answers of the reduction to calls, and the light forger -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types Room)
variable {G : Setup} {V α Q : Type} {R : Q → Type} {D : Form G V}

theorem Pay.support {w : Q → ℕ} {p : Prog Q R α} {n P} (h : Pay w p n P) (g) : ∀ a ∈ (fixed g p).support, P a := by
  induction p generalizing n with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, u, v⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b u) a v
  | ask x k ih => exact ih _ (h.2 _)
theorem Pay.both {p : Prog Q R α} {P P' : α → Prop} (h : Pay (fun _ => 0) p 0 P) (h' : Pay (fun _ => 0) p 0 P') : Pay (fun _ => 0) p 0 fun a => P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem give_ok (hG : G.Ok) {q : Desk G V} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit) (i l p x) : Pay (fun _ => 0) (q.give i D l p x) 0 fun y => ∀ z ∈ y.1.2, z.1.Ok := by
  have h : Rates (G := G) (fun _ => 0) 0 0 0 0 0 0 0 0 0 0 := by constructor <;> intros <;> exact le_rfl
  rw [Desk.give]; split
  swap; · exact .ret nofun
  rename_i b e
  refine Pay.bind (n := 0) (m := 0) ((pay_take h hG (hq _ _ e) ..).up (by simp [rate])) fun y hy => ?_
  rcases y with _ | ⟨y, b'⟩
  · exact .ret nofun
  refine .ret fun z m => ?_
  dsimp only at m; split_ifs at m <;> cases m
  exact (hy _ rfl).1.1
theorem desk_keeps (hG : G.Ok) {q : Desk G V} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit) (i l x) : Pay (fun _ => 0) (q.step i D l x) 0 fun y =>
    (∀ p, ∀ a ∈ y.2.procs p, a.Fit) ∧ ∀ z ∈ y.1.2, z.1.Ok := by
  have h : Rates (G := G) (fun _ => 0) 0 0 0 0 0 0 0 0 0 0 := by constructor <;> intros <;> exact le_rfl
  refine Pay.both ((pay_desk_fit h hG hq x).mono (by simp [rate]) fun y u => u) ?_
  rcases x with x | ⟨p, t, z, parts⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, z⟩
  · cases x <;> exact .ret nofun
  · rw [Desk.step]; split_ifs
    exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => nofun), .ret nofun]
  · exact .ret nofun
  · exact give_ok hG hq ..
  · exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (give_ok hG hq ..) fun _ u => .ret u
/-- Only the parties of G.corrupt are corrupt, each process is fit, and each step under an identifier names a task that passed its tests. -/
def Sound (c : Config (layered D)) : Prop := (∀ j, c.log.Corrupt j → j ∈ G.corrupt) ∧ (∀ i p, ∀ a ∈ (c.state i).2.procs p, a.Fit) ∧
  ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ c.log.events → t.Ok
theorem sound_step (hG : G.Ok) (x) {c : Config (layered D)} (h : Sound c) : Pay (fun _ => 0) ((model D).answer x c) 0 fun y => Sound y.2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact .ret h
    have k (v) : Pay (fun _ => 0) ((layered D).step i run x v (c.state i)) 0 fun y => (∀ p, ∀ a ∈ y.2.2.procs p, a.Fit) ∧ ∀ z ∈ y.1.1.2, z.1.Ok :=
      Pay.via (w := fun _ => 0) (Pay.map _ ((desk_keeps (D := D) hG (h.2.1 i) i _ x).via fun _ => Pay.free _)) fun _ => Pay.free _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j p a m => ?_, fun j r z w t rid n l m => (List.mem_cons.1 m).elim (fun e => ?_) (h.2.2 _ _ _ _ _ _ _ _)⟩
    · by_cases e : j = i
      · subst e; simp only [update_self] at m; exact u.1 p a m
      · exact h.2.1 j p a (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state ▸ m)
    · obtain ⟨y, l'⟩ := y; cases e; exact u.2 _ rfl
theorem borne : Borne := fun G V D e level A hG few => by
  have := countable_oracle (G := G)
  rw [adv_eq', show forgery D level A = _ from adv_eq' (goal D level) A]
  refine on_le _ (fun _ c c' => c = c' ∧ Sound c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (sound_step hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start D × Config (layered D) => Sound y.2) (.map _ ?_) g y m
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
      .ret ⟨fun j v => by obtain ⟨k, v, e⟩ := List.mem_map.1 v; cases e; exact mem_toList.1 v, fun _ _ _ v => (by cases v), fun _ _ _ _ _ _ _ _ v => by simp at v⟩
  · subst u
    simp only [goal, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ Forked D c.log e ∧ Fed c.log
    · have : Budget c.log := fewHits G V D _ e hG s.1 fun i run x y t rid n l m =>
        have ok := s.2.2 _ _ _ _ _ _ _ _ m
        ⟨ok, v.2.1 _ _ _ _ _ _ _ _ m, few _ (ok.2.1.mono ok.1)⟩
      simp [v.1, v.2.1, v.2.2, this]
    · simp [v]
theorem pointwise : Pointwise := fun G V D => ⟨fun x s u => let ⟨f, e, w⟩ := unlayer_profile (pick := forged D) x s u; ⟨f, Made.weigh_plain (w 1), e⟩, unlayer_profile (pick := forged D),
  fun n₀ M₀ S₀ M A hG room hM => unlayer_own (pick := forged D) (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) room.2.1 hM (by
    have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega)⟩
theorem light : Light := fun G _ _ κ _ ok => Forms.nma_same _ _ fun k => Forms.light.1 G κ _ k ok
end MoulinMajority.Sealed.OnBytes
