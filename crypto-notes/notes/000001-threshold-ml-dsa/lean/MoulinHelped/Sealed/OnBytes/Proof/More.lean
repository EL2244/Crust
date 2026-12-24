import MoulinHelped.Sealed.OnBytes.Proof.Top
import MoulinHelped.Sealed.OnBytes.Proof.World
/-! # Few forks in the game, the answers of the reduction to calls, and the light forger -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sessions (types Room)
variable {G : Setup} {V α Q : Type} {R : Q → Type} {D : Form G V}

theorem Pay.support {w : Q → ℕ} {p : Prog Q R α} {n P} (h : Pay w p n P) (g) : ∀ a ∈ (fixed g p).support, P a := by
  induction p generalizing n with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, u, v⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b u) a v
  | ask x k ih => exact ih _ (h.2 _)
theorem Pay.both₀ {p : Prog Q R α} {P P' : α → Prop} (h : Pay (fun _ => 0) p 0 P) (h' : Pay (fun _ => 0) p 0 P') : Pay (fun _ => 0) p 0 fun a => P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem give_ok (hG : G.Ok) {q : Desk G V} {i} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit i) (l p x) :
    Pay (fun _ => 0) (q.give i D l p x) 0 fun y => ∀ z ∈ y.1.2, z.1.Ok ∧ z.1 matches .batch .. := by
  have h : Rates (G := G) i (fun _ => 0) 0 0 0 0 0 0 0 0 0 0 0 0 := by constructor <;> intros <;> exact le_rfl
  rw [Desk.give]; split
  swap; · exact .ret nofun
  rename_i b e
  refine Pay.bind (n := 0) (m := 0) ((pay_take h hG (hq _ _ e) ..).up (by simp [rate])) fun y hy => ?_
  rcases y with _ | ⟨y, b'⟩
  · exact .ret nofun
  refine .ret fun z m => ?_
  dsimp only at m; split_ifs at m <;> cases m
  exact ⟨(hy _ rfl).1.1, (hy _ rfl).1.2.2.1⟩
theorem desk_keeps (hG : G.Ok) {q : Desk G V} {i} (hq : ∀ p, ∀ a ∈ q.procs p, a.Fit i) (l x) : Pay (fun _ => 0) (q.step i D l x) 0 fun y =>
    (∀ p, ∀ a ∈ y.2.procs p, a.Fit i) ∧ ∀ z ∈ y.1.2, z.1.Ok ∧ z.1 matches .batch .. := by
  have h : Rates (G := G) i (fun _ => 0) 0 0 0 0 0 0 0 0 0 0 0 0 := by constructor <;> intros <;> exact le_rfl
  refine Pay.both₀ ((pay_desk_fit h hG hq x).mono (by simp [rate]) fun y u => u) ?_
  rcases x with x | ⟨p, t, z, parts⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, z⟩
  · cases x <;> exact .ret nofun
  · rw [Desk.step]; split_ifs
    exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => nofun), .ret nofun]
  · exact .ret nofun
  · exact give_ok hG hq ..
  · exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (give_ok hG hq ..) fun _ u => .ret u
/-- Only the parties of G.corrupt are corrupt, each process is fit, and each step under an identifier names a batch that passed its tests. -/
def Sound (c : Config (layered D)) : Prop := (∀ j, c.log.Corrupt j → j ∈ G.corrupt) ∧ (∀ i p, ∀ a ∈ (c.state i).2.procs p, a.Fit i) ∧
  ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ c.log.events → t.Ok ∧ t matches .batch ..
theorem sound_step (hG : G.Ok) (x) {c : Config (layered D)} (h : Sound c) : Pay (fun _ => 0) ((model D).answer x c) 0 fun y => Sound y.2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact .ret h
    have k (v) : Pay (fun _ => 0) ((layered D).step i run x v (c.state i)) 0 fun y => (∀ p, ∀ a ∈ y.2.2.procs p, a.Fit i) ∧ ∀ z ∈ y.1.1.2, z.1.Ok ∧ z.1 matches .batch .. :=
      Pay.via (w := fun _ => 0) (Pay.map _ ((desk_keeps (D := D) hG (h.2.1 i) _ x).via fun _ => Pay.free _)) fun _ => Pay.free _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j p a m => ?_, fun j r z w t rid n l m => (List.mem_cons.1 m).elim (fun e => ?_) (h.2.2 _ _ _ _ _ _ _ _)⟩
    · by_cases e : j = i
      · subst e; simp only [update_self] at m; exact u.1 p a m
      · exact h.2.1 j p a (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state ▸ m)
    · obtain ⟨y, l'⟩ := y; cases e; exact u.2 _ rfl
theorem corrupt_stays (x) {c : Config (layered D)} (h : ∀ j ∈ G.corrupt, c.log.Corrupt j) :
    Pay (fun _ => 0) ((model D).answer x c) 0 fun y => ∀ j ∈ G.corrupt, y.2.log.Corrupt j := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact .ret h
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun ⟨⟨y, s⟩, _⟩ _ => .ret
      fun j m => List.mem_cons_of_mem _ (h j m)
/-- A condition on the log may give way to another that follows from it on logs of the game. -/
theorem swap_le (hG : G.Ok) (win : Goal (layered D) α) {P P' : Log (layered D) → Prop}
    (h : ∀ c : Config (layered D), Sound c → (∀ j ∈ G.corrupt, c.log.Corrupt j) → P c.log → P' c.log) (A) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← win a g) ∧ P g.log)) A ≤
      (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← win a g) ∧ P' g.log)) A := by
  have := countable_oracle (G := G)
  rw [adv_eq', adv_eq']
  refine on_le _ (fun _ c c' => c = c' ∧ Sound c ∧ ∀ j ∈ G.corrupt, c.log.Corrupt j) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s, k⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (sound_step hG x s).support g y m, (corrupt_stays x k).support g y m⟩) (fun g f c c' ⟨u, s, k⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start D × Config (layered D) => Sound y.2 ∧ ∀ j ∈ G.corrupt, y.2.log.Corrupt j) (.map _ ?_) g y m
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
      .ret ⟨⟨fun j v => by obtain ⟨k, v, e⟩ := List.mem_map.1 v; cases e; exact Finset.mem_toList.1 v, fun _ _ _ v => (by cases v), fun _ _ _ _ _ _ _ _ v => by simp at v⟩,
        fun j v => List.mem_map.2 ⟨j, Finset.mem_toList.2 v, rfl⟩⟩
  · subst u
    simp only [_root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ P c.log
    · simp [v.1, v.2, h c s k v.2]
    · simp [v]
theorem few_eq (hG : G.Ok) (win : Goal (layered D) α) (A) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← win a g) ∧ FewForks D g.log ∧ Fed g.log)) A =
      (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← win a g) ∧ Budget g.log ∧ Fed g.log)) A :=
  le_antisymm (swap_le hG win (P := fun w => FewForks D w ∧ Fed w) (P' := fun w => Budget w ∧ Fed w) (fun _ s _ u => ⟨few_budget _ s.1 s.2.2 u.1, u.2⟩) A)
    (swap_le hG win (P := fun w => Budget w ∧ Fed w) (P' := fun w => FewForks D w ∧ Fed w) (fun _ s k u => ⟨budget_few hG _ k s.2.2 u.1, u.2⟩) A)
theorem borne : Borne := fun _ _ D level A hG => few_eq hG ((model D).unapproved level) A
theorem pointwise : Pointwise := fun G V D => ⟨fun x s u => let ⟨f, e, w⟩ := unlayer_profile (pick := forged D) x s u; ⟨f, Made.weigh_plain (w 1), e⟩, unlayer_profile (pick := forged D),
  fun n₀ M₀ S₀ M A hG room hM => unlayer_own (pick := forged D) (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) room.2.1 hM (by
    have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega)⟩
theorem light : Light := fun G _ _ κ _ ok => Forms.nma_same _ _ fun k => (Probed.light G false κ ok).1.1 _ k
end MoulinHelped.Sealed.OnBytes
