import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsNames
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsLeaf
/-! # Ciphertexts for each pair, and the calls of the solver against the KEM -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Linking.Fairly (Mon Obeys obeys_run)
open MoulinMajority.Adaptive.OnBytes.Linking.Solver (tally tally_of of_tally through_solver)
open MoulinMajority.Adaptive.OnBytes (RingCall)
variable {G : Setup} {α β : Type} {W : Gear G}

/-! ## Only the start of a key run makes ciphertexts -/
theorem placed_once (τ : Task G) (S : Finset (Party G)) : (placed τ S).Nodup :=
  List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun _ u _ v e => (mem_sdiff.1 ((mem_sort _).1 u)).2 (e ▸ (mem_inter.1 ((mem_sort _).1 v)).2)⟩
section
variable {w : Wish G → ℕ} (h : ∀ x, (x matches .send ..) = false → w x = 0) {i : Party G}
include h
theorem free_old (κ : Ring G) (q : Steps G β) : Pay w (old κ q) 0 fun _ => True :=
  (Pay.free q).via fun _ => pay_wish _ (h _ rfl).le
theorem free_needs (b : Seat G) (u) (q : Code G β) : Pay w (q.via (b.needs W i u)) 0 fun _ => True :=
  (Pay.free q).via fun x => by cases x <;> first | exact free_old h .. | exact pay_wish _ (h _ rfl).le
theorem free_elim {γ : Type} (s : Option γ) (κ : Ring G) (b : β) (q : γ → Steps G β) : Pay w (s.elim (pure b) fun y => old κ (q y)) 0 fun _ => True := by
  cases s; exacts [.ret trivial, free_old h ..]
theorem free_take (b : Seat G) (armed x) : Pay w (b.take W i armed x) 0 fun _ => True := by
  unfold Seat.take Seat.greet Seat.reply Seat.drop Seat.ends Seat.tags contextOf
  repeat' first
    | exact free_old h ..
    | exact free_needs h ..
    | exact free_elim h ..
    | exact .each (n := 0) fun _ => free_old h ..
    | exact Pay.ret trivial
    | exact pay_wish _ (h _ rfl).le
    | refine Pay.map _ ?_
    | refine Pay.bind (n := 0) (m := 0) (P := fun _ => True) ?_ fun _ _ => ?_
    | split
    | dsimp only
theorem free_give (q : Desk G) (p x) : Pay w (q.give W i p x) 0 fun _ => True := by
  rw [Desk.give]; split
  swap; · exact .ret trivial
  refine Pay.bind (n := 0) (m := 0) (free_take h ..) fun r _ => ?_
  rcases r with _ | ⟨_, _, _⟩ <;> exact .ret trivial
omit h in
theorem pay_once {f : Party G → Acts G β} {j : Party G} (l : List (Party G)) (d : l.Nodup) (u : ∀ k, Pay w (f k) (if k = j then 1 else 0) fun _ => True) :
    Pay w (l.mapM f) (if j ∈ l then 1 else 0) fun _ => True := by
  induction l with
  | nil => exact .ret trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    refine ((u a).bind fun _ _ => (ih d.of_cons).bind (m := 0) fun _ _ => .ret trivial).up ?_
    have := (List.nodup_cons.1 d).1
    by_cases e : a = j
    · subst e; simp [this]
    · simp [e, Ne.symm e]
theorem pay_sends {j : Party G} (h' : ∀ u t k, w (.send u t k) ≤ if k = j then 1 else 0) (q : Desk G) (x) {n}
    (l : ∀ p t u parts, x = .inr (.start p t u parts) → j ∈ mates i t → 1 ≤ n) : Pay w (q.step W i x) n fun _ => True := by
  rcases x with x | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, y⟩
  · cases x <;> exact .ret trivial
  · rw [Desk.step]; split
    swap; · exact .ret trivial
    refine pay_ite (fun m => ?_) fun _ => .ret trivial
    refine Pay.up (n := 0 + (0 + 0) + (0 + ((if j ∈ placed t (mates i t) then 1 else 0) + 0))) (Pay.bind (P := fun _ => True) (Pay.bind (pay_wish _ (h _ rfl).le) fun _ _ =>
      Pay.bind (pay_wish _ (h _ rfl).le) fun _ _ => .ret trivial) fun _ _ => pay_ite (fun _ => .ret trivial) fun _ => Pay.bind (pay_wish _ (h _ rfl).le) fun _ _ =>
      Pay.bind (pay_once _ (placed_once ..) fun k => pay_wish _ (h' ..)) fun _ _ => .ret trivial) ?_
    split_ifs with v
    exacts [l _ _ _ _ rfl (mem_placed.1 v), Nat.zero_le _]
  · exact .ret trivial
  · exact (free_give h ..).up (Nat.zero_le _)
  · rw [Desk.step]
    refine Pay.up (n := 0 + (0 + 0)) (Pay.bind (P := fun _ => True) ?_ fun _ _ => Pay.bind (free_give h ..) fun _ _ => .ret trivial) (Nat.zero_le _)
    cases q.procs p
    exacts [.ret trivial, pay_ite (fun _ => .map _ (free_old h ..)) fun _ => .ret trivial]
end
/-- A layer that pays for each marked message, and for nothing else. -/
theorem run_marked {I I' Q Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Common.Layer I R α I' R' α') {c : Q → Bool} {c' : Q' → Bool}
    (h₁ : ∀ i, Pay (fun x => (onBelow c' x).toNat) (L.first i) 0 fun _ => True) (h₂ : ∀ x s, Pay (fun x => (onBelow c' x).toNat) (L.host x s) (c x).toNat fun _ => True)
    (h₃ : ∀ a s, Pay (fun x => (onBelow c' x).toNat) (L.last a s) 0 fun _ => True) {A n} (hA : ∀ i, Law.Calls c (A i) n) (i) : Law.Calls c' (L.run A i) n :=
  ((Pay.aside L.ν ((h₁ i).bind fun y _ => (((Pay.ofCalls (w := fun x => (c x).toNat) (k := 1) (hA y.1) fun _ => by simp).serve h₂ _).bind fun r _ => h₃ r.1 r.2))).up (by omega)).calls
theorem replayer_marked (hG : G.Fit) {c : Threshold.Move (layered W) → Bool} (h : ∀ z, c (.oracle z) = false) {A n} (hA : ∀ i, Law.Calls c (A i) n) (i) :
    Law.Calls c ((replayer W α).run A i) n := by
  refine run_marked (replayer W α) (fun _ => .ret trivial) (fun x s => ?_) (fun _ _ => .ret trivial) hA i
  cases x with
  | corrupt j =>
    refine ⟨le_rfl, fun y => ?_⟩
    cases y
    exacts [trivial, .map _ ((pay_redo (j := 0) hG (fun z => show (c _).toNat ≤ 0 by simp [h]) ..).mono (by simp [again]) fun _ _ => trivial)]
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
variable {fin : α → Seats W → X Bool}
theorem world_paired (hG : G.Fit) {A M P r} (hA : Paced A M P r) : Paired ((worldBy W fin).run ((replayer W α).run A)) P r := fun i j => by
  have key (c : Threshold.Move (layered W) → Bool) (h : ∀ z, c (.oracle z) = false) (h' : ∀ run p t u l, j ∈ mates i t → c (.step i run (.inr (.start p t u l))) = true) {n}
      (hc : ∀ y, Law.Calls c (A y) n) : Law.Calls (fun | .wish a (.send _ _ b) => a = i ∧ b = j | _ => false) ((worldBy W fin).run ((replayer W α).run A) ()) n := by
    refine run_marked (worldBy W fin) (fun _ => .ret trivial) (fun x s => pay_alone ?_) (fun _ _ => (Pay.free _).via fun z => .ask (Sum.inl (Svc.side z)) id le_rfl fun _ => trivial)
      (replayer_marked hG h hc) ()
    rcases x with ((z | z) | z) | ⟨a, run, x⟩ | a | ⟨_, a⟩
    iterate 3 exact .ask _ _ (Nat.zero_le _) fun _ => trivial
    · refine pay_ite (fun _ => .map _ (Pay.via (w := fun y => (match y with | .send _ _ b => decide (a = i ∧ b = j) | _ => false).toNat) ?_
        fun y => .ask (Svc.wish a y) id (by cases y <;> exact le_rfl) fun _ => trivial)) fun _ => .ret trivial
      by_cases e : a = i
      · subst e
        exact pay_sends (j := j) (fun y v => by cases y <;> first | rfl | cases v) (fun _ _ k => by split_ifs with v <;> simp [v]) _ x fun p t u l e m => by rw [e, h' run p t u l m]; rfl
      · exact (pay_less (Pay.free _) fun y => by cases y <;> simp [e]).up (Nat.zero_le _)
    · exact pay_ite (fun _ => .ret trivial) fun _ => .ask (Svc.fall a) _ (Nat.zero_le _) fun _ => trivial
    · exact pay_ite (fun _ => .ask (Svc.pk a) _ (Nat.zero_le _) fun _ => trivial) fun _ => .ret trivial
  split_ifs with v
  · exact key (keyStart i) (fun _ => rfl) (fun _ _ t _ _ m => by cases t <;> simp_all [keyStart, mates]) fun y => (hA.2 y).1 i
  · exact key (outside P) (fun _ => rfl) (fun _ _ t _ _ m => decide_eq_true ⟨j, m, v⟩) fun y => (hA.2 y).2

/-! ## The solver -/
theorem pay_answering {Q : Type} {R : Q → Type} {w : Q → ℕ} {i : Party G} {κ ora pub rd key} (h₁ : ∀ z, Pay (R := R) w (ora z) 0 fun _ => True) (h₂ : ∀ x, Pay w (pub x) 0 fun _ => True)
    (h₃ : ∀ c, Pay w (rd c) 0 fun _ => True) (h₄ : ∀ j u, Pay w (key j u) 0 fun _ => True) (x) : Pay w (answering i κ ora pub rd key x) 0 fun _ => True := by
  have many {γ δ : Type} (l : List γ) {f : γ → Prog Q R δ} (h : ∀ j, Pay w (f j) 0 fun _ => True) : Pay w (l.mapM f) 0 fun _ => True :=
    (Pay.mapM l fun j _ => h j).mono (by simp) fun _ _ => trivial
  cases x with
  | ora => exact h₁ _
  | hash => exact h₂ (.hash _)
  | pub => exact .map _ (h₂ _)
  | nonce => exact h₃ (.nonce ..)
  | seeds => exact h₃ (.seeds ..)
  | runKey => exact h₄ _ (.run ..)
  | tag => exact h₄ _ (.echo ..)
  | check => exact .map _ (h₄ _ (.echo ..))
  | expects => exact .map _ (h₄ _ (.mark ..))
  | due => exact .map _ (many _ fun _ => h₄ _ (.mark ..))
  | close l v S last m =>
    refine Pay.bind (m := 0) (many _ fun _ => h₄ _ (.mark ..)) fun _ _ => Pay.bind (m := 0) (many _ fun _ => h₄ _ (.mark ..)) fun _ _ => ?_
    cases last
    exacts [Pay.bind (n := 0) (m := 0) (P := fun _ => True) (.ret trivial) fun _ _ => Pay.bind (m := 0) (h₂ (.cover ..)) fun _ _ => .ret trivial,
      Pay.bind (m := 0) (many _ fun _ => h₂ (.markHash ..)) fun _ _ => Pay.bind (m := 0) (h₂ (.cover ..)) fun _ _ => .ret trivial]
/-- The weight of a call of Encaps or Decaps. -/
abbrev toll (G : Setup) : RingCall G ⊕ (Cell G ⊕ Extra G) ⊕ Ora → ℕ := fun x => (onBelow Adaptive.OnBytes.Linking.Solver.keyed x).toNat
theorem obeys_pay {Q Z : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) α} {n k P} (h : Pay (fun x => (onBelow c x).toNat) p n P) (l : n ≤ k) :
    Obeys ((tally c).side V) k p fun a k' => P a ∧ k ≤ k' + n := by
  induction p generalizing n k with
  | ret => exact ⟨h, Nat.le_add_right ..⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih =>
    rcases x with x | x
    · have : (c x).toNat ≤ n := h.1
      exact ⟨this.trans l, fun r _ => (ih r (h.2 r) (Nat.sub_le_sub_right l _)).mono fun _ _ v => ⟨v.1, by have := v.2; simp only [Sum.elim_inl] at this; omega⟩⟩
    · exact ⟨trivial, fun r _ => ih r (h.2 r) l⟩
namespace Rung
variable (t : Rung G)
theorem toll_rd (c) : Pay (toll G) (rd c) 0 fun _ => True := .ask (Sum.inr (Sum.inl (Sum.inl c))) id le_rfl fun _ => trivial
theorem toll_rx (c) : Pay (toll G) (rx c) 0 fun _ => True := .ask (Sum.inr (Sum.inl (Sum.inr c))) id le_rfl fun _ => trivial
theorem toll_ora (z) : Pay (toll G) (ora z) 0 fun _ => True := .ask (Sum.inr (Sum.inr z)) id le_rfl fun _ => trivial
theorem toll_ringed (x) : Pay (toll G) (ringed x) (Adaptive.OnBytes.Linking.Solver.keyed x).toNat fun _ => True := .ask (Sum.inl x) id le_rfl fun _ => trivial
theorem toll_spare (R u) : Pay (toll G) (spare R u) 0 fun _ => True := by cases u <;> exact toll_rx _
theorem toll_ask (x) : Pay (toll G) (t.ask x) 0 fun _ => True := by
  refine vault_leaf (m := Rings G) _ (fun _ p => Pay (toll G) p 0 fun _ => True) (fun c _ => toll_rd c) x ?_
  split
  swap; · exact toll_rd (.base _)
  rename_i y u
  cases Vault.spare t.vault y
  exacts [toll_rd (.base _), by cases u <;> exact toll_rx _]
theorem toll_more (x) : Pay (toll G) (t.more x) 0 fun _ => True := by
  cases x with
  | half => exact toll_ringed (.ask ..)
  | coins y τ i j =>
    rw [more]; cases t.vault.draws.find? _
    · exact toll_rx (.base (.coins ..))
    dsimp only [Option.elim]; split
    · cases t.coins.lookup _
      exacts [toll_rx (.coins ..), .ret trivial]
    · exact toll_rx (.beside _ _ (.coins ..))
  | pad y => rw [more]; cases Vault.spare t.vault y <;> exact toll_rx _
  | _ => exact toll_rx (.base _)
theorem toll_under (i j o R u) : Pay (toll G) (t.under i j o R u) 0 fun _ => True := by
  cases o; exacts [toll_spare .., locked_leaf (a := t.ask) (fun _ p => Pay (toll G) p 0 fun _ => True) (fun _ _ => t.toll_ask _) ..]
theorem toll_padded (i j o R rid x) : Pay (toll G) (t.padded i j o R rid x) 0 fun _ => True := by cases o; exacts [toll_rx (.pad ..), t.toll_more (.pad ..)]
/-- Each name in use has its key, or its holder has fallen. -/
def Formed (l : List (Party G × Party G × Handle G)) : Prop := ∀ z ∈ l, z.1 ∈ t.vault.fallen ∨ (t.keys.lookup z).isSome
theorem toll_form {l} (f : t.Formed l) {i} (n : i ∉ t.vault.fallen) (j o) :
    Pay (toll G) (form i t (j, o)) (if ∀ x ∈ o, (i, j, x) ∈ l then 0 else 1) fun t' => t'.Formed (o.toList.map (i, j, ·) ++ l) := by
  cases o with
  | none => exact .ret f
  | some h =>
    simp only [form, Option.elim]
    refine pay_ite (fun v => .ret (List.forall_mem_cons.2 ⟨.inr v, f⟩)) fun v => ?_
    rw [if_neg fun u => v ((f _ (u h rfl)).resolve_left n)]
    refine Pay.bind (n := 0) (m := 1) (P := fun _ => True) ?_ fun _ _ => Pay.bind (n := 1) (m := 0) (toll_ringed (.theirs ..)) fun _ _ => .ret fun z m => ?_
    · cases (t.kept.lookup _).getD _
      exacts [toll_ringed (.mine ..), toll_ringed (.ask ..)]
    · simp only [List.lookup_append]
      rcases List.mem_cons.1 m with rfl | m
      exacts [.inr (by simp), (f z m).imp_right fun u => by simp [u]]
theorem form_known {l} (f : t.Formed l) {i} (n : i ∉ t.vault.fallen) (L : List (Party G × Option (Handle G))) (k : ∀ x ∈ L, ∀ h ∈ x.2, (i, x.1, h) ∈ l) :
    L.foldlM (form i) t = pure t := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨j, _ | h⟩ := x
    · exact ih fun x m => k x (.tail _ m)
    rw [List.foldlM_cons, form, Option.elim, if_pos ((f _ (k _ (.head _) h rfl)).resolve_left n)]
    exact ih fun x m => k x (.tail _ m)
theorem toll_answer (s : Trail G) (f : t.Formed s.names) (x) (o : s.Allows x) :
    ∃ n ≤ s.left, Pay (toll G) (answer W x t) n fun y => y.2.Formed (s.next x y.1).names ∧ (s.next x y.1).left + n = s.left := by
  rcases x with z | x | x | z | j | i | ⟨i, x⟩
  · exact ⟨0, Nat.zero_le _, .map _ ((toll_ora z).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
  · exact ⟨0, Nat.zero_le _, .map _ ((t.toll_ask x).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
  · exact ⟨0, Nat.zero_le _, .map _ ((t.toll_more x).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
  · exact ⟨0, Nat.zero_le _, .map _ ((toll_ora z).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
  · exact ⟨0, Nat.zero_le _, .ret ⟨f, rfl⟩⟩
  · refine ⟨0, Nat.zero_le _, pay_ite (fun _ => .ret ⟨f, rfl⟩) fun _ => Pay.bind (n := 0) (m := 0) (toll_ringed (.fall i)) fun _ _ =>
      Pay.bind (n := 0) (m := 0) (P := fun k => k.fallen = t.vault.fallen ++ [i]) ?_ fun k e => .ret ⟨fun z m => (f z m).imp_left fun u => e ▸ List.mem_append_left _ u, rfl⟩⟩
    exact Pay.up (n := _ * (0 + (0 + 0)) + 0) (Pay.bind (.mapM _ fun _ _ => (toll_rd _).bind fun _ _ => (toll_rd _).bind fun _ _ => .ret trivial) fun _ _ => .ret rfl) (by simp)
  rcases x with ⟨κ, x⟩ | c | ⟨u, τ, j⟩ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _
  · refine ⟨0, Nat.zero_le _, pay_ite (fun _ => .ret (by cases x <;> exact ⟨f, rfl⟩)) fun n => ?_⟩
    rw [wish, t.form_known f (fun u => n (.inl u)) _ (List.forall_mem_map.2 fun j m => o j m), LawfulMonad.pure_bind]
    exact Pay.bind (n := 0) (m := 0) (pay_answering toll_ora t.toll_ask toll_rd (fun _ => t.toll_under _ _ _ _) x) fun _ _ => .ret (by cases x <;> exact ⟨f, rfl⟩)
  · exact ⟨0, Nat.zero_le _, pay_ite (fun _ => .ret ⟨f, rfl⟩) fun _ => .map _ ((toll_rd _).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
  · have e : s.left - 1 + 1 = s.left := Nat.sub_add_cancel o.2.2
    refine ⟨1, o.2.2, pay_ite (fun _ => .ret ⟨f, e⟩) fun _ => ?_⟩
    rw [wish]; cases t.sends.lookup _
    exacts [pay_ite (fun _ => .map _ ((toll_rx _).mono (Nat.zero_le _) fun _ _ => ⟨f, e⟩)) fun _ => .map _ ((toll_ringed (.enc ..)).mono le_rfl fun y _ => by cases y <;> exact ⟨f, e⟩),
      .ret ⟨f, e⟩]
  · have e : (if ∀ x ∈ h, (i, j, x) ∈ s.names then s.left else s.left - 1) + (if ∀ x ∈ h, (i, j, x) ∈ s.names then 0 else 1) = s.left := by
      split_ifs with v
      · rfl
      · obtain ⟨x, m, v⟩ : ∃ x ∈ h, (i, j, x) ∉ s.names := by simpa using v
        exact Nat.sub_add_cancel ((o x m).2.2.1.resolve_left v)
    refine ⟨_, (Nat.le_add_left ..).trans e.le, pay_ite (fun n => .ret ⟨List.forall_mem_append.2 ⟨fun z m => .inl ?_, f⟩, e⟩) fun n => Pay.bind (m := 0) (t.toll_form f (fun u => n (.inl u)) j h) fun t' v =>
      Pay.bind (n := 0) (m := 0) (t'.toll_under ..) fun _ _ => Pay.bind (n := 0) (m := 0) (t'.toll_ask (.streams ..)) fun _ _ =>
      Pay.bind (n := 0) (m := 0) (t'.toll_padded ..) fun _ _ => .ret ⟨v, e⟩⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact n.resolve_right id
  · exact ⟨0, Nat.zero_le _, pay_ite (fun _ => .ret ⟨f, rfl⟩) fun _ => Pay.bind (n := 0) (m := 0) (toll_rd _) fun _ _ =>
      Pay.bind (n := 0) (m := 0) (toll_rx _) fun _ _ => .map _ ((toll_rx _).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
  · exact ⟨0, Nat.zero_le _, pay_ite (fun _ => .ret ⟨f, rfl⟩) fun _ => .map _ ((toll_rx _).mono le_rfl fun _ _ => ⟨f, rfl⟩)⟩
end Rung
theorem ringing_keyed {B : Caller (Svc.Ans (G := G))} {n} (h : Obeys trail ⟨[], [], [], [], n⟩ (B ()) fun _ _ => True) (pk) : Law.Calls Adaptive.OnBytes.Linking.Solver.keyed ((ringing W).run B pk) n := by
  refine of_tally (obeys_run (w := trail) (ringing W) (fun s c t => t.Formed s.names ∧ s.left ≤ c) (fun _ _ => ⟨fun _ m => (by cases m), le_rfl⟩) ?_
    (fun _ _ _ => trivial) fun _ => h)
  intro x (t : Rung G) s c ⟨f, l⟩ o
  obtain ⟨k, u, p⟩ := t.toll_answer (W := W) s f x o
  exact (obeys_pay p (u.trans l)).mono fun y c' v => ⟨trivial, v.1.1, by have := v.1.2; have := v.2; show (s.next x y.1).left ≤ _; omega⟩
theorem upper_run (A) : (upper W fin).run A = (ringing W).run ((worldBy W fin).run ((replayer W α).run A)) := by rw [upper, composes, composes]
theorem solver_counted : SolverCounted := fun _ _ _ _ _ _ _ _ p y hG hM =>
  through_solver _ p _ (fun pk => by rw [upper_run]; exact ringing_keyed (obeys_world hG (replayer_passes hG hM).2.1) pk) y
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
