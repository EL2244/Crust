import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Own
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CountsPairs
import MoulinMajority.Sealed.Adaptive.Proof.Eval
/-! # The shape of the code above the KEM -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed
open Classical Common Common.Threshold Finset Moulin.Proof
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {W : Gear G}

/-! ## Calls of oracles -/
/-- One call of a private oracle at most. -/
abbrev Single (p : Rings G β) : Prop := Law.Plain Sum.isRight p 1
theorem single_ask (s : Rung G) (x : Point G) : Single (s.ask x) := by
  unfold Rung.ask
  refine Vault.ask_ind (m := Rings G) s.vault (fun _ p => Single p) (fun c => ?_) x ⟨rfl, one_pos, fun _ => trivial⟩
  cases c <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem plain_queried {p : Rings G β} {n} (h : Law.Plain Sum.isRight p n) : Law.Plain queried p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact h
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩]
theorem single_more (s : Rung G) (x : More G) (h : ∀ k y, x ≠ .half k y) : Single (s.more x) := by
  cases x with
  | half => exact (h _ _ rfl).elim
  | coins y t i j =>
    rw [Rung.more]; cases List.find? _ _
    · exact ⟨rfl, one_pos, fun _ => trivial⟩
    dsimp only [Option.elim]; split
    · generalize s.coins.lookup _ = o; cases o
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
    · exact ⟨rfl, one_pos, fun _ => trivial⟩
  | _ => exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem ringing_pointwise : Law.Pointwise Svc.marked queried 1 (ringing W).host := by
  rintro (z | x | x | _ | _ | _ | _) s h <;> try cases h
  · exact ⟨Rung.ora z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · exact ⟨_, plain_queried (single_ask s x), rfl⟩
  · refine ⟨s.more x, ?_, rfl⟩
    by_cases e : ∃ k y, x = .half k y
    · obtain ⟨k, y, rfl⟩ := e; exact ⟨rfl, one_pos, fun _ => trivial⟩
    · exact plain_queried (single_more s x fun k y v => e ⟨k, y, v⟩)
variable {fin : α → Seats W → X Bool}
theorem upper_pointwise : Law.Pointwise Threshold.Move.isOracle queried 1 (upper W fin).host := by
  refine pointwise_comp (o' := Threshold.Move.isOracle) (fun x s h => ?_) (pointwise_comp (o' := Svc.marked) (fun x s h => ?_) ringing_pointwise)
  · cases x <;> first | exact ⟨.ask (.inl (.oracle _)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases h
  · rcases x with ((z | x) | x) | _ | _ | _ <;> try cases h
    exacts [⟨.ask (.inl (.ora z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨.ask (.inl (.ask x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨.ask (.inl (.more x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]

/-! ## Reads at messages -/
abbrev Reads (p : Rings G β) (n : ℕ) (P : β → Prop) : Prop := Pay (fun x => (tally true x).toNat) p n P
abbrev Quiet (p : Rings G β) : Prop := Reads p 0 fun _ => True
theorem plain_quiet {p : Rings G β} {n} (h : Law.Plain Sum.isRight p n) : Quiet p := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact h.elim
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨le_rfl, fun r => ih r (h.2.2 r)⟩]
theorem quiet_rd (c : Cell G) : Quiet (Rung.rd c) := ⟨le_rfl, fun _ => trivial⟩
theorem quiet_rx (c : Extra G) : Quiet (Rung.rx c) := ⟨le_rfl, fun _ => trivial⟩
theorem quiet_mapM {γ : Type} {f : γ → Rings G β} (l : List γ) (h : ∀ j, Quiet (f j)) : Quiet (l.mapM f) :=
  (Pay.mapM l fun j _ => h j).mono (Nat.mul_zero _).le fun _ _ => trivial
theorem quiet_under (s : Rung G) (i j o u) : Quiet (s.under i j o u) := by
  cases o
  · cases u <;> exact quiet_rx _
  · exact plain_quiet (single_ask s (.keyed _ u))
theorem quiet_answering (i : Party G) {pub : (x : Point G) → Rings G x.Ans} {key : Party G → (u : Keyed G) → Rings G u.Ans} (hp : ∀ x, Quiet (pub x))
    (hk : ∀ j u, Quiet (key j u)) (x : Want G) : Quiet (answering i Rung.ora pub Rung.rd key x) := by
  cases x with
  | ora z => exact ⟨le_rfl, fun _ => trivial⟩
  | nonce => exact quiet_rd _
  | seeds => exact quiet_rd _
  | hash => exact hp _
  | pub => exact hp _
  | runKey => exact hk ..
  | tag => exact hk ..
  | check => exact .map _ (hk ..)
  | expects => exact .map _ (hk ..)
  | due => exact .map _ (quiet_mapM _ fun _ => hk ..)
  | close l v S last m =>
    refine Pay.bind (m := 0) (quiet_mapM _ fun _ => hk ..) fun _ _ => Pay.bind (m := 0) (quiet_mapM _ fun _ => hk ..) fun due _ => ?_
    split
    exacts [Pay.bind (m := 0) (quiet_mapM _ fun _ => hp _) fun _ _ => Pay.bind (m := 0) (hp _) fun _ _ => .ret trivial,
      Pay.bind (n := 0) (m := 0) (.ret trivial) fun _ (_ : True) => Pay.bind (m := 0) (hp _) fun _ _ => .ret trivial]
/-- Each name of the list has its key, unless its holder has fallen. -/
def Made (s : Rung G) (n : List (Party G × Party G × Handle G)) : Prop := ∀ x ∈ n, x.1 ∈ s.vault.fallen ∨ (s.keys.lookup x).isSome
theorem form_again {i : Party G} {s : Rung G} (l : List (Party G × Option (Handle G))) (h : ∀ x ∈ l, ∀ y ∈ x.2, (s.keys.lookup (i, x.1, y)).isSome) :
    l.foldlM (Rung.form W i) s = pure s := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : Rung.form W i s x = pure s := by
      obtain ⟨j, _ | y⟩ := x
      exacts [rfl, if_pos (h _ (.head _) y rfl)]
    rw [List.foldlM_cons, e]; exact ih fun x m => h x (.tail _ m)
theorem form_reads {i j : Party G} {s : Rung G} {n} (h : Made s n) (o : Option (Handle G)) :
    Reads (Rung.form W i s (j, o)) (1 + 1) fun s => Made s (o.toList.map (i, j, ·) ++ n) := by
  cases o with
  | none => exact .ret h
  | some y =>
    dsimp only [Rung.form, Option.elim]; split_ifs with c
    · exact .ret fun x m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ c)) (h x)
    refine Pay.bind (P := fun _ => True) ?_ fun u _ => ⟨le_rfl, fun v x m => ?_⟩
    · cases Option.getD _ _ <;> exact ⟨le_rfl, fun _ => trivial⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact .inr (by simp [List.lookup_append])
      · exact (h x m).imp_right fun e => by simp [List.lookup_append, e]
/-- The names that a call uses, and those that it brings. -/
def Uses (n : List (Party G × Party G × Handle G)) : Svc G → Prop | .wish i (.old κ x) => ∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h) ∈ n | _ => True
def brings : Svc G → List (Party G × Party G × Handle G) | .wish i (.flow j h ..) => h.toList.map (i, j, ·) | _ => []
def isFlow (x : Svc G) : Bool := x matches .wish _ (.flow ..)
theorem answer_reads (x : Svc G) {s : Rung G} {n} (h : Made s n) (u : Uses n x) :
    Reads (Rung.answer W x s) (x.marked.toNat + 2 * (isFlow x).toNat) fun r => Made r.2 (brings x ++ n) := by
  rcases x with z | x | x | z | j | i | ⟨i, x⟩
  · exact ⟨Nat.zero_le _, fun _ => h⟩
  · exact .map _ ((plain_quiet (single_ask s x)).mono (Nat.zero_le _) fun _ _ => h)
  · refine .map _ ?_
    by_cases e : ∃ k y, x = .half k y
    · obtain ⟨k, y, rfl⟩ := e; exact ⟨le_rfl, fun _ => h⟩
    · exact (plain_quiet (single_more s x fun k y v => e ⟨k, y, v⟩)).mono (Nat.zero_le _) fun _ _ => h
  · exact ⟨le_rfl, fun _ => h⟩
  · exact h
  · rw [Rung.answer]; split_ifs
    · exact h
    refine Pay.up (n := 0) ⟨le_rfl, fun y => Pay.bind (p := s.vault.fell Rung.rd i) (n := 0) (m := 0) (P := fun k => k.fallen = s.vault.fallen ++ [i]) ?_
      fun k e x m => (h x m).imp_left fun v => ?_⟩ (Nat.zero_le _)
    · exact Pay.bind (m := 0) (quiet_mapM _ fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun _ _ => .ret rfl
    · exact e ▸ List.mem_append_left _ v
  rw [Rung.answer]; split_ifs with c
  · refine .ret fun y m => (List.mem_append.1 m).elim (fun m => .inl ?_) (h y)
    cases x <;> try cases m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact c.resolve_right id
  have up : i ∉ s.vault.fallen := fun v => c (.inl v)
  cases x with
  | old κ x =>
    rw [Rung.wish, form_again _ fun y m z v => ?_]
    · rw [pure_bind]
      refine Pay.bind (n := 0) (m := 0) (quiet_answering i (fun x => plain_quiet (single_ask s x)) (fun _ _ => quiet_under ..) x) fun _ _ => .ret ?_
      cases x <;> exact h
    · obtain ⟨j, m', rfl⟩ := List.mem_map.1 m
      exact (h _ (u j m' z v)).resolve_left up
  | cts => exact ⟨le_rfl, fun _ => h⟩
  | send v t j =>
    rw [Rung.wish]; generalize s.sends.lookup _ = o; cases o
    swap; · exact h
    dsimp only [Option.elim]; split_ifs
    exacts [⟨le_rfl, fun _ => h⟩, ⟨le_rfl, fun y => by cases y <;> exact h⟩]
  | flow j o rid out =>
    refine Pay.up (Pay.bind (m := 0) (form_reads h o) fun s' h' => Pay.bind (m := 0) (quiet_under ..) fun y _ => .map _ ?_) le_rfl
    split <;> exact (plain_quiet (single_ask ..)).mono le_rfl fun _ _ => h'
  | wide => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => h⟩⟩
theorem served_reads {p : Served G β} {l n a b} {s : Rung G} (o : Owned p l n) (ha : Law.Calls Svc.marked p a) (hb : Law.Calls isFlow p b) (h : Made s n) :
    Reads (p.serve (Rung.answer W) s) (a + 2 * b) fun _ => True := by
  induction p generalizing l n a b s with
  | ret => trivial
  | draw d k ih => exact fun c m => ih c (o c m) (ha c m) (hb c m) h
  | ask x k ih =>
    have v : Uses n x ∧ ∀ r, ∃ l', Owned (k r) l' (brings x ++ n) := by
      rcases x with _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _⟩ <;> first | exact ⟨trivial, fun r => ⟨_, o r⟩⟩ | exact ⟨o.1, fun r => ⟨_, o.2 r⟩⟩ | exact ⟨trivial, fun r => ⟨_, o.2 r⟩⟩
    refine (Pay.bind (p := Rung.answer W x s) (answer_reads x h v.1) fun r h' => ih r.1 (v.2 r.1).choose_spec (ha.2 r.1) (hb.2 r.1) h').up ?_
    have := ha.1; have := hb.1; omega
theorem full (x : Threshold.Move (layered W)) (h : x.isOracle) : ∃ p : PMF x.Reply, ∀ r, r ∈ p.support := by
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases h
  · exact ⟨z.law, by cases z <;> exact PMF.mem_support_uniformOfFintype⟩
  · refine ⟨x.law, ?_⟩
    cases x with
    | keyed k u => cases u <;> exact PMF.mem_support_uniformOfFintype
    | _ => exact PMF.mem_support_uniformOfFintype
  · exact ⟨x.law, by cases x <;> exact PMF.mem_support_uniformOfFintype⟩
theorem upper_tally {all A M n} (hM : Common.Sends Threshold.Move.isOracle A M) (h : ∀ B, Common.Sends Threshold.Move.isOracle B M →
    (∀ i, Law.Calls Threshold.Move.isOracle (B i) 0) → ∀ k pk, Law.Calls (tally all)
      (((worldBy W fin).run ((replayer W α).run B) ()).serve (Rung.answer W) { vault := { keys := k }, pk := pk }) n) :
    (upper W fin).Own Threshold.Move.isOracle (tally all) A n := by
  refine own_of_flat (ν := fun x h => (full x h).choose) (fun x h => (full x h).choose_spec) fun pk => ?_
  have : IsEmpty (replayer W α).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (worldBy W fin).Z := inferInstanceAs (IsEmpty Empty)
  rw [upper, code_comp, code_comp]
  refine reads_right (reads_right fun k _ => ?_)
  show Law.Calls _ (Prog.bind (Prog.serve _ _ _) _) _
  exact Law.calls_bind.2 (Law.spends_of_calls (h _ (fun i => flat_sends (hM i)) (fun i => flat_none _) k pk) le_rfl fun _ _ _ => trivial)
theorem upper_own (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : (upper W fin).Own Threshold.Move.isOracle kemRead A (own G M) := by
  refine tally_true ▸ upper_tally hM fun B hB none k pk => ?_
  have hB' := (replayer_passes (α := α) hG hB).2.1
  refine Law.calls_mono (served_reads (W := W) (world_owns hG hB') (served_calls hG hB none) (world_tame hG hB').flows nofun).calls ?_
  have : 2 * (2 * G.n * M) ≤ inside G M := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have : own G M = inside G M + inside G M := by unfold own inside; ring
  omega
theorem served_toll {p : Served G β} {s : Trail G} {t : Rung G} (o : MoulinMajority.Linking.Fairly.Obeys trail s p fun _ _ => True) (f : t.Formed s.names) :
    Pay (toll G) (p.serve (Rung.answer W) t) s.left fun _ => True := by
  induction p generalizing s t with
  | ret => trivial
  | draw d k ih => exact fun c m => ih c (o c m) f
  | ask x k ih =>
    obtain ⟨n, l, u⟩ := t.toll_answer (W := W) s f x o.1
    exact (Pay.bind (p := Rung.answer W x t) (m := s.left - n) u fun r v => (ih r.1 (o.2 r.1 trivial) v.1).up (Nat.eq_sub_of_add_eq v.2).le).up (by omega)
theorem upper_decaps (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : (upper W fin).Own Threshold.Move.isOracle (tally false) A (2 ^ 8 * M) :=
  upper_tally hM fun B hB _ k pk => Law.calls_iff.2 (OnBytes.Superposed.Lifting.spends_less (by rintro ((_ | _ | _ | _ | _) | _) <;> simp [tally, OnBytes.Linking.Solver.keyed])
    (Law.calls_iff.1 (served_toll (W := W) (obeys_world hG (replayer_passes (α := α) hG hB).2.1) nofun).calls) le_rfl fun _ _ _ _ _ => trivial)
end MoulinMajority.Adaptive.Sealed.Keys.Superposed
