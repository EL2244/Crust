import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.CoordinatorOutBase
import Refine.MoulinMajorityFull.Proof.CoordinatorRoundForms
import Refine.MoulinMajorityFull.Proof.LandedIs
import Refine.MoulinMajorityFull.Proof.StreamHash
open Common MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {b : Board G}
open MoulinMajority.ByteBlame.Road (Fitted WordFits)
open MoulinMajority.Linking
namespace AtRunState'
theorem per_le (n m : ℕ) : ceilDiv n m ≤ n := by
  unfold ceilDiv
  rcases m with _ | m
  · simp
  · rcases n with _ | n
    · simp
    · exact Nat.div_le_of_le_mul (by simp; nlinarith)
theorem ks_of (P : Plan) (p : P.products ≤ 3900000) : P.k1 + P.k2 ≤ 4000 := by
  unfold Plan.k2 Plan.k1
  cases u : (List.range 17).argmin fun j => 2 ^ j + ceilDiv P.products (2 ^ j) with
  | none => simp at u
  | some a =>
    have := List.le_of_mem_argmin (a := 11) (by simp) u
    have : ceilDiv P.products (2 ^ 11) ≤ 1905 := by unfold ceilDiv; omega
    simp only [Option.getD_some]; omega
theorem attempts_le (h : Road.Batch t) : t.attempts ≤ 32 := by obtain ⟨ok, b⟩ := h; cases t <;> simp_all [Task.Ok, Task.attempts]
theorem ks_small (h : QuorumFits c t) : t.plan.k1 + t.plan.k2 ≤ 4000 := ks_of _ (by
  obtain ⟨ok, b⟩ := h.batch; cases t <;> simp_all [Task.plan, Task.Ok]; omega)
theorem pack_small (h : QuorumFits c t) (z : t.slots ≠ 0) : 2 ≤ t.slots ∧ t.slots ≤ 128 ∧ polysPerUnit t ≤ 128 ∧ attemptGroups t ≤ 32 ∧ polysPerVector t ≤ 45056 ∧
    (plan t).k1 + (plan t).k2 ≤ 4000 ∧ t.candidates ≤ 64 := by
  have K := attempts_le h.batch
  have few : t.parties.card ≤ 128 := by simpa [Task.partyList] using Out.few h
  have k : 2 ≤ t.slots ∧ t.slots ≤ 128 := by
    obtain ⟨ok, b⟩ := h.batch
    rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> simp_all [Task.Ok, Task.slots, Task.parties]
    omega
  have c' : polysPerUnit t ≤ 128 := by unfold polysPerUnit ceilDiv; exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have T : attemptGroups t ≤ 32 := (per_le _ _).trans K
  have B : polysPerVector t ≤ 45056 := by unfold polysPerVector; nlinarith
  refine ⟨k.1, k.2, c', T, B, ks_of _ (by show max _ _ ≤ _; omega), ?_⟩
  unfold Task.candidates Task.audits; rw [if_neg z]; omega
def Little (x : Form) : Prop := x.length ≤ 5 ∧ ∀ y ∈ x, y.2 < 2 ^ 22
def Slim (t : MoulinMajority.Task G) : MoulinMajority.Field G → Prop
  | .sum _ x | .list x | .toCoordinator _ x => Little x | .echo _ _ _ x more => Little (x ++ more) | .deal b => Little (dealForm t b)
  | .batched _ x => x.2 < 2 ^ 22 ∧ x.2 ≠ 0 | .word k | .image k | .clear k => k < 2 ^ 22 | _ => True
theorem slim_fields (h : QuorumFits c t) {l : Link G} (e : l.task = t) (a : l.attempts ≤ 32) (b : l.live ≤ 32) (d : l.taken ≤ 32) :
    l.fields.length ≤ 4 ∧ ∀ f ∈ l.fields, Slim t f := by
  have ks := ks_small h
  have g (n) : t.groups n ≤ n := per_le _ _
  have g1 := g 2816
  have g2 := g (1536 * l.attempts)
  unfold Link.fields
  rw [e]
  split_ifs with z
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim t f) ?_ (by simp)
    by_cases k0 : t.slots = 0
    swap
    · obtain ⟨k2, k1, -, T, -, ks', cd⟩ := pack_small h k0
      have K := attempts_le h.batch
      have cl : t.slots * openedIn t 11 < 2 ^ 22 := by
        have : openedIn t 11 = 244 * attemptGroups t := by simp [openedIn, Packed.ahead, zeroed]; omega
        rw [this]; nlinarith
      obtain ⟨-, u⟩ := h.batch
      revert cl cd ks' K k0
      rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, Task.slots, Task.attempts] at u ⊢
      intro K ks' cd cl
      simp only [Slim, Little]
      simp
      omega
    have df (b) : Little (dealForm t b) := by
      have p1 := per_le (t.plan.count t b).1 t.width
      have p2 := per_le (t.plan.count t b).2 t.width
      have : (t.plan.count t b).1 < 2 ^ 22 ∧ (t.plan.count t b).2 < 2 ^ 22 := by
        obtain ⟨ok, u⟩ := h.batch
        revert ks; cases t <;> cases b <;> simp_all [Task.plan, Task.Ok, Plan.count] <;> omega
      simp only [Little, dealForm]; simp; omega
    have K := attempts_le h.batch
    obtain ⟨-, u⟩ := h.batch
    revert ks g1 df K k0
    rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, checkRounds, Task.slots, Task.attempts] at u ⊢
    intro K g1 d0 d1 ks
    simp only [Slim, d0, d1]
    simp [Little]
    omega
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim t f) ?_ (by simp)
    simp [onlineRounds, Slim, Little]; omega
theorem entry_le {n kept fl f} (e : FieldIs t n kept fl f) (s : Slim t f) (np : ∀ m, f ≠ .packed m) : fl.entry.val.length ≤ 5 := by
  have u := e.2.2
  have v {l x} (h : VecsAre l x) : l.val.length = x.length := h.length_eq
  have o {l k} (h : OneOctets l k) : l.val.length = 1 := by obtain ⟨_, e, -⟩ := h; simp [e]
  cases f <;> dsimp only [Slim, Little] at u s <;>
    first | exact (np _ rfl).elim | exact u.elim | (rw [o u.2.1]; omega) | (rw [v u.2.1]; first | exact s.1 | simp) | (rw [v u.2.2.1]; first | exact s.1 | simp)
theorem fitted_of {l : Link G} (on : b.On l) {m} (h : ∀ j, (∃ d, b.parts l.task j d = some (m j)) ∨ j ∉ l.task.parties ∧ m j = []) : Fitted l m :=
  fun j => (h j).imp_left fun ⟨d, e⟩ => ⟨d, (on.parts j d).symm.trans e⟩
theorem fills_length {x : Form × ℕ} {y : Bytes} (h : Road.Fills x y) : y.length = x.1.size + x.2 := by
  obtain ⟨v, e, rfl, he⟩ := h; rw [List.length_append, Byte.pack_length, he]
theorem clear_fields {l : Link G} {e} (m : Field.clear e ∈ l.fields) :
    l.fields = [.packed 11, .clear e, .echo "held" l.task.partyList (holders l.task true)] ∧ e = l.task.slots * openedIn l.task 11 := by
  revert m; unfold Link.fields; split_ifs
  · refine Linking.Keep.mem_getD (P := fun F => Field.clear e ∈ F → F = [.packed 11, .clear e, .echo "held" l.task.partyList (holders l.task true)] ∧
      e = l.task.slots * openedIn l.task 11) ?_ (by simp)
    rcases l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, checkRounds, Task.slots]
    rintro rfl; exact ⟨rfl, rfl⟩
  · exact Linking.Keep.mem_getD (P := fun F => Field.clear e ∈ F → _) (by simp [onlineRounds]) (by simp)
def said (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) : Bytes :=
  if ∃ e, Field.clear e ∈ b.fields then MoulinMajority.pack [(false, t.slots * openedIn t 11)] (ofP fun x => b.read t m (x / t.slots) (x % t.slots)) else b.word
theorem common_said {l : Link G} (on : b.On l) (m) : b.common l.task m = (ByteBlame.formReply l m (said b l.task m)).common := by
  unfold said
  split_ifs with c
  · obtain ⟨e, u⟩ := c
    obtain ⟨F, rfl⟩ := clear_fields (on.fields ▸ u)
    simp only [Board.common, ByteBlame.formReply, on.fields, F, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons]; rfl
  · rw [Board.common, on.fields]
    exact List.flatMap_congr fun ⟨f, n⟩ u => by
      cases f <;> first | rfl | exact (c ⟨_, on.fields ▸ List.fst_mem_of_mem_zipIdx u⟩).elim
theorem said_fits {l : Link G} (on : b.On l) (wf : WordFits l b.word) (m) : WordFits l (said b l.task m) := by
  unfold said
  split_ifs with c
  · obtain ⟨e, u⟩ := c
    obtain ⟨F, rfl⟩ := clear_fields (on.fields ▸ u)
    refine ⟨by simp [F], by simp [F], fun n v => ?_⟩
    obtain rfl : n = l.task.slots * openedIn l.task 11 := (clear_fields v).2
    exact ⟨_, rfl⟩
  · exact wf
theorem said_plain (h : ∀ e, Field.clear e ∉ b.fields) (m) : said b t m = b.word := if_neg fun ⟨e, u⟩ => h e u
theorem common_fits (hb : Road.Batch t) (sd : b.Sound t) {c} (br : b.Brings t c) : CommonFits t b.fields c.common := by
  obtain ⟨-, -, l, rfl, on, wf, -⟩ := sd
  obtain ⟨m, hm, rfl⟩ := br
  have ft := fitted_of on hm
  have k := congrArg (List.map fun x => x.2.2.1.size + x.2.2.2) (Road.cs_keys' (l := l) (m := m) (word := said b l.task m))
  have fit := Road.cs_fit hb ft (said_fits on wf m)
  show _ = (b.common l.task m).length
  have e : (l.fields.zipIdx.flatMap (Road.csAt l m (said b l.task m))).map (fun y => y.2.length) =
      (l.fields.zipIdx.flatMap (Road.csAt l m (said b l.task m))).map fun y => y.1.2.2.1.size + y.1.2.2.2 :=
    List.map_congr_left fun y u => fills_length (fit y u)
  rw [common_said on, Road.common_eq, List.length_flatten, List.map_map, on.fields, formsSize_eq, sizes, ← cut_common_forms, List.map_map]
  rw [List.map_map] at k
  exact congrArg List.sum (k.trans e.symm)
theorem code_plain {F : List (MoulinMajority.Field G)} (h : ∀ e, Field.clear e ∉ F) : codeFields F = F :=
  List.filter_eq_self.2 fun f m => by cases f <;> first | rfl | exact (h _ m).elim
theorem common_fits_at (hb : Road.Batch t) (sd : b.Sound t) {c} (br : b.Brings t c) : CommonFitsAt t (codeFields b.fields) c.common := by
  have ft := common_fits hb sd br
  obtain ⟨-, -, l, rfl, on, -⟩ := sd
  by_cases u : ∃ e, Field.clear e ∈ b.fields
  · obtain ⟨e, u⟩ := u
    obtain ⟨F, rfl⟩ := clear_fields (on.fields ▸ u)
    rw [CommonFits, on.fields, F] at ft
    rw [CommonFitsAt, on.fields, F, ← ft]
    simp [codeFields, formsOf, commonAt, show Field.common l.task (.packed 11) = [] from rfl]
  · have n : Field.packed 11 ∉ b.fields := by
      rw [on.fields] at u ⊢
      revert u; unfold Link.fields; split_ifs
      · refine Linking.Keep.mem_getD (P := fun F => (¬ ∃ e, Field.clear e ∈ F) → Field.packed 11 ∉ F) ?_ (by simp)
        rcases l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, checkRounds]
      · exact Linking.Keep.mem_getD (P := fun F => (¬ ∃ e, Field.clear e ∈ F) → Field.packed 11 ∉ F) (by simp [onlineRounds]) (by simp)
    rw [code_plain fun e m => u ⟨e, m⟩]; exact ft.at n
theorem form_le {x : Form} (h : Little x) : x.size ≤ 2 ^ 28 := by
  have : ∀ y ∈ x.map (fun y => (y.2 * MoulinMajority.width y.1 + 7) / 8), y ≤ 2 ^ 25 := fun y m => by
    obtain ⟨z, u, rfl⟩ := List.mem_map.1 m
    have := h.2 z u
    have : z.2 * MoulinMajority.width z.1 ≤ 2 ^ 22 * 44 := Nat.mul_le_mul this.le (by unfold MoulinMajority.width; split_ifs <;> omega)
    omega
  have a := List.sum_le_card_nsmul _ _ this
  have := h.1
  simp only [List.length_map, smul_eq_mul] at a
  show (x.map _).sum ≤ _
  omega
theorem common_le (h : QuorumFits c t) (sd : b.Sound t) (by' : ∀ f ∈ b.fields, (f.senders t).length ≤ 128) : formsSize (formsOf (·.common t) b.fields) ≤ 2 ^ 40 := by
  obtain ⟨-, -, l, lt, on, -, a1, a2, a3, -⟩ := sd
  obtain ⟨s1, s2⟩ := slim_fields h lt a1 a2 a3
  have fo : ∀ f ∈ l.fields, Road.Formal t f := fun f m => lt ▸ Road.batch_plain (lt ▸ h.batch) m
  have few := Out.few h
  have one : ∀ f ∈ l.fields, formsSize (f.common t) ≤ 2 ^ 36 := fun f m => by
    have s := s2 f m; have o := fo f m
    have each : ∀ y ∈ sizes (f.common t), y ≤ 2 ^ 28 := by
      cases f <;> simp only [sizes, Field.common, List.map_map, List.mem_map, List.map_cons, List.map_nil, List.mem_singleton, List.not_mem_nil,
        Function.comp, forall_exists_index, and_imp, forall_eq, false_imp_iff, implies_true, or_false, List.mem_cons] <;> dsimp only [Slim] at s
      · rintro _ _ _ rfl; simp [Form.size]
      · have := form_le s; omega
      · rintro _ _ _ rfl; have := form_le s; simp only [Field.entry]; omega
      · rename_i x more
        rintro _ j _ rfl
        have := form_le s
        have := form_le (x := x) ⟨by have := s.1; simp at this; omega, fun y u => s.2 y (by simp [u])⟩
        simp only [Field.entry]; split_ifs <;> simp_all <;> omega
      · simp [Form.size]; omega
      · have := form_le (x := [(true, _)]) ⟨by simp, by simpa using s⟩; omega
      · have := form_le (x := [(false, _)]) ⟨by simp, by simpa using s⟩; omega
    have n := by' f (on.fields ▸ m)
    have := List.sum_le_card_nsmul _ _ each
    have := common_length_le t f
    simp only [sizes, List.length_map, smul_eq_mul] at *
    rw [formsSize_eq, sizes]; nlinarith
  rw [on.fields]
  have : ∀ F : List (MoulinMajority.Field G), (∀ f ∈ F, formsSize (f.common t) ≤ 2 ^ 36) → formsSize (formsOf (·.common t) F) ≤ F.length * 2 ^ 36 := by
    intro F u; induction F with
    | nil => simp [formsOf, formsSize]
    | cons f F ih =>
      rw [formsOf, List.flatMap_cons, formsSize_append]
      have := ih fun g m => u g (by simp [m]); have := u f (by simp); simp only [formsOf, List.length_cons] at *; omega
  have := this _ one; omega
end AtRunState'
end Refine.MoulinMajorityFull.Coordinator
