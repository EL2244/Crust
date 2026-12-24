import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundSlim
open Refine.MoulinMajorityFull.Coordinator.Out MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open _root_.Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {F : coordinator.Round} {M : Round G} {b : Board G}

theorem le_one_iff {x : U8} {n : ℕ} (hn : n ≤ 128) : [byte x] = MoulinMajority.le 1 n ↔ x.val = n := by
  simp only [MoulinMajority.le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.cons.injEq, and_true, Fin.ext_iff, byte_val,
    Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
theorem contains_spec (s : Slice U8) (x : U8) : core.slice.Slice.contains core.cmp.PartialEqU8 s x ⦃ r => r = decide (x ∈ s.val) ⦄ := by
  unfold core.slice.Slice.contains
  generalize s.val = l
  induction l with
  | nil => simp [List.anyM, pure]
  | cons a l ih =>
    by_cases e : x = a
    · simp [List.anyM, e, pure]
    · simpa [List.anyM, e] using ih
theorem blame_spec (h : QuorumFits c t) {p} (hp : At t p j) (d : Slice U8) (y : plan.Finding)
    (hy : y.cheaters.val.length + y.pairs.val.length < 2 ^ 16) : coordinator.blame c p d y ⦃ r => toldOf r = blame t j (bytes d.val) (toldOf y) ⦄ := by
  have big := Code.usize_big
  have named (own : U8) (ho : own.val = G.point j) (no : ∀ i ∈ t.partyList.erase j, bytes d.val ≠ MoulinMajority.le 1 (G.point i)) :
      (do let v ← alloc.vec.Vec.push y.cheaters own; ok { y with cheaters := v }) ⦃ r => toldOf r = blame t j (bytes d.val) (toldOf y) ⦄ := by
    step as ⟨v, hv⟩
    rw [blame, List.find?_eq_none.2 fun i m => by simpa using no i m]
    simp [toldOf, hv, nats, ho]
  unfold coordinator.blame
  step with Out.point h hp as ⟨own, ho⟩
  split
  · rename_i one
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (show d.val.length = 1 by scalar_tac)
    have fits (i) : bytes d.val = MoulinMajority.le 1 (G.point i) ↔ x.val = G.point i := by rw [hx]; exact le_one_iff (h.ok.1 i).2
    step as ⟨a, ha⟩
    obtain rfl : a = x := by simp [ha, hx]
    split
    · rename_i ne
      step as ⟨a', ha'⟩
      obtain rfl : a' = a := by simp [ha', hx]
      have old := h.is.old
      step with contains_spec as ⟨u, hu⟩
      split
      · rename_i inn
        have : a'.val ∈ t.partyList.map G.point := by
          rw [← old]; exact List.mem_map_of_mem (by simpa [inn] using hu)
        obtain ⟨i, hi, e⟩ := List.mem_map.1 this
        have ij : i ≠ j := by rintro rfl; simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at ne; omega
        have find : (t.partyList.erase j).find? (fun i => bytes d.val = MoulinMajority.le 1 (G.point i)) = some i := by
          have m : i ∈ t.partyList.erase j := (List.mem_erase_of_ne ij).2 hi
          cases u : (t.partyList.erase j).find? (fun i => bytes d.val = MoulinMajority.le 1 (G.point i)) with
          | none => exact absurd ((fits i).2 e.symm) (by simpa using List.find?_eq_none.1 u i m)
          | some k =>
            have := (fits k).1 (by simpa using List.find?_some u)
            rw [point_inj h (List.mem_of_mem_erase (List.mem_of_find?_eq_some u)) hi (by omega)]
        step as ⟨a'', ha''⟩
        obtain rfl : a'' = a' := by simp [ha'', hx]
        split <;> step as ⟨v, hv⟩ <;> rw [blame, find] <;> simp only [toldOf, hv, List.map_append, List.map_cons, List.map_nil] <;>
          congr 3 <;> scalar_tac
      · rename_i out
        refine named own ho fun i m e => out ?_
        have : a'.val ∈ c.old.val.map (·.val) := by rw [old, (fits i).1 e]; exact List.mem_map_of_mem (List.mem_of_mem_erase m)
        obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
        rw [hu]; simpa using (UScalar.eq_of_val_eq ez) ▸ hz
    · rename_i eq
      refine named own ho fun i m e => ?_
      have := (fits i).1 e
      have ij := point_inj h (List.mem_of_mem_erase m) (at_mem hp) (by simp only [bne_iff_ne, ne_eq, not_not] at eq; rw [← this, eq, ho])
      exact (olds_nodup.not_mem_erase (a := j)) (ij ▸ m)
  · rename_i ne
    refine named own ho fun i _ e => ne ?_
    have := congrArg List.length e
    simp only [bytes_length, MoulinMajority.le, List.length_map, List.length_range] at this; scalar_tac

def routeFor (w : wire.Name) (kept : Bool) : MoulinMajority.Field G → wire.Route
  | .nonces | .list _ => .Listed | .sum .. => .Summed | .echo .. => .Echo w | .ciphertexts .. => .Direct | .deal _ => .Dealt
  | .toCoordinator .. => if kept then .Kept else .Told | .octets _ => .Told | .word _ | .image _ => .Added | .batched .. => .Spread w
  | .packed m => if m = 2 then .Pack else .Give | .clear _ => .Give
theorem route_of (e : FieldIs t n kept fl f) : fl.route = ok (routeFor fl.name kept f) := by
  have := e.2.2
  rw [Out.route]
  cases f <;> cases kept <;> first | exact this.elim | (simp only [routeOf, routeFor, this.1]; split_ifs <;> rfl) | simp_all [routeOf, routeFor]
theorem told_spec (e : RoundAt c t F M) : F.told ⦃ r => r.map (·.val) = M.b.told ⦄ := by
  unfold Round.told Round.told_loop
  have l := e.fields.length_eq
  let P : MoulinMajority.Field G → Bool := fun | .octets _ => true | .toCoordinator .. => ¬ (M.b.logged ∧ M.b.n = 2) | _ => false
  refine scan_loop _ (fun k => ∀ x ∈ M.b.fields.take k, P x = false) _ _ _ (by simp) (by simp) (fun k it it' _ hk en I => ?_) fun it en I => ?_
  · simp only [Round.told_loop.body, en, bind_tc_ok]
    have hk : k.val < M.b.fields.length := by simpa [l] using hk
    step as ⟨x, hx⟩
    have s := (List.forall₂_iff_get.1 e.fields).2 k.val (by omega) hk
    simp only [List.get_eq_getElem] at s
    rw [hx, route_of s.is, bind_tc_ok]
    have yes (u : P M.b.fields[k.val] = true) : some k.val = M.b.told := by
      refine (List.findIdx?_eq_some_iff_getElem.2 ⟨hk, u, fun a ha => ?_⟩).symm
      simpa using I _ (List.mem_take_iff_getElem.2 ⟨a, by omega, rfl⟩)
    have no (u : P M.b.fields[k.val] = false) : ∀ x ∈ M.b.fields.take (k.val + 1), P x = false := fun y m => by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, List.mem_append] at m
      exact m.elim (I y) fun m => by simp_all
    have fo := s.formal
    revert yes no fo
    cases M.b.fields[k.val] <;> (try cases u : M.b.summed) <;> simp_all [P, Board.summed, routeFor, Formal] <;> split_ifs <;> simp_all
  · simp only [Round.told_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 (List.findIdx?_eq_none_iff.2 fun y m => I y (by simpa [l] using m)).symm

theorem form (h : QuorumFits c t) (z : t.slots = 0) : ∃ S key K, t = .batch S key ⟨K, 0, 0⟩ ∧ 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K := by
  obtain ⟨ok, b⟩ := h.batch
  rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> first | cases b | skip
  obtain rfl : k = 0 := z
  obtain ⟨a1, a2, a3, ⟨-, rfl⟩ | a⟩ := ok.2.2.2
  exacts [⟨S, key, K, rfl, a1, a2, a3⟩, by omega]
theorem attempts_le (h : QuorumFits c t) : t.attempts ≤ 32 := by
  obtain ⟨ok, b⟩ := h.batch
  rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> first | exact ok.2.2.2.2.1 | cases b
theorem formal_fields (h : QuorumFits c t) {l : Link G} (e : l.task = t) (z : t.slots ≠ 0 → l.attempts = 0) : ∀ f ∈ codeFields l.fields, Formal t f := by
  have d : t.dealers ⊆ t.partyList := Linking.Keep.dealers_sub
  have r := ByteBlame.Road.rounders_olds (t := t)
  have w : holders t true ⊆ t.partyList := signers_pre.subset
  suffices ∀ f ∈ l.fields, (∀ e, f ≠ .clear e) → Formal t f from fun f m => this f (List.mem_filter.1 m).1 (by rintro e rfl; simpa using (List.mem_filter.1 m).2)
  unfold Link.fields
  rw [e]
  by_cases k0 : t.slots = 0
  · have kp : t.partyList = holders t true := by rw [holders, if_pos rfl, signers_zero k0]; rfl
    split_ifs
    · refine Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, (∀ e, f ≠ .clear e) → Formal t f) ?_ (by simp)
      obtain ⟨S, key, K, rfl, -⟩ := form h k0
      simp [Task.rounds, checkRounds, Formal, d, r, ← kp, Task.slots]
    · exact Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, (∀ e, f ≠ .clear e) → Formal t f) (L := onlineRounds _ _ _ _) (by simp [onlineRounds, Formal, ← kp]) (by simp)
  rw [if_pos (z k0)]
  refine Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, (∀ e, f ≠ .clear e) → Formal t f) ?_ (by simp)
  obtain ⟨-, u⟩ := h.batch
  revert d r w k0
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, Task.slots] at u ⊢
  intro d r w
  simp [Formal, d, r, w, Task.slots]
theorem per_le (n m : ℕ) : ceilDiv n m ≤ n := by
  unfold ceilDiv
  rcases m with _ | m
  · simp
  · rcases n with _ | n
    · simp
    · exact Nat.div_le_of_le_mul (by simp; nlinarith)
theorem short_vecs {m l x} (h : VecsAre l x) (u : x.length ≤ m ∧ ∀ y ∈ x, y.2 < 2 ^ 22) : Short m l.val := by
  refine ⟨h.length_eq ▸ u.1, fun v m => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
  have := (List.forall₂_iff_get.1 h).2 k hk (h.length_eq ▸ hk)
  rw [List.get_eq_getElem] at this
  rw [this.1]; exact u.2 _ (List.get_mem ..)
theorem short_octets {l n} (h : OneOctets l n) (u : n < 2 ^ 22) : Short 5 l.val := by
  obtain ⟨v, e, o⟩ := h; rw [e]; exact ⟨by simp, by simpa [o.1] using u⟩
def Four : MoulinMajority.Field G → Prop | .sum _ x | .list x | .toCoordinator _ x => x.length ≤ 4 | _ => True
theorem stands_of (h : QuorumFits c t) (e : FieldIs t n kept fl f) (s : Sl.Slim t f) (o : Formal t f) (four : Four f) {cv} (tb : Tabled t cv fl f) :
    Stands t n kept fl f := by
  have K : t.attempts ≤ 32 := attempts_le h
  have ka : t.audits ≤ 32 := by unfold Task.audits; split_ifs <;> omega
  have kc : t.candidates = t.attempts + t.audits := rfl
  have le := olds_le h
  have oc (d) : octetsAt t n d < 2 ^ 22 := by
    have : t.dealers.length ≤ 128 := by
      obtain ⟨-, u⟩ := h.batch; cases t <;> simp_all [Task.dealers, Task.partyList]
    have : t.parties.card ≤ 128 := by rwa [Task.partyList, Finset.length_sort] at le
    unfold octetsAt; split_ifs <;> omega
  have u := e.2.2
  refine ⟨e, fun q => ?_, fun q add => ?_, o, fun w x a => by subst a; exact s.2, fun m a => by subst a; exact tb.1, fun a => ?_⟩
  rotate_right
  · have v {l x} (h : VecsAre l x) : l.val.length = x.length := h.length_eq
    have w {l k} (h : OneOctets l k) : l.val.length = 1 := by obtain ⟨_, e, -⟩ := h; simp [e]
    cases f <;> first | exact o.elim | exact tb.1.1 | exact (a _ _ _ _ _ rfl).elim | (rw [w u.2.1]; omega) | (rw [v u.2.1]; first | exact four | simp [dealForm]) | (rw [v u.2.2.1]; simp)
  all_goals cases f <;> dsimp only [Sl.Slim, Sl.Little] at u s
  all_goals first
    | exact o.elim
    | exact (q _ rfl).elim
    | exact short_vecs u.2.1 s
    | exact short_octets u.2.1 (by first | omega | exact oc _)
    | exact short_octets u.2.2 (oc _)
    | exact short_vecs u.2.2.1 s
    | exact short_vecs u.2.1 ⟨by simp, by simpa using s⟩
    | exact short_vecs u.2.2.1 ⟨by simp, by simpa using s.1⟩
    | exact short_vecs u.2.2.2.1 ⟨by have := s.1; simp at this; omega, fun y m => s.2 y (by simp [m])⟩
    | (rw [u.2.2]; first | exact short_vecs u.2.1 s | exact short_octets u.2.1 (by omega))
    | (rw [u.2.2.1]; exact short_vecs u.2.1 s)
    | (rw [u.2.2.2.1]; exact short_vecs u.2.2.1 ⟨by simp, by simpa using s.1⟩)
    | exact (add rfl).elim
theorem four_fields (l : Link G) : ∀ f ∈ l.fields, Four f := by
  unfold Link.fields
  split_ifs
  · refine Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, Four f) ?_ (by simp)
    rcases l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, checkRounds, Four]
  · exact Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, Four f) (by simp [onlineRounds, Four]) (by simp)
theorem sound_link (hb : b.Sound t) (sh : t.slots ≠ 0 → b.fields = t.rounds.getD b.n []) : ∃ l : Link G, l.task = t ∧ b.fields = l.fields ∧
    (t.slots ≠ 0 → l.attempts = 0) ∧ l.attempts ≤ 32 ∧ l.live ≤ 32 ∧ l.taken ≤ 32 := by
  by_cases z : t.slots = 0
  · obtain ⟨-, -, k, kt, on, w, a1, a2, a3⟩ := hb
    exact ⟨k, kt, on.fields, fun u => (u z).elim, a1, a2, a3.1⟩
  · obtain ⟨-, ⟨j, -⟩, -⟩ := hb
    exact ⟨bareLink t b.n j, rfl, sh z, fun _ => rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem sound_stands (h : QuorumFits c t) (hb : b.Sound t) (sh : t.slots ≠ 0 → b.fields = t.rounds.getD b.n []) {l : List wire.Field}
    (e : List.Forall₂ (FieldIs t b.n b.summed) l (codeFields b.fields)) (tb : List.Forall₂ (Tabled t b.covers) l (codeFields b.fields)) :
    List.Forall₂ (Stands t b.n b.summed) l (codeFields b.fields) ∧ b.fields.length ≤ 4 ∧ b.Worded t := by
  obtain ⟨k, kt, on, z, a1, a2, a3⟩ := sound_link hb sh
  have fo := formal_fields h kt z
  have f4 := four_fields k
  obtain ⟨s1, s2⟩ := Sl.slim_fields h kt a1 a2 a3
  rw [← on] at s1 s2 fo f4
  obtain ⟨-, -, k', kt', on', w, -, -, -, sums⟩ := hb
  refine ⟨?_, s1, by rw [on'.fields]; exact w.1, by rw [on'.fields]; exact w.2.1, fun u x => ?_, sums⟩
  swap
  · rw [on]
    unfold Link.fields
    split_ifs
    · refine Linking.Keep.mem_getD (P := fun F => Field.batched u x ∈ F → F = [.batched u x]) ?_ (by simp)
      rcases k.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp +contextual [Task.rounds, checkRounds]
    · exact Linking.Keep.mem_getD (P := fun F => Field.batched u x ∈ F → F = [.batched u x]) (by simp +contextual [onlineRounds]) (by simp)
  rw [List.forall₂_iff_get] at e tb ⊢
  exact ⟨e.1, fun k a d => have m := List.get_mem (codeFields b.fields) ⟨k, d⟩
    stands_of h (e.2 k a d) (s2 _ (List.mem_filter.1 m).1) (fo _ m) (f4 _ (List.mem_filter.1 m).1) (tb.2 k a d)⟩
end Refine.MoulinMajorityFull.Coordinator.Cf
