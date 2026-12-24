import Ml87.Glaze.Joined.Proof.Engine.HonestNet
-- A copy of `Glaze.Joined.Proof.Engine.HonestSeats` at the constants of ML-DSA-87.
/-! # The calls of honest members, and the pass -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Mode World Crs Got Sent Task Echo Outputs)
variable [Cap]
variable {Γ : Setting} {T : Finset (Party Γ.ρ)} {B : Order Γ} {r : ℕ} {s : Crs (setup Γ ∅)} {w w' : World (setup Γ ∅)} {cs : List (Moulin.Engine.Common (setup Γ ∅))}
  {st st' : Party Γ.ρ → Halted (setup Γ ∅)} {bad : Party Γ.ρ → Prop} {d : Desk Γ ∅} {sp : Spoken Γ} {o : List (Outputs (setup Γ ∅))} {id : Sid}

theorem order_task {C} (row : B.row < 256) (blocks : B.blocks < 2 ^ 16) (file : B.file = []) : order (task (C := C) T B) = B := by
  obtain ⟨b, ρ, name, f⟩ := B
  dsimp only at row blocks file
  subst file
  simp only [order, task, coded]
  generalize e : Nat.ofDigits 256 (List.ofFn fun i => (name i).val) = N
  refine congr (congr (congr (congrArg Order.mk (by omega)) (by omega)) (funext fun i => Fin.ext ?_)) rfl
  rw [Fin.val_ofNat, show (b + 2 ^ 16 * (ρ + 256 * N)) / 2 ^ 24 = N by omega, ← e, Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by norm_num) _ (by
    intro l hl; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl; exact (name j).2), List.drop_eq_getElem_cons (by simp), Nat.ofDigits_cons, List.getElem_ofFn]
  have := (name i).2
  simp only [Fin.eta]; omega
variable (T) in
/-- The shares that the members take at the step List. -/
def taken (w : World (setup Γ ∅)) (j : Party Γ.ρ) : ℕ → Quartet := w.runs[seatOf T j]?.elim 0 shares
theorem take_turns (ord : order (task (C := ∅) T B) = B) (lk : Lock T B w cs st) (tk : d.task id = some (task T B)) : ∀ (l : List (Party Γ.ρ)) (sp : Spoken Γ), l.Nodup →
    (∀ j ∈ l, j ∈ T ∧ d.seat (id, j) = some (seatOf T j) ∧ sp (id, j) = none) → ∃ sp', InTurn (fun i z z' => (some (taken T w i), z') ∈ ((engine Γ ∅ r).own bad i (.take id T B) z).support) l
      (s, d, sp, w, o) (s, d, sp', w, o) ∧ ∀ j, sp' (id, j) = if j ∈ l then some [] else sp (id, j)
  | [], sp, _, _ => ⟨sp, rfl, fun _ => rfl⟩
  | i :: l, sp, nd, h => by
    obtain ⟨hi, seat, free⟩ := h i (.head _)
    obtain ⟨a, ha, -⟩ := lk.seat i hi
    obtain ⟨sp', t, q⟩ := take_turns ord lk tk l (update sp (id, i) (some [])) (List.nodup_cons.1 nd).2 fun j hj =>
      ⟨(h j (.tail _ hj)).1, (h j (.tail _ hj)).2.1, (update_of_ne (by rintro ⟨⟩; exact (List.nodup_cons.1 nd).1 hj) ..).trans (h j (.tail _ hj)).2.2⟩
    refine ⟨sp', ⟨_, ?_, t⟩, fun j => ?_⟩
    · simp only [notMem_empty, if_false, tk, seat, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, ord, free, taken,
        show (task (C := ∅) T B).old = T from rfl, and_self, if_true]
      exact (PMF.mem_support_pure_iff ..).2 rfl
    · rw [q]; by_cases e : j = i
      · subst e; simp
      · simp [e]
theorem say_turns {x : Run Γ} {a : x.Ans} {pre : List (Run Γ)} (hx : ∀ i (sp : Spoken Γ) w c, d.seat (id, i) = some c → sp (id, i) = some pre → (engine Γ ∅ r).own bad i x (s, d, sp, w, o) =
      (play r s (feed c x) (w, o)).map fun y => (a, s, d, update sp (id, i) (some (pre ++ [x])), y.2)) : ∀ (l : List (Party Γ.ρ)) (sp : Spoken Γ) w w', l.Nodup →
    (∀ j ∈ l, d.seat (id, j) = some (seatOf T j) ∧ sp (id, j) = some pre) → InTurn (Turn T B r s cs st' ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ fun _ => 0) l w w' →
    ∃ sp', InTurn (fun i z z' => (a, z') ∈ ((engine Γ ∅ r).own bad i x z).support) l (s, d, sp, w, o) (s, d, sp', w', o) ∧ ∀ j, sp' (id, j) = if j ∈ l then some (pre ++ [x]) else sp (id, j)
  | [], sp, _, _, _, _, h => by cases h; exact ⟨sp, rfl, fun _ => rfl⟩
  | i :: l, sp, w, w', nd, h, ⟨v, ⟨_, m, hm, _⟩, t⟩ => by
    obtain ⟨sp', t, q⟩ := say_turns hx l (update sp (id, i) (some (pre ++ [x]))) v w' (List.nodup_cons.1 nd).2 (fun j hj =>
      ⟨(h j (.tail _ hj)).1, (update_of_ne (by rintro ⟨⟩; exact (List.nodup_cons.1 nd).1 hj) ..).trans (h j (.tail _ hj)).2⟩) t
    refine ⟨sp', ⟨_, ?_, t⟩, fun j => ?_⟩
    · beta_reduce
      rw [hx i sp w _ (h i (.head _)).1 (h i (.head _)).2, play_eq]
      exact (PMF.mem_support_map_iff ..).2 ⟨(m, v, o), (PMF.mem_support_map_iff ..).2 ⟨_, hm, rfl⟩, rfl⟩
    · rw [q]; by_cases e : j = i
      · subst e; simp
      · simp [e]
/-- One round in which the members answer their runs. -/
theorem say_round {x : Run Γ} {a : x.Ans} {pre : List (Run Γ)} (hx : ∀ i (sp : Spoken Γ) w c, d.seat (id, i) = some c → sp (id, i) = some pre → (engine Γ ∅ r).own bad i x (s, d, sp, w, o) =
      (play r s (feed c x) (w, o)).map fun y => (a, s, d, update sp (id, i) (some (pre ++ [x])), y.2)) (lk : Lock T B w cs st) (ne : cs ≠ []) {e}
    (hop : ∀ j ∈ T, ∃ m k, st j = .inr (m, k) ∧ Calm m ∧ m.echo = e ∧ Hop₁ (k ⟨{ vals := said x }, 0, 0, (0, 0, 1, 0), 0, none⟩) (st' j) ∧ Alive (st' j))
    {l : List (Party Γ.ρ)} (nd : l.Nodup) (all : ∀ i, i ∈ l ↔ i ∈ T) (seat : ∀ j ∈ T, d.seat (id, j) = some (seatOf T j)) (said' : ∀ j ∈ T, sp (id, j) = some pre) :
    ∃ sp' w', InTurn (fun i z z' => (a, z') ∈ ((engine Γ ∅ r).own bad i x z).support) l (s, d, sp, w, o) (s, d, sp', w', o) ∧ (∀ j ∈ T, sp' (id, j) = some (pre ++ [x])) ∧
      Lock T B w' (⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ :: cs) st' ∧ Flow (rules r) s w w' := by
  obtain ⟨w', t, lk'⟩ := lk.round (r := r) (s := s) (x := ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩) (held := fun _ => 0) (fun q => absurd q ne) hop nd all
  obtain ⟨sp', t', q⟩ := say_turns hx l sp w w' nd (fun j hj => ⟨seat j ((all j).1 hj), said' j ((all j).1 hj)⟩) t
  exact ⟨sp', w', t', fun j hj => (q j).trans (if_pos ((all j).2 hj)), lk', turns_flow t⟩
/-- **The pass.** -/
theorem pass_path (ne : T.Nonempty) (ord : Orderly (rules r) s w) {κ : Party Γ.ρ → Ended (setup Γ ∅)} (lk : Lock T B w cs fun j => .inl (some (κ j))) (long : cs ≠ []) {out} (ho : ∀ j ∈ T, (κ j).out = some out) :
    ∃ e w', Can r bad ((fun _ => ()) <$> call (R := Net.Reply) (.pass 0)) (s, d, sp, w, o) () (s, d, sp, w', o ++ [e]) ∧ e.told = out.told ∧
      ∀ j ∈ T, e.shares j = out.held.map (portion (task (C := ∅) T B) j (κ j).σ) := by
  obtain ⟨h, hh⟩ : ∃ h, (T.sort (· ≤ ·)).head? = some h := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 ne.choose_spec)))
  have hm : h ∈ T := (mem_sort _).1 (List.mem_of_mem_head? hh)
  obtain ⟨a, ha, pa⟩ := lk.seat h hm
  rw [show seatOf T h = 0 by obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 hh; rw [seatOf, e, List.idxOf_cons_self]] at ha
  have gate : Gate w 0 a := ⟨ha, by simpa [Moulin.Engine.Run.Leads, Moulin.Engine.honest, pa.dg, pa.party, task, Task.old] using hh, by rw [pa.kept]; rfl, by rw [lk.level.2]; nofun,
    pa.dg ▸ tagged lk.mark fun _ _ => rfl⟩
  have run (j) (hj : j ∈ T) : (w.run (task T B, cs) j).bind (·.kept) = some (κ j) := by
    obtain ⟨b, hb, pb⟩ := lk.seat j hj
    rw [← pb.dg, ← pb.party, Moulin.Engine.Redraw.run_self ord.sane (List.mem_of_getElem? hb) (by rw [pb.dg]; exact long), Option.bind_some, pb.kept, pb.party]; rfl
  obtain ⟨e, he, told, sh⟩ : ∃ e, w.entry (rules r) s a = some e ∧ e.told = out.told ∧ ∀ j ∈ T, e.shares j = out.held.map (portion (task (C := ∅) T B) j (κ j).σ) := by
    simp only [World.entry, pa.kept, Sum.elim_inl, _root_.id, ho h hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pa.dg]
    exact ⟨_, rfl, rfl, fun j hj => by dsimp only; rw [run j hj]; rfl⟩
  refine ⟨e, { w with passed := 0 :: w.passed }, .map (fun _ => ()) (.call (y := (some (), d, { w with passed := 0 :: w.passed }, o ++ [e])) ?_), told, sh⟩
  simp only [carried, acted, ha, Option.elim_some, if_pos gate, stored, he, PMF.pure_map, Option.isSome_some, if_true]
  exact (PMF.mem_support_pure_iff ..).2 rfl

end Glaze.Game.Joined.OnEngine
