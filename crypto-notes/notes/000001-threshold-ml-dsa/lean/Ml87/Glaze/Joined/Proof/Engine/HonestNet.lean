import Ml87.Glaze.Joined.Proof.Engine.HonestWorld
import Ml87.Glaze.Joined.Proof.Engine.Forms
-- A copy of `Glaze.Joined.Proof.Engine.HonestNet` at the constants of ML-DSA-87.
/-! # The calls of the honest network -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Mode World Crs Got Sent Task Echo Outputs Seen lawD)
open MoulinUnaided.Engine.Witness (sums cells)
variable [Cap]
variable {Γ : Setting} {T : Finset (Party Γ.ρ)} {B : Order Γ} {r : ℕ} {s : Crs (setup Γ ∅)} {w w' : World (setup Γ ∅)} {cs : List (Moulin.Engine.Common (setup Γ ∅))}
  {st st' : Party Γ.ρ → Halted (setup Γ ∅)} {bad : Party Γ.ρ → Prop} {d : Desk Γ ∅} {sp : Spoken Γ} {o : List (Outputs (setup Γ ∅))} {α β : Type}

variable (r bad) in
/-- The program can give `a` and lead from `z` to `z'`. -/
def Can (p : Calling Γ ∅ α) (z : (engine Γ ∅ r).State) (a : α) (z' : (engine Γ ∅ r).State) : Prop := (a, z') ∈ (lawWith ((engine Γ ∅ r).net bad) p z).support
theorem Can.pure {a : α} {z} : Can r bad (pure a) z a z := mem_lawWith_pure.2 rfl
theorem Can.bind {p : Calling Γ ∅ α} {f : α → Calling Γ ∅ β} {z a z' b z''} (h : Can r bad p z a z') (h' : Can r bad (f a) z' b z'') : Can r bad (p >>= f) z b z'' := mem_lawWith_seq.2 ⟨_, h, h'⟩
theorem Can.map {p : Calling Γ ∅ α} (f : α → β) {z a z'} (h : Can r bad p z a z') : Can r bad (f <$> p) z (f a) z' := mem_lawWith_map.2 ⟨_, h, rfl⟩
theorem Can.call {x : Net Γ ∅} {y} (h : y ∈ (carried r s (Moulin.Engine.real (rules r) s) (stored r s) (fun _ _ l => l) x d w o).support) :
    Can r bad (call (R := Net.Reply) x) (s, d, sp, w, o) y.1 (s, y.2.1, sp, y.2.2) := by
  unfold Can
  rw [lawWith_call]
  refine (PMF.mem_support_map_iff ..).2 ⟨((y.1, y.2.1), y.2.2), ?_, rfl⟩
  have e := law_carry r s (Moulin.Engine.real (rules r) s) (stored r s) (fun _ _ l => l) x d w o
  refine (congrArg (_ ∈ PMF.support ·) (Eq.trans (congrArg (lawWith · _ _) (funext₂ fun x u => ?_)) e)).mpr ((PMF.mem_support_map_iff ..).2 ⟨y, h, rfl⟩)
  cases x; exacts [play_eq .., rfl]
def bodies (y : Party Γ.ρ → Seen (setup Γ ∅)) (j : Party Γ.ρ) : Moulin.Engine.Body (setup Γ ∅) := (y j).elim {} (·.1)
/-- The desk keeps its tasks, its seats and the runs that wait at List. -/
def Keeps (d d' : Desk Γ ∅) : Prop := d'.task = d.task ∧ d'.seat = d.seat ∧ d.ready ⊆ d'.ready
theorem roll_turns {x held} (out : past (task T B, cs) ∉ Set.Icc 0 2) : ∀ (l : List (Party Γ.ρ)) w w' y d, InTurn (Turn T B r s cs st' x held) l w w' → ∃ y' d',
    Can r bad (l.foldlM (fun y j => update y j <$> call (R := Net.Reply) (.reply (seatOf T j) x (held j))) y) (s, d, sp, w, o) y' (s, d', sp, w', o) ∧ Keeps d d' ∧
      (past (task T B, cs) = -1 → ∀ j ∈ l, seatOf T j ∈ d'.ready) ∧ ∀ j, (j ∈ l ∨ bodies y j = bodyOf (st' j)) → bodies y' j = bodyOf (st' j)
  | [], w, _, y, d, h => by cases h; exact ⟨y, d, .pure, ⟨rfl, rfl, Subset.rfl⟩, fun _ => nofun, fun _ h => h.resolve_left nofun⟩
  | i :: l, w, w', y, d, ⟨v, ⟨⟨a, ha, dg⟩, m, hm, body⟩, h⟩ => by
    obtain ⟨y', d', c, k, rd, b⟩ := roll_turns out l v w' (update y i m) (d.note (seatOf T i) (m.isSome ∧ past a.dg = -1)) h
    have some : m.isSome := by cases m; exacts [(nomatch body), rfl]
    refine ⟨y', d', .bind (.map _ (.call (y := (m, d.note (seatOf T i) (m.isSome ∧ past a.dg = -1), v, o)) ?_)) c, ?_, fun p j hj => ?_, fun j hj => b j ?_⟩
    · simp only [carried, ha, Option.elim_some, dg, if_neg out]
      exact (PMF.mem_support_map_iff ..).2 ⟨_, hm, rfl⟩
    · unfold Desk.note at k; split at k
      exacts [⟨k.1, k.2.1, (subset_insert ..).trans k.2.2⟩, k]
    · obtain rfl | hj := List.mem_cons.1 hj
      · refine k.2.2 ?_
        rw [Desk.note, if_pos ⟨some, dg ▸ p⟩]; exact mem_insert_self ..
      · exact rd p j hj
    · by_cases e : j = i
      · subst e; refine .inr ?_
        rw [bodies, update_self]; cases m; exacts [(nomatch body), Option.some.inj body]
      · rw [bodies, update_of_ne e]; exact hj.imp_left fun q => (List.mem_cons.1 q).resolve_left e
theorem relay_congr {m m' : Party Γ.ρ → Moulin.Engine.Body (setup Γ ∅)} (h : ∀ j ∈ T, m j = m' j) (L) : MoulinUnaided.Engine.Witness.common (task T B) L m = MoulinUnaided.Engine.Witness.common (task T B) L m' ∧
    MoulinUnaided.Engine.Witness.held (task T B) L m = MoulinUnaided.Engine.Witness.held (task T B) L m' := by
  have c : cells (task T B) m = cells (task T B) m' := by funext p; unfold cells; rw [sum_congr rfl fun j hj => by rw [h j hj]]
  have v : sums (G := setup Γ ∅) T (m · |>.vals) = sums (G := setup Γ ∅) T (m' · |>.vals) := by
    have e : (T.sup fun j => (m j).vals.length) = T.sup fun j => (m' j).vals.length := sup_congr rfl fun j hj => by rw [h j hj]
    exact List.ext_getElem (by simp only [sums, List.length_ofFn, e]) fun i _ _ => by
      simp only [sums, List.getElem_ofFn]; exact sum_congr rfl fun j hj => by rw [h j hj]
  refine ⟨?_, by funext j p x; simp only [MoulinUnaided.Engine.Witness.held, c]⟩
  unfold MoulinUnaided.Engine.Witness.common
  rw [c, show sums (task T B).old (m · |>.vals) = _ from v, sum_congr rfl fun j hj => by rw [h j hj], sum_congr (f := fun i => (m i).pr) rfl fun j hj => by rw [h j hj]]
  rfl
variable (T B) in
/-- The replies of the honest coordinator to calm messages. -/
def hub (m : Party Γ.ρ → Sent (setup Γ ∅)) (j : Party Γ.ρ) : Got (setup Γ ∅) := ⟨MoulinUnaided.Engine.Witness.common (task T B) (layout (task T B)) (m · |>.body),
  MoulinUnaided.Engine.Witness.held (task T B) (layout (task T B)) (m · |>.body) j, 0, (0, 0, 1, 0), 0, none⟩
/-- **Rounds of the relay** along the paths of the members. -/
theorem relay_path {fin : Party Γ.ρ → Halted (setup Γ ∅)} (al : ∀ j ∈ T, Alive (fin j)) : ∀ (ms : List (Party Γ.ρ → Sent (setup Γ ∅))) (ns : List ℕ) cs st w y d, ns.length = ms.length → Lock T B w cs st →
    (∀ j ∈ T, Trace (resume (st j)) (ms.map fun m => (m j, hub T B m j)) (fin j)) → (∀ m ∈ ms, ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e) → (∀ j ∈ T, bodies y j = bodyOf (st j)) →
    (2 < past (task T B, cs) ∨ past (task T B, cs) + ms.length ≤ 0) → ∃ y' d' w' cs', Can r bad (ns.foldlM (fun y _ => roll T fun j => call (R := Net.Reply)
      (.reply (seatOf T j) (summed T B (bodies y)) (MoulinUnaided.Engine.Witness.held (task T B) (layout (task T B)) (bodies y) j))) y) (s, d, sp, w, o) y' (s, d', sp, w', o) ∧
      Lock T B w' (cs' ++ cs) fin ∧ cs'.length = ms.length ∧ Keeps d d' ∧ Flow (rules r) s w w' ∧ (ms ≠ [] → past (task T B, cs) + ms.length = 0 → ∀ j ∈ T, seatOf T j ∈ d'.ready)
  | [], [], cs, st, w, y, d, _, lk, tr, _, _, _ => ⟨y, d, w, [], .pure, ⟨lk.level, lk.len, fun j hj => resume_nil (tr j hj) ▸ lk.seat j hj, fun j hj => resume_nil (tr j hj) ▸ lk.mark j hj⟩, rfl,
      ⟨rfl, rfl, Subset.rfl⟩, .refl, nofun⟩
  | m :: ms, _ :: ns, cs, st, w, y, d, len, lk, tr, calm, body, out => by
    obtain ⟨e, ce⟩ := calm m (.head _)
    have : ∀ j, ∃ z, j ∈ T → (∃ k, st j = .inr (m j, k) ∧ Hop₁ (k (hub T B m j)) z) ∧ Trace (resume z) (ms.map fun m => (m j, hub T B m j)) (fin j) := fun j => by
      by_cases hj : j ∈ T
      swap; · exact ⟨.inl none, fun h => absurd h hj⟩
      obtain ⟨k, e, t⟩ := resume_cons (tr j hj)
      obtain ⟨z, a, b⟩ := t.resume
      exact ⟨z, fun _ => ⟨⟨k, e, a⟩, b⟩⟩
    choose st' hs using this
    have same := relay_congr (B := B) (m := bodies y) (m' := (m · |>.body)) (fun j hj => by obtain ⟨⟨k, q, -⟩, -⟩ := hs j hj; rw [body j hj, q]; rfl) (layout (task T B))
    obtain ⟨v, turns, lk'⟩ := lk.round (r := r) (s := s) (st' := st') (x := summed T B (bodies y)) (held := MoulinUnaided.Engine.Witness.held (task T B) (layout (task T B)) (bodies y)) (e := e)
      (fun _ _ => rfl) (fun j hj => by
        obtain ⟨⟨k, q, hop⟩, t⟩ := hs j hj
        refine ⟨_, k, q, (ce j hj).1, (ce j hj).2, by rw [summed, same.1, same.2]; exact hop, ?_⟩
        rcases ms with _ | ⟨m', ms⟩
        · exact resume_nil t ▸ al j hj
        · obtain ⟨_, q, -⟩ := resume_cons t
          obtain ⟨_, c⟩ := calm m' (.tail _ (.head _))
          rw [q]; exact ⟨nofun, fun _ u => by cases u; exact (c j hj).1⟩) (sort_nodup T (· ≤ ·)) fun _ => mem_sort _
    simp only [List.length_cons] at out len
    obtain ⟨y₁, d₁, c₁, k₁, rd, b₁⟩ := roll_turns (bad := bad) (sp := sp) (o := o) (by simp only [Set.mem_Icc]; omega) _ _ _ (fun _ => none) d turns
    have nx : past (task T B, summed T B (bodies y) :: cs) = past (task T B, cs) + 1 := past_cons (d := (task T B, cs))
    obtain ⟨y', d', w', cs', c, lk'', l, k, f, rd'⟩ := relay_path al ms ns _ st' v y₁ d₁ (by omega) lk' (fun j hj => (hs j hj).2) (fun m h => calm m (.tail _ h))
      (fun j hj => b₁ j (.inl ((mem_sort _).2 hj))) (by rw [nx]; omega)
    refine ⟨y', d', w', cs' ++ [summed T B (bodies y)], .bind c₁ c, by simpa using lk'', by simp [l], ⟨k.1.trans k₁.1, k.2.1.trans k₁.2.1, k₁.2.2.trans k.2.2⟩, (turns_flow turns).trans f,
      fun _ p j hj => ?_⟩
    simp only [List.length_cons] at p
    by_cases n : ms = []
    · subst n; exact k.2.2 (rd (by simp at p; omega) j ((mem_sort _).2 hj))
    · exact rd' n (by rw [nx]; omega) j hj
/-- **The starts**, in the order of the members. -/
theorem start_path (ok : (task (C := ∅) T B).Ok) (hr : #T ≤ r) (hop : ∀ j ∈ T, ∃ x ∈ (lawD false (Moulin.Engine.drawn j)).support,
    Hop₁ ((Moulin.Engine.scene (rules r) s (task T B)).party j x).run (st j) ∧ Alive (st j)) : ∀ (l pre : List (Party Γ.ρ)) w y, T.sort (· ≤ ·) = pre ++ l → Level w → w.runs.length = pre.length →
    (∀ j ∈ pre, (∃ a, w.runs[seatOf T j]? = some a ∧ Placed (task T B) a j [] (st j)) ∧ Marked (task T B) w j [] (st j) ∧ bodies y j = bodyOf (st j)) → ∃ y' w',
    Can r bad (l.foldlM (fun y j => update y j <$> call (R := Net.Reply) (.start j T (coded B))) y) (s, d, sp, w, o) y' (s, d, sp, w', o) ∧ Lock T B w' [] st ∧
      (∀ j ∈ T, bodies y' j = bodyOf (st j)) ∧ Flow (rules r) s w w'
  | [], pre, w, y, e, lv, len, h => by
    have mem {j} (hj : j ∈ T) : j ∈ pre := by simpa [e] using (mem_sort (· ≤ ·)).2 hj
    exact ⟨y, w, .pure, ⟨lv, by rw [len, ← length_sort (· ≤ ·), e, List.append_nil], fun j hj => (h j (mem hj)).1, fun j hj => (h j (mem hj)).2.1⟩, fun j hj => (h j (mem hj)).2.2, .refl⟩
  | i :: l, pre, w, y, e, lv, len, h => by
    have nd := e ▸ sort_nodup T (· ≤ ·)
    have hi : i ∈ T := (mem_sort (· ≤ ·)).1 (by simp [e])
    have new : i ∉ pre := fun q => (List.nodup_append.1 nd).2.2 i q i (.head _) rfl
    have at' : seatOf T i = w.runs.length := by rw [seatOf, e, List.idxOf_append_of_notMem new, List.idxOf_cons_self, len]; rfl
    obtain ⟨x, hx, hp, al⟩ := hop i hi
    have go : w.Starts (rules r) i (task T B) := ⟨ok, mem_sdiff.2 ⟨mem_union_left _ hi, notMem_empty _⟩, (at' ▸ seatOf_lt hi).trans_le hr, fun q => nomatch q.2⟩
    obtain ⟨body, lv', ⟨b, runs, pb⟩, mb, tags⟩ := landed (ρ := rules r) (s := s) (w := w.push (.fresh i (task T B) x)) (c := w.runs.length) (a := .fresh i (task T B) x) lv (by simp [World.push]) rfl rfl rfl rfl al
    generalize hu : (w.push (.fresh i (task T B) x)).after (Moulin.Engine.real (rules r) s : Mode (bare _)) w.runs.length (.fresh i (task T B) x) (st i) = u at *
    have act : (u.1, u.2, o) ∈ (acted (rules r) s (Moulin.Engine.real (rules r) s) (stored r s) (.start i (task T B)) w o).support := by
      simp only [acted, if_pos go, show ∀ c, (Moulin.Engine.real (rules r) s : Mode (bare _)).exact c = false from fun _ => rfl, Bool.and_false, settled]
      refine (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_map_iff ..).2 ⟨u, (PMF.mem_support_map_iff ..).2 ⟨_, ?_, hu⟩, rfl⟩⟩
      rw [show Mode.steps (rules r) s (Moulin.Engine.real (rules r) s : Mode (bare _)) w.runs.length i (task T B) x = (Moulin.Engine.scene (rules r) s (task T B)).party i x by
        unfold Mode.steps; rw [if_pos (show i ∈ (task T B).old from hi)]; exact ite_self _]
      exact hops_upTo hp
    obtain ⟨y', w', c, k⟩ := start_path ok hr hop l (pre ++ [i]) u.2 (update y i u.1) (by simp [e]) lv' (by simp [runs, World.push, len]) fun j hj => by
      obtain hj' | hj := List.mem_append.1 hj
      · obtain ⟨⟨a, ha, pa⟩, m, q⟩ := h j hj'
        have lt := (List.getElem?_eq_some_iff.1 ha).1
        exact ⟨⟨a, by rw [runs, List.getElem?_set_ne lt.ne', World.push, List.getElem?_append_left lt, ha], pa⟩, fun e he hj => let ⟨τ, h, q⟩ := m e he hj; ⟨τ, tags h, q⟩,
          by rw [bodies, update_of_ne (by rintro rfl; exact new hj')]; exact q⟩
      · obtain rfl := List.mem_singleton.1 hj
        refine ⟨⟨b, by rw [runs, at', List.getElem?_set_self (by simp [World.push])], pb⟩, mb, ?_⟩
        rw [bodies, update_self]; rcases q : u.1 with _ | m <;> rw [q] at body; exacts [(nomatch body), Option.some.inj body]
    exact ⟨y', w', .bind (.map _ (.call (y := (u.1, d, u.2, o)) ((PMF.mem_support_map_iff ..).2 ⟨_, act, rfl⟩))) c, k.1, k.2.1,
      .head ⟨_, moves_acted act, fun _ _ e => by cases e; rfl⟩ k.2.2⟩
/-- **The seats.** -/
theorem seat_path {id} (sv : Served (task (C := ∅) T B)) (lk : Lock T B w cs st) : ∀ (l : List (Party Γ.ρ)) (d : Desk Γ ∅), l.Nodup → (∀ j ∈ l, j ∈ T ∧ seatOf T j ∈ d.ready ∧ d.seat (id, j) = none) →
    (∀ t ∈ d.task id, t = task T B) → ∃ d', Can r bad (l.forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.seat id (seatOf T j))) (s, d, sp, w, o) () (s, d', sp, w, o) ∧
      (l ≠ [] ∨ d.task id = some (task T B) → d'.task id = some (task T B)) ∧ ∀ j, j ∈ l ∨ d.seat (id, j) = some (seatOf T j) → d'.seat (id, j) = some (seatOf T j)
  | [], d, _, _, _ => ⟨d, .pure, fun h => h.resolve_left (· rfl), fun _ h => h.resolve_left nofun⟩
  | i :: l, d, nd, h, tk => by
    obtain ⟨hi, rd, free⟩ := h i (.head _)
    obtain ⟨a, ha, pa⟩ := lk.seat i hi
    have go : Seats d id (seatOf T i) a := ⟨rd, pa.party ▸ free, pa.dg ▸ tk, pa.dg ▸ sv⟩
    have e₁ : (d.sit id (seatOf T i) a).task id = some (task T B) := by simp [Desk.sit, pa.dg]
    obtain ⟨d', c, k₁, k₂⟩ := seat_path sv lk l (d.sit id (seatOf T i) a) (List.nodup_cons.1 nd).2 (fun j hj => by
      have ne : j ≠ i := by rintro rfl; exact (List.nodup_cons.1 nd).1 hj
      obtain ⟨a₁, a₂, a₃⟩ := h j (.tail _ hj)
      exact ⟨a₁, mem_erase.2 ⟨fun e => ne (seatOf_inj a₁ e), a₂⟩, (update_of_ne (by simpa [pa.party] using ne) ..).trans a₃⟩) fun t q => (Option.some.inj (e₁.symm.trans q)).symm
    refine ⟨d', .bind (.map (fun _ => ()) (.call (y := (true, _, w, o)) ?_)) c, fun _ => k₁ (.inr e₁), fun j hj => k₂ j ?_⟩
    · simp only [carried, ha, Option.elim_some, if_pos go]; exact (PMF.mem_support_pure_iff ..).2 rfl
    · by_cases e : j = i
      · subst e; exact .inr (by simp [Desk.sit, pa.party])
      · exact hj.imp (fun q => (List.mem_cons.1 q).resolve_left e) fun q => (update_of_ne (by simpa [pa.party] using e) ..).trans q

end Glaze.Game.Joined.OnEngine
