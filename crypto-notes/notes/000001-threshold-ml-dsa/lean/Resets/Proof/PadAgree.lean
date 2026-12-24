import Resets.Proof.PadSteps
/-! # The game with private pads and the reduction's game agree -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  {lead : U.Head → Option P.Round} {tell : τ.Id → P.Node U → List τ.Mark} {ν : (x : O) → PMF (RO x)} {C : Finset τ.Id}
  (key : Slot τ → K) (f : Committee τ → ℕ)
  {w : Log (P.padded U K T lead tell)} {c : τ.Id → P.Padder U} {t : Tb P U K T} {X : Cells P U T} {s : Tab RO}
  {b : Pads P U K T} {g : Config (P.sealed U lead)} {W : Tab (P.Wide U)}

variable (ν C) in
abbrev Lhs (x : Move (P.padded U K T lead tell)) (u) := under (top C key (ro ν) (fun _ => none) 2) (middle C key) x u
variable (ν C) in
abbrev Rhs (x : Move (P.padded U K T lead tell)) (v) :=
  under (under (ro (wide ν P U)) (Model.static f : Model (P.sealed U lead)).answer) (padder C key) x v

theorem hash_pair (J : Laced ν C ((w, c), t, X, s) (b, g, W)) (i n k) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Laced ν C ((w, c), t, r.2, s) ({ b with hash := r'.2 }, g, W)) 1 0
      (cell (i, n, some k) X) (ro (fun _ => unif P.Out) (i, n, k) b.hash) := by
  refine (ro_pair (fun _ : τ.Id × P.Node U × Option T => unif P.Out) (fun _ : τ.Id × P.Node U × T => unif P.Out) rfl rfl .rfl
    (heq_of_eq (J.hash i n k))).mono (fun r r' ⟨y1, y2, y3, y4, y5⟩ => ⟨eq_of_heq y1,
      J.cells (pd := b.pad) (fun i' n' k' => ?_) fun j hj => ?_⟩) le_rfl le_rfl
  · by_cases d : (i', n', k') = (i, n, k)
    · cases d; rw [y4, y5, eq_of_heq y1]
    · rw [y2 _ fun y => d (by cases y; rfl), y3 _ d]; exact J.hash ..
  · simp only [y2 (j, _, none) (by simp)]; exact J.own j hj
/-- A pad becomes known. -/
theorem Laced.fix (J : Laced ν C ((w, c), t, X, s) (b, g, W)) {i n p} {X' : Cells P U T}
    (h1 : ∀ z, z ≠ (i, n, none) → X' z = X z) (h2 : X' (i, n, none) = some p) (h3 : Known C b.posted i n) {d} :
    Laced ν C ((w, c), t, X', s) ({ b with pad := @update _ _ d b.pad (i, n) (some p) }, g, W) := by
  refine J.cells (hs := b.hash) (fun j m k => (h1 _ (by simp)).trans (J.hash j m k)) fun j hj => ?_
  have I := J.own j hj
  have ne : ∀ m, (j, m) ≠ (i, n) → @update _ _ d b.pad (i, n) (some p) (j, m) = b.pad (j, m) ∧ X' (j, m, none) = X (j, m, none) :=
    fun m e => ⟨upd_ne' e, h1 _ fun y => e (by cases y; rfl)⟩
  refine { I with fixed := fun m a e => ?_, masked := fun m a e e' => ?_, blank := fun m e e' => ?_ } <;>
    by_cases y : (j, m) = (i, n)
  · cases y; simp only [update_self] at e; cases e; exact ⟨h2, h3⟩
  · rw [(ne m y).1] at e; rw [(ne m y).2]; exact I.fixed m a e
  · cases y; simp at e
  · rw [(ne m y).1] at e; rw [(ne m y).2]; exact I.masked m a e e'
  · cases y; simp at e
  · rw [(ne m y).1] at e; rw [(ne m y).2]; exact I.blank m e e'

theorem ask_agree (hq : ∀ H, U.quorum H ≤ #(U.signers H)) (J : Laced ν C ((w, c), t, X, s) (b, g, W)) (i n k) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Laced ν C r.2 r'.2) 1 0
      (Lhs ν C key (.oracle (.inr (.inr (i, k), n))) ((w, c), t, X, s)) (Rhs ν C key f (.oracle (.inr (.inr (i, k), n))) (b, g, W)) := by
  have iff : (i ∉ C ∧ ∀ j ∈ others i n, j ∉ C → b.table (place C key j i n) ≠ none) ↔ i ∉ C ∧ Full C i n t :=
    and_congr_right fun hi => forall₃_congr fun j _ hj => by
      rw [place, if_neg (not_or.2 ⟨hj, hi⟩), ← show t _ = b.table _ from J.table ((j, some i), none, n) (.inl (by simp))]
  simp only [Lhs, Rhs, under, middle, padder, lawWith_map, Top.call, lawWith_call, top, PMF.map_comp]
  by_cases d : i ∉ C ∧ Full C i n t
  swap
  · rw [if_pos (by by_cases a : i ∈ C <;> simp_all), if_neg (mt iff.1 d), lawWith_map, law_fetch]
    simp only [PMF.map_comp]
    exact Coupled.map ((hash_pair J i n k).mono (fun _ _ y => y) le_rfl le_rfl)
  have known : Known C b.posted i n := fun j hj a => J.given j i n (by
    have := (iff.2 d).2 j hj a; rwa [place, if_neg (not_or.2 ⟨a, d.1⟩)] at this)
  rw [if_neg (by simp [d.1, d.2]), if_pos (iff.2 d), lawWith_seq]
  erw [law_total]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine coupled_bind (total_retab key _ J.table fun j hj a => ?_) fun r r' ⟨y1, y2⟩ => ?_
  · have := (iff.2 d).2 j hj a.1; rwa [place, if_neg (not_or.2 ⟨a.1, d.1⟩)] at this
  have J' := J.retab y2 fun _ _ _ y => y.elim
  simp only [comp, ← y1]
  by_cases e : k = r.1
  swap
  · rw [if_neg e, if_pos e, lawWith_map, law_fetch]
    simp only [PMF.map_comp]
    exact Coupled.map ((hash_pair J' i n k).mono (fun _ _ y => y) le_rfl le_rfl)
  rw [if_pos e, if_neg (not_not.2 e)]
  have I := J'.own i d.1
  rcases hp : b.pad (i, n) with _ | p
  · rcases hs : b.sent (i, n) with _ | a
    · rw [cell, ro_none _ (I.blank n hp hs)]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      exact coupled_maps _ _ _ fun p _ => ⟨rfl, J'.fix (fun z y => by dsimp only; exact upd_ne' y) (by simp) known⟩
    · obtain ⟨y, v1, v2⟩ := I.masked n a hp hs
      obtain ⟨H, l⟩ := n
      obtain ⟨μ, dt⟩ := I.det
      obtain ⟨Y, past, rfl, -⟩ := dt.vault H l y v1
      obtain ⟨g', o1, -, o2⟩ := open_to f hq J' d.1 H Y past v1 (.inr known)
      rw [cell, ro_some _ v2]
      simp only [lawWith_map, o2, PMF.pure_map]
      exact Coupled.pure ⟨rfl, (J'.opened d.1 o1).fix (fun _ _ => rfl) v2 known⟩
  · rw [cell, ro_some _ (I.fixed n p hp).1]
    simp only [lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, J'⟩

theorem via_lift (i) (p : Prog O RO α) :
    (onOracles (Ask := P.Need U) (Ans := Sessions.Need.Ans T) p).via (need C key i) = raised C p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext ih)
theorem left_step {i run x} (d : i ∉ C ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)) :
    Lhs ν C key (.step i run x) ((w, c), t, X, s) = (lawWith (top C key (ro ν) (fun _ => none) 2)
      (((c i).act lead tell i run x).via (need C key i)) (t, X, s)).map fun r =>
        (some r.1.1, (w.add (.step i run x r.1.1.1 r.1.1.2), update c i r.1.2), r.2) := by
  simp only [Lhs, under, middle]; rw [if_pos d, lawWith_map, PMF.map_comp]; rfl

theorem go_agree (hq : ∀ H, U.quorum H ≤ #(U.signers H)) (ht : Tells tell) (J : Laced ν C ((w, c), t, X, s) (b, g, W))
    {i p H past Y} (hi : i ∉ C) (k1 : (g.state i).desk.procs p = some ⟨H, past, some Y⟩)
    (k : (g.state i).desk.take i (Y i).1 (.inr (.go p)) = ({ (g.state i).desk with
      procs := update (g.state i).desk.procs p (some ⟨H, Y :: past, none⟩) }, .done, .run p H past Y)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Laced ν C r.2 r'.2) 1 0
      (Lhs ν C key (.step i (Y i).1 (.inr (.inl (.go p)))) ((w, c), t, X, s))
      (Rhs ν C key f (.step i (Y i).1 (.inr (.inl (.go p)))) (b, g, W)) := by
  obtain ⟨hc, hd⟩ : c i = ⟨(g.state i).store, (g.state i).desk, (g.state i).mem, {n | (i, n) ∈ b.posted}⟩ ∧
    b.desk i = (g.state i).desk := J.core i hi
  have I := J.own i hi
  have hid : Hid C (i, none) := ⟨hi, fun _ a => by cases a⟩
  have d : ¬ (i ∈ C ∨ (Sum.inr (.inl (.go p)) : Command τ ⊕ (P.Order U ⊕ τ.Id × P.Node U)).isLeft ∧ (i, (Y i).1) ∈ b.begun) := by
    simp [hi]
  rw [left_step key ⟨hi, fun l => by cases l⟩, hc]
  simp only [Rhs, under, padder, Sessions.Padder.act]
  rw [if_neg d, hd]
  simp only [k, via_bind, via_lift, via_call, need, reads, dif_pos hid, lawWith_seq, Top.call, lawWith_call, top, host,
    law_raised, PMF.map_comp, PMF.bind_map, PMF.map_bind, Sum.map_inr, under, sealed_go f (fun y => hi ((J.cor' i).1 y)) k,
    lawWith, lawWith_bind, PMF.pure_bind, PMF.bind_bind, comp_def, PMF.pure_map]
  have := coupled_support (J.round_pair hi (g.state i).store ((g.state i).mem p) H Y past)
  refine (congrArg (Coupled _ 1 0 · _) ?_).mp (coupled_bind (f := fun l : (_ × P.Mem) × Tb P U K T × Tab RO =>
    (lawWith (top C key (ro ν) (fun _ => none) 2) ((if past = [] ∧ lead H = some Y then pure 0 else
      call (R := Two RO (Sessions.Need.Ans T)) (.inr (.pad (H, Y :: past)))).via (need C key i)) (l.2.1, X, l.2.2)).bind fun a =>
      .pure (some (.inl (.ran H (l.1.1.1 + a.1)), (tell i (H, Y :: past)).map .release ++
          if past = [] ∧ lead H = some Y then tokens l.1.1.2 else []),
        (w.add (.step i (Y i).1 (.inr (.inl (.go p))) (.inl (.ran H (l.1.1.1 + a.1))) ((tell i (H, Y :: past)).map .release ++
          if past = [] ∧ lead H = some Y then tokens l.1.1.2 else [])),
          update c i ⟨(g.state i).store, { (g.state i).desk with
            procs := update (g.state i).desk.procs p (some ⟨H, Y :: past, none⟩) }, update (g.state i).mem p l.1.2,
            {n | (i, n) ∈ b.posted}⟩), a.2)) this ?_)
  · simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun a => congrArg _ (funext fun x => ?_))
    split_ifs <;> simp only [via_bind, via_pure, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  rintro ⟨r, t', s'⟩ ⟨_, W'⟩ ⟨⟨⟨⟩, y2, y3, y4⟩, hr⟩
  obtain ⟨kp, same, dt⟩ := I.det.round k1 hr
  have fine := lawWith_leaves (P := fun r : (P.Out × List (Note τ)) × P.Mem => (∀ k, .key k ∉ r.1.2) ∧
    ∀ y, .release y ∈ r.1.2 → y ∈ tell i (H, Y :: past)) (p := round i _ _ H Y past)
    (fun a => leaves_onOracles (ht i _ _ H Y past a)) W _ hr
  have mine : (i, H, Y :: past) ∈ b.posted := (I.proc p _ k1).2.resolve_left (by simp [Sessions.View.full])
  have keep : ∀ n y, (g.state i).vault n = some y → (after (g.state i) p H Y past r).vault n = some y := fun n y e => by
    by_cases a : n = (H, Y :: past)
    · subst a; rw [after_self, same y e]
    · rw [after_ne _ _ _ _ _ _ a, e]
  -- the relation after the step, for each value sent and each change of the cell
  have next : ∀ (o : P.Out) (X' : Cells P U T) (sn : τ.Id × P.Node U → Option P.Out),
      (∀ z, z ≠ (i, (H, Y :: past), none) → X' z = X z) → (∀ z, z ≠ (i, H, Y :: past) → sn z = b.sent z) →
      (∀ a, b.pad (i, H, Y :: past) = some a → X' (i, (H, Y :: past), none) = some a) →
      (∀ a, b.pad (i, H, Y :: past) = none → sn (i, H, Y :: past) = some a → X' (i, (H, Y :: past), none) = some (a - r.1.1)) →
      (b.pad (i, H, Y :: past) = none → sn (i, H, Y :: past) = none → X' (i, (H, Y :: past), none) = none) →
      Laced ν C ((w.add (.step i (Y i).1 (.inr (.inl (.go p))) (.inl (.ran H o)) ((tell i (H, Y :: past)).map .release)),
        update c i ⟨(g.state i).store, { (g.state i).desk with
          procs := update (g.state i).desk.procs p (some ⟨H, Y :: past, none⟩) }, update (g.state i).mem p r.2,
          {n | (i, n) ∈ b.posted}⟩), t', X', s')
        (⟨update b.desk i { (g.state i).desk with procs := update (g.state i).desk.procs p (some ⟨H, Y :: past, none⟩) },
          b.begun, b.posted, b.table, b.hash, sn, b.pad⟩, ⟨g.log.add (.step i (Y i).1 (.inr (.inl (.go p))) .done []),
          update g.state i (after (g.state i) p H Y past r), g.shared⟩, W') := by
    intro o X' sn a1 a2 a3 a4 a5
    have I' := I.later (.step i (Y i).1 (.inr (.inl (.go p))) (.inl (.ran H o)) ((tell i (H, Y :: past)).map .release))
      subset_rfl kp
    have ne : ∀ n, n ≠ (H, Y :: past) → X' (i, n, none) = X (i, n, none) ∧ sn (i, n) = b.sent (i, n) := fun n e =>
      ⟨a1 _ fun y => e (by cases y; rfl), a2 _ fun y => e (by cases y; rfl)⟩
    refine J.stepped (y := .inr (.go p)) (m := after (g.state i) p H Y past r) hi y2 kp y3 y4
      (fun j n k e => a1 _ fun y => by cases y; simp at e) (fun j e n => a2 _ fun y => e (Prod.mk.inj y).1) subset_rfl J.posted
      (fun _ _ _ y => y) (J.chain i) ⟨dt, fun p' v e => ?_, fun H' Y' past' y e => ?_, fun n a e => ?_, fun n a e e' => ?_,
        fun n e e' => ?_⟩ ⟨by simp, by simp, by simp, by simp, by simp⟩ (by simp)
    · by_cases a : p' = p
      · subst a; obtain rfl := upd_some e; exact ⟨(I.proc _ _ k1).1, .inr mine⟩
      · exact I.proc p' v ((update_of_ne a ..).symm.trans e)
    · by_cases a : (H', Y' :: past') = (H, Y :: past)
      · cases a; rw [after_self] at e; cases e
        exact ⟨mine, fine.1, fun m y => ⟨_, _, _, List.mem_cons_self, List.mem_map.2 ⟨m, fine.2 m y, rfl⟩⟩,
          fun _ _ e => by cases e; exact ⟨_, _, _, _, List.mem_filterMap.2 ⟨_, List.mem_cons_self, rfl⟩⟩, by simp, by simp⟩
      · rw [after_ne _ _ _ _ _ _ a] at e; exact I'.vault H' Y' past' y e
    · by_cases y : n = (H, Y :: past)
      · subst y; exact ⟨a3 a e, (I.fixed _ a e).2⟩
      · rw [(ne n y).1]; exact I.fixed n a e
    · by_cases y : n = (H, Y :: past)
      · subst y; exact ⟨r.1, after_self .., a4 a e e'⟩
      · rw [(ne n y).2] at e'; rw [(ne n y).1]
        exact (I.masked n a e e').imp fun y h => ⟨keep _ _ h.1, h.2⟩
    · by_cases y : n = (H, Y :: past)
      · subst y; exact a5 e e'
      · rw [(ne n y).2] at e'; rw [(ne n y).1]; exact I.blank n e e'
  have old : ∀ a, b.pad (i, H, Y :: past) = none → b.sent (i, H, Y :: past) = some a →
      X (i, (H, Y :: past), none) = some (a - r.1.1) := fun a e e' => by
    obtain ⟨y, v1, v2⟩ := I.masked _ a e e'
    rw [same y v1]; exact v2
  dsimp only
  by_cases l : past = [] ∧ lead H = some Y
  · have J' := next (r.1.1 + 0) X b.sent (fun _ _ => rfl) (fun _ _ => rfl) (fun a e => (I.fixed _ a e).1) old (I.blank _)
    obtain ⟨g', o1, o3, o2⟩ := open_to f hq J' hi H Y past (y := r.1) (by simp only [update_self, after_self]) (.inl l)
    simp only [if_pos l, via_pure, lawWith_pure, PMF.pure_bind, lawWith_map]
    erw [o2]
    rw [PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨by rw [add_zero], (J'.opened hi o1).more o3.2⟩
  simp only [if_neg l, via_call, need, Top.call, lawWith_call, top, if_true, PMF.bind_map, lawWith_map, PMF.map_comp,
    List.append_nil]
  have up : ∀ {d} (a : P.Out), (∀ z, z ≠ (i, H, Y :: past) → @update _ _ d b.sent (i, H, Y :: past) (some a) z = b.sent z) :=
    fun _ _ y => upd_ne' y
  rcases hp : b.pad (i, H, Y :: past) with _ | q
  · rcases hs : b.sent (i, H, Y :: past) with _ | a
    · rw [cell, ro_none _ (I.blank _ hp hs), PMF.bind_map]
      simp only [lawWith_sample, PMF.map_comp]
      rw [← unif_map_add r.1.1, PMF.map_comp, unif_map_add]
      refine coupled_maps (unif P.Out) _ _ fun v _ => ⟨rfl, next _ _ _ (fun z y => by dsimp only; exact upd_ne' y) (up _) (by simp [hp])
        (fun a _ e => ?_) (by simp)⟩
      simp only [update_self, Option.some.injEq] at e ⊢
      rw [← e]; simp
    · rw [cell, ro_some _ (old a hp hs), PMF.pure_bind]
      simp only [lawWith_pure, PMF.pure_map, comp, add_sub_cancel]
      refine Coupled.pure ⟨rfl, next _ _ _ (fun _ _ => rfl) (up _) (by simp [hp]) (fun a' _ e => ?_) (by simp)⟩
      simp only [update_self, Option.some.injEq] at e
      rw [← e]; exact old a hp hs
  · have J' := next (r.1.1 + q) X (update b.sent (i, H, Y :: past) (some (r.1.1 + q))) (fun _ _ => rfl) (up _)
      (fun a e => (I.fixed _ a e).1) (by simp [hp]) (by simp [hp])
    obtain ⟨g', o1, -, o2⟩ := open_to f hq J' hi H Y past (y := r.1) (by simp only [update_self, after_self]) (.inr (I.fixed _ q hp).2)
    rw [cell, ro_some _ (I.fixed _ q hp).1, PMF.pure_bind]
    simp only [lawWith_map]
    erw [o2]
    simp only [PMF.pure_map, comp]
    exact Coupled.pure ⟨rfl, J'.opened hi o1⟩
end Resets
