import MoulinHelped.Witness.HelpersOnBytes.Spec
import MoulinHelped.Witness.OnBytes.Roster
import MoulinHelped.Witness.PackedOnBytes.Quiet
open Common.Hop
noncomputable section
namespace MoulinHelped.Fast.Witb
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit MoulinHelped.ByteMove.PkWit MoulinHelped.Fast.RealW
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : ByteMove.Wit.Tab k}
theorem refused_wave {s : St k} {c : ℕ} {data : Bytes} (h : Qu k g s.1.1 (fun _ : Bytes => False) (act k (.sign c data) s.1.1)) :
    ∀ r s', Answers k g s (.sign c data) r s' → r = none ∧ s' = s := by
  intro r s' a
  unfold Answers at a
  rw [host_serve] at a
  erw [raise_map, ← bind_pure_comp, fixed_bind, PMF.mem_support_bind_iff] at a
  obtain ⟨⟨⟨r', w'⟩, st'⟩, m, e⟩ := a
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 e) with ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := qu_walk h m
  subst e1
  rcases e2 with e2 | ⟨_, -, f⟩
  · rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact f.elim

theorem old_opening : RealW.OldOpening := by
  intro G k g s c data a b m hd
  apply refused_wave
  generalize s.1.1 = w0
  show Qu k g w0 _ (act k (.sign c data) w0)
  simp only [act]
  refine qu_bind qu_get fun st e => ?_
  subst e
  rcases st.links[c]? with _ | l
  · exact qu_failure
  · simp only [hd]; exact qu_failure

theorem old_task : RealW.OldTask := by
  intro G k g s j data v kind K roster seats name more hd hv
  apply refused_start
  generalize s.1.1 = w0
  unfold startRun
  refine qu_bind qu_get fun st e => ?_
  subst e
  simp only [hd]
  rcases hρ : Option.map (fun x : ℕ × Bytes × Bytes => x.1) (List.find? (fun x => decide (x.2.2 = roster)) st.committees) with _ | ρ
  · exact qu_failure
  simp only []
  generalize (st.stored.find? fun y => y.2.1 = name ∧ y.2.2.1.committee = ρ ∧
    (j ∈ (G.members ρ).filter (fun i => seats.tail.contains (.ofNat 256 (G.point i))) → y.1 = j)) = held
  generalize (kind : ℕ) = kd
  split
  next => exact qu_bind (qu_need _) fun _ _ => qu_bind (qu_pure (P := fun _ => True) trivial) fun _ _ =>
      qu_bind (qu_need _) fun _ h => (hv h).elim
  next => exact qu_bind (qu_keyHash (fun _ => trivial) _) fun _ _ => qu_bind (qu_need _) fun _ _ =>
      qu_bind (qu_pure (P := fun _ => True) trivial) fun _ _ => qu_bind (qu_need _) fun _ h => (hv h).elim
  next => exact qu_bind (qu_keyHash (fun _ => trivial) _) fun _ _ => qu_bind (qu_need _) fun _ _ =>
      qu_bind (qu_pure (P := fun _ => True) trivial) fun _ _ => qu_bind (qu_need _) fun _ h => (hv h).elim
  next new y x =>
    rcases hn : Option.map (fun x : ℕ × Bytes × Bytes => x.1) (List.find? (fun x => decide (x.2.2 = new)) st.committees) with _ | ρ'
    · exact qu_failure
    · exact qu_bind (qu_keyHash (fun _ => trivial) _) fun _ _ => qu_bind (qu_need _) fun _ _ =>
        qu_bind (qu_pure (P := fun _ => True) trivial) fun _ _ => qu_bind (qu_need _) fun _ h => (hv h).elim
  next => exact qu_failure

theorem counted_tail' (L : List ℕ) : (counted L).tail = L.map (Fin.ofNat 256) := by
  have (L : List ℕ) : L.flatMap (le 1) = L.map (Fin.ofNat 256) := by
    induction L with
    | nil => rfl
    | cons x L ih => rw [List.flatMap_cons, ih]; simp [le]
  rw [counted, this]; rfl

theorem not_enough {S : Finset (Party G)} {key : KeyInfo} {K k w : ℕ} {seats T : Bytes}
    (hs : seats = counted ((S.sort (· ≤ ·)).map G.point))
    (hT : T = counted (((T.tail.map (·.val)).toFinset).sort (· ≤ ·)))
    (hk : ¬ (T.tail.length = G.threshold key.committee ∧ ∀ p ∈ T.tail, p ∈ seats.tail)) :
    ¬ (Task.batch S key ⟨K, k, w, (T.tail.map (·.val)).toFinset⟩ : Task G).Ok := by
  rintro ⟨-, -, ⟨-, hc, hsub⟩, -⟩
  apply hk
  have e1 : T.tail = (((T.tail.map (·.val)).toFinset).sort (· ≤ ·)).map (Fin.ofNat 256) := by
    conv_lhs => rw [hT]
    exact counted_tail' _
  refine ⟨?_, fun p hp => ?_⟩
  · rw [e1, List.length_map, Finset.length_sort]; exact hc
  · rw [e1, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [Finset.mem_sort] at ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hsub ha)
    rw [hs, counted_tail', List.mem_map]
    exact ⟨G.point i, List.mem_map.2 ⟨i, (Finset.mem_sort _).2 hi, rfl⟩, rfl⟩

theorem few_keepers : RealW.FewKeepers := by
  intro G k g s j data v Kb y seats name T kind more hd hkind hk
  apply refused_start
  generalize hw : s.1.1 = w0
  unfold startRun
  refine qu_bind qu_get fun st e => ?_
  subst e
  rcases Kb with _ | ⟨K, _ | ⟨_, _⟩⟩
  all_goals simp only [hd]
  all_goals try exact qu_failure
  rcases hρ : Option.map (fun x : ℕ × Bytes × Bytes => x.1) (List.find? (fun x => decide (x.2.2 = y)) st.committees) with _ | ρ
  · exact qu_failure
  simp only []
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hρ
  have hzy : z.2.2 = y := by simpa using List.find?_some hz
  have hkz := hk z (hw ▸ List.mem_of_find?_eq_some hz) hzy
  generalize hh : (st.stored.find? fun x => x.2.1 = name ∧ x.2.2.1.committee = z.1 ∧
    (j ∈ (G.members z.1).filter (fun i => seats.tail.contains (.ofNat 256 (G.point i))) → x.1 = j)) = held
  obtain rfl | rfl := hkind
  all_goals try rw [show ((2 : Fin 256) : ℕ) = 2 from rfl]
  all_goals try rw [show ((4 : Fin 256) : ℕ) = 4 from rfl]
  all_goals rcases more with _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, m4⟩⟩⟩
  all_goals try rcases m1 with _ | ⟨s1, _ | ⟨w1, _ | ⟨_, _⟩⟩⟩
  all_goals rcases held with _ | x
  all_goals try exact qu_failure
  all_goals have hx : x.2.2.1.committee = z.1 := by have := List.find?_some hh; simp only [decide_eq_true_eq] at this; exact this.2.1
  all_goals rw [← hx] at hkz
  all_goals first
    | (refine qu_bind (qu_keyHash (fun _ => trivial) _) fun yh _ => qu_bind (qu_need _) fun _ hn => qu_bind (qu_pure rfl) fun tk e => ?_
       subst e
       exact qu_bind (qu_need _) fun _ _ => qu_bind (qu_down keeps_count) fun _ _ =>
         qu_bind (qu_down (keeps_start_bad j (not_enough hn.1 hn.2.1 hkz))) fun r e => by subst e; exact qu_failure)
    | (refine qu_bind (qu_keyHash (fun _ => trivial) _) fun yh _ => qu_bind (qu_need _) fun _ hn => qu_bind (qu_pure rfl) fun tk e => ?_
       subst e
       exact qu_bind (qu_need _) fun _ _ => qu_bind (qu_down keeps_count) fun _ _ =>
         qu_bind (qu_down (keeps_start_bad j (not_enough hn.2.1 hn.2.2.1 hkz))) fun r e => by subst e; exact qu_failure)

theorem old_roster : RealW.OldRoster := by
  intro G k g s ρ data c h2 hc r s' a
  have hn : ¬ RosterOk k s.1.1 ρ data (rosterHash k g data) := by
    rintro ⟨h, -⟩
    have e := congrArg (·[2]?) h
    simp only [List.getElem?_take, show 2 < 4 from by norm_num, if_true, h2, List.map_cons, List.map_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    revert e
    generalize G.params ρ = cl
    rcases hc with rfl | rfl | rfl <;> cases cl <;> decide
  rw [answers_roster] at a
  simp only [rosterStep, if_neg hn] at a
  obtain ⟨rfl, rfl⟩ := a
  exact ⟨rfl, rfl⟩
end MoulinHelped.Fast.Witb
