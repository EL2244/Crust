import Moulin.Counted.TightSwap
import MoulinHelped.Counted.Proof.Coordinator.LawHome
import MoulinHelped.Model.Bytes.Combined
import MoulinHelped.Proof.Approvals.JoinPath
import MoulinHelped.Proof.CallWireFrame
open Cost.Tight MoulinHelped.Approvals MoulinHelped.OnBytes
noncomputable section
namespace MoulinHelped.Counted.Cheaters.Kept
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Counted.Programs.Mask MoulinHelped.Counted.Cheaters.Home MoulinHelped.ByteBlame.Road
open MoulinHelped.Approvals (D Report File pass ora hashed holding certified ownRecord starting respond)
variable {G : Setup} {β γ : Type} {k : Kit G}

theorem Walk.leaves {ok} {P : β → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Walk ok P p) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun a => ih a (h a)
  | ask x f ih => exact fun y => ih y (h.2 y)
theorem wire_grows (x : ByteMove G) (s : Wires G) : Leaves (fun y => s.committees ⊆ y.2.committees) (s.answer k x) := by
  have i : s.committees ⊆ s.committees := List.Subset.refl _
  have out {p : W G Bytes} (h : Pres (fun _ => True) (fun w => s.committees ⊆ w.committees) p) : Leaves (fun y => s.committees ⊆ y.2.committees) (p s) :=
    leaves_mono (Walk.leaves (h s i)) fun _ u => u.1
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, ct, y, a, b, lo, hi⟩ | ⟨j, data⟩ | ⟨c, common, own⟩ | c | ⟨c, data⟩ | ⟨y, n⟩ | ⟨c, o⟩
  · exact fun _ => i
  · exact Home.leaves_map (leaves_all (fun _ => i) _)
  · exact out (pres_bind pres_get fun s' u => pres_bind pres_hash fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set (List.subset_cons_of_subset _ u)) fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' u => pres_bind (P := fun _ => True) ?_ fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_sec)
    cases y <;> exact pres_hash
  · exact opening_rule k s (Pres _ fun w => s.committees ⊆ w.committees) (fun q => Leaves _ (q s)) (fun f h => out (p := f s) h) pres_fail
      (fun _ _ h => pres_bind pres_need fun _ _ => h) (fun key _ h => pres_bind (pres_keyHash key) fun y _ => h y)
      fun _ _ _ _ _ => pres_launch (fun _ _ => id) fun _ _ => id
  · refine out (pres_bind pres_get fun s' u => ?_)
    split
    exacts [pres_reply (fun _ _ => id) (fun _ _ => id) trivial _ _, pres_fail]
  · refine out (pres_bind pres_get fun s' u => ?_)
    split
    swap; · exact pres_fail
    refine pres_bind pres_need fun _ _ => pres_bind (pres_modify fun _ => id) fun _ _ => pres_bind (pres_down fun _ _ => trivial) fun y _ => ?_
    cases y
    exacts [pres_fail, pres_pure]
  · refine out (pres_bind pres_get fun s' u => ?_)
    split
    swap; · exact pres_fail
    split
    swap; · exact pres_fail
    refine pres_bind pres_need fun _ _ => pres_bind pres_down fun _ _ => pres_bind pres_hash fun _ _ => ?_
    dsimp only
    split_ifs <;> refine pres_bind (pres_down fun _ _ => trivial) fun y _ => ?_ <;> split <;>
      first | exact pres_bind (pres_set u) fun _ _ => pres_put (fun _ _ => id) _ | exact pres_fail
  · exact out (pres_bind pres_sec fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' _ => ?_)
    split
    swap; · exact pres_fail
    exact pres_bind pres_need fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_pure
theorem wire_roster (ρ data) (s : Wires G) :
    Leaves (fun y => y.1.isSome → (∀ x ∈ s.committees, x.1 ≠ ρ) ∧ ∃ x ∈ y.2.committees, x.1 = ρ) (s.answer k (.committee ρ data)) := by
  intro y
  change Leaves _ ((need' _ >>= _ : W G Bytes) s)
  unfold need'
  split_ifs with c
  exacts [fun _ => ⟨fun x m => (c.2.2.2.2.1 x m).1, _, List.mem_cons_self, rfl⟩, nofun]
def Refuses (s : Wires G) (p : W G Bytes) : Prop := Leaves (fun y => y.1 = none) (p s)
theorem wire_start {j data v K r S name more} (e : decodeParts data = some (v :: [1] :: K :: r :: S :: name :: more)) (n : name ≠ [])
    (s : Wires G) : Leaves (fun y => y.1 = none) (s.answer k (.start j data)) := by
  change Refuses s (startRun k j data)
  unfold startRun
  refine (show ∀ f : Wires G → W G Bytes, Refuses s (f s) → Refuses s (get >>= f) from fun _ h => h) _ ?_
  split
  swap; · rfl
  rename_i u
  cases e.symm.trans u
  extract_lets home jp
  clear_value jp
  split
  swap; · rfl
  dsimp only
  split
  · unfold need'; rw [if_neg fun c => n c.2.1]; rfl
  any_goals rfl
  all_goals cases ‹((1 : Fin 256) : ℕ) = _›

variable (k) in
def Ends (p : D G β) (d : Hosts G) (w : Wires G) (Q : Option β → Hosts G → Wires G → Prop) : Prop :=
  Leaves (fun r => Q r.1.1 r.1.2 r.2) ((p d).serve (fun x s => Wires.answer k x s) w)
variable {d d₀ : Hosts G} {w w₀ : Wires G} {Q : Option γ → Hosts G → Wires G → Prop}
theorem wp_bind {p : D G β} {f : β → D G γ} (h : Ends k p d w fun o d' w' => o.elim (Q none d' w') fun b => Ends k (f b) d' w' Q) :
    Ends k (p >>= f) d w Q := by
  unfold Ends
  rw [Join.d_bind, serve_bind']
  exact leaves_bind h fun ⟨⟨o, d'⟩, w'⟩ u => by cases o <;> exact u
theorem wp_need {P : Prop} {f : Unit → D G γ} (h : Q none d w) (h' : P → Ends k (f ()) d w Q) : Ends k (Approvals.need P >>= f) d w Q := by
  unfold Approvals.need; split_ifs with c
  exacts [h' c, h]
theorem wp_pass {x : ByteMove G} {P : x.Reply × Wires G → Prop} {g : x.Reply → Option β} {f : β → D G γ} (h : Leaves P (w.answer k x))
    (u : ∀ y w', P (y, w') → w.committees ⊆ w'.committees → (g y).elim (Q none d w') fun b => Ends k (f b) d w' Q) : Ends k (Approvals.pass x g >>= f) d w Q := by
  refine wp_bind (leaves_bind (P := fun r => P r ∧ w.committees ⊆ r.2.committees) ?_ fun r e => u _ _ e.1 e.2)
  have := wire_grows (k := k) x w
  change Leaves _ (w.answer k x)
  generalize w.answer k x = p at h this
  induction p with
  | ret => exact ⟨h, this⟩
  | draw l f ih => exact fun b => ih b (h b) (this b)
  | ask x f ih => exact fun b => ih b (h b) (this b)
def Stay (d₀ d : Hosts G) : Prop := d.committees = d₀.committees ∧ d.spent = d₀.spent ∧ d₀.disk ⊆ d.disk
variable (k d₀ w₀) in
structure Calm (p : D G β) : Prop where
  out : ∀ d w, Stay d₀ d → w₀.committees ⊆ w.committees → Ends k p d w fun _ d' w' => Stay d₀ d' ∧ w₀.committees ⊆ w'.committees
theorem calm_bind {p : D G β} {f : β → D G γ} (h : Calm k d₀ w₀ p) (u : ∀ b, Calm k d₀ w₀ (f b)) : Calm k d₀ w₀ (p >>= f) :=
  ⟨fun d w a b => wp_bind (leaves_mono (h.out d w a b) fun ⟨⟨o, d'⟩, w'⟩ e => by
    cases o
    exacts [e, (u _).out _ _ e.1 e.2])⟩
theorem calm_get {f : Hosts G → D G γ} (u : ∀ s, Stay d₀ s → Calm k d₀ w₀ (f s)) : Calm k d₀ w₀ (get >>= f) :=
  ⟨fun d w a b => (u d a).out d w a b⟩
theorem calm_pure (x : β) : Calm k d₀ w₀ (pure x : D G β) := ⟨fun _ _ a b => ⟨a, b⟩⟩
theorem calm_fail : Calm k d₀ w₀ (failure : D G β) := ⟨fun _ _ a b => ⟨a, b⟩⟩
theorem calm_need (P : Prop) : Calm k d₀ w₀ (Approvals.need P : D G Unit) := by unfold Approvals.need; split_ifs; exacts [calm_pure _, calm_fail]
theorem calm_set {s : Hosts G} (h : Stay d₀ s) : Calm k d₀ w₀ (set s : D G PUnit) := ⟨fun _ _ _ b => ⟨h, b⟩⟩
theorem calm_modify {f : Hosts G → Hosts G} (h : ∀ s, Stay s (f s)) : Calm k d₀ w₀ (modify f : D G PUnit) :=
  ⟨fun d _ a b => ⟨⟨(h d).1.trans a.1, (h d).2.1.trans a.2.1, List.Subset.trans a.2.2 (h d).2.2⟩, b⟩⟩
theorem calm_pass (x : ByteMove G) (g : x.Reply → Option β) : Calm k d₀ w₀ (Approvals.pass x g) :=
  ⟨fun _ w a b => leaves_bind (wire_grows x w) fun _ e => ⟨a, List.Subset.trans b e⟩⟩
theorem calm_ora (z) : Calm k d₀ w₀ (ora z) := calm_pass _ _
theorem calm_hashed (s y) : Calm k d₀ w₀ (hashed s y) := ⟨fun _ w a b => leaves_bind (wire_grows _ w) fun _ e => ⟨a, List.Subset.trans b e⟩⟩
theorem calm_map {p : D G β} (f : β → γ) (h : Calm k d₀ w₀ p) : Calm k d₀ w₀ (f <$> p) :=
  calm_bind (f := fun x => pure (f x)) h fun _ => calm_pure _
theorem calm_ite {P : Prop} [Decidable P] {p q : D G β} (h : Calm k d₀ w₀ p) (h' : Calm k d₀ w₀ q) : Calm k d₀ w₀ (if P then p else q) := by
  split_ifs <;> assumption
theorem stay_refl (d : Hosts G) : Stay d d := ⟨rfl, rfl, List.Subset.refl _⟩
theorem calm_key (r : Report) : Calm k d₀ w₀ r.keyHash := calm_bind (calm_ora _) fun _ => calm_bind (calm_hashed ..) fun _ => calm_hashed ..
theorem calm_holding (r : Report) : Calm k d₀ w₀ (holding r) := calm_map _ (calm_hashed ..)
theorem calm_cert (f : File) : Calm k d₀ w₀ (certified f) :=
  calm_bind (calm_holding _) fun _ => calm_bind (calm_ora _) fun _ => calm_bind (calm_bind (calm_bind (calm_bind (calm_ora _) fun _ =>
    calm_bind (calm_ora _) fun _ => calm_pure _) fun _ => calm_bind (calm_ora _) fun _ => calm_pure _) fun _ =>
      calm_bind (calm_ora _) fun _ => calm_pure _) fun _ => calm_pure _
theorem calm_own (h r) : Calm k d₀ w₀ (ownRecord k h r) := by
  refine calm_get fun s _ => ?_
  split
  exacts [calm_bind (calm_key _) fun _ => calm_bind (calm_key _) fun _ => calm_bind (calm_need _) fun _ => calm_pure _, calm_fail]
theorem calm_steps : (∀ x : OperatorCall G, Calm k d₀ w₀ (x.answer k)) ∧ (∀ c u v, Calm k d₀ w₀ (respond k c u v)) ∧
    (∀ c, Calm k d₀ w₀ (Approvals.act k (.abort c))) ∧ (∀ c u, Calm k d₀ w₀ (Approvals.act k (.sign c u))) ∧ ∀ a, Calm k d₀ w₀ (OnBytes.tested a) := by
  refine ⟨fun x => ?_, fun c u v => ?_, fun c => ?_, fun c u => ?_, fun a => ?_⟩
  on_goal 1 => cases x <;> unfold OperatorCall.answer
  on_goal 7 => unfold respond
  on_goal 8 => unfold Approvals.act
  on_goal 9 => unfold Approvals.act
  on_goal 10 => rcases a with a | a | a <;> unfold OnBytes.tested
  all_goals repeat' (first
    | exact fun _ => stay_refl _ | exact fun _ => ⟨rfl, rfl, List.subset_cons_self _ _⟩
    | with_reducible_and_instances first
      | exact calm_pure _ | exact calm_fail | exact calm_hashed .. | exact calm_pass .. | exact calm_need _ | exact calm_key _
      | exact calm_holding _ | exact calm_cert _ | exact calm_own .. | exact calm_map _ (calm_own ..) | refine calm_modify ?_
      | refine calm_get fun _ _ => ?_ | refine calm_bind ?_ fun _ => ?_ | refine calm_ite ?_ ?_
    | exact calm_set (by assumption) | split)
def Tied (d : Hosts G) (w : Wires G) : Prop := ((d.committees.map (·.1)).Nodup ∧
  ∀ g ∈ d.spent, g.2.joins = false → g.2.r.name = [] ∨ ∃ e ∈ d.disk, e.1 = g.1 ∧ e.2.name = g.2.r.name) ∧
  ∀ x ∈ d.committees, ∃ y ∈ w.committees, y.1 = x.1
theorem Tied.stay (i : Tied d₀ w₀) (a : Stay d₀ d) (b : w₀.committees ⊆ w.committees) : Tied d w :=
  ⟨⟨a.1 ▸ i.1.1, fun g m e => (i.1.2 g (a.2.1 ▸ m) e).imp_right fun ⟨x, u, v⟩ => ⟨x, a.2.2 u, v⟩⟩,
    fun x m => (i.2 x (a.1 ▸ m)).imp fun _ u => ⟨b u.1, u.2⟩⟩
theorem Calm.tied {p : D G β} (h : Calm k d w p) (i : Tied d w) : Ends k p d w fun _ => Tied :=
  leaves_mono (h.out d w (stay_refl _) (List.Subset.refl _)) fun _ u => i.stay u.1 u.2
theorem tied_roster (i : Tied d w) (ρ data) : Ends k (Approvals.act k (.committee ρ data)) d w fun _ => Tied := by
  refine wp_pass (wire_roster ρ data w) fun y w' e u => ?_
  cases y with
  | none => exact i.stay (stay_refl _) u
  | some y =>
    obtain ⟨a, x, m, b⟩ := e rfl
    refine leaves_bind (wire_grows _ w') fun r v => ⟨⟨List.nodup_cons.2 ⟨fun c => ?_, i.1.1⟩, i.1.2⟩, List.forall_mem_cons.2 ⟨⟨x, v m, b⟩,
      fun y n => (i.2 y n).imp fun _ c => ⟨v (u c.1), c.2⟩⟩⟩
    obtain ⟨y, n, c⟩ := List.mem_map.1 c
    obtain ⟨z, n', c'⟩ := i.2 y n
    exact a z n' (c'.trans c)
theorem tied_start (i : Tied d w) (j data) : Ends k (starting k j data) d w fun _ => Tied := by
  unfold starting
  refine (show ∀ f : Hosts G → D G Bytes, Ends k (f d) d w _ → Ends k (get >>= f) d w _ from fun _ h => h) _ ?_
  split
  swap; · exact i
  rename_i kind _ roster _ name more e
  extract_lets h new batch joins g
  refine wp_need i fun _ => ?_
  split
  swap; · exact i
  rename_i r er
  extract_lets jp
  have go (d' w') (a : Stay d d') (b : w.committees ⊆ w'.committees) (c : kind ≠ 1 → r.name = name) : Ends k (jp ()) d' w' fun _ => Tied := by
    have named : Leaves (fun y => y.1.isSome → kind = 1 → name = []) (w'.answer k (.start j data)) := by
      by_cases n : kind = 1 ∧ name ≠ []
      · exact leaves_mono (wire_start (n.1 ▸ e) n.2 w') fun y u v => by simp [u] at v
      · exact leaves_all (fun _ _ u => by simpa [u] using n) _
    refine wp_pass named fun y w'' u v => ?_
    have i' := i.stay a (List.Subset.trans b v)
    cases y with
    | none => exact i'
    | some y =>
      refine ⟨⟨i'.1.1, List.forall_mem_append.2 ⟨fun x m no => ?_, i'.1.2⟩⟩, i'.2⟩
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
      have f : x.joins = joins ∧ x.r.name = name := by
        simp only [g, Option.mem_toList] at mx
        split_ifs at mx
        have := List.find?_some mx
        simp only [decide_eq_true_eq] at this
        exact ⟨this.2.1, this.2.2.1⟩
      by_cases one : kind = 1
      · exact .inl (f.2.trans (u rfl one))
      rw [← f.1, if_neg (by simpa using no), Option.map_eq_some_iff] at er
      obtain ⟨z, ez, rfl⟩ := er
      rw [Option.filter_eq_some_iff] at ez
      exact .inr ⟨z, a.2.2 (List.mem_of_find?_eq_some ez.1), of_decide_eq_true ez.2, (c one).trans f.2.symm⟩
  clear_value jp
  split_ifs with c
  · refine wp_bind (leaves_mono ((calm_key r).out d w (stay_refl _) (List.Subset.refl _)) fun ⟨⟨o, d'⟩, w'⟩ u => ?_)
    cases o
    exacts [i.stay u.1 u.2, wp_need (i.stay u.1 u.2) fun v => go _ _ u.1 u.2 fun _ => v.2.1]
  · exact go _ _ (stay_refl _) (List.Subset.refl _) fun n => absurd n c
theorem tied_answer (x : Call G) (i : Tied d w) :
    Leaves (fun r => Tied r.1.2 r.2) ((Approvals.answer k x d).serve (fun x s => Wires.answer k x s) w) := by
  rcases x with x | x
  · exact (calm_steps.1 x).tied i
  cases x
  case committee => exact tied_roster i _ _
  case start => exact tied_start i _ _
  case reply => exact (calm_steps.2.1 _ _ _).tied i
  case abort => exact (calm_steps.2.2.1 _).tied i
  case sign => exact (calm_steps.2.2.2.1 _ _).tied i
  all_goals exact leaves_bind (wire_grows _ w) fun _ e => i.stay (stay_refl _) e
theorem tied_run (A : (Party G → Bytes) → Prog (Call G) Reply (End G)) (pk) : Leaves (fun r => Tied r.1.2.2 r.2)
    (((approvalLayer k fun o : End G => OnBytes.tested o.1).run A pk).serve (fun x s => Wires.answer k x s) { pk := pk }) := by
  rw [Join.gate_run]
  refine (serve_bind' ..) ▸ leaves_bind (P := fun r => Tied r.1.2 r.2) ?_ fun r i => ?_
  · have i : Tied ({ pk := pk } : Hosts G) { pk := pk } := ⟨⟨.nil, nofun⟩, nofun⟩
    generalize ({ pk := pk } : Hosts G) = d, ({ pk := pk } : Wires G) = w at i ⊢
    induction A pk generalizing d w with
    | ret => exact i
    | draw l f ih => exact fun b => ih b d w i
    | ask x f ih => exact (serve_bind' ..) ▸ leaves_bind (tied_answer x i) fun r u => ih _ _ _ u
  · exact (serve_bind' ..) ▸ leaves_bind ((calm_steps.2.2.2.2 _).tied i) fun _ => id
end MoulinHelped.Counted.Cheaters.Kept
