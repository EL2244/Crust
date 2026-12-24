import Block.Requests.Plain.Statement
import Block.Requests.Joined.Main
import Block.Plain.Proof.Engine
/-! # With lists, the line of a key stays on fit committees -/
noncomputable section
namespace Block.Listed.Plain
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Requests
open Common.Threshold.Refused.Proof
open Block.Plain (Under Good ideal_named target under_le named_enrol)
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
section
variable [Kit] {S : Scheme τ' Oracle Oracle.Answer} {w : Log S} {i n x o l}
theorem started_add {j k c} : (w.add (.step i n x o l)).Started j k c ↔ w.Started j k c ∨ (j = i ∧ k = n ∧ x = .inl c) := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, q⟩ => q.symm.imp (fun q => ⟨a, b, q⟩) fun q => ⟨q.1, q.2.1, q.2.2.1.symm⟩,
    fun q => q.elim (fun ⟨a, b, q⟩ => ⟨a, b, .inr q⟩) fun q => ⟨o, l, .inl ⟨q.1, q.2.1, q.2.2.symm, rfl, rfl⟩⟩⟩
theorem noted_add {j k y} : (w.add (.step i n x o l)).Noted j k y ↔ w.Noted j k y ∨ (j = i ∧ k = n ∧ y ∈ l) := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, c, q, m⟩ => q.symm.imp (fun q => ⟨a, b, c, q, m⟩) fun q => ⟨q.1, q.2.1, by rw [← q.2.2.2.2]; exact m⟩,
    fun q => q.elim (fun ⟨a, b, c, q, m⟩ => ⟨a, b, c, .inr q, m⟩) fun q => ⟨x, o, l, .inl ⟨q.1, q.2.1, rfl, rfl, rfl⟩, q.2.2⟩⟩
theorem corrupt_add : (w.add (.step i n x o l)).Corrupt = w.Corrupt := by funext j; simp [Log.Corrupt, Log.add]
end
variable [kit : Kit] {Q : Caps} {bad : ℕ → Prop} {α : Type}
theorem shared_named (c) (y : (lists Q).Ask) (z : (lists Q).Shared) (h : Block.Plain.Named bad z.1.1) :
    Leaves (fun r => Block.Plain.Named bad r.2.1.1) ((lists Q).ideal bad c y z) := by
  rcases y with y | y | y
  · exact Leaves.map _ ((ideal_named c y z.1 h).mono fun _ q => q.1)
  · rcases c with _ | c
    · exact h
    · by_cases b : bad c
      · exact (congrArg (fun r : _ × (lists Q).Shared => Block.Plain.Named bad r.2.1.1) (if_pos b)).mpr h
      · exact (congrArg (fun r : _ × (lists Q).Shared => Block.Plain.Named bad r.2.1.1) (if_neg b)).mpr h
  · exact h
/-- A step of a party with lists, on the resource and the board. -/
abbrev Run (Q : Caps) (bad : ℕ → Prop) (i : ℕ) (p : Party' α) (z : (lists Q).Shared) := (p.via (protocol' Q).route).serve ((lists Q).link bad i) z
theorem under_wide {P : α → Prop} {p : Party α} (u : Under bad P p) (i) (z : (lists Q).Shared) (h : Block.Plain.Named bad z.1.1) :
    Leaves (fun r => P r.1 ∧ Block.Plain.Named bad r.2.1.1) (Run Q bad i (p.via wide) z) := by
  induction p generalizing z with
  | ret a => exact ⟨u, h⟩
  | draw d k ih => exact fun b => ih b (u b) z h
  | ask x k ih =>
    rcases x with (x | ⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | x
    · exact fun r => ih r (u r) z h
    · exact Leaves.bind (shared_named (some i) (.inl (.name sid t N)) z h) fun r q => ih r.1 (u _) r.2 q
    · exact Leaves.bind (Leaves.map (P := fun r : Option Fetched × (lists Q).Shared => Block.Plain.Named bad r.2.1.1 ∧ (r.1.isSome → t.Fit bad))
        (fun r : Option Fetched × Prep × Pair => (r.1, r.2, z.2)) ((ideal_named (Q := Q) (some i) (.fetch sid t new) z.1 h).mono fun _ q => ⟨q.1, q.2 _ _ _ rfl⟩)) fun r q => ih r.1 (u _ q.2) r.2 q.1
    · exact Leaves.bind (shared_named (some i) (.inl (.join sid)) z h) fun r q => ih r.1 (u _) r.2 q
    · exact Leaves.bind (shared_named (some i) (.inl (.coin sid)) z h) fun r q => ih r.1 (u _) r.2 q
    · cases x <;> exact Leaves.bind (shared_named (some i) (.inr (.inl _)) z h) fun r q => ih r.1 (u _) r.2 q
theorem under_caught {P : Machine → Prop} {p : Machine.Result} (u : Under bad (fun r => P r.2) p) : Leaves (fun r => P r.2) (caught p) := by
  rw [caught_eq]
  refine Leaves.map _ ?_
  generalize ([] : List (Act rounds Val F)) = l
  induction p generalizing l with
  | ret a => exact u
  | draw d k ih => exact fun b => ih b (u b) l
  | ask x k ih =>
    rcases x with (x | _ | _ | _ | _) | x
    exacts [fun r => ih r (u r) l, ih _ (u _) l, ih none (u none nofun) l, ih _ (u _) l, ih _ (u _) l, ih _ (u _) _]
theorem Under.imp {P P' : α → Prop} {p : Party α} (u : Under bad P p) (h : ∀ a, P a → P' a) : Under bad P' p := by
  induction p with
  | ret a => exact h a u
  | draw d k ih => exact fun b => ih b (u b)
  | ask x k ih => rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact fun r => ih r (u r) | exact fun r q => ih r (u r q)
theorem oracles {P : α → Prop} {β : Type} {p : Prog Oracle Oracle.Answer β} {T : β → Prop} (hp : Leaves T p) {k : β → Party' α} {i z}
    (h : ∀ b, T b → Leaves (fun r => P r.1 ∧ Block.Plain.Named bad r.2.1.1) (Run Q bad i (k b) z)) :
    Leaves (fun r => P r.1 ∧ Block.Plain.Named bad r.2.1.1) (Run Q bad i ((p.via fun y => .ask (.inl (.inl y)) .ret) >>= k) z) := by
  induction p with
  | ret b => exact h b hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask y f ih => exact fun r => ih r (hp r)
theorem round_good {aim} {i n} {s : State} (g : Good bad aim s.1) (o) {x notes} (hx : ∀ a cmd, x a = .inl cmd → target cmd = none)
    (hn : ∀ k, .key k ∉ notes) (z) (h : Block.Plain.Named bad z.1.1) :
    Leaves (fun r => (Good bad aim r.1.2.1 ∧ ∀ k, .key k ∉ r.1.1.2) ∧ Block.Plain.Named bad r.2.1.1) (Run Q bad i (round i n s o x notes) z) := by
  have t (l) (m : Machine) (g : Good bad aim m) : Leaves (fun r => Good bad aim r.2) (turns (fun a m => caught (m.step i (Requests.run n a) (x a))) l m) := by
    induction l generalizing m with
    | nil => exact g
    | cons a l ih => exact Leaves.bind (under_caught (Under.imp (Block.Plain.step g (x a) fun cmd e c q => by rw [hx a cmd e] at q; cases q)
        fun _ q => q.1)) fun r q => Leaves.bind (ih r.2 q) fun _ q => q
  refine oracles (P := fun r : (_ × List (Note τ')) × State => Good bad aim r.2.1 ∧ ∀ k, .key k ∉ r.1.2) (t _ _ g) fun ⟨l, m⟩ g => ?_
  dsimp only
  split
  · exact ⟨⟨g, nofun⟩, h⟩
  · split
    · exact Leaves.bind (shared_named (some i) (.inr (.inl _)) z h) fun r q => Leaves.bind (shared_named (some i) (.inr (.inl _)) r.2 q)
        fun _ q => ⟨⟨g, hn⟩, q⟩
    · exact Leaves.bind (shared_named (some i) (.inr (.inl _)) z h) fun _ q => ⟨⟨g, hn⟩, q⟩
def target' : Command τ' → Option (Committee τ) | .keygen c _ | .reshare _ c _ => some (com c) | _ => none
def Aims (w : Log (lists Q)) (i n : ℕ) (c : Committee τ) : Prop :=
  (∃ cmd, w.Started i n cmd) ∧ ∀ cmd, w.Started i n cmd → ∀ c' ∈ target' cmd, c' = c
abbrev AimsAt (w : Log (lists Q)) (i k : ℕ) (c : Committee τ) : Prop := ∃ n, k = Requests.run n none ∧ Aims w i n c
structure Inv (bad : ℕ → Prop) (g : Config (lists Q)) : Prop where
  corrupt : g.log.Corrupt = bad
  named : Block.Plain.Named bad g.shared.1.1
  good : ∀ i, Good bad (AimsAt g.log i) (g.state i).1
  keys : ∀ i n k, g.log.Noted i n (.key k) → ∃ c, Aims g.log i n c ∧ Fit bad c
theorem Aims.add {w : Log (lists Q)} {i n x o l j k c} (new : x.isLeft → ∀ t, ¬ w.Started i n t) (h : Aims w j k c) :
    Aims (w.add (.step i n x o l)) j k c :=
  ⟨h.1.imp fun _ q => started_add.2 (.inl q), fun cmd q => (started_add.1 q).elim (h.2 cmd) fun ⟨a, b, e⟩ =>
    let ⟨_, u⟩ := h.1; absurd (a ▸ b ▸ u) (new (e ▸ rfl) _)⟩
theorem step_good {w : Log (lists Q)} {i n} {s : State} (g : Good bad (AimsAt w i) s.1) (x) (new : ∀ cmd, x = .inl cmd → ∀ c ∈ target' cmd, Aims w i n c)
    (z) (h : Block.Plain.Named bad z.1.1) : Leaves (fun r => (Good bad (AimsAt w i) r.1.2.1 ∧ ∀ k, .key k ∈ r.1.1.2 → ∃ c, Aims w i n c ∧ Fit bad c) ∧
      Block.Plain.Named bad r.2.1.1) (Run Q bad i (Requests.step i n s x) z) := by
  have side (y) (hy : ∀ cmd, y = .inl cmd → ∀ c ∈ target cmd, Aims w i n c) : Leaves (fun r => (Good bad (AimsAt w i) r.1.2.1 ∧
      ∀ k, .key k ∈ r.1.1.2 → ∃ c, Aims w i n c ∧ Fit bad c) ∧ Block.Plain.Named bad r.2.1.1) (Run Q bad i (Requests.aside i n s y) z) := by
    rw [Requests.aside, Run, via_map, serve_map]
    refine Leaves.map _ ((under_wide (Block.Plain.step g y fun cmd e c q => ⟨n, rfl, hy cmd e c q⟩) i z h).mono fun r q => ⟨⟨q.1.1, fun k m => ?_⟩, q.2⟩)
    obtain ⟨y, m, e⟩ := List.mem_filterMap.1 m
    obtain rfl : y = .key k := by cases y <;> cases e; rfl
    obtain ⟨c, ⟨n', e, a⟩, f⟩ := q.1.2 k m
    exact ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos kit.m) e ▸ a, f⟩
  have still : Leaves (fun r => (Good bad (AimsAt w i) r.1.2.1 ∧ ∀ k, .key k ∈ r.1.1.2 → ∃ c, Aims w i n c ∧ Fit bad c) ∧ Block.Plain.Named bad r.2.1.1)
    (Run Q bad i (pure ((none, []), s) : Result') z) := ⟨⟨g, nofun⟩, h⟩
  have more {o x notes} (hx hn) : Leaves (fun r => (Good bad (AimsAt w i) r.1.2.1 ∧ ∀ k, .key k ∈ r.1.1.2 → ∃ c, Aims w i n c ∧ Fit bad c) ∧
      Block.Plain.Named bad r.2.1.1) (Run Q bad i (Requests.round i n s o x notes) z) := (round_good g o hx hn z h).mono fun _ q => ⟨⟨q.1.1, fun k m => (q.1.2 k m).elim⟩, q.2⟩
  rcases x with (⟨c, x | x⟩ | ⟨a, c, x | x⟩ | ⟨a, S, msg, x | ⟨sid, l⟩⟩ | r | r | (x | x)) | x | y
  any_goals exact still
  any_goals exact side _ (by rintro _ e c q; cases e <;> exact new _ rfl c q)
  · simp only [Requests.step]; split_ifs
    exacts [more (by rintro _ _ ⟨⟩; rfl) (by simp), still]
  · simp only [Requests.step]
    cases s.2 n
    exacts [still, more nofun nofun]
theorem Inv.answer (x) (g : Config (lists Q)) (h : Inv bad g) : Leaves (fun r => Inv bad r.2) ((model' Q).answer x g) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, y⟩
  · exact fun _ => h
  · simp only [Model.answer]
    split_ifs with ok
    swap; · exact h
    let w := g.log.add (.step i n x none [])
    have same (o l) : Aims (g.log.add (.step i n x o l)) = Aims w := by funext j k c; simp only [Aims, w, started_add]
    have up (j) : Good bad (AimsAt w j) (g.state j).1 := (h.good j).mono fun _ _ ⟨k, e, q⟩ => ⟨k, e, q.add ok.2.2⟩
    rw [h.corrupt]
    refine Core.leaves_seq _ fun _ => Leaves.bind (step_good (up i) x (fun cmd e c t => ⟨⟨cmd, started_add.2 (.inr ⟨rfl, rfl, e⟩)⟩, fun cmd' q c' t' => ?_⟩)
      g.shared h.named) fun ⟨⟨y, s⟩, z⟩ ⟨⟨a, b⟩, c⟩ => ⟨corrupt_add.trans h.corrupt, c, fun j => ?_, fun j k key q => ?_⟩
    · rcases started_add.1 q with q | ⟨-, -, q⟩
      · exact absurd q (ok.2.2 (e ▸ rfl) _)
      · cases e.symm.trans q; cases t.symm.trans t'; rfl
    · rw [show AimsAt (g.log.add (.step i n x y.1 y.2)) j = AimsAt w j by funext k c; simp only [AimsAt, same]]
      dsimp only
      by_cases e : j = i
      · subst e; rw [@update_self _ _ (_)]; exact a
      · rw [@update_of_ne _ _ (_) _ _ e]; exact up j
    · rw [same]
      rcases noted_add.1 q with t | ⟨rfl, rfl, t⟩
      exacts [(h.keys j k key t).imp fun _ => .imp_left (·.add ok.2.2), b key t]
  · simp only [Model.answer, model', Model.static, false_and, if_false]; exact h
  · simp only [Model.answer]
    split_ifs
    · exact Leaves.map _ ((shared_named c y g.shared (h.corrupt ▸ h.named)).mono fun _ q => ⟨h.corrupt, h.corrupt ▸ q, h.good, h.keys⟩)
    · exact h
theorem Inv.start (C : Finset ℕ) (s B) :
    Inv (Q := Q) (· ∈ C) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, s), B⟩ :=
  ⟨by funext i; simp [Log.Corrupt], nofun, fun _ _ => nofun, fun _ _ _ => by simp [Log.Noted]⟩
theorem Inv.fit {g : Config (lists Q)} (I : Inv bad g) {s h₀ h} (b : g.log.Born h₀) (l : (model' Q).Line g.log s h₀ h) : Fit bad (com h.com) := by
  have one {i n cmd k c} (a : g.log.Started i n cmd) (q : g.log.Noted i n (.key k)) (t : c ∈ target' cmd) : Fit bad c :=
    let ⟨_, u, f⟩ := I.keys i n k q; u.2 cmd a c t ▸ f
  cases l with
  | first => obtain ⟨_, -, _, -, _, _, a, q⟩ := b.resolve_left id; exact one a q rfl
  | next _ _ _ p => obtain ⟨_, -, _, _, a, q⟩ := p; exact one a q rfl
theorem Inv.won {g : Config (lists Q)} (I : Inv bad g) (f) : Paired (· → ·) (won _ f g) ((model' Q).bearing.unanswered 4 f g) := by
  simp only [Plain.won, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun _ => .right _ fun _ => .ret fun ⟨a, b, u⟩ => ⟨⟨a, protects_bearing.2 b⟩, new_bearing.2 fun h l ⟨r, e, en, all, _⟩ => ?_⟩
  have hon (c) : (model' Q).Honest g.log h c ↔ ¬ g.log.Corrupt c :=
    ⟨fun q b => q.2 ⟨c, rfl, b, fun z => z.1⟩, fun q => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => q (e ▸ b)⟩⟩
  obtain ⟨c, m, n, d⟩ := u r e.2 (by_contra fun no => not_le.2 (I.fit b l).2.2.2 (en.trans (card_le_card fun c hc => by
    rw [@mem_filter _ _ (_)] at hc ⊢
    exact ⟨hc.1, I.corrupt ▸ not_not.1 fun q => hc.2.elim (fun d => no ⟨c, d⟩) (· ((hon c).2 q))⟩)))
  exact d (all c m ((hon c).2 n))
omit kit
open Block.Joined (Params Members layout)
open MoulinBlock.Engine (Rest)
attribute [local irreducible] Block.Joined.handed MoulinBlock.Engine.crs layout MoulinBlock.Engine.answer MoulinBlock.Engine.real
theorem onEngine [Params] (Z : Members) (C R Q n) (A : Attacker Q Z C R) : joined Q n A ≤ forgery Q n A := by
  have enter (v e) (w : (after Q Z C R).σ) (q : Inv (· ∈ C) w.1.1) : Leaves (fun r => Inv (· ∈ C) r.2.1.1) ((rest Q Z C R).handOver v e w) := by
    rw [show (rest Q Z C R).handOver v e w = _ from if_pos trivial]
    refine Leaves.map _ ?_
    dsimp only
    split_ifs
    exacts [fun _ => ⟨q.corrupt, named_enrol q.named _ _, q.good, q.keys⟩, q]
  refine under_le { after Q Z C R with last := fun f w => (decide ·) <$> won _ f w.1.1 } (I := fun w : (after Q Z C R).σ => Inv (· ∈ C) w.1.1)
    (Inv.start C ..) (fun x w q => ?_) enter (fun a w q => decided (q.won a)) ..
  show Leaves _ ((rest Q Z C R).functionality layout x w)
  rcases x with x | ⟨_ | v, _ | _⟩ <;> simp only [Rest.functionality]
  · refine Leaves.map _ (Leaves.map _ ?_)
    cases x <;> simp only [gate] <;> (try split_ifs) <;> first | exact Inv.answer _ _ q | exact q
  · split_ifs
    exacts [fun _ => q, q]
  · exact q
  · exact q
  · split_ifs
    exacts [fun _ => enter _ _ _ q, q]
theorem covered : Covered := ⟨fun Q C A => Prog.Le.pr _ (Prog.Le.bind_leaves (leaves_play (M := model' Q) (I := Inv (· ∈ C))
  (fun s => Inv.start C s _) Inv.answer A) fun r I => (I.won r.1).le), onEngine⟩
theorem whole [Params] {κ κ' e : ℝ} (H : InNumbers (2 ^ 60) κ e) (hκ : 1.0012 * κ ≤ κ') : Whole κ' e := by
  intro Q Z C R n A k M r m ok hZ hn hr hb ha h1 h2 h3 hk r0 m0 hard B Y hY
  obtain ⟨t, u⟩ := Sizes.terms m0 hard
  rw [Sizes.tail] at u
  have y0 : 0 ≤ Y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    exacts [MoulinTracked.Signer.positive _ _, add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity)]
  exact (onEngine Z C R Q n A).trans (Sizes.add_up r0 m0 (Real.rpow_nonneg y0 e) (Nat.cast_nonneg Z.n) (by exact_mod_cast hn) (by exact_mod_cast hZ) hκ t u
    (H Q Z C R n A k M ok hn hr (by omega) ha h1 h2 h3 hk Y hY))
theorem priced : Priced := ⟨@whole .small _ _ _ Main.in_numbers.1.1 (by norm_num), @whole .large _ _ _ Main.in_numbers.2.1 (by norm_num)⟩
end Block.Listed.Plain
