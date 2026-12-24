import MoulinUnaided.Proof.Whole.Channels.LateNetLaw
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop} {b b' : Book G It} {v v' : View G It} {s s' : Λ.σ} {T T' : Tab Λ.V}

def Plain {T : Kinds} : Step G T → Prop | .test .. | .other => True | _ => False
theorem aim_through {r j y} (h : b.through v r j = some y) (x) : ∃ st, b.aim A B v (.net r j x) = some ⟨y.1, j, y.2.1.task, st⟩ ∧
    Plain st := by
  refine ⟨_, by simp only [Book.aim, h, Option.map_some]; rfl, ?_⟩
  cases Option.filter _ _ <;> trivial
theorem aimed (hG : G.Ok) (hs : b.Sound A nb B) (hl : ¬ b.Lost A B) {x a} (ha : b.aim A B (view s) x = some a) :
    (ghost (I := I) A nb B Good view Has).Aimed ((), (b, s), T) a := by
  have thru {r j y} (h : b.through (view s) r j = some y) (st) (hd : ∀ n d m, st = .test n d m → d.1 = y.2.2.2.rid) :
      (ghost (I := I) A nb B Good view Has).Aimed ((), (b, s), T) ⟨y.1, j, y.2.1.task, st⟩ := by
    obtain ⟨-, h1, h2, h3, h4, -⟩ := of_through h
    refine ⟨fun _ => by rw [← h3]; exact congrArg (Option.map _) h2, fun n d m e ρ hρ => ⟨?_, fun _ => h4⟩⟩
    cases h1.symm.trans hρ
    exact hd n d m e ▸ root_eq hG hs hl h2 (hd n d m e ▸ h1)
  cases x with
  | start j t name => cases ha; exact ⟨fun h => (h rfl).elim, nofun⟩
  | reply c r ns held =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ha
    refine ⟨fun _ => congrArg (Option.map _) (of_sees hz).1, fun n d m e ρ hρ => ?_⟩
    dsimp only at e
    split_ifs at e
    all_goals try cases e
    rcases h : z.2.2.filter fun e => e = .one ∨ c ∈ b.met with _ | e' <;> rw [h, show b.rid c = some ρ from hρ] at e <;> cases e
    exact ⟨root_eq hG hs hl (of_sees hz).1 hρ, fun hn =>
      (of_decide_eq_true (Option.filter_eq_some_iff.1 h).2).resolve_left fun e => hn (congrArg _ e)⟩
  | gate c =>
    obtain ⟨z, hz, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨hz, h⟩ := Option.filter_eq_some_iff.1 hz
    refine ⟨fun _ => congrArg (Option.map _) (of_sees hz).1, fun n d m e ρ' hρ' => ?_⟩
    cases e; cases hρ.symm.trans hρ'
    exact ⟨root_eq hG hs hl (of_sees hz).1 hρ, fun _ => (of_decide_eq_true h).2.2⟩
  | net r j x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
    refine thru hy _ fun n d m e => ?_
    rcases h : Option.filter _ _ with _ | e' <;> rw [h] at e <;> cases e
    exact holds_rid ..
  | relay r j l g last =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact thru (Option.filter_eq_some_iff.1 hy).1 _ fun n d m e => by cases e; rfl
  | turn c x =>
    obtain ⟨w, -, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact thru hy _ nofun
  | early c l g =>
    obtain ⟨z, hz, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨hz, h⟩ := Option.filter_eq_some_iff.1 hz
    have hρ := (Option.filter_eq_some_iff.1 hρ).1
    refine ⟨fun _ => congrArg (Option.map _) (of_sees hz).1, fun n d m e ρ' hρ' => ?_⟩
    cases e; cases hρ.symm.trans hρ'
    exact ⟨root_eq hG hs hl (of_sees hz).1 hρ, fun _ => (of_decide_eq_true h).2⟩
  | other y => cases ha
theorem find_suffix {γ : Type} {l l' : List γ} (h : l <:+ l') {p : γ → Bool} {a} (e : l.reverse.find? p = some a) :
    l'.reverse.find? p = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.reverse_append, List.find?_append, e]; rfl
theorem grows (hG : G.Ok) (hz : Fine A nb B Good Has b s) (hz' : Fine A nb B Good Has b' s') (le : b.Le b') (hl : ¬ b'.Lost A B)
    (hk : ∀ i d, Has s i d → B.sealed s' d i = B.sealed s d i) :
    (ghost (I := I) A nb B Good view Has).Grows ((), (b, s), T) ((), (b', s'), T') := by
  refine ⟨hz', fun d w h => ?_, fun i n d x ⟨y, hy, h⟩ => ⟨y, le.sent.subset hy, h⟩, fun i d x j ⟨y, hy, h1, h2, h3, _⟩ => ?_⟩
  · have h : b.root d = some w := h
    unfold Book.root at h
    split_ifs at h with h'
    cases h
    exact root_eq hG hz'.sound hl (prefix_get le.runs h'.choose_spec.1) (le.rid _ _ h'.choose_spec.2)
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Told G It =>
      decide (y.seat = i ∧ y.name = .inl .one ∧ y.hold.chain A B = d))).2 ⟨y, List.mem_reverse.2 hy, decide_eq_true ⟨h1, h2, h3⟩⟩)
    have h4 := List.find?_some ht
    obtain ⟨rfl, h5, -⟩ := of_decide_eq_true h4
    simp only [Sight.tabled, sight, ht, find_suffix le.sent ht, Option.elim_some]
    exact congrFun (hk _ _ (hz.has t (List.mem_reverse.1 (List.mem_of_find?_eq_some ht)) h5)) j
variable (I A nb B Good view Has) in
structure Ready (b : Book G It) (s : Λ.σ) (T : Tab Λ.V) (o : Option B.Out × Λ.σ × Tab Λ.V) (m : Noted G It Pad Share Long) : Prop where
  gr : (ghost (I := I) A nb B Good view Has).Grows ((), (b, s), T) ((), (m.2, o.2.1), o.2.2)
  st : ∀ n d, m.2.stored A B o.2.1 n d = b.stored A B s n d ∨ m.1 = .wave n d ∧ b.stored A B s n d = none
  hz : Fine A nb B Good Has m.2 o.2.1
  hl : ¬ m.2.Lost A B
variable (hG : G.Ok) (hS : Splits A B) (hB : B.Lawful Λ Good view Has) (hz : Fine A nb B Good Has b s) {x off y N}
  {o : Option B.Out × Λ.σ × Tab Λ.V} (hd : b.deed A B nb (view s) off x = some y) (ho : o ∈ (run Λ (B.act y) (s, T)).support)
include hG in
theorem went_plain {m : Noted G It Pad Share Long} (k : Ready I A nb B Good view Has b s T o m)
    (e1 : m.2.runs = b.runs) (e2 : m.2.rid = b.rid) (e3 : m.2.gates = b.gates) (h1 : m.1 ≠ .started) (h2 : ∀ no, m.1 ≠ .gated no)
    (met : ∀ c, (c ∈ b.met → c ∈ m.2.met) ∧ (c ∈ m.2.met → c ∈ b.met ∨
      ∃ a ∈ b.aim A B (view s) x, c = a.run ∧ ∃ d y, a.step = .test (.inl .one) d y))
    (echo : ∀ n d y, m.1 = .echo n d y → n ≠ .inl .one ∧ ∃ a ∈ b.aim A B (view s) x, Plain a.step ∧
      ∃ y', b.runs[a.run]? = some y' ∧ y'.task = a.task ∧ b.rid a.run = some d.1 ∧ a.run ∈ m.2.met ∧
        ∃ t ∈ m.2.sent, t.seat = a.seat ∧ t.name = n ∧ t.hold.chain A B = d ∧ t.x = y)
    (wave : ∀ n d, m.1 = .wave n d → ∃ a ∈ b.aim A B (view s) x, Plain a.step ∧
      ∃ y', b.runs[a.run]? = some y' ∧ y'.task = a.task ∧ b.rid a.run = some d.1 ∧ ∃ g ∈ b.gates, g.rid = d.1) :
    (ghost (I := I) A nb B Good view Has).Went ((), (b, s), T) (b.aim A B (view s) x) m.1 ((), (m.2, o.2.1), o.2.2) := by
  obtain ⟨gr, st, hz', hl⟩ := k
  refine ⟨gr, fun h => (h1 h).elim, fun c => .inl (by simp only [ghost, e1]), fun a ha r l hs n d y h => ?_,
    fun c => .inl (congrFun e2 c), met, fun n d y h => ?_, fun no h => (h2 no h).elim,
    fun r => by simp only [ghost, e3]; exact ⟨id, .inl⟩, fun n d h => ?_, st⟩
  · obtain ⟨-, a', ha', h, -⟩ := echo n d y h
    cases ha.symm.trans ha'; rw [hs] at h; cases h
  · obtain ⟨h0, a, ha, h1, y', h2, h3, h4, h5, h6⟩ := echo n d y h
    exact ⟨a, ha, fun e => by { rw [e] at h1; cases h1 }, d.1, (congrFun e2 _).trans h4, h3 ▸ root_eq hG hz'.sound hl (e1 ▸ h2) (e2 ▸ h4), h6,
      fun e => (h0 e).elim, fun _ => h5⟩
  · obtain ⟨a, ha, h1, y', h2, h3, h4, h5⟩ := wave n d h
    exact ⟨a, ha, by revert h1; cases a.step <;> simp [Plain], d.1, h4, h3 ▸ root_eq hG hz'.sound hl (e1 ▸ h2) (e2 ▸ h4), h5⟩
include hG in
theorem went_pad {w : Option (Party G × ℕ × List It)} (hw : ∀ w' ∈ w, ∃ j y, b.through (view s) w'.2.1 j = some y ∧ ∃ st, b.aim A B (view s) x = some ⟨y.1, j, y.2.1.task, st⟩ ∧
    Plain st) (k : Ready I A nb B Good view Has b s T o (b.pad A B w)) : (ghost (I := I) A nb B Good view Has).Went ((), (b, s), T)
      (b.aim A B (view s) x) (b.pad A B w).1 ((), ((b.pad A B w).2, o.2.1), o.2.2) := by
  rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨w', hw', g, hg, _, e⟩ <;> rw [e] at k ⊢
  · exact went_plain hG k rfl rfl rfl nofun nofun (fun _ => ⟨id, .inl⟩) nofun nofun
  refine went_plain hG k rfl rfl rfl nofun nofun (fun _ => ⟨id, .inl⟩) nofun ?_
  rintro _ _ ⟨⟩
  obtain ⟨j, y, h1, st, h2, h3⟩ := hw w' hw'
  obtain ⟨h4, h5, h6, -⟩ := of_through h1
  cases h4.symm.trans hg
  exact ⟨_, h2, h3, _, h6, rfl, h5, _, List.mem_of_getElem? hg, rfl⟩
include hG in
theorem went_told {r j y e a m L st} {b₂ : Book G It} (hy : b.through (view s) r j = some y) (ha : b.aim A B (view s) x = some ⟨y.1, j, y.2.1.task, st⟩)
    (hs : Plain st) (hr : a.rid = y.2.2.2.rid) (e1 : b₂.runs = b.runs) (e2 : b₂.rid = b.rid) (e3 : b₂.gates = b.gates)
    (e4 : b₂.met = b.met) (k : Ready I A nb B Good view Has b s T o (b₂.echo A B j (.inr e) a m r L)) : (ghost (I := I) A nb B Good view Has).Went ((), (b, s), T) (b.aim A B (view s) x)
      (b₂.echo A B j (.inr e) a m r L).1 ((), ((b₂.echo A B j (.inr e) a m r L).2, o.2.1), o.2.2) := by
  obtain ⟨-, h1, h2, -, h3, -⟩ := of_through hy
  refine went_plain hG k e1 e2 e3 nofun nofun (fun c => ⟨fun h => e4 ▸ h, fun h => .inl (e4 ▸ h)⟩) ?_ nofun
  rintro _ _ _ ⟨⟩
  exact ⟨nofun, _, ha, hs, _, h2, rfl, h1.trans (congrArg _ hr.symm), e4 ▸ h3, _, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
include hG hS hB hz hd ho in
theorem went (hl : ¬ (b.note A B (view s) (view o.2.1) o.1 N x).2.Lost A B) : let m := b.note A B (view s) (view o.2.1) o.1 N x
    (ghost (I := I) A nb B Good view Has).Went ((), (b, s), T) (b.aim A B (view s) x) m.1 ((), (m.2, o.2.1), o.2.2) := by
  intro m
  have hn : Noting A B b _ _ _ _ x m := noting ..
  have hz' : Fine A nb B Good Has m.2 o.2.1 := hz.step hB hd ho
  have gr := grows (view := view) (T := T) (T' := o.2.2) hG hz hz' hn.le hl fun i d h => ((hB.keeps y (s, T) hz.good o ho).2.2 i d h).2
  have k : Ready I A nb B Good view Has b s T o m := ⟨gr, stored_step (N := N) hS hB hz hd ho, hz', hl⟩
  have le := hn.le
  clear gr
  clear_value m
  cases hn with
  | idle | offered => exact went_plain hG k rfl rfl rfl nofun nofun (fun _ => ⟨id, .inl⟩) nofun nofun
  | started j t name =>
    obtain ⟨⟨h1, h2, -⟩, -⟩ := Option.ite_none_right_eq_some.1 hd
    refine ⟨k.gr, fun _ => ⟨_, rfl, rfl, by simp [ghost], by simp [ghost], h1, h2⟩, fun c => ?_, nofun, fun _ => .inl rfl,
      fun _ => ⟨id, .inl⟩, nofun, nofun, fun _ => ⟨id, .inl⟩, nofun, k.st⟩
    by_cases hc : c = b.runs.length
    · exact .inr ⟨rfl, _, rfl, hc⟩
    · refine .inl (congrArg (Option.map _) ?_)
      rcases lt_or_gt_of_ne hc with h | h
      · exact List.getElem?_append_left h
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
  | first c r ns held y d e d' m _ h1 h2 _ h3 h4 =>
    have ha : b.aim A B (view s) (.reply c r ns held) = some ⟨c, y.seat, y.task, .first (y.named, (parties y.task).map ns)
        (if Reshares y.task then .inr y.named else .inl y.named.roster)⟩ := by simp only [Book.aim, h1, Option.map_some, h2, if_true]
    have hr : (b.first A B c y ns d' m).2.rid c = some (y.named, (parties y.task).map ns) := Function.update_self ..
    rw [ha]
    refine ⟨k.gr, nofun, fun _ => .inl rfl, ?_, fun c' => ?_, fun _ => ⟨id, .inl⟩, ?_, nofun, fun _ => ⟨id, .inl⟩, nofun, k.st⟩
    · rintro _ ⟨⟩ _ _ ⟨⟩ _ _ _ ⟨⟩
      refine ⟨rfl, h4, hr, fun c' j t h5 h6 => ?_⟩
      obtain ⟨y', hy', ⟨⟩⟩ := Option.map_eq_some_iff.1 h5
      have := rid_eq hG k.hz.sound (names_of k.hl) (le.rid _ _ h6) hr hy' (of_sees h1).1
      refine ⟨fun e => ?_, this.1⟩
      cases this.2 (by_contra fun h => k.hl (.inl h)) e
      cases h4.symm.trans h6
    · by_cases hc : c' = c
      exacts [.inr ⟨_, rfl, hc, ⟨_, _, rfl⟩, _, _, _, rfl⟩, .inl (Function.update_of_ne hc ..)]
    · rintro _ _ _ ⟨⟩
      exact ⟨_, rfl, nofun, _, hr, root_eq hG k.hz.sound k.hl (of_sees h1).1 hr, ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl⟩,
        fun _ => ⟨_, _, rfl⟩, fun h => (h rfl).elim⟩
  | next c r ns held y d e d' e' ρ n m _ h1 h2 _ h3 =>
    obtain ⟨st', ha, hs, hm⟩ : ∃ st, b.aim A B (view s) (.reply c r ns held) = some ⟨c, y.seat, y.task, st⟩ ∧ Plain st ∧
        (e = some .one → ∃ d y, st = .test (.inl .one) d y) := by
      refine ⟨_, by simp only [Book.aim, h1, Option.map_some, h2, if_false]; rfl, ?_, ?_⟩
      · rw [h3]; cases Option.filter _ _ <;> trivial
      · rintro rfl; rw [h3]; exact ⟨_, _, by simp only [Option.filter_some, true_or, decide_true, if_true]; rfl⟩
    have met (c') : (c' ∈ b.met → c' ∈ if e = some .one then c :: b.met else b.met) ∧ ((c' ∈ if e = some .one then c :: b.met else b.met) →
        c' ∈ b.met ∨ ∃ a ∈ b.aim A B (view s) (.reply c r ns held), c' = a.run ∧ ∃ d y, a.step = .test (.inl .one) d y) := by
      split_ifs with h
      · exact ⟨List.mem_cons_of_mem _, fun h' => (List.mem_cons.1 h').symm.imp_right fun h' => ⟨_, ha, h', hm h⟩⟩
      · exact ⟨id, .inl⟩
    rcases next_cases (A := A) (B := B) (b := { b with met := if e = some .one then c :: b.met else b.met }) (c := c) (j := y.seat) n
      ⟨y.seat ∈ y.task.old, d', ρ, []⟩ m with e | ⟨_, h4, h5, e⟩ <;> rw [e] at k ⊢
    · exact went_plain hG k rfl rfl rfl nofun nofun met nofun nofun
    · refine went_plain hG k rfl rfl rfl nofun nofun met ?_ nofun
      rintro _ _ _ ⟨⟩
      exact ⟨fun e => h4 (Sum.inl.inj e), _, ha, hs, _, (of_sees h1).1, rfl, h3, h5, _, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
  | gated c z ρ _ h1 h2 =>
    obtain ⟨z', ρ', -, -, h4, h5, -, -, ha⟩ := of_deed_gate hd
    cases h2.symm.trans h4
    rw [ha]
    refine ⟨k.gr, nofun, fun _ => .inl rfl, fun _ _ _ _ _ _ _ _ h => (by cases h), fun _ => .inl rfl, fun _ => ⟨id, .inl⟩, fun _ _ _ h => (by cases h), fun _ _ => ⟨_, rfl, ⟨_, _, rfl⟩, ?_⟩,
      fun r => ⟨fun ⟨g, hg, e⟩ => ⟨g, List.mem_append_left _ hg, e⟩, fun ⟨g, hg, e⟩ => ?_⟩, fun _ _ h => (by cases h), k.st⟩
    · intro r hr
      cases h2.symm.trans hr
      exact ⟨fun ⟨g, hg, e⟩ => h5 g hg e, _, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · refine (List.mem_append.1 hg).imp (fun h => ⟨g, h, e⟩) fun h => ⟨⟨_, rfl⟩, _, rfl, ?_⟩
      cases List.mem_singleton.1 h; exact e ▸ h2
  | opened r j i z h1 h2 h3 =>
    refine went_pad hG (fun w hw => ⟨j, z, ?_, aim_through h2 i⟩) k
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    have := hB.pads _ (s, T) hz.good o ho
    simp only [moved, h3, if_true, show (view o.2.1).waves.getLast? = some w from hw, h1, filter_true] at this
    exact this.2.2 ▸ h2
  | turned c i h1 =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨w', hw', ha'⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨z, h2, rfl⟩ := Option.map_eq_some_iff.1 ha'
    refine went_pad hG (fun w hw => ⟨w'.1, z, ?_, _, ha, trivial⟩) k
    have := hB.pads _ (s, T) hz.good o ho
    simp only [moved, show (view o.2.1).waves[c]? = some w from hw, h1, filter_true] at this
    obtain ⟨w'', h3, h4⟩ := this.2.2
    cases hw'.symm.trans h3
    exact h4 ▸ h2
  | told r j i z e m h1 =>
    obtain ⟨_, ha, hs⟩ := aim_through (A := A) h1 i
    exact went_told hG h1 ha hs (holds_rid ..) rfl rfl rfl rfl k
  | took r j l g last z _ h1 _ e =>
    subst e
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 hd
    have ha := (Option.filter_eq_some_iff.1 ha).1
    obtain ⟨z', h2, rfl⟩ := Option.map_eq_some_iff.1 ha
    cases h1.symm.trans (Option.filter_eq_some_iff.1 h2).1
    exact went_told hG h1 ha trivial (holds_rid ..) rfl rfl rfl rfl k
end MoulinUnaided.Whole.DigestLayer
