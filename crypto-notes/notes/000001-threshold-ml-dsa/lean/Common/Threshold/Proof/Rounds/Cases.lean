import Common.Threshold.Statement.Rounds.Cases
import Common.Threshold.Proof.Rounds.Controls
/-! # Proofs for the small schemes: votes, silent signers, marks, and the premises of the controls -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal

section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {w : Log S} {K : Coordinator S} {M : Model S}
theorem holds_given_iff {l : List (Record S)} (n : ∀ q ∈ l, q.verdict.key = none) {h c} : Holds w l h c ↔ S.given w.pub h := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have no : ∀ h D, ¬ q.Made w h D := fun h D ⟨_, e, _⟩ => by rw [n q List.mem_cons_self] at e; cases e
    exact ⟨fun x => x.elim (fun ⟨D, m, _⟩ => absurd m (no _ _)) fun x => (ih fun q hq => n q (List.mem_cons_of_mem _ hq)).1 x.2,
      fun x => .inr ⟨fun h D m => absurd m (no _ _), (ih fun q hq => n q (List.mem_cons_of_mem _ hq)).2 x⟩⟩
/-- The rule for goals that are never won. -/
theorem adv_zero {g : (x : O) → RO x} (B : Cheaters S) (C : Finset τ.Id) (n : ℕ)
    (P : ℕ → Log S → Record S → List (Record S) → Prop → Prog O RO Prop) (Inv : K.Mem → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv K.fresh (fun _ => none) [] (start C r))
    (between : ∀ m l a b, Inv m a.1 l a.2 → Moves g K B.name M a b → Inv m b.1 l b.2)
    (session : ∀ m u l c t, Inv m u l c → Leads g K B.name M t l (K.lead c.log.pub B.name t m) (u, [], c) fun x z =>
      Inv x.2 z.1 (closing t l x.1 z) z.2.2 ∧ (t.Safe M z.2.2.log → (K.authentic → Authentic z.2.2.log (closing t l x.1 z)) →
        ∀ d ∈ (fixed g (K.done B.name M z.2.2.log ⟨t, z.2.1, x.1⟩ l)).support, Leaves Not (P B.name z.2.2.log ⟨t, z.2.1, x.1⟩ l d))) :
    K.adv B M (.fixed g) C n (fun s => K.goal s M (P s)) = 0 :=
  le_antisymm ((adv_le B C n P (ε := 0) (by simp) Inv init between (fun m u l c t i => (session m u l c t i).mono fun _ _ h => h.1)
    fun m u l c t i => ((session m u l c t i).mono fun _ _ h =>
      (goal_zero fun a b d hd e he => leaves_support g _ (h.2 a b d hd) e he).le).value_le).trans_eq rfl) (Env.pr_nonneg _ _)
theorem beside_ite {α : Type} {lie} {V : α → Prop} {c : Prop} [Decidable c] {p q : Prog (Act S) Act.Reply α}
    (a : c → Beside lie V p) (b : ¬ c → Beside lie V q) : Beside lie V (if c then p else q) := by
  split_ifs with h; exacts [a h, b h]
theorem sign_parties (h : Holding τ) (P m) : (Task.sign h P m).parties = P := by simp [Task.parties, Task.old, Task.new]
/-- On a holding that was neither given nor made, nobody of the pool is able. -/
theorem unable {s l h P m rs v c} (n : ∀ q ∈ l, q.verdict.key = none) (ng : ¬ S.given w.pub h) (hc : c ∈ P) :
    ¬ K.Able s w ⟨.sign h P m, rs, v⟩ l c := fun a => ng ((holds_given_iff n).1 (a.2.1 (h, P) rfl hc))
theorem stands_silent {s r l c} (hc : c ∈ r.task.parties) (h : ¬ w.Clean c ∨ ¬ K.Able s w r l c ∨ r.Missed c) :
    K.Stands s w r l 1 ⟨{c}, true⟩ :=
  ⟨by simpa using hc, by simp, c, mem_singleton_self _, h.imp_right fun h => ⟨rfl, fun q => h.elim (· q.1) fun m => q.2 (.inl m)⟩⟩
end

theorem badVote : BadVote := by
  intro Q R Γ code m x k hx M gull meek
  let t (_ : Fin 2 → Γ.PK) : Task (VoteTypes 2 Γ) := .sign (pairRequest m 0).share univ m
  let lie (c : Fin 2) : Option (Option (votes (Γ := Γ) code fair).Out) :=
    if c = 1 then some (some (some (0, 1, ((2, univ), m), x))) else none
  have D : ∀ names, Driven (tally code names) M {1} t lie := fun names => leaves_all _ fun r =>
    ⟨fun _ _ e => e, fun c o e => ⟨c, by by_contra n; simp [lie, mem_singleton.not.1 n] at e, rfl⟩, ⟨2, univ, ()⟩, univ,
      .inr ⟨_, m, rfl, rfl, trivial⟩, subset_rfl, fun c _ => ⟨c, rfl⟩, by
        have : ({c ∈ (univ : Finset (Fin 2)) | Bad (votes (Γ := Γ) code fair) {1} r.1 c} : Finset (Fin 2)) = {1} := by
          ext c; simp [Bad, eq_comm]
        simp only [M, Model.static]; rw [this]; simp⟩
  have win : ∀ names (win : ℕ → Goal _ _), (∀ g r c, Ending (tally code names) M {1} t 0 lie r c.log →
      (∃ D, 1 ∈ D ∧ r.verdict.found = names D) → (∀ d ∈ (fixed g ((tally code names).done 0 M c.log r [])).support, ¬ d) → Sure g (win 0 [r] c)) →
      FixedAndRandom fun E => (tally code names).adv (badVoter code m x) M E {1} 1 win = 1 := fun names win h => always fun g => by
    refine stubborn_wins (D names) (fun _ v _ => (∃ D, 1 ∈ D ∧ v.found = names D) ∧ ∃ got, v.sig = some got ∧ got 1 = some x)
      (fun _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial) (fun pub inj car b u c B y hy => ?_) win
      fun r u c e ⟨v, got, a₁, a₂⟩ _ => h g r c e v fun d hd => ?_
    · obtain ⟨B', H⟩ := B.round inj car hy
      have o₁ := ((H 1).1 _ (if_pos rfl)).2 (Option.isSome_iff_exists.2 ⟨_, sent_some.2 ⟨rfl, by simp [t, sign_parties],
        by simp [tally], fun y e => by cases e; exact ⟨⟨rfl, rfl, subset_rfl⟩, nofun⟩⟩⟩)
      show Runs _ _ _ _ _ _ (Prog.via _ _ >>= _) _ _ _
      refine (runs_bind _ _ _ _ _).2 (runs_oracles_via _ _ _ fun ok hok => ⟨⟨⟨_, ?_, rfl⟩, _, rfl, ?_⟩, B'⟩)
      · have := mem_support_each g _ ok hok 1
        dsimp only at this o₁
        erw [o₁] at this
        simpa using leaves_support g _ (hx _) _ this
      · dsimp only at o₁ ⊢; erw [o₁]; rfl
    · simp only [Coordinator.done, e.task, t, a₁, Option.elim] at hd
      rw [mem_support_fixed_bind] at hd
      obtain ⟨ok, hok, hd⟩ := hd
      have := mem_support_each g _ ok hok 1
      rw [a₂] at this
      have no := leaves_support g _ (hx _) _ this
      rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]
      exact not_le.2 (lt_of_le_of_lt (card_le_card (t := {0}) fun c hc => by
        have := (mem_filter.1 hc).2; fin_cases c; simp; exact absurd this no) (by simp [pairRequest]))
  have has : ∀ pub, (t pub).Has {} fun _ => True := fun _ => ⟨fun x hx => by cases hx; simp [pairRequest], nofun⟩
  refine ⟨(win _ _ fun g r c e ⟨D, a, b⟩ _ => goal_sure e.safe (fun _ => e.links) fun d _ => sure_pure ?_).and
    (win _ _ fun g r c e ⟨D, a, b⟩ u => goal_sure e.safe (fun _ => e.links) fun d hd =>
      sure_pure ⟨e.due, e.has has, u d hd, by simp [b]⟩), fun names => win _ _ fun g r c e _ u =>
      goal_sure e.safe (fun _ => e.links) fun d hd => sure_pure ⟨e.links, e.due, e.has has, u d hd, fun f hf q => ?_,
        fun x hx => ⟨fun _ _ => ?_, fun _ _ _ _ => e.nore _ _ _ _ _⟩, fun _ _ q => e.alone q.1, nofun⟩⟩
  · rw [if_neg (ne_empty_of_mem a)] at b
    exact ⟨_, b ▸ List.mem_singleton_self _, e.unfounded (.inr (.inr (by simp [Bad, lie])))⟩
  rotate_left
  · rw [e.task] at hx; cases hx; rfl
  · have hf : f ∈ r.frames := by simpa using hf
    by_cases c₁ : f.card = 1
    · rw [(e.heard f hf).1 _ (by rw [c₁]; exact if_pos rfl)] at q; cases q
    · have nb : ¬ Bad (votes (Γ := Γ) code fair) {1} c.log.pub f.card := by simpa [Bad, eq_comm] using c₁
      exact ⟨(e.clean _ (e.within f hf)).2 nb, e.timely _ (if_neg c₁) nb f hf rfl⟩

theorem hollow_drives {X Y : Type} {S : Scheme (HollowTypes X Y) Empty fun _ => Unit} (K : Coordinator S)
    (M : Model S) (card : ∀ y i, S.card y i = i) (giv : ∀ y, S.given y ⟨y, 2, univ, ()⟩) (sg : ∀ y, K.signs y 0)
    (tol : M.tolerates ⟨2, univ, ()⟩ ∅) : Driven K M ∅ (fun y => .sign ⟨y, 2, univ, ()⟩ univ 0) fun _ => none :=
  leaves_all _ fun r => ⟨fun a b e => by rwa [card, card] at e, nofun, ⟨2, univ, ()⟩, univ, .inr ⟨_, 0, rfl, giv _, sg _⟩, subset_rfl,
    fun c _ => ⟨c, card _ _⟩, by rw [filter_false_of_mem fun c _ => not_bad _ _]; exact tol⟩
theorem thiefFails : ThiefFails := by
  intro X Y f keys M
  refine (hollow_drives _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) (by simp [M, Model.static])).wins
    ((ruleBinds _ _ _ _ (thief f keys) M _ 0 {} (.inl ()) (fun w i run x al c z => ?_)
    (fun y o ho => ⟨rfl, fun h P m _ x hx => ?_⟩) fun _ _ => Task.Has.mono (need := {}) (P := fun _ => True)
      ⟨fun x hx => by cases hx; simp, fun x hx => by cases hx⟩ le_rfl le_rfl fun _ _ _ => ⟨rfl, not_bad _ _⟩).1 _)
  · rcases x with x | x | x
    exacts [rfl, rfl, absurd rfl al]
  · rcases ho 0 _ rfl with e | e <;> (dsimp only at hx; rw [e] at hx; cases hx)
theorem inverter_zero {X Y : Type} {f : X → Y} {keys : PMF X} (M : Model (hollow f keys)) (B : Cheaters (hollow f keys)) (C n)
    (P : ℕ → Log (hollow f keys) → Record (hollow f keys) → List (Record (hollow f keys)) → Prop → Prog Empty (fun _ => Unit) Prop)
    (h : ∀ (w : Log (hollow f keys)) t v l d, (∀ q ∈ l, q.verdict.key = none) → t.Safe M w →
      ((d ∨ ¬ (inverter f keys).Due w.pub t) ∧ v.found = [] ∨ ∃ h P m, t = .sign h P m ∧ h ≠ ⟨w.pub, 2, univ, ()⟩ ∧
        v.found = P.toList.map fun c => ⟨{c}, true⟩) → Leaves Not (P B.name w ⟨t, [], v⟩ l d)) :
    (inverter f keys).adv B M (.fixed fun x => x.elim) C n (fun s => (inverter f keys).goal s M (P s)) = 0 := by
  refine adv_zero B C n P (fun _ _ l c => (∃ x, f x = c.log.pub) ∧ ∀ q ∈ l, q.verdict.key = none) (fun r hr => ⟨?_, nofun⟩)
    (fun _ _ _ _ i m => ⟨m.pub ▸ i.1, i.2⟩) fun _ _ l c t i => And.intro ⟨i.1, fun q hq => (List.mem_cons.1 hq).elim (fun e => ?_) (i.2 q)⟩
      fun safe _ d hd => h _ _ _ _ d i.2 safe ?_
  · rw [fixed_map, PMF.mem_support_map_iff] at hr; obtain ⟨x, -, rfl⟩ := hr; exact ⟨x, rfl⟩
  · subst e; dsimp only; split; split_ifs; all_goals rfl
  · cases t with
    | sign h P m =>
      by_cases e : h = ⟨c.log.pub, 2, univ, ()⟩
      · subst e
        simp only [Coordinator.done, if_true, dif_pos i.1, Option.elim, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd
        exact .inl ⟨.inl (hd ▸ i.1.choose_spec), by simp⟩
      · exact .inr ⟨h, P, m, rfl, e, by simp [e]⟩
    | prepare h P => exact .inl ⟨.inl (by simpa [Coordinator.done] using hd), rfl⟩
    | _ => exact .inl ⟨.inr fun q => q.2.2, rfl⟩
theorem inverterForges : InverterForges := by
  intro X Y f keys K M B
  refine ⟨fun B C n => ?_, ?_, fun f₀ => ?_⟩
  · intro a
    have pos : ∀ {w : Log (hollow f keys)} {h P m}, (Task.sign h P m).Safe M w → 0 < h.com.T := fun s =>
      (Nat.zero_le _).trans_lt (s.2.2 _ rfl).1.1
    refine ⟨inverter_zero M B C n _ ?_, inverter_zero M B C n _ ?_, inverter_zero M B C n _ ?_, inverter_zero M B C n _ ?_⟩ <;> intro w t v l d n safe H
    · rintro ⟨-, du, nd, has⟩
      rcases H with ⟨H, -⟩ | ⟨h, P, m, rfl, ne, -⟩
      · exact nd.elim (fun nd => H.elim nd (· du)) nofun
      · have := has.1 _ rfl
        obtain ⟨c, hc⟩ := card_pos.1 ((pos safe).trans_le this)
        have := (@mem_filter _ _ (_) _ _).1 hc
        exact unable n ne this.1 this.2.1
    · rintro ⟨x, hx, ns⟩
      rcases H with ⟨-, H⟩ | ⟨h, P, m, rfl, ne, H⟩ <;> simp only [H] at hx
      · cases hx
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact ns (stands_silent (by simpa [sign_parties] using hc) (.inr (.inl (unable n ne (mem_toList.1 hc)))))
    · rintro ⟨du, has, nd, ns⟩
      rcases H with ⟨H, -⟩ | ⟨h, P, m, rfl, ne, H⟩
      · exact H.elim nd (· du)
      · obtain ⟨c, hc⟩ : P.Nonempty := card_pos.1 ((pos safe).trans_le (by simpa using has.1 _ rfl))
        exact ns _ (H ▸ List.mem_map.2 ⟨c, mem_toList.2 hc, rfl⟩)
          (stands_silent (by simpa [sign_parties] using hc) (.inr (.inl (unable n ne hc))))
    · rintro ⟨-, du, has, nd, -, ho, -⟩
      rcases H with ⟨H, -⟩ | ⟨h, P, m, rfl, ne, -⟩
      · exact H.elim nd (· du)
      · obtain ⟨c, hc⟩ : P.Nonempty := card_pos.1 ((pos safe).trans_le (by simpa using has.1 _ rfl))
        exact ne ((holds_given_iff n).1 ((ho _ rfl).1 c hc))
  · refine pr_one _ _ (leaves_bind _ _ (leaves_play M _ keys _ rfl fun x => ?_))
    have e : ∃ y, f y = f x := ⟨x, rfl⟩
    have cl : ∀ c, (Log.mk (S := hollow f keys) (f x) []).Clean c := fun c => ⟨⟨c, rfl, trivial⟩, by simp [Log.Party, Log.Corrupt]⟩
    show Leaves (fun v => v) (K.served M {} 0 [⟨.sign ⟨f x, 2, univ, ()⟩ univ 0, [], if _ then _ else _⟩] ⟨⟨f x, []⟩, _, _⟩)
    erw [if_pos rfl, dif_pos e]
    exact ⟨safe_of (C := ∅) (fun _ _ e => e) (by simp [Log.Corrupt]) (.inr ⟨_, _, rfl, rfl⟩) (fun c _ => ⟨c, rfl⟩)
      (by rw [filter_false_of_mem fun c _ => not_bad _ _]; simp [M, Model.adaptive, Model.static]) (by simp) (by simp [Log.Started]),
      fun _ => nofun, fun _ _ _ x => x.elim, ⟨fun y hy => by cases hy; exact subset_rfl, nofun, trivial⟩,
      ⟨fun y hy => by cases hy; simp, nofun⟩, e.choose_spec,
      ⟨_, _, rfl⟩, by simp, fun c _ => ⟨⟨c, rfl, trivial⟩, fun q => ⟨q, fun y hy _ => by cases hy; rfl, fun z => z.2⟩⟩⟩
  · intro origin
    refine ⟨breaks_of M (adaptive_below _) _ ∅ _ (leaves_play M _ keys _ rfl fun x => ?_), fun x => trivial⟩
    have e : ∃ y, f y = f x := ⟨x, rfl⟩
    show Counts M ((forgeryOf origin [⟨.sign ⟨f x, 2, univ, ()⟩ univ 0, [], if _ then _ else _⟩]).getD f₀, ⟨⟨f x, []⟩, _, _⟩)
    erw [if_pos rfl, dif_pos e]
    have : forgeryOf origin [⟨.sign ⟨f x, 2, univ, ()⟩ univ 0, [], { sig := some e.choose }⟩] =
        some ⟨⟨f x, 2, univ, ()⟩, 0, e.choose⟩ := if_pos rfl
    rw [this]
    exact ⟨e.choose_spec, .inl rfl, fit_of_clean (S := hollow f keys) (fun c => c.T - 1) ⟨f x, []⟩ ⟨f x, 2, univ, ()⟩ (by simp)
      (fun c => ⟨c, rfl⟩) (by simp [Log.Corrupt]), by simp [Log.Started],
      by simp [Log.Started]⟩

theorem marksAreUneven : MarksAreUneven := by
  intro Id X O RO ⟨i⟩ ⟨x⟩ Impartial
  refine ⟨⟨fun bad bad' i x z a b => by cases x <;> simp [audit, a, b], fun _ _ _ => rfl, fun h => ?_⟩, fun _ _ _ => rfl, fun h => ?_⟩
  · have k : ((), [(i, True)]) = ((), [(i, False)]) := Prog.ret.inj (h (fun _ => True) (fun _ => False) i true [])
    simp at k
  · have := h (fun _ => True) (fun _ => False) i (some (i, x)) []
    simp only [tapped, pure] at this
    simp at this

theorem polling_beside {b v n name t lie} {V : Verdict (JointTypes 3) → Prop} (h : V v)
    (h' : b = true → (∀ c, lie c ≠ some none) → V { v with sig := some () }) :
    Beside lie (V ·.1) ((polling b v n).lead () name t ()) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro o ho
    exact beside_ite (fun q => h' q.1 fun c e => by have := q.2 c; rcases ho c _ e with e | e <;> simp [e] at this) fun _ => ih
theorem controlsApply : ControlsApply := by
  unfold ControlsApply
  intro M t u off n name
  have bad : ∀ j c : Fin 3, Bad burning {j} () c ↔ c = j := fun j c => by simp [Bad, eq_comm]
  have dr : ∀ b v C lie t' P, #C ≤ 1 → (∀ c o, lie c ≠ some (some o)) → (t' = t P ∨ t' = u ∧ P = univ) →
      Drives (polling b v n) M C t' lie () := fun b v C lie t' P hC hl ht =>
    ⟨fun _ _ e => e, fun c o e => absurd e (hl c o), ⟨2, univ, ()⟩, P, ht.elim
      (fun e => .inr ⟨(), 0, e ▸ rfl, rfl, trivial⟩) fun e => .inl ⟨by rw [e.1, e.2], trivial⟩,
      subset_univ _, fun c _ => ⟨c, rfl⟩, by
        have : ({c ∈ (univ : Finset (Fin 3)) | Bad burning C () c} : Finset (Fin 3)) = C := by ext c; simp [Bad]
        simp only [M, Model.static]; rw [this]; omega⟩
  have of : ∀ j c o, off j c ≠ some (some o) := fun j c o => by simp only [off, silentAt]; split_ifs <;> simp
  have mute : ∀ j {p : Prop}, (∀ c, off j c ≠ some none) → p := fun j _ h => absurd (if_pos rfl) (h j)
  have out : ¬ ({0, 2} : Finset (Fin 3)) ⊆ (t {0, 1} ()).parties := by rw [sign_parties]; decide
  have out' : ¬ ({2} : Finset (Fin 3)) ⊆ (t {0, 1} ()).parties := by rw [sign_parties]; decide
  have en : ∀ {b v t' lie} {V : Unit → Verdict (JointTypes 3) → Prop}, V () v →
      (b = true → (∀ c, lie c ≠ some none) → V () { v with sig := some () }) → Ends (polling b v n) t' name lie V :=
    fun h h' _ => polling_beside h h'
  refine ⟨fun b v j P => ⟨dr _ _ _ _ _ P (by simp) nofun (.inl rfl), dr _ _ _ _ _ P (by simp) (of j) (.inl rfl),
      dr _ _ _ _ _ _ (by simp) nofun (.inr ⟨rfl, rfl⟩), dr _ _ _ _ _ _ (by simp) (of j) (.inr ⟨rfl, rfl⟩)⟩,
    ⟨en ⟨rfl, nofun⟩ nofun, fun _ _ => Task.Has.mono (need := {}) (P := fun _ => True) ⟨fun x hx => by cases hx; simp, nofun⟩
      le_rfl le_rfl fun _ _ _ => ⟨rfl, not_bad _ _⟩⟩,
    ⟨en ⟨rfl, nofun⟩ fun _ => mute 2, fun _ _ => ⟨fun x hx => ?_, nofun⟩⟩,
    ⟨en ⟨⟨rfl, nofun⟩, fun f hf => List.mem_singleton.1 hf ▸ .inl out'⟩ fun _ => mute 1, fun x hx => by cases hx; simp, nofun⟩,
    en ⟨⟨{0}, true⟩, List.mem_map.2 ⟨0, mem_toList.2 (mem_univ _), rfl⟩, .inr (.inr fun c hc => by
      obtain rfl := mem_singleton.1 hc; exact ⟨fun q => absurd ((bad _ _).1 q) (by decide), fun _ => if_neg (by decide)⟩)⟩ fun _ => mute 2,
    en ⟨_, List.mem_singleton_self _, .inl out⟩ fun _ => mute 2,
    en ⟨_, rfl, ?_⟩ (fun q => by cases q), fun _ _ _ _ _ => by simp [Leaves], fun named => ⟨?_, ?_⟩⟩
  · cases hx
    exact le_trans (by decide : 2 ≤ #({0, 1} : Finset (Fin 3))) (card_le_card fun c hc => (@mem_filter _ _ (_) _ _).2
      ⟨mem_univ _, have : c ≠ 2 := by revert c; decide
        ⟨if_neg this, fun q => this ((bad _ _).1 q)⟩⟩)
  · exact lt_of_le_of_lt (card_le_card (t := {0}) fun c hc => by
      have := (@mem_filter _ _ (_) _ _).1 hc
      exact (by decide : ∀ c : Fin 3, c ∈ ({0, 2} : Finset (Fin 3)) → c ≠ 2 → c ∈ ({0} : Finset (Fin 3))) c this.1
        fun q => this.2 ((bad _ _).2 q)) (by decide)
  · simp only [ne_eq, not_true_eq_false, if_false]
    exact fun _ => .inl fun _ _ _ => rfl
  · exact ⟨fun _ _ e => e, nofun, ⟨2, univ, ()⟩, univ, .inr ⟨(), 0, rfl, rfl, trivial⟩, subset_rfl, fun c _ => ⟨c, rfl⟩, by
      rw [filter_false_of_mem fun c _ => not_bad _ _]; simp [Model.adaptive, Model.static]⟩
end Common.Threshold.Rounds
