import KeyMoves.Proof.BlameBind
import KeyMoves.Proof.BlameCoin
import KeyMoves.Proof.BlameReplay
import KeyMoves.Proof.BlameEcho
import KeyMoves.Proof.BlameConfirm

/-! # Names in a resharing -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {e₁ e₂ e₃ : ℝ} {q : ℕ} {w : Stage T X} {j : Role}

theorem good_iff : z.good j = true ↔ j ∈ roles z.G z.G' := by obtain ⟨_ | _, j⟩ := j <;> simp [mem_roles]
theorem Move.Ready.crew (h : z.Ready w.2.1) (r : Reached D C w.2) : Troupe D z.invite z.good w.2.1 := by
  obtain ⟨tr, r⟩ := r
  obtain ⟨⟨⟨i, hi⟩, a₂, -, a₄⟩, ⟨⟨i', hi'⟩, b₂, -, b₄⟩, -, -, c₃, -, c₅, c₆, c₇⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, j⟩ - g
    · have := a₂ j (good_old.1 g); exact ⟨(r.seat_ok (.head _) this.1).1, this.2, this.1⟩
    · have := b₂ j (good_new.1 g); exact ⟨(r.seat_ok (.head _) this.1).1, this.2, this.1⟩
  · rintro ⟨_ | _, j⟩ - g
    · obtain ⟨G, e, -⟩ := a₄ j (good_old.1 g)
      obtain ⟨x, e'⟩ := Option.isSome_iff_exists.1 (c₇ j (good_old.1 g))
      exact ⟨x.point, Option.isSome_iff_exists.2 ⟨G, e⟩, x, e', rfl⟩
    · obtain ⟨G, e, -⟩ := b₄ j (good_new.1 g)
      exact ⟨0, Option.isSome_iff_exists.2 ⟨G, e⟩, rfl⟩
  · rintro ⟨_ | _, j⟩ hj
    exacts [c₅ j (mem_roles.1 hj), c₆ j (mem_roles.1 hj)]
  · rintro (_ | _)
    exacts [(r.seat_ok (.head _) (a₂ i hi).1).2.2.2, (r.seat_ok (.head _) (b₂ i' hi').1).2.2.2]
  · rintro ⟨_ | _, i⟩ - ⟨_ | _, l⟩ - g e <;> obtain ⟨u, rfl⟩ := Prod.mk.inj e
    · exact g
    · exact good_new.2 (c₃ u.symm ▸ good_old.1 g)
    · exact good_old.2 (c₃ u ▸ good_new.1 g)
    · exact g
/-- A good role goes on only if both lists are committees that hold all invited lines. -/
theorem Goes.talk_small {ok v good u u'} (e : Goes ok (KeyMoves.talk D C A v good) u y u') (hj : j ∈ y.cast) (g : good j = true) :
    (∀ b, (v.side b).Admissible D) ∧ ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome := by
  unfold KeyMoves.talk at e
  extract_lets blank at e
  replace e := e.bind; obtain ⟨_, z₀, -, e⟩ := e
  replace e := e.memory.bind; obtain ⟨opened, z₁, g₁, e⟩ := e
  extract_lets n num at e
  replace e := e.bind; obtain ⟨_, z₂, -, e⟩ := e
  replace e := e.now.memory
  extract_lets sent nc leaf out₀ here list at e
  replace e := e.bind; obtain ⟨r, z₃, -, e⟩ := e
  replace e := e.bind; obtain ⟨_, z₄, -, e⟩ := e
  replace e := e.now.memory
  extract_lets disputes out₁ fine pairs at e
  replace e := e.bind; obtain ⟨r', z₅, -, e⟩ := e
  replace e := e.bind; obtain ⟨_, z₆, -, e⟩ := e
  replace e := e.now.memory
  extract_lets out₂ out twins at e
  replace e := e.pure
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨a, b⟩ := List.mem_filter.1 hj
  simp only [out, List.map_append, List.mem_append, not_or, decide_eq_true_eq] at b
  obtain ⟨x, hx, -⟩ := (passes_judge a).1 b.1.1.1
  obtain ⟨-, all⟩ := Goes.mapM (R := fun _ _ => True) (I := fun _ => True) (P := fun _ _ => True) (Q := fun _ (a : Role × ℕ × Option (List (Val T))) _ => a.2.2.isSome = true →
    (∀ b, (v.side b).Admissible D) ∧ ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome) (List.pairwise_of_forall fun _ _ => trivial)
    (fun j _ w a w' _ _ e => ⟨trivial, fun some => by
      obtain ⟨o, w₁, e₁, e₂⟩ := e.now.bind
      obtain ⟨rfl, rfl⟩ := e₂.pure
      obtain ⟨r, e₃, f⟩ := (leads_map ..).1 e₁
      cases f
      rcases leads_keyed e₃ with ⟨rfl, -⟩ | ⟨o, -, -, -, e₄⟩
      · cases some
      have d := Can.did e₄.can
      generalize r.2.1 = s' at d
      cases d with | invite _ _ old young lines =>
      exact ⟨fun | false => old | true => young, lines⟩, fun _ _ => ⟨fun _ _ => trivial, fun _ _ h => h⟩⟩) g₁ trivial fun _ _ => trivial
  rcases e : opened.lookup j with _ | ⟨m, _ | o⟩
  · simp [sent, g, e] at hx
  · simp [sent, g, e] at hx
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (mem_of_lookup e)
  exact all.flip.get (i := i) hi (all.length_eq ▸ hi) (by simp only [List.get_eq_getElem, e]; rfl)
theorem ends_run (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) (steady : S → A.Steady) : z.Ends D C A S (13 * q + 256) (z.run D C A)
    fun _ w => Reached D C w.2 ∧ (S → z.Ready w.2.1) ∧ (z.K.Admissible D → #(z.I \ z.G) ≤ z.K.f) := by
  rw [leadRows_eq]
  refine Move.Ends.le (Enacts.bind (q' := 9 * q + 256) (Mid := fun y _ => (y.cast.Sublist z.invite.invited ∧ (y.cast.filter z.good).length ≤ 256) ∧ True)
    ((Acted.talk hA).shows (Post := fun _ y w => (Reached D C w.2 ∧ (S → z.Ready w.2.1) ∧ (z.K.Admissible D → #(z.I \ z.G) ≤ z.K.f)) ∧
      Talked D A S z.invite z.good y w.2.1) fun t w y w' _ ⟨r, h, few⟩ e _ => ?_) (fun _ y _ _ e => ⟨⟨e.talk_cast, ?_⟩, trivial⟩)
    fun y => .given fun ⟨sub, count⟩ => .ite (fun few => .pure fun _ w _ ⟨⟨r, h, _⟩, c⟩ => ⟨r, h, c.fair.append Fair.nil.just, fun p _ e => ?_⟩) fun many => ?_) (by omega)
  · obtain ⟨u, v, c⟩ := e.talk hD.names r (fun p => (h p).crew r) steady; exact ⟨⟨u, fun p => (h p).calm (v.calm p), few⟩, c⟩
  · rcases c : y.cast.filter z.good with _ | ⟨j, l⟩
    · exact Nat.zero_le _
    obtain ⟨hj, g⟩ := List.mem_filter.1 (c ▸ List.mem_cons_self : j ∈ y.cast.filter z.good)
    obtain ⟨sides, lines⟩ := e.talk_small hj g
    have := (List.filter_sublist.trans e.talk_cast : (y.cast.filter z.good).Sublist _).length_le
    have u := card_le_card (s := z.I) (t := z.K.all) fun i hi => let ⟨_, e⟩ := Option.isSome_iff_exists.1 (lines (old i) (mem_roles.2 hi)); Com.mem_all_of_line e
    have v := card_le_card (s := z.I') (t := z.K'.all) fun i hi => let ⟨_, e⟩ := Option.isSome_iff_exists.1 (lines ⟨true, i⟩ (mem_roles.2 hi)); Com.mem_all_of_line e
    have a : z.K.N ≤ 128 := (sides false).1.2.1
    have b : z.K'.N ≤ 128 := (sides true).1.2.1
    simp only [Invite.invited, roles, List.length_append, List.length_map, length_rising, c, Com.card_all] at this u v ⊢; omega
  · replace h := h p
    have all {j} (g : z.good j = true) : j ∈ y.cast := (c.split _ (h.invited g)).2 (by rw [(List.append_eq_nil_iff.1 e).1]; nofun)
    have sides := (h.crew r).sides
    have := card_le_card (s := z.G) (t := y.S) fun i hi => mem_S.2 (all (good_old.2 hi))
    have := card_le_card (s := z.G') (t := y.S') fun i hi => mem_S'.2 (all (good_new.2 hi))
    have : z.K.threshold = z.K.N - z.K.f := (sides false).1.threshold_eq.1
    have : z.K'.threshold = z.K'.N - z.K'.f := (sides true).1.threshold_eq.1
    have := h.1.2.2.1; have := h.2.1.2.2.1; omega
  have replay (b shares lists) : z.Ends D C A S (5 * q) (z.replay D C A y b shares lists) (z.AtReplay D C A S y b shares lists) :=
    (ends_replay hD hA sub.subset).le (by omega)
  exact ((ends_deal hD hA fun seed dealOf => ends_binding hD hA fun hash => ends_coin (q' := 6 * q) hD hA (fun _ _ => (replay ..).le (by omega)) fun _ _ =>
    (ends_comb hD hA (replay _) fun _ _ => (ends_commit hD hA (ends_share hD hA fun _ => ends_echo hD hA (ends_pass hD hA (ends_store hD hA)))).le (by omega)).le
    (by omega)).le (by omega)).imp fun _ w ⟨⟨r, h, few⟩, c⟩ => ⟨⟨c.nodup, c.invited, c.apart, c.fair, c.split, by omega, by omega, r, h, steady, few, c.sides⟩, c⟩
theorem few_others {K : Com T} {G I : Finset ℕ} (many : K.N - K.f ≤ #G) (sub : G ⊆ I) (lines : ∀ j ∈ I, (K.line j).isSome) : #(I \ G) ≤ K.f := by
  have := card_le_card (s := I) (t := K.all) fun j hj => let ⟨_, e⟩ := Option.isSome_iff_exists.1 (lines j hj); Com.mem_all_of_line e
  have := K.card_all; rw [card_sdiff_of_subset sub]; omega
theorem Move.Ready.few {s : State T} (h : z.Ready s) : #(z.I \ z.G) ≤ z.K.f := few_others h.1.2.2.1 h.2.2.1 h.2.2.2.2.2.2.1

theorem thenMove_le {α : Type} {q'} (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {B : Environment T X} (hB : Law.Calls Act.opensCoin B q) {pick : X → Move T}
    {P : Move T → State T → Prop} {c : Move T → Led T X α} {E : Move T → α → State T × (ℕ → T.V) → Prop} (h : ∀ x, Enacts D C q' (fun _ => True) (c (pick x))
      (fun _ z => Reached D C z.2 ∧ P (pick x) z.2.1) fun _ a z => TrueState D C z.2.2 [z.2.1] → E (pick x) a z.2) :
    chance (thenMove D C B pick P c E) id ≤ (q + q') * 128 ^ 2 * e₁ :=
  then_le (c := fun x => c (pick x)) (P := fun x => P (pick x)) (E := fun x => E (pick x)) hD hC hB fun x =>
    (h x).mono le_rfl (fun _ h => h) (fun _ _ _ ⟨_, ⟨tr, h, _⟩, a⟩ => ⟨⟨tr, h.trace⟩, a⟩) fun _ _ _ h => h
theorem nobodyFramed : NobodyFramed := fun T D C e₁ e₂ e₃ q q' X B pick A hD hC hB hA => by
  refine (thenMove_le (q' := 13 * q' + 256) hD hC hB fun x => ?_).trans (le_of_eq (by push_cast; ring))
  by_cases linked : (pick x).Linked D
  swap; · exact (ends_run (S := False) hD hA nofun).acted.shows fun _ _ _ _ _ h => (linked h.2).elim
  refine (ends_run (S := False) hD hA nofun).mono le_rfl (fun _ h => h)
    (fun _ _ _ h => ⟨h.1, nofun, fun a => (card_le_card linked.1).trans a.2⟩) fun _ r w ⟨_, _, fair, _⟩ _ l hl c => ?_
  have g : l.1 ∉ roles (pick x).G (pick x).G' := fun g => nomatch ((fair l hl).2 (good_iff.2 g)).1.symm.trans c
  refine ⟨g, ?_⟩
  have := (fair l hl).1
  obtain ⟨⟨_ | _, i⟩, _⟩ := l
  exacts [mem_roles.2 (linked.1 (mem_sdiff.2 ⟨mem_roles.1 this, fun c => g (mem_roles.2 c)⟩)),
    mem_roles.2 (linked.2 (mem_sdiff.2 ⟨mem_roles.1 this, fun c => g (mem_roles.2 c)⟩))]
theorem namesInRows : NamesInRows := fun T D C e₁ e₂ e₃ q q' X B pick A hD hC hB hA steady => by
  refine (thenMove_le (q' := 13 * q' + 256) hD hC hB fun x => (ends_run (S := True) hD hA fun _ => steady).mono le_rfl (fun _ h => h)
    (fun _ _ _ ⟨h, a⟩ => ⟨h, fun _ => a, fun _ => a.few⟩)
    fun _ r w ⟨_, _, fair, e⟩ _ => ⟨fun l hl => ⟨(fair l hl).1, fun c g => ?_⟩, e trivial⟩).trans (le_of_eq (by push_cast; ring))
  obtain ⟨u, late⟩ := (fair l hl).2 (good_iff.2 g)
  obtain ⟨x, j, late⟩ := late trivial
  rcases c with c | c
  · cases u.symm.trans c
  · cases late.symm.trans (c x j)

end KeyMoves
