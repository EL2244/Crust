import MoulinCores.Proof.Wire.PledgedRuns

/-! # A pledge costs nothing -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer Joined.Second
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {N : Counts} {key : Key} {ν : Vec 5 Short → PMF Pair} {π : Open p}
  {W : Desk R} {V : Vault p} {y : Name → p.Party → Vec 5 Fq} {L : List Name} {off : Name → Vec 6 Fq}

theorem step_enter (h : Good C (((W, V, y), π), L, off)) (n i j E δ named marks) :
    Step C C' N key ν (.inl (.inr (.call (.act n (.enter i j E δ)) named marks))) (((W, V, y), π), L, off) := by
  by_cases m : j ∈ lag π V (n, i)
  swap
  · exact step_plain h (x := .act n (.enter i j E δ)) m _ _ (if_neg fun e => m (by rw [show lag π V (n, i) = {j} from e]; simp)) rfl fun τ => by
      simp only [redeem, both, if_neg m]
  have ne : π (n, i) ≠ none := fun e => by simp [lag, e] at m
  have lg : lag π V (n, i) = (V.tries (n, i)).plan.honest \ (V.tries (n, i)).entered := if_neg ne
  obtain ⟨hk, st⟩ := h.1.pledged _ ne
  obtain ⟨r, hr, -, -, up', b₁, -, b₃, -⟩ := h.1.facts st
  have hj := mem_sdiff.1 (lg ▸ m)
  have sub : (V.tries (n, i)).entered ⊆ (V.tries (n, i)).plan.honest := fun l m => by
    obtain ⟨r', x, z, -⟩ := h.1.tidy.status l n (h.1.tidy.entered _ l (b₃ ▸ m)).2
    cases x.symm.trans hr; exact b₁ ▸ z
  have last : insert j (V.tries (n, i)).entered = (V.tries (n, i)).plan.honest ↔ (lag π V (n, i)).erase j = ∅ := by
    rw [lg, ← sdiff_insert, sdiff_eq_empty_iff_subset]
    exact ⟨Eq.ge, (insert_subset hj.1 sub).antisymm⟩
  have one : lag π V (n, i) = {j} ↔ (lag π V (n, i)).erase j = ∅ := ⟨fun e => by rw [e, erase_singleton], fun e => by rw [← insert_erase m, e]; rfl⟩
  obtain ⟨a, b⟩ := move_entry (ν := ν) (C := C) (C' := C') (N := N) (key := key) (W := W) (V := V) (y := y) (a := (n, i)) (j := j)
    ⟨hk, by simp [hr], up' j (b₁ ▸ hj.1), st, b₃ ▸ hj.2⟩ E δ named marks _ rfl
  have pl : pledged ν C C' N key (.inl (.inr (.call (.act n (.enter i j E δ)) named marks))) ((W, V, y), π) =
      (fun r => (r.1, r.2, π)) <$> moveWith ν C C' N key (.call (.act n (.enter i j E δ)) named marks) (W, V, y) := rfl
  have gh : ghost (.inl (.inr (.call (.act n (.enter i j E δ)) named marks))) (((W, V, y), π), L, off) =
      (L, if (lag π V (n, i)).erase j = ∅ then update off (n, i) E else off) := by
    simp only [ghost, one]; split_ifs <;> rfl
  have zero : off (n, i) = 0 := h.2.2 _ (.inr (ne_empty_of_mem m))
  rw [Step, virt, pl, gh, Functor.map_map]
  refine ⟨?_, (Ends.map_iff _ _).2 (b.mono ?_)⟩
  swap
  · rintro _ ⟨z, d, e⟩
    simp only [Good, e, lag_enter m]
    have bk := booked (N := N) h.1.tidy (.act n (.enter i j E δ))
    obtain ⟨k, hk'⟩ := Option.ne_none_iff_exists'.1 hk
    rw [Book.step, hk', show W.book.requests[n]? = _ from hr] at bk
    simp only [Book.act, if_pos (And.intro (up' j (b₁ ▸ hj.1)) (And.intro st (b₃ ▸ hj.2)))] at bk
    have bk := bk 0
    refine ⟨⟨bk.1, fun c s r' x => ?_, h.1.pledged⟩, h.2.1, fun c s => ?_⟩
    · have := h.1.tied c s r' x
      by_cases w : c = (n, i)
      · subst w; simp only [enterAt, update_self]; exact ⟨this.1, this.2.1, by rw [this.2.2.1], this.2.2.2⟩
      · simp only [enterAt, update_of_ne w]; exact this
    · by_cases w : c = (n, i)
      · subst w
        rw [update_self] at s
        rw [if_neg (s.resolve_left ne), zero]
      · rw [update_of_ne w] at s
        split_ifs
        exacts [(update_of_ne w ..).trans (h.2.2 c s), h.2.2 c s]
  have mem : (n, i) ∈ L := (h.2.1 _).2 ne
  have after (z d) : draws (coming key ν (enterAt (n, i) j z d (W, V, y)).2.1) L = (entries (Common.image key.1.2) (noiseOf ν V (n, i)) ((lag π V (n, i)).erase j).toList
      (base key V (n, i) + Common.image key.1.2 z - d)).bind fun x => (draws (coming key ν V) L).map (update · (n, i) x) := by
    rw [draws_pull mem, coming, base_enter, show noiseOf ν (enterAt (n, i) j z d (W, V, y)).2.1 (n, i) = noiseOf ν V (n, i) by
      funext j; simp only [noiseOf, enterAt, update_self]]
    simp only [enterAt, update_self, sdiff_insert, ← lg]
    exact congrArg _ (funext fun x => draws_off (fun c _ w => by
      simp only [coming, base, update_of_ne w]; exact entries_congr (fun j _ => by simp only [noiseOf, update_of_ne w]) _) x)
  have one' (τ) : real C C' N key ν (.inl (.inr (.call (.act n (.enter i j E δ)) named marks))) (both (((W, V, y), π), L, off) τ) =
      pure ((some (if (lag π V (n, i)).erase j = ∅ then (τ (n, i) j).2 + E else (τ (n, i) j).2), none),
        ⟨π, {a | π a ≠ none ∧ a ∈ W.book.rounded}, fun a l => if l ∈ update (lag π V) (n, i) ((lag π V (n, i)).erase j) a then some (τ a l).2 else none⟩,
        fwd π ⟨lag π V, τ, off⟩ (W, V, y)) := by
    simp only [real, redeem, both, if_pos m, serve_pure, map_pure]
    congr 3
    · congr 2
      refine propext ⟨fun e => eq_empty_of_forall_notMem fun l z => ?_, fun e l => ?_⟩
      · simpa [ne_of_mem_erase z, mem_of_mem_erase z] using e l
      · by_cases z : l = j
        · simp [z]
        · have : l ∉ lag π V (n, i) := fun w => notMem_empty l (e ▸ mem_erase.2 ⟨z, w⟩)
          simp [z, this]
    · congr 1; funext c l
      by_cases w : c = (n, i)
      · subst w; by_cases z : l = j <;> simp [z]
      · simp [w]
  rw [bind_map_left, fill, draws_pull mem, coming, ← lg, entries_erase m, entries]
  refine (Prog.Same.sample_map _ _ _).trans (.trans ?_ (a.left _).symm)
  simp only [one', LawfulMonad.bind_assoc, pure_bind, fill, after, last, toList_eq_nil, PMF.bind_bind, PMF.bind_map]
  refine (Prog.Same.sample_bind _ _ _).trans (.right _ fun z => (Prog.Same.sample_bind _ _ _).trans ?_)
  have fin (d E') (e : (if (lag π V (n, i)).erase j = ∅ then d + E else d) = d + E') (e' : (if (lag π V (n, i)).erase j = ∅ then update off (n, i) E else off) (n, i) = E') (x t) :
      (((some (if (lag π V (n, i)).erase j = ∅ then (update t (n, i) (update x j (z, d)) (n, i) j).2 + E else (update t (n, i) (update x j (z, d)) (n, i) j).2), none),
        ⟨π, {a | π a ≠ none ∧ a ∈ W.book.rounded}, fun a l => if l ∈ update (lag π V) (n, i) ((lag π V (n, i)).erase j) a then
          some (update t (n, i) (update x j (z, d)) a l).2 else none⟩, fwd π ⟨lag π V, update t (n, i) (update x j (z, d)), off⟩ (W, V, y)) :
          (Option (Vec 6 Fq) × Option (Message R)) × Ahead p × State (R := R)) = ((some (d + E'), none),
        both ((enterAt (n, i) j z (d + E') (W, V, y), π), L, if (lag π V (n, i)).erase j = ∅ then update off (n, i) E else off) (update t (n, i) x)) := by
    simp only [update_self, e, both]
    rw [fwd_enter m (off := off) (fun c w => by split_ifs; exacts [update_of_ne w .., rfl]) (by rw [e', zero, zero_add]), lag_enter m]
    congr 3; funext c l
    by_cases w : c = (n, i)
    · subst w; by_cases z : l = j <;> simp [z]
    · simp [w]
  by_cases c : (lag π V (n, i)).erase j = ∅
  · have f := fin (base key V (n, i) + Common.image key.1.2 z) E (if_pos c) (by rw [if_pos c, update_self])
    simp only [c, if_true, toList_empty, entries, PMF.pure_bind] at f ⊢
    refine (Prog.Same.sample_pure _ _).trans (.trans ?_ (Prog.Same.sample_pure _ _).symm)
    refine (Prog.Same.sample_map _ _ _).trans (.trans ?_ ((Prog.Same.sample_map _ _ _).trans (Prog.Same.sample_map _ _ _)).symm)
    exact .right _ fun t => .of_eq (congrArg pure (f 0 t))
  · simp only [if_neg c]
    refine .right _ fun d => ?_
    have f := fin d 0 (by rw [if_neg c, add_zero]) (by rw [if_neg c, zero])
    simp only [if_neg c, add_zero] at f
    refine (Prog.Same.sample_bind _ _ _).trans (.trans ?_ ((Prog.Same.sample_map _ _ _).trans (Prog.Same.sample_bind _ _ _)).symm)
    refine .right _ fun x => (Prog.Same.sample_map _ _ _).trans (.trans ?_ (Prog.Same.sample_map _ _ _).symm)
    exact .right _ fun t => .of_eq (congrArg pure (f x t))

theorem step_pledge (h : Good C (((W, V, y), π), L, off)) (a t) : Step C C' N key ν (.inr (a, t)) (((W, V, y), π), L, off) := by
  have g : p.OnGrid (grid t) := by
    unfold grid; split_ifs with z
    exacts [z, fun _ => ⟨Nat.two_pow_pos _, dvd_zero _⟩]
  have re (w : Ahead p × State (R := R)) : real C C' N key ν (.inr (a, t)) w = (each p.N fun j => force a j).serve (hostOf (moveWith ν C C' N key)) w.2 >>= fun d =>
      (fun r => ((), if r.1.1.isSome then { w.1 with pledges := update w.1.pledges a (some t), terms := update w.1.terms a d.1 } else w.1, r.2)) <$>
        moveWith ν C C' N key (.call (.act a.1 (.round a.2 (grid t) t.2.1 t.2.2)) (fun _ => default) fun _ _ => (0, default, 0)) d.2 := by
    simp only [real, redeem, serve_seq, serve_map, serve_call, serve_pure, _root_.map_bind, bind_map_left, hostOf, map_pure, bind_pure_comp, Functor.map_map]; rfl
  have ro (s : State (R := R)) := (move_round (ν := ν) (C := C) (C' := C') (N := N) (key := key) (W := s.1) (V := s.2.1) (y := s.2.2) a.1 a.2 (grid t)
    t.2.1 t.2.2 (fun _ => default) (fun _ _ => (0, default, 0)) _ _ rfl rfl).1
  have inH {j} (s : W.book.status j a.1 ≠ .idle) {r} (hr : W.book.requests[a.1]? = some r) : j ∈ p.signers r.crew \ C := by
    obtain ⟨r', x, z, -⟩ := h.1.tidy.status j _ s
    cases x.symm.trans hr; exact z
  by_cases c : Started W.book a ∧ π a = none
  · obtain ⟨⟨hk, -, st, o⟩, e⟩ := id c
    obtain ⟨r, hr, -, -, up', b₁, -, b₃, -⟩ := h.1.facts st
    have l : lag π V a = ∅ := if_pos e
    have sub : W.book.entered a ⊆ p.signers r.crew \ C := fun l m => inH (h.1.tidy.entered _ l m).2 hr
    have z : off a = 0 := h.2.2 a (.inl e)
    simp only [Step, virt, pledged, ghost, if_pos c, map_pure, pure_bind]
    refine ⟨?_, ⟨⟨h.1.tidy, h.1.tied, fun b m => ?_⟩, fun b => ?_, fun b m => ?_⟩⟩
    · simp only [fill, draws]
      refine (Prog.Same.sample_map _ _ _).trans (.trans (.right _ fun τ => ?_) ((Prog.Same.sample_map _ _ _).trans (Prog.Same.sample_bind _ _ _)).symm)
      have tr : (both (((W, V, y), π), L, off) τ).2.2.1.tries a = V.tries a := both_free (K := ⟨lag π V, τ, off⟩) ⟨rfl, fun a m => h.2.2 a (.inl m)⟩ e V
      have en : (both (((W, V, y), π), L, off) τ).2.1.book.entered a = W.book.entered a := by show _ ∪ lag π V a = _; rw [l, union_empty]
      rw [re]
      refine ((forced_all (W := (both (((W, V, y), π), L, off) τ).2.1) (V := (both (((W, V, y), π), L, off) τ).2.2.1) (y := (both (((W, V, y), π), L, off) τ).2.2.2)
        (a := a) (S := (V.tries a).plan.honest \ (V.tries a).entered) (by rw [tr]) (by rw [tr, b₁, b₃]; exact sub) fun j => ?_).left _).trans ?_
      · rw [b₁, b₃, mem_sdiff, Opens, en]
        exact ⟨fun u => ⟨inH u.2.2.1 hr, u.2.2.2.2⟩, fun u => ⟨hk, by show W.book.requests[a.1]? ≠ none; simp [hr], up' j u.1, st, u.2⟩⟩
      · rw [show entries (Common.image key.1.2) (noiseOf ν (both (((W, V, y), π), L, off) τ).2.2.1 a) _ (base key (both (((W, V, y), π), L, off) τ).2.2.1 a) =
          coming key ν V a by simp only [coming, base, tr]; congr 1; funext j; simp only [noiseOf, tr]; rfl]
        simp only [LawfulMonad.bind_assoc, pure_bind]
        have ent (x) : Entered C (fillAt a ((V.tries a).plan.honest \ (V.tries a).entered) x (both (((W, V, y), π), L, off) τ).2).1.book a := by
          refine ⟨hk, r, hr, st, ?_, fun m => Or.elim m o (· e)⟩
          rw [b₁, b₃]; exact (update_self ..).trans (by rw [en, union_sdiff_of_subset sub])
        refine .trans (.right _ fun x => ((ro (fillAt a _ x (both (((W, V, y), π), L, off) τ).2)).map _).trans (.of_eq ?_)) (Prog.Same.sample_map _ _ _).symm
        rw [if_pos (And.intro (ent x) g)]
        simp only [map_pure, comp, both, fwd_pledge e o z, Option.isSome_some, if_true]
        congr 4
        · ext b
          by_cases w : b = a <;> simp [w, o]
        · funext b j
          by_cases w : b = a <;> simp [w, lag_pledge]
    · by_cases w : b = a
      · subst w; exact ⟨hk, st⟩
      · exact h.1.pledged b (by simpa only [update_of_ne w] using m)
    · by_cases w : b = a <;> simp [w, h.2.1 b]
    · by_cases w : b = a
      · exact w ▸ z
      · simp only [update_of_ne w, lag_pledge, if_neg w] at m; exact h.2.2 b m
  · refine step_of (if_neg c) (fun τ => ?_) (by simp only [pledged, if_neg c]; exact ⟨h, fun _ _ => rfl⟩)
    have shut (j) : ¬ Opens (both (((W, V, y), π), L, off) τ).2.1.book a j := fun u => by
      obtain ⟨r, hr, -, -, -, b₁, -, b₃, -⟩ := h.1.facts u.2.2.2.1
      refine u.2.2.2.2 (mem_union.2 ?_)
      by_cases e : π a = none
      · obtain ⟨-, r', x, z⟩ := h.1.tidy.rounded a (by_contra fun o => c ⟨⟨u.1, u.2.1, u.2.2.2.1, o⟩, e⟩)
        exact .inl (z ▸ inH u.2.2.1 x)
      · show _ ∨ j ∈ lag π V a
        rw [lag, if_neg e, b₁, b₃, mem_sdiff]
        exact (Classical.em _).imp_right fun z => ⟨inH u.2.2.1 hr, z⟩
    rw [re, unforced (fun j => j) shut, pure_bind]
    refine .symm (((ro _).map _).trans (.of_eq ?_))
    rw [if_neg fun ⟨⟨k, r, x, u, _, w⟩, _⟩ => c ⟨⟨k, by show W.book.requests[a.1]? ≠ none; rw [show W.book.requests[a.1]? = _ from x]; nofun, u, fun z => w (.inl z)⟩,
      by_contra fun z => w (.inr z)⟩]
    simp only [pledged, if_neg c]; rfl

theorem step (c) (u : Ghost R) (h : Good C u) : Step C C' N key ν c u := by
  obtain ⟨⟨⟨W, V, y⟩, π⟩, L, off⟩ := u
  rcases c with (z | z | ⟨x, named, marks⟩) | ⟨a, t⟩
  · exact step_of rfl (fun _ => .refl _) fun _ => ⟨h, fun _ _ => rfl⟩
  · exact step_hash h z
  · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact step_plain h (by trivial) named marks rfl rfl fun _ => rfl
    cases x <;> try exact step_plain h (by trivial) named marks rfl rfl fun _ => rfl
    exacts [step_pass h .., step_enter h .., step_round h ..]
  · exact step_pledge h a t

theorem run {α : Type} (A : Pledger R α) : ((fun r => (r.1, r.2.1.1.book.key, r.2.1.1.book.signed)) <$> A.serve (pledged ν C C' N key) (({}, {}, 0), fun _ => none)).Same
    ((fun r => (r.1, r.2.1.book.key, r.2.1.book.signed)) <$> (redeeming A).serve (hostOf (moveWith ν C C' N key)) ({}, {}, 0)) := by
  have := (serve_filled (fill key ν) (Good C) (h := real C C' N key ν) (h' := virt C C' N key ν) step A ((({}, {}, 0), fun _ => none), [], 0)
    ⟨⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun⟩, by simp, fun _ _ => rfl⟩).map fun r => (r.1, r.2.2.1.book.key, r.2.2.1.book.signed)
  have e : both (R := R) ((({}, {}, 0), fun _ => none), [], 0) 0 = ({}, {}, {}, 0) := by
    have a : pending (p := p) (fun _ => none) {} = fun _ => none := funext fun _ => pending_none (.inl rfl)
    have b : lag (p := p) (fun _ => none) {} = fun _ => ∅ := funext fun _ => if_pos rfl
    have c : grow (p := p) ⟨fun _ => ∅, 0, 0⟩ {} = {} := congrArg (Vault.mk _ _ _) (funext fun _ => grown_none ⟨rfl, rfl⟩ _)
    simp [both, fwd, a, b, c, ahead, up, fore]; exact ⟨rfl, rfl⟩
  rw [redeeming, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map, ← serve_abs (h := virt C C' N key ν) Prod.fst
    (fun x s => by simp only [Functor.map_map, Prod.mk.eta, id_map']) A ((({}, {}, 0), fun _ => none), [], 0), Functor.map_map]
  rw [fill, draws, PMF.pure_map, e] at this
  refine .symm (((Prog.Same.sample_pure _ _).map _).symm.trans (this.trans ?_))
  rw [_root_.map_bind, ← bind_pure_comp]
  refine .right _ fun r => ?_
  rw [Functor.map_map, fill]
  exact (Prog.Same.sample_map _ _ _).trans (Prog.Same.sample_const _ (pure (r.1, r.2.1.1.1.book.key, r.2.1.1.1.book.signed)))
theorem ends {σ : Type} (x : With (R := R) Bytes (fun _ => Out) ((Bytes × Sig) × σ)) (book : σ → Book p) :
    (aside Table.law x >>= fun r => accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ (book r.2).key ≠ none ∧ r.1.1 ∉ (book r.2).signed) : P Prop) =
      aside Table.law ((fun r => (r.1, (book r.2).key, (book r.2).signed)) <$> x) >>= fun r =>
        accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.1 ≠ none ∧ r.1.1 ∉ r.2.2) := by
  simp only [aside, serve_map, bind_map_left]
end Pledges
open Common Common.KeyOnly Pledges

theorem redeems_eq (p : Profile) (R : Rings p) (ν : Vec 5 Short → PMF Pair) (C C' : Finset p.Party) (N : Counts) (A : Opened → Pledger R (Bytes × Sig)) :
    Pr (gamePledged ν C C' N A) = Pr (gameShown ν C C' N fun w => redeeming (A w)) := by
  rw [Joined.Second.shown_eq]
  refine Hash.pr_same (.right _ fun key => .right _ fun w => ?_)
  exact (Prog.Same.of_eq (ends (key := key) _ fun s : State (R := R) × Open p => s.1.1.book)).trans <| .trans ((((Pledges.run (A w)).serve _ _).map _).left _)
    (.of_eq (ends (key := key) _ fun s : State (R := R) => s.1.book).symm)
theorem redeems : Redeems := fun p R ν C C' N A => (redeems_eq p R ν C C' N A).le
/-- A program that makes no pledge. -/
def unpledged {p : Profile} {R : Rings p} {α : Type} (A : Player R α) : Pledger R α :=
  A.via fun c => call (R := Two (Two (fun _ => Out) Move.Reply) fun _ => Unit) (.inl c)
theorem noPledge (p : Profile) (R : Rings p) (ν : Vec 5 Short → PMF Pair) (C C' : Finset p.Party) (N : Counts) (A : Opened → Player R (Bytes × Sig)) :
    Pr (gamePledged ν C C' N fun w => unpledged (A w)) = Pr (gameShown ν C C' N A) := by
  rw [redeems_eq]
  congr 2; funext w
  have e (c : Bytes ⊕ Move R) : redeem (.inl c) {} = (·, {}) <$> call c := by
    rcases c with z | z | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _⟩ <;> try rfl
    cases x <;> simp [redeem]
  rw [redeeming, unpledged]
  induction A w using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [via_bind, via_call, serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]

end MoulinCores.Wire
