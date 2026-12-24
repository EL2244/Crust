import Graupel.Witness.Strong.Release.Trace
/-! # Graupel: the strong and one-more games at a true release hold the earlier games, and their excuse holds -/
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Does)
open Graupel.Mirror (pickVal eventVal marksVal requestOf_eq)
open Graupel.Control.More (finisher)
open Graupel.Release (entries Released)
open Graupel.Release.Marks (Mark marked hashAt releases released Excused)
open Graupel.OneMore.Up (Fine)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}
  {c : Conf F T N} {k : List Mark} {h : Threshold.Holding types} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-! ## What a release shows in the log -/
theorem answered_at (w : Whole g (c, k)) {view o v z} {r : Request types} {I rid i run s} (aux : r.aux = .inr (rid, I))
    (all : ∀ j ∈ r.signers, (model F T N).Honest c.log r.share j → Released F T N (k.map (·.1)) c.log (view, o, v) z j r)
    (began : c.log.Started i run (.sign r)) (mark : ((i, run, z), s) ∈ k) : ∃ z₁ b p z₂ n, (v z.1.attempt).isSome ∧
    Event.step (S := scheme F T N) i run (.inr (Input.openers o)) (Output.valueShares z₁) [] ∈ c.log.events ∧
    bodiesOf F T N c.log i rid = some b ∧ s = some p.1 ∧
    pickVal g c.log.pub.A (digestOf g c.log.pub.pk r.msg) r.signers rid b o z.1.attempt = some (some p) ∧
    Event.step (S := scheme F T N) i run (.inr (Input.values v)) (Output.responseShares z₂) n ∈ c.log.events ∧
    (i ∈ r.signers ∧ (model F T N).Honest c.log r.share i) ∧ z.1.attempt ∈ I := by
  obtain ⟨⟨l, tied, -, named⟩, w⟩ := w
  obtain ⟨p, v', z', n, hash, ⟨q, _, I', o', b, z'', began', aux', bodies, second, picks⟩, third, live⟩ := w.marks _ mark
  cases named.once _ _ _ _ began began'
  cases aux.symm.trans aux'
  obtain ⟨mem, good, -⟩ := More.signer tied named second began aux
  have fin := (all i mem (good _)).1
  obtain ⟨ρ, _, _, _, first, -, second', -⟩ := finisher tied named fin aux
  obtain ⟨_, _, _, _, opened, aux', held⟩ := tied.third _ _ _ _ _ third
  obtain ⟨_, _, _, ev⟩ := id opened
  cases named.once _ _ _ _ began ⟨_, _, ev⟩
  cases aux.symm.trans aux'
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ first opened aux aux (held _ live) (held _ live)
  cases (tied.second _ _ _ _ _ second).2.2 _ _ _ second'
  obtain ⟨-, ρ', _, _, began', -, second'', third'⟩ := fin
  obtain ⟨⟨_, _, _, _, _, ev'⟩, -⟩ := tied.second _ _ _ _ _ second''
  cases named.once _ _ _ _ began' ⟨_, _, ev'⟩
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, ev'⟩ opened aux aux (held _ live) (held _ live)
  cases (w.third _ _ _ _ _ third).2.2 _ _ _ third'
  exact ⟨_, b, p, _, _, live, second, bodies, hash, picks _ _ ⟨rfl, rfl⟩, third, ⟨mem, good _⟩, held _ live⟩
theorem answered_of (w : Whole g (c, k)) {x} (m : x ∈ releases F T N k c.log h msg) : ∃ y r I i run z b p, r.share = h ∧ r.msg = msg ∧
    r.aux = .inr (x.1.1, I) ∧ (y.2.2 x.1.2).isSome ∧ (model F T N).Enough c.log h (Finished F T N c.log y · r) ∧
    (∀ j ∈ r.signers, (model F T N).Honest c.log h j → Finished F T N c.log y j r) ∧ c.log.Started i run (.sign r) ∧
    Event.step (S := scheme F T N) i run (.inr (Input.openers y.2.1)) (Output.valueShares z) [] ∈ c.log.events ∧
    bodiesOf F T N c.log i x.1.1 = some b ∧ x.2 = p.1 ∧
    pickVal g c.log.pub.A (digestOf g c.log.pub.pk msg) r.signers x.1.1 b y.2.1 x.1.2 = some (some p) ∧
    (∃ z z' n, z.1.attempt = x.1.2 ∧ ((i, run, z), some x.2) ∈ k ∧
      Event.step (S := scheme F T N) i run (.inr (Input.values y.2.2)) (Output.responseShares z') n ∈ c.log.events) ∧
    ∃ z, z.1.attempt = x.1.2 ∧ (model F T N).Enough c.log h (Released F T N (k.map (·.1)) c.log y z · r) ∧
      ∀ j ∈ r.signers, (model F T N).Honest c.log h j → Released F T N (k.map (·.1)) c.log y z j r := by
  obtain ⟨⟨view, o, v⟩, z, r, I, rfl, rfl, aux, attempt, enough, all, i, run, began, mark⟩ := m
  obtain ⟨_, b, p, _, _, live, second, bodies, hash, pick, third, -⟩ := answered_at w aux all began mark
  exact ⟨(view, o, v), r, I, i, _, _, b, p, rfl, rfl, aux, attempt ▸ live,
    enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left (·.1)))), fun j m u => (all j m u).1,
    began, second, bodies, Option.some.inj hash, attempt ▸ pick, ⟨z, _, _, attempt, mark, third⟩, z, attempt, enough, all⟩
theorem released_le (w : Whole g (c, k)) : released F T N k c.log h msg ≤ answered F T N c.log h msg :=
  Set.ncard_le_ncard (by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨y, r, I, _, _, _, _, _, a, b, d, e, f, u, -⟩ := answered_of w m
    exact ⟨y, r, I, a, b, d, e, f, u⟩) (Set.toFinite _)
theorem excused_marked (w : Whole g (c, k)) {ct} (u : Excused F T N k c.log h msg ct) : ct ∈ marksVal F T N g c.log h msg := by
  obtain ⟨x, m, rfl⟩ := u
  obtain ⟨⟨view, o, v⟩, r, I, i, run, z, b, p, rfl, rfl, aux, live, enough, all, ⟨_, _, began⟩, second, bodies, hash, pick, -⟩ :=
    answered_of w m
  obtain ⟨⟨l, -, -, named⟩, -⟩ := w
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem second, ?_⟩
  simp only [eventVal, requestOf_eq named.once began aux, bodies, Option.elim]
  refine List.mem_filterMap.2 ⟨x.1.2, List.mem_finRange _, ?_⟩
  rw [if_pos ⟨trivial, trivial, view, v, live, enough, all⟩, hash]
  exact congrArg (Option.map _) (congrArg Option.join pick)
/-- Under a protected key, no attempt on the message is released exactly if the message is new. -/
theorem none_iff (w : Whole g (c, k)) {f : Forgery types} (safe : (model F T N).Protects c.log true f.origin) :
    releases F T N k c.log f.origin f.msg = ∅ ↔
      ∀ y z, (model F T N).New c.log (Released F T N (k.map (·.1)) c.log y z) true 4 f := by
  obtain ⟨⟨l, tied, -, named⟩, w⟩ := w
  refine ⟨fun none y z h line ⟨r, own, enough, all, _⟩ => ?_, fun new => Set.eq_empty_of_forall_notMem
    fun _ ⟨y, z, r, _, a, b, _, _, enough, all, _⟩ => new y z _ .first ⟨r, ⟨a, b⟩, enough, all, fun _ _ _ ⟨_, _, e, run, s, n⟩ => ?_⟩⟩
  swap
  · obtain ⟨_, s', m⟩ := named.noted _ _ _ n
    cases named.once _ _ _ _ s s'
    exact ⟨e ▸ m, nofun⟩
  obtain rfl : h = f.origin := by
    cases line with
    | first => rfl
    | next _ _ _ s =>
      obtain ⟨i, -, _, _, -, _, o, _, ev, m⟩ := s
      rw [(tied.clean _ _ _ _ _ ev).2] at m
      cases o <;> simp [notes] at m
  obtain ⟨j, did⟩ : ∃ j, Released F T N (k.map (·.1)) c.log y z j r := by_contra fun no =>
    ((safe.2 _ .first).trans_le (enough.trans (card_le_card fun j m => mem_filter.2 ((mem_filter.1 m).imp_right
      (·.resolve_left fun u => no ⟨j, u⟩))))).false
  obtain ⟨-, run, began, mark⟩ := did
  obtain ⟨⟨_, s⟩, mem, rfl⟩ := List.mem_map.1 mark
  obtain ⟨p, _, _, _, hash, ⟨q, rid, I, _, _, _, began', aux, -⟩, -⟩ := w.marks _ mem
  cases named.once _ _ _ _ began began'
  obtain rfl : s = some p.1 := hash
  exact Set.eq_empty_iff_forall_notMem.1 none ((rid, z.1.attempt), p.1)
    ⟨y, z, r, I, own.1, own.2, aux, rfl, enough, all, _, _, began, mem⟩

/-! ## The games side by side -/
abbrev host := Release.Marks.answer F T N (entries F T N)
theorem onto {σ : Type} {H : (x : Move (scheme F T N)) → σ → Prog Oracle Oracle.Ans (x.Reply × σ)} (π : Conf F T N × List Mark → σ)
    (e : ∀ x s, (fun r => (r.1, π r.2)) <$> host x s = H x (π s)) (p : Player F T N β) (s) :
    (fun r => (r.1, π r.2)) <$> p.serve host s = p.serve H (π s) := Graupel.Out.serve_onto π e p s
theorem play_last (A : Threshold.Adversary (scheme F T N) α) :
    (model F T N).play C A = (fun r => (r.1, r.2.1)) <$> Release.Marks.play F T N C A := by
  simp only [Model.play, Release.Marks.play, _root_.map_bind, onto (H := (model F T N).answer) Prod.fst
    fun _ _ => (Proof.Text.map_twice ..).trans (id_map _)]
  congr!
theorem play_plain (A : Threshold.Adversary (scheme F T N) α) :
    Release.play F T N C A = (fun r => (r.1, r.2.1, r.2.2.map (·.1))) <$> Release.Marks.play F T N C A := by
  have e := onto (β := α) (H := Release.answer F T N) (fun s => (s.1, s.2.map (·.1))) fun x s => (Proof.Text.map_twice ..).trans (by
    simp only [Release.answer, marked, List.map_append, List.map_map, comp_def, List.map_id'])
  simp only [Release.play, Release.Marks.play, _root_.map_bind, e]
  rfl
theorem play_map (f : α → β) (A : Threshold.Adversary (scheme F T N) α) : Release.Marks.play F T N C (fun y => f <$> A y) =
    (fun r => (f r.1, r.2)) <$> Release.Marks.play F T N C A := by
  simp only [Release.Marks.play, _root_.map_bind, Proof.Text.serve_map]
/-- A goal that holds whenever another does, on all runs. -/
theorem goal_le {p : Prog Oracle Oracle.Ans α} {f f' : α → Prog Oracle Oracle.Ans Prop}
    (h : ∀ g, Sure g p fun a => Sure g (f a) Not ∨ Sure g (f' a) id) :
    (Env.random Oracle.dist).Pr (p >>= f) ≤ (Env.random Oracle.dist).Pr (p >>= f') := by
  refine (Live.random_le _ (p' := p >>= f') (p'' := p >>= fun _ => pure False) fun g => Live.fixed_le ((h g).mono fun a u => ?_)).trans_eq ?_
  · rcases u with u | u
    · rw [Live.fixed_zero u]; exact zero_le
    · rw [Live.fixed_one u]; exact (PMF.coe_le_one ..).trans le_self_add
  · rw [chance_zero (p := p >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero]
theorem sure_valid (w : Log (scheme F T N)) (f : Forgery types) : Sure g ((model F T N).valid w 4 f)
    (· = (Fine (fun y => g (.H y)) f.origin.key f.msg f.sig ∧ (model F T N).Protects w true f.origin)) := (More.sure_verify ..).next rfl
theorem sure_more (budget) (a : Many) : Sure g ((model F T N).oneMore budget a c) (· = ((∀ v ∈ a.2.2.map
    (Fine (fun y => g (.H y)) a.1.key a.2.1), v) ∧ a.2.2.Nodup ∧ (model F T N).Protects c.log true a.1 ∧
      budget c.log a.1 a.2.1 < a.2.2.length)) := (sure_mapM (More.sure_verify c.log.pub a.1.key a.2.1) a.2.2).next rfl
theorem either {p q : Prog Oracle Oracle.Ans Prop} {P Q : Prop} (a : Sure g p (· = P)) (b : Sure g q (· = Q)) (u : P → Q) :
    Sure g p Not ∨ Sure g q id :=
  (Classical.em P).symm.imp (fun n => a.mono fun _ e => e ▸ n) fun y => b.mono fun _ e => e ▸ u y
theorem sure_twice (y) : ∃ P, Sure g (twice F T N y c) (· = P) := ⟨_, (sure_valid ..).next ((More.sure_verify ..).next rfl)⟩
theorem laterForms : LaterForms := fun E F T N C => by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · rw [forgeMore, Model.adv, Model.game, play_last, bind_map_left]
    exact goal_le fun g => (sure_whole A).mono fun r w => either (sure_more ..) (sure_more ..)
      fun ⟨a, b, d, e⟩ => ⟨a, b, d, (released_le w).trans_lt e⟩
  · rw [forgeStrong, Model.adv, Model.game, play_last, bind_map_left]
    refine goal_le fun g => (sure_whole A).mono fun r w => ?_
    obtain ⟨P, two⟩ := sure_twice (g := g) (c := r.2.1) r.1
    exact either (sure_bind.2 ((sure_valid ..).next ((sure_marks ..).next (two.next rfl))))
      (sure_bind.2 ((sure_valid ..).next (two.next rfl))) (.imp_left (.imp_right fun n u => n (excused_marked w u)))
theorem oneIsPlain : OneIsPlain := fun E F T N C A => by
  have one (g) (r : Forgery types × Conf F T N × List Mark) : Sure g (Release.goal F T N (r.2.2.map (·.1)) r.1 r.2.1) (· = _) :=
    (sure_valid ..).next rfl
  have zero {k : List Mark} {w h msg} : released F T N k w h msg < 1 ↔ releases F T N k w h msg = ∅ := by
    rw [Nat.lt_one_iff, released, Set.ncard_eq_zero (Set.toFinite _), Set.image_eq_empty]
  rw [Release.forge, play_plain, bind_map_left, Release.Marks.forgeMore, Release.Marks.forgeStrong, Release.Marks.success,
    Release.Marks.success, play_map, play_map, bind_map_left, bind_map_left]
  refine ⟨le_antisymm (goal_le fun g => (sure_whole A).mono fun r w => either (sure_more ..) (one g r) fun ⟨a, _, d, e⟩ =>
    ⟨⟨a _ List.mem_cons_self, d⟩, (none_iff w d).1 (zero.1 e)⟩) (goal_le fun g => (sure_whole A).mono fun r w =>
      either (one g r) (sure_more ..) fun ⟨⟨a, d⟩, e⟩ => ⟨fun _ m => List.mem_singleton.1 m ▸ a, List.nodup_singleton _, d,
        zero.2 ((none_iff w d).2 e)⟩), goal_le fun g => (sure_whole A).mono fun r w => ?_⟩
  obtain ⟨P, two⟩ := sure_twice (g := g) (c := r.2.1) (r.1, r.1.sig)
  exact either (one g r) (sure_bind.2 ((sure_valid ..).next (two.next rfl))) fun ⟨a, e⟩ =>
    .inl ⟨a, fun ⟨x, m, _⟩ => Set.notMem_empty x ((none_iff w a.2).2 e ▸ m)⟩

/-! ## The excuse under the premise -/
theorem lift {p : Player F T N α} {P} {w : Conf F T N} (h : Plays g p w P) (l) :
    Sure g (p.serve host (w, l)) fun r => P (r.1, r.2.1) :=
  sure_map.1 ((onto (H := (model F T N).answer) Prod.fst (fun _ _ => (Proof.Text.map_twice ..).trans (id_map _)) p (w, l)).symm ▸ h)
theorem asks_keep (p : Prog Oracle Oracle.Ans α) {P} (h : Sure g p P) (s) :
    Sure g ((asks F T N p).serve host s) fun r => P r.1 ∧ r.2 = s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem excusesPick : ExcusesPick := fun E F T N C t I msg few many good any has ε most pos right alike passes B => by
  refine le_trans ?_ (excuses E F T N C t I msg few many good any has ε most pos right alike passes)
  let first := Release.Marks.play F T N C fun y => (y.1.pk, ·) <$> stopped F T N id y.1.pk t I msg t.signers
  have split {β : Type} (f : PK → ByAttempt Pick → Player F T N β) : Release.Marks.play F T N C (fun y =>
      stopped F T N id y.1.pk t I msg t.signers >>= f y.1.pk) = first >>= fun r => (f r.1.1 r.1.2).serve host r.2 := by
    simp only [first, Release.Marks.play, LawfulMonad.bind_assoc, Proof.Text.serve_map, bind_map_left]
    exact bind_congr fun _ => Law.serve_bind ..
  have a := split fun pk c => (fun σ => (c, (⟨⟨pk, committee T N⟩, msg, σ⟩ : Forgery types))) <$> asks F T N (B pk c)
  have b := split fun pk _ => breaker F T N pk msg
  rw [Release.forge, play_plain, bind_map_left, Release.Marks.success]
  erw [a, b]
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine goal_le fun g => Sure.mono ((sure_whole _).and (show Sure g first fun r => ∃ D : Dealt, r.1.1 = D.table.pk ∧ (∃ s, Opens D.table.pk s) ∧ (∃ rid view x o v', Control.Ran F T N C g D t I msg rid view x o v'
      (r.1.2, r.2.1) ∧ ∀ j ∈ t.signers, bodiesOf F T N r.2.1.log j rid = some x) ∧ ∃ o v, (∀ a, (v a).isSome → (r.1.2 a).isSome) ∧
      ∀ e ∈ r.2.1.log.events, Only t.signers o v e from sure_bind.2 (sure_map.2 (sure_deal.mono ?_)))) ?_
  · rintro _ ⟨D, rfl, opens⟩
    exact Sure.mono (lift (P := fun r => ∃ D : Dealt, r.1.1 = D.table.pk ∧ (∃ s, Opens D.table.pk s) ∧ (∃ rid view x o v',
      Control.Ran F T N C g D t I msg rid view x o v' (r.1.2, r.2) ∧ ∀ j ∈ t.signers, bodiesOf F T N r.2.log j rid = some x) ∧
      ∃ o v, (∀ a, (v a).isSome → (r.1.2 a).isSome) ∧ ∀ e ∈ r.2.log.events, Only t.signers o v e) (Plays.map (Sure.mono
      ((plays_whole D (fun _ => passes _) few many good any has).and (plays_only D)) fun _ u => ⟨D, rfl, opens, u⟩)) [])
      fun _ u => u
  rintro ⟨⟨_, c⟩, w, l⟩ ⟨whole, D, rfl, opens, ⟨rid, view, x, o, v', ⟨sh, -, val, h⟩, bodies⟩, o₀, v₀, some', only⟩
  have safe := protects sh few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u)
  by_cases none : releases F T N l w.log ⟨D.table.pk, committee T N⟩ msg = ∅
  · refine .inr (sure_bind.2 (Sure.mono (asks_keep _ (P := (· = forged T N g D.table.pk msg)) ?_ _) ?_))
    · have first : Sure g (digest (fun x => call (Oracle.H x)) D.table.pk msg) (· = digestOf g D.table.pk msg) := rfl
      exact first.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    exact sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v =>
      ⟨⟨v, safe⟩, (none_iff (f := forged T N g D.table.pk msg) whole safe).1 none⟩))
  obtain ⟨y, m⟩ := Set.nonempty_iff_ne_empty.2 none
  refine .inl (sure_bind.2 ?_)
  erw [Proof.Text.serve_map]
  refine sure_map.2 (Sure.mono (asks_keep _ (sure_all _ fun _ => trivial) _) ?_)
  rintro ⟨σ, _⟩ ⟨-, rfl⟩
  refine sure_map.2 (sure_map.2 (sure_all _ fun _ ⟨u, all⟩ => u.2 ⟨y, m, ?_⟩))
  obtain ⟨z, r, I', i, run, _, b, p, -, -, aux, live, -, fin, began, second, bodies', hash, pick, -⟩ := answered_of whole m
  obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ began <;> cases u
  cases aux
  obtain ⟨j, mj⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  obtain rfl : o = o₀ := let ⟨_, ⟨_, z⟩, _⟩ := h j mj; (only _ z).1
  obtain ⟨same, -, mi⟩ := only _ second
  cases (bodies i mi).symm.trans bodies'
  obtain ⟨-, _, _, _, -, -, -, third⟩ := fin j mj ((honest_iff sh ..).2 (good j mj).2)
  obtain ⟨p', hp⟩ := Option.isSome_iff_exists.1 (some' _ ((only _ third : z.2.2 = v₀) ▸ live))
  rw [sh.pub, same] at pick
  cases (val _ p' hp).symm.trans (congrArg Option.join pick)
  exact hash ▸ (all _ _ hp).symm
end Graupel.Control.Trace
namespace Graupel.Control
theorem laterForms : LaterForms := Trace.laterForms
theorem oneIsPlain : OneIsPlain := Trace.oneIsPlain
theorem excusesPick : ExcusesPick := Trace.excusesPick
end Graupel.Control
