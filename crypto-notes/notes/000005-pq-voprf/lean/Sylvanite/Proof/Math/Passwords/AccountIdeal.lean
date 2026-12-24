import Sylvanite.Proof.Math.Passwords.AccountIdealLay
import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Proof.Math.Passwords.Login.Script
/-! The simulator's game is `mild true` behind the layer. -/
namespace Sylvanite.Pw.Account
open Final Final.Model Harden Web Ind Account.Ideal

namespace Ideal
def Moved : Move → Move → Prop
  | .send m w, .send m' w' => m = m' ∧ w.bare = w'.bare
  | .passed _ m j, .passed _ m' j' => m = m' ∧ j = j'
  | .done, .done => True
  | _, _ => False

variable (x x' : Left) (l : Shown) (c : Cfg) (refs : List Bytes)

theorem setL_al (g r n) : AL Moved (setL x c refs g r n) (setL x' c refs g r n) := by
  unfold setL
  refine AL.fresh.bind ?_; rintro k' _ rfl
  have rest (k k₁) : AL Moved (do
      luck
      let (m, j) ← opens (.call (.enrol c (two x.name (len64 g)) (two (x.read r) [1]) (k, k')))
      pure (.send m (.set j ⟨refs.headD [], c.stretch, r, k⟩ n))) (do
      luck
      let (m, j) ← opens (.call (.enrol c (two x'.name (len64 g)) (two (x'.read r) [1]) (k₁, k')))
      pure (.send m (.set j ⟨refs.headD [], c.stretch, r, k₁⟩ n))) :=
    AL.luck.bind fun _ _ _ => AL.bind (AL.enrol c (by rfl) (by rfl) (by rfl)) (by rintro _ _ rfl; exact .pure ⟨rfl, rfl⟩)
  refine .ite (fun _ => AL.bind (Φ := fun _ _ => True) (.pure trivial) fun _ _ _ => rest _ _) fun _ => ?_
  exact (AL.luck.bind fun _ _ _ => AL.fresh).bind fun _ _ _ => rest _ _

theorem moveL_al (r) : AL Moved (moveL x l c refs r) (moveL x' l c refs r) := by
  unfold moveL
  refine AL.get.bind fun s s' n => ?_
  rw [n.2.due]
  exact AL.bind (AL.move c _) (by rintro _ _ rfl; exact .pure ⟨rfl, rfl⟩)

theorem stored_near {t t' : Table} (h : t.Near t') (i : ℕ) : t.stored[i]? = none ∧ t'.stored[i]? = none ∨
    ∃ f k, t.stored[i]? = some f ∧ t'.stored[i]? = some { f with secret := k } := by
  have := congrArg (·[i]?) h.stored
  simp only [List.getElem?_map] at this
  rcases e : t.stored[i]? with _ | ⟨_, _, _, _⟩ <;> rcases e' : t'.stored[i]? with _ | ⟨_, _, _, k⟩ <;>
    simp [e, e', Filed.bare] at this
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, k, rfl, by simp [this]⟩]

theorem testL_al (g r r' d ch v) : AL Moved (testL x l c refs g r r' d ch v) (testL x' l c refs g r r' d ch v) := by
  unfold testL
  refine AL.get.bind ?_
  rintro ⟨d₀, t⟩ ⟨_, t'⟩ ⟨rfl, n⟩
  dsimp only at n ⊢
  refine .ite (fun _ => .throw _) fun _ => ?_
  refine .ite (fun _ => AL.bind (AL.unknown c (by rfl) (by rfl)) (by rintro _ _ rfl; exact .pure ⟨rfl, rfl⟩)) fun _ => ?_
  refine .ite (fun _ => .throw _) fun _ => ?_
  rw [← n.cur]
  rcases stored_near n ((t.cur g).getD 0) with ⟨a, a'⟩ | ⟨f, k, a, a'⟩ <;> simp only [a, a']
  · exact .throw _
  refine .ite (fun _ => AL.bind (AL.stray c _ (by rfl) (by rfl)) (by rintro _ _ rfl; exact .pure ⟨rfl, rfl⟩)) fun _ => ?_
  exact .ite (fun _ => AL.bind (AL.quiet c _ (by rfl)) (by rintro _ _ rfl; exact .pure ⟨rfl, rfl⟩))
    fun _ => AL.bind (AL.known c _ (by rfl)) (by rintro _ _ rfl; exact .pure ⟨rfl, rfl⟩)

theorem resumeL_al (g a) {w w' : Wait} (e : w.bare = w'.bare) : AL Moved (resumeL l g a w) (resumeL l g a w') := by
  rcases w with ⟨j, i, p, m, r, d, v⟩ | ⟨j, f, n⟩ <;> rcases w' with _ | ⟨j', f', n'⟩ <;> simp only [Wait.bare, reduceCtorEq] at e
  · cases e
    unfold resumeL
    refine (AL.desk _).bind ?_; rintro y _ rfl
    refine (AL.closes j y 1 rfl).guarded.bind fun _ _ _ => ?_
    cases i
    · exact .throw _
    refine AL.get.bind ?_
    rintro ⟨d₀, t⟩ ⟨_, t'⟩ ⟨rfl, -⟩
    dsimp only
    exact .ite (fun _ => .throw _) fun _ => .ite (fun _ => .throw _) fun _ =>
      .pure (by split; exacts [⟨rfl, rfl⟩, trivial])
  obtain ⟨rfl, e', rfl⟩ := Wait.set.inj e
  unfold resumeL
  refine (AL.desk _).bind ?_; rintro y _ rfl
  refine (AL.closes j y 2 (f := some f) (f' := some f') (congrArg some e')).guarded.bind fun _ _ _ => AL.get.bind ?_
  rintro ⟨d₀, t⟩ ⟨_, t'⟩ ⟨rfl, h⟩
  dsimp only at h ⊢
  refine .ite (fun _ => .throw _) fun _ => .ite (fun _ => .throw _) fun _ => ?_
  have s : t.stored.length = t'.stored.length := by simpa using congrArg List.length h.stored
  refine AL.bind (AL.set (by exact ⟨rfl, { h with cur := by rw [h.cur, s] }⟩)) fun _ _ _ => ?_
  exact .ite (fun _ => .throw _) fun _ => .pure trivial

theorem sized_al (rs) : AL Eq (sized l rs) (sized l rs) := .ite (fun _ => .throw _) fun _ => .pure rfl

abbrev After (o o' : Out × List (ℕ × Entry) × Option Bytes × Table) : Prop :=
  o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ o.2.2.2.Near o'.2.2.2

private def runL (d : Desk) (k : ℕ) (es : List Entry) (t : Table) (g : ℕ) (r : Ref) (door : Door) (v : ℕ) (p : List Bytes → Lay Move) :
    Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) :=
  (t.keys[c.key]?.filter fun _ => c.stretch.ok).elim (pure (none, es.map (k, ·), none, t)) fun key =>
    (fun o => (some (Move.seen door o.1, o.2.1.written, o.2.1.stored), match o.1 with
      | .ok (.send _ w) => (es.map (k, ·), none, { o.2.2 with jobs := Function.update o.2.2.jobs g (o.2.2.jobs g ++ [some w]) })
      | .ok (.passed x mv j) => if door = .moves then ((Entry.pass v r mv :: es).map (k, ·), some x,
          if mv then { o.2.2 with due := Function.update o.2.2.due v j } else o.2.2) else (es.map (k, ·), none, o.2.2)
      | _ => (((if o.2.1.stored then [Entry.store g] else []) ++ es).map (k, ·), none, o.2.2))) <$>
      (p (key :: c.older.filterMap (t.keys[·]?))).run ({ d with written := [], stored := false }, t)

private theorem jobs_near {t t' : Table} (h : t.Near t') (g) {u u' : List (Option Wait)}
    (e : u.map (·.map Wait.bare) = u'.map (·.map Wait.bare)) :
    Table.Near { t with jobs := Function.update t.jobs g u } { t' with jobs := Function.update t'.jobs g u' } :=
  have x i : (Function.update t.jobs g u i).map (·.map Wait.bare) = (Function.update t'.jobs g u' i).map (·.map Wait.bare) := by
    by_cases z : i = g
    · subst z; simpa using e
    · simpa [z] using h.jobs i
  { h with jobs := x }

private theorem run_alike (d k es) {t t' : Table} (h : t.Near t') (g r door v) {p p'} (hp : ∀ refs, AL Moved (p refs) (p' refs)) :
    Alike After (runL c d k es t g r door v p) (runL c d k es t' g r door v p') := by
  unfold runL
  rw [← h.keys]
  cases t.keys[c.key]?.filter fun _ => c.stretch.ok
  · exact .pure ⟨rfl, rfl, h⟩
  refine Alike.map (hp _ _ _ (by exact ⟨rfl, h⟩)) ?_
  rintro ⟨_ | _ | _ | _, d₁, u⟩ ⟨_ | _ | _ | _, _, u'⟩ ⟨e, rfl, n⟩ <;> first | exact e.elim | skip
  · cases e; exact ⟨rfl, rfl, n⟩
  · obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, rfl, jobs_near n g (by simp [n.jobs g, e])⟩
  · obtain ⟨rfl, rfl⟩ := e
    dsimp only; split
    swap; · exact ⟨rfl, rfl, n⟩
    refine ⟨rfl, rfl, ?_⟩
    dsimp only; split
    exacts [{ n with due := by dsimp only; rw [n.due] }, n]
  · exact ⟨rfl, rfl, n⟩

theorem stepL_alike (i) {t t' : Table} (h : t.Near t') : Alike After (stepL x l i t) (stepL x' l i t') := by
  obtain ⟨c, d, k, e⟩ := i
  unfold stepL
  refine .same .draw fun _ => ?_
  change Alike After (if k < t.count then _ else _) (if k < t'.count then _ else _)
  rw [← h.count]
  split
  · exact .pure ⟨rfl, rfl, h⟩
  have u : Table.Near { t with count := k + 1 } { t' with count := k + 1 } := { h with count := rfl }
  have idle : Alike After (pure (none, [], none, { t with count := k + 1 })) (pure (none, [], none, { t' with count := k + 1 })) :=
    .pure ⟨rfl, rfl, u⟩
  have tests (r r' door ch g v refs) : AL Moved (do sized l [r, r']; onDesk ready; testL x l c refs g r r' door ch v)
      (do sized l [r, r']; onDesk ready; testL x' l c refs g r r' door ch v) :=
    (sized_al l _).bind fun _ _ _ => (AL.desk _).bind fun _ _ _ => testL_al x x' l c refs g r r' door ch v
  have renews (r g refs) : AL Moved (do onDesk ready; if l.notes.moves then moveL x l c refs r else setL x c refs g r true)
      (do onDesk ready; if l.notes.moves then moveL x' l c refs r else setL x' c refs g r true) :=
    (AL.desk _).bind fun _ _ _ => .ite (fun _ => moveL_al x x' l c refs r) fun _ => setL_al x x' c refs g r true
  have enrols (r g refs) : let p (x : Left) : Lay Move := do
        sized l [r]; onDesk ready
        if (← get).1.get = .fails then throw none
        if l.notes.record ≠ none then throw (some .conflict)
        setL x c refs g r false
      AL Moved (p x) (p x') := by
    refine (sized_al l _).bind fun _ _ _ => (AL.desk _).bind fun _ _ _ => AL.get.bind ?_
    rintro ⟨d₀, _⟩ ⟨_, _⟩ ⟨rfl, -⟩
    exact .ite (fun _ => .throw _) fun _ => .ite (fun _ => .throw _) fun _ => setL_al x x' c refs _ r false
  dsimp only
  split
  · cases e
    case named a =>
      dsimp only
      rw [← h.names]
      split
      exacts [.pure ⟨rfl, rfl, { u with names := rfl }⟩, .pure ⟨rfl, rfl, { u with names := rfl }⟩]
    all_goals exact idle
  cases e <;> dsimp only
  case named => exact idle
  case enrol r =>
    split
    · exact idle
    exact run_alike c d k _ u _ _ _ _ (enrols r _)
  case check r door =>
    split
    · exact idle
    split <;> exact run_alike c d k _ u _ _ _ _ (tests _ _ _ _ _ _)
  case change r r' =>
    split
    · exact idle
    split <;> exact run_alike c d k _ u _ _ _ _ (tests _ _ _ _ _ _)
  case renew =>
    cases l.notes.next
    · exact idle
    exact run_alike c d k _ u _ _ _ _ (renews _ _)
  case answer g j a =>
    have y := congrArg (·[j]?) (h.jobs g)
    have z := jobs_near u g (u := (t.jobs g).set j none) (u' := (t'.jobs g).set j none) (by simp [List.map_set, h.jobs g])
    simp only [List.getElem?_map] at y
    rcases e : (t.jobs g)[j]? with _ | _ | w <;> rcases e' : (t'.jobs g)[j]? with _ | _ | w' <;> simp [e, e'] at y
    · exact idle
    · exact idle
    simp only [Option.join_some, Option.filter_some]
    split
    swap; · exact idle
    rcases w with _ | ⟨_, f, _⟩ <;> rcases w' with _ | ⟨_, f', _⟩ <;> simp only [Wait.bare, reduceCtorEq] at y
    · cases y; exact run_alike c d k _ z _ _ _ _ fun _ => resumeL_al l g a rfl
    · have : f.pw = f'.pw := (congrArg Filed.pw (Wait.set.inj y).2.1 :)
      simp only [Option.elim, this]
      exact run_alike c d k _ z _ _ _ _ fun _ => resumeL_al l g a (w := .set _ f _) (w' := .set _ f' _) y
  case lose => exact .pure ⟨rfl, rfl, u⟩

theorem loadL_alike (y) {t t' : Table} (h : t.Near t') : Alike (fun o o' => o.1 = o'.1 ∧ o.2.Near o'.2) (loadL y t) (loadL y t') :=
  .same _ fun ok => .pure ⟨rfl, by cases ok; exacts [h, { h with keys := congrArg (· ++ _) h.keys }]⟩
end Ideal

variable {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak) (hard) (shape : Bytes → Option Shape)

private theorem sim_bis {Q Q' R R' α β σ} {Φ : α → β → Prop} {c : Comp Q R α} {c'} (b : Bis Φ c c')
    (h : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (c.sim h s) (c'.sim h s) := by
  induction b generalizing s with
  | pure e => exact .pure ⟨e, rfl⟩
  | query q _ ih => exact (Bis.refl (h q s)).bind fun _ _ e => e ▸ ih _ _
  | sample p _ ih => exact .sample p fun r => ih r s

theorem actor_eq (A : Adv M Leak _ _ Bool) :
    (actor shape).game.play S hard A = (mild shape true).play S hard (layer.adv A) := by
  let G := (mild shape true).through layer
  rw [← play_through, Game.play_eq, Game.play_eq]
  congr 1
  let I (s : ((ℕ → Book) × Table × Rear S.CK S.St) × List Leak) (s' : (layer.ω × Rear S.CK S.St) × List Leak) : Prop :=
    (s.1.1 = fun n => (s'.1.1.1 n).1) ∧ s.1.2.1.Near s'.1.1.2 ∧ Right s.1.2.2 s'.1.2 ∧ s.2 = s'.2
  have st : ∀ q (s : (ℕ → Book) × Table × Rear S.CK S.St) (s' : layer.ω × Rear S.CK S.St) l, I (s, l) (s', l) →
      Bis (fun o o' => o.1 = o'.1 ∧ I (o.2, l) (o'.2, l)) ((actor shape).game.step (SK := S.SK) q s) (G.step q s') := by
    rintro (⟨n, m, i⟩ | ⟨n, u⟩ | y | ⟨n, m⟩) ⟨b, t, r⟩ ⟨⟨w, t'⟩, r'⟩ l ⟨rfl, h₁, h₂, -⟩ <;>
      dsimp only [G, Game.through, Actor.game, layer, actor] at h₁ h₂ ⊢
    · by_cases z : leakage.admits m i ((w n).1.shows m)
      swap; · erw [if_neg z, if_neg z]; exact .pure ⟨rfl, rfl, h₁, h₂, rfl⟩
      erw [if_pos z, if_pos z, Functor.map_map]
      conv => enter [3]; erw [Comp.sim_map, Functor.map_map]
      refine Bis.map ((stepL_alike _ _ _ i h₁).sim h₂) fun o o' e => ⟨congrArg some e.1.1, ?_, e.1.2.2, e.2, rfl⟩
      dsimp only
      rw [e.1.2.1]
      exact (Function.comp_update Prod.fst w n (_, _)).symm
    · exact .pure ⟨rfl, (Function.comp_update Prod.fst w n (_, _)).symm, h₁, h₂, rfl⟩
    · erw [Functor.map_map]
      conv => enter [3]; erw [Comp.sim_map, Functor.map_map]
      exact Bis.map ((loadL_alike y h₁).sim h₂) fun o o' e => ⟨e.1.1, rfl, e.1.2, e.2, rfl⟩
    · exact .pure ⟨rfl, rfl, h₁, h₂, rfl⟩
  refine ((Bis.sim (h := (actor shape).game.handle (M := M) S hard) (h' := G.handle S hard) I ?_ A
    (s := ((fun _ => abstract.blank, {}, {}), [])) (t := ((layer.init, {}), []))
    ⟨rfl, ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨nofun, nofun⟩, rfl, rfl⟩, rfl⟩).map
    (Ψ := Eq) fun _ _ e => e.1).eq
  rintro (q | q | q) ⟨s, l⟩ ⟨s', _⟩ ⟨a, b, c, rfl⟩ <;> simp only [Game.handle]
  · exact Bis.both _ fun _ => ⟨rfl, a, b, c, rfl⟩
  · exact ((sim_bis (st q s s' l ⟨a, b, c, rfl⟩) _ l).map fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2.1, e.2⟩).subst _
  · exact .pure ⟨rfl, a, b, c, rfl⟩

end Sylvanite.Pw.Account
