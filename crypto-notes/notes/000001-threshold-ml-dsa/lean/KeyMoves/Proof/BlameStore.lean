import KeyMoves.Proof.BlameShare
import KeyMoves.Proof.BlameUnstored

/-! # The new places store -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}
variable {w w' : Stage T X} {ok : Pos T → Val T → Prop} {th : T.Name} {γ : T.B} {rows : ℕ → List T.B} {o : T.V}

/-- The good new roles store, or are late, or refuse. On timely links none refuses. -/
theorem Move.Base.stores (hH : Injective D.H) (h : z.Base D C A S y w) {out} {Q : Role → Finset ℕ}
    (e : Goes ok (doAll D C A z.good (roles ∅ y.S') fun j => .store (z.invite.owner j) (y.num j) o (Q j)) w out w')
    (news : z.Runs D S y (roles ∅ y.S') (fun _ => z.Fixed y b th γ rows) w.2.1) (tags : S → A.Timely → ∀ l ∈ roles ∅ y.S', z.G ⊆ Q l ∧ ∀ i ∈ Q l, i ∈ y.S ∧
      w.2.1.Tagged D (y.leaf l (old i)).tagKey (.tag 10 (old i) l th (y.leaf (old i) l).ct (.vec o))) :
    z.Closed D C A S (y.found ++ (refused out).filter (A.late w.1 ·.1),
      if (refused out).all (A.late w.1 ·.1) then some (D.H (.sheet (z.sheet D y b γ rows o))) else none) w' := by
  let name := D.H (.sheet (z.sheet D y b γ rows o))
  have line (p : S) {j} (g : j ∈ z.G') : z.K'.line j = some (z.K'.owner j, z.K'.owner j) :=
    let ⟨_, r⟩ := h.reached; (r.seat_ok (.head _) ((h.ready p).2.1.2.1 j g).1).2.1
  obtain ⟨⟨a₁, a₂⟩, all⟩ := Goes.mapM (R := (· ≠ ·)) (I := fun u => Reached D C u.2 ∧ Calm z.invite z.good (fun _ => none) w.2.1 u.2.1)
    (P := fun j u => z.Has D S y j (z.Fixed y b th γ rows) u.2.1 ∧ (S → A.Timely → (u.2.1.place (z.invite.owner j)).rows.lookup name = none))
    (Q := fun j a u => a.1 = j ∧ ((a.2 = none ∧ (S → A.Timely → A.late w.1 j = true)) ∨ a.2.isSome ∧ (S → Stores u.2.1 z.K' name j.index))) ((roles_nodup ..).filter _)
    (fun i hi u a u' ⟨i₁, i₂⟩ ⟨⟨r, alive, plays, st, th', seals, coin, rows'⟩, free⟩ e => by
      obtain ⟨hi', g⟩ := List.mem_filter.1 hi
      obtain ⟨new, hi⟩ := mem_news.1 hi'
      obtain ⟨_ | _, i⟩ := i <;> cases new
      obtain ⟨ro, sets, -⟩ := plays.rows
      have gen (p : S) : ∃ Γ ∈ (u.2.1.place (z.invite.owner ⟨true, i⟩)).gen,
          (⟨r.rid, z.K, z.K', r.sets.2, r.seals, r.coin, r.rows, o, Γ.key⟩ : Sheet T) = z.sheet D y b γ rows o :=
        let ⟨Γ, gen, key⟩ := ((h.ready p).calm i₂).2.1.2.2.2 i (good_new.1 g); ⟨Γ, gen, by rw [plays.rid, sets, seals, coin, rows', key]; rfl⟩
      split at e
      · obtain ⟨rfl, rfl⟩ := e.pure; exact ⟨⟨i₁, i₂⟩, ⟨rfl, .inl ⟨rfl, fun _ _ => ‹_›⟩⟩, fun _ _ => ⟨fun _ h => h, fun _ _ h => h⟩⟩
      replace e := e.map
      obtain ⟨a, e, rfl⟩ := e
      obtain ⟨tr, trace⟩ := id i₁
      obtain ⟨j₁, -, -, ⟨rfl, rfl, no⟩ | ⟨out, rfl, e'⟩⟩ := Goes.doAct e i₁ rfl
      · refine ⟨⟨i₁, i₂⟩, ⟨rfl, .inl ⟨rfl, fun p timely => (no ?_).elim⟩⟩, fun _ _ => ⟨fun _ h => h, fun _ _ h => h⟩⟩
        obtain ⟨Γ, gen, sheet⟩ := gen p
        obtain ⟨sub, tags⟩ := tags p timely _ hi'
        refine .is ((alive.live p).rows st ro) (.some gen (.guard ⟨by rw [plays.me], sets ▸ fun j hj => (tags j hj).1, ?_, fun j hj => ?_⟩ (.guard ?_ (.pure _))))
        · rw [(h.sizes p).1.threshold_eq.1]; exact (h.ready p).1.2.2.1.trans (card_le_card sub)
        · have c := mem_S.1 (tags j hj).1
          exact (plays.hears c (h.peer c nofun (.inl rfl))).2 (i₂.tagged (th' ▸ (tags j hj).2))
        · rw [sheet]; simpa using free p timely
      have d := Can.did e'.can
      have other {j} (hj : j ∈ y.cast) (gj : z.good j = true) (ne : ⟨true, i⟩ ≠ j) : Kept (z.invite.owner j) (some (y.num j)) u.2.1 u'.2.1 :=
        d.kept hH trace ⟨nofun, fun m e f => ne (h.apart _ hi j hj g gj (by cases e; rw [f.1, f.2]))⟩
      refine ⟨⟨j₁, i₂.trans ⟨d.before, fun j _ _ => d.kept hH trace ⟨nofun, nofun⟩⟩⟩, ⟨rfl, .inr ⟨rfl, fun p => ?_⟩⟩, fun j hj => ?_⟩
      · obtain ⟨Γ, gen, sheet⟩ := gen p
        generalize u'.2.1 = s' at d
        cases d with | store live' _ ro' gen' _ _ _ _ sheet' free' =>
        cases (alive.live p).run.symm.trans live'.run; cases gen.symm.trans gen'; cases (ro.unique ro').1; cases (ro.unique ro').2
        cases sheet'.trans sheet
        simp [Stores, State.withRow, List.lookup_append, name, show z.K'.owner i = z.invite.owner ⟨true, i⟩ from rfl]
      · obtain ⟨hj, gj⟩ := List.mem_filter.1 hj
        obtain ⟨new, hj⟩ := mem_news.1 hj
        obtain ⟨_ | _, j⟩ := j <;> cases new
        refine ⟨fun ne ⟨p₁, p₂⟩ => ⟨p₁.kept (other hj gj ne), fun p timely => Eq.trans ?_ (p₂ p timely)⟩,
          fun ne b q => q.imp_right (.imp_right (.imp_right fun q p => ?_))⟩
        · generalize u'.2.1 = s' at d
          cases d
          exact congrArg (·.rows.lookup name) (State.put_ne _ fun e => ne (by rw [(h.sizes p).2.1.line_inj (line p (good_new.1 gj)) (line p (good_new.1 g)) e]))
        · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (q p)
          exact Option.isSome_iff_exists.2 ⟨x, (other hj gj ne.symm).rows _ _ e⟩)
    e.memory ⟨h.reached, .refl⟩ fun j hj => ⟨news j (List.mem_filter.1 hj).1 (List.mem_filter.1 hj).2, fun p timely => by
      obtain ⟨hj, g⟩ := List.mem_filter.1 hj
      obtain ⟨_ | _, j⟩ := j <;> cases (mem_news.1 hj).1
      obtain ⟨tr, trace⟩ := h.reached
      refine trace.unstored hH (h.ready p).2.1.2.2.1 (fun l hl => ⟨((h.ready p).2.1.2.1 l hl).1, ?_⟩) (good_new.1 g)
      obtain ⟨r, live, plays, -⟩ := news _ (mem_news.2 ⟨rfl, h.goes p timely (good_new.2 hl)⟩) (good_new.2 hl)
      exact ⟨_, r, (live.live p).run, plays.me, plays.rid, plays.two⟩⟩
  obtain ⟨u, v⟩ := lookup_forall₂
    (Q := fun (j : Role) a => (a = none ∧ (S → A.Timely → A.late w.1 j = true)) ∨ a.isSome ∧ (S → Stores w'.2.1 z.K' name j.index)) all
  have no {x} (hx : x ∈ refused out) : x.1 ∈ y.cast ∧ x.2 = false ∧ (S → A.Timely → A.late w.1 x.1 = true) := by
    obtain ⟨x, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hz, no⟩ := List.mem_filter.1 hy
    obtain ⟨m, c | c⟩ := v x hz
    · exact ⟨(mem_news.1 (List.mem_filter.1 m).1).2, rfl, c.2⟩
    · simp [Option.isNone_iff_eq_none.1 no] at c
  refine ⟨a₁, fun p => (h.ready p).calm a₂, h.fair.append fun x hx => ?_, fun p => ?_⟩
  · obtain ⟨hx, late⟩ := List.mem_filter.1 hx
    exact ⟨h.invited _ (no hx).1, fun _ => ⟨(no hx).2.1, fun _ => ⟨_, _, late⟩⟩⟩
  by_cases late : (refused out).all (A.late w.1 ·.1) = true
  swap
  · rw [if_neg late]; exact fun timely => (late (List.all_eq_true.2 fun x hx => (no hx).2.2 p timely)).elim
  rw [if_pos late, List.filter_eq_self.2 (List.all_eq_true.1 late)]
  intro j hj out'
  rw [List.map_append, List.mem_append, not_or] at out'
  obtain ⟨a, e, c | c⟩ := u ⟨true, j⟩ (List.mem_filter.2 ⟨mem_news.2 ⟨rfl, (h.split _ ((h.ready p).invited (good_new.2 hj))).2 out'.1⟩, good_new.2 hj⟩)
  · exact (out'.2 (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_of_lookup e, by simp [c.1]⟩, rfl⟩, rfl⟩)).elim
  · exact c.2 p

end KeyMoves
