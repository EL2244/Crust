import KeyMoves.Proof.LeadCast

/-! # Complaints and disclosure name no good role -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {v : Invite T} {good : Role → Bool} {s s' : State T} {y : Talk T} {t : Task T} {i j l : Role} {r r' : Run T} {S : Prop}

theorem sure_complain {p n a} (live : s.Live D p n r) (out : r.out l = some a) (me : r.me.new = false) (cast : l ∈ r.cast) (waits : r.Waits) :
    Sure (complain D s p n l) := by
  obtain ⟨K, j, sits⟩ := live.sits
  refine .is sits.code (.some live.run (.some out (.guard ⟨me, cast⟩ ?_)))
  unfold Run.Waits at waits
  rcases e : r.invite with _ | _ <;> simp only [e] at waits ⊢ <;> exact .guard waits (.pure _)
theorem sure_disclose {p n} (live : s.Live D p n r) (low : 2 ≤ r.step) (high : r.step < 7) : Sure (disclose D s p n) :=
  let ⟨_, _, sits⟩ := live.sits; .is sits.code (.some live.run (.guard ⟨low, high⟩ (.pure _)))

theorem show_knows {key ks} (h : key ∈ ks) (e : s'.logs.shown = s.logs.shown ++ ks) : s'.Knows D key := knows_iff.2 (.inl (e ▸ List.mem_append_right _ h))

/-- A complaint names no good role, if each tag from a good role is valid. With no finding nothing has happened, and each tag toward a good role is valid. -/
theorem Goes.complaints (hH : Injective D.H) {ls bad out} (e : Goes ok (complaints D C A v good y ls bad) z out z') (h : Reached D C z.2)
    (apart : Apart v good y.cast y.num) (nd : ls.Nodup) (sub : ∀ l ∈ ls, l ∈ y.cast)
    (runs : ∀ l ∈ ls, good l = true → l.new = false ∧ (∀ i ∈ y.cast, bad l i = true → i ∈ v.peers l) ∧
      ∃ r, Alive D S (v.owner l) (y.num l) r z.2.1 ∧ y.Plays D v t l r ∧ r.Waits)
    (fair : ∀ l ∈ ls, ∀ i ∈ y.cast, good i = true → bad l i = false) :
    Reached D C z'.2 ∧ Calm v good (fun _ => none) z.2.1 z'.2.1 ∧ Just S A good y.cast out ∧
      (out = [] → z' = z ∧ ∀ l ∈ ls, good l = true → ∀ i ∈ y.cast, bad l i = false) := by
  obtain ⟨r, z₁, e₁, e₂⟩ := e.bind
  obtain ⟨rfl, rfl⟩ := e₂.memory.now.pure
  have first {l i} (e : y.cast.find? (bad l) = some i) : i ∈ y.cast ∧ bad l i = true := ⟨List.mem_of_find?_eq_some e, List.find?_some e⟩
  obtain ⟨a, -, c, no, done⟩ := e₁.doAllIf (S := S) hH h apart (nd.filter _) (fun j hj => sub j (List.mem_filter.1 hj).1)
    (fun j => ⟨rfl, rfl, fun _ _ e => e⟩) (P := fun l s => ∃ r, Alive D S (v.owner l) (y.num l) r s ∧ y.Plays D v t l r ∧ r.Waits)
    (Q := fun l _ s => s.Knows D (y.leaf l ((y.cast.find? (bad l)).getD l)).tagKey) (fun j hj g _ => (runs j (List.mem_filter.1 hj).1 g).2.2)
    (fun _ _ _ k ⟨r, a, b⟩ => ⟨r, a.lasts k.lasts, b⟩) (fun _ _ _ _ k h => k.knows h) fun j hj g _ _ _ _ ⟨r, a, b, w⟩ => by
      obtain ⟨hj, some⟩ := List.mem_filter.1 hj
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 some
      obtain ⟨old, peer, -⟩ := runs j hj g
      have out := b.out i (peer i (first hi).1 (first hi).2)
      rw [hi]
      refine ⟨fun p => sure_complain (a.live p) out (b.me ▸ old) ((b.cast i).2 (first hi).1) w, fun _ _ e => ?_⟩
      cases Can.did e.can with | complain live out' =>
      cases (a.resolve_right (·.2.not_live live)).run.symm.trans live.run; cases out.symm.trans out'
      simp only [hi, Option.getD_some]
      exact show_knows (.head _) rfl
  refine ⟨a, c.none, (no.mono fun j hj => sub j (List.mem_filter.1 hj).1).append fun b hb => ?_, fun e => ?_⟩
  · obtain ⟨l, hl, hb⟩ := List.mem_filterMap.1 hb
    obtain ⟨hl, met⟩ := List.mem_filter.1 hl
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hb
    dsimp only
    split
    · next c => exact ⟨c.2.2.1, fun g => by simp [fair l hl _ c.2.2.1 g] at c⟩
    · next c =>
      refine ⟨sub l hl, fun g => (c ?_).elim⟩
      rw [if_pos g] at hw
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hw
      dsimp only at hi
      have m : l ∈ ls.filter fun l => (y.cast.find? (bad l)).isSome := List.mem_filter.2 ⟨hl, by rw [hi]; rfl⟩
      obtain ⟨_, _, k⟩ := (done l m g).resolve_left fun c => of_decide_eq_true met (List.mem_map.2 ⟨_, c.2.1, rfl⟩)
      rw [hi] at k
      exact ⟨k, rfl, first hi⟩
  · obtain ⟨e₃, e₄⟩ := List.append_eq_nil_iff.1 e
    have none (l) (hl : l ∈ ls) (g : good l = true) : y.cast.find? (bad l) = none := by
      simpa [g] using List.filterMap_eq_nil_iff.1 e₄ l (List.mem_filter.2 ⟨hl, by simp [e₃]⟩)
    refine ⟨?_, fun l hl g i hi => by simpa using List.find?_eq_none.1 (none l hl g) i hi⟩
    replace e₁ := e₁.memory
    rw [List.filter_eq_nil_iff.2 fun l hl g => by simpa [none l (List.mem_filter.1 hl).1 g] using (List.mem_filter.1 hl).2] at e₁
    exact e₁.pure.2
/-- Disclosure names no good role, and each good role that is not out has shown its seed or its salts. -/
theorem Goes.disclosure (hH : Injective D.H) {out} (e : Goes ok (disclosure D C A v good y) z out z') (h : Reached D C z.2) (apart : Apart v good y.cast y.num)
    (nd : y.cast.Nodup) (runs : ∀ l ∈ y.cast, good l = true → ∃ r, Alive D S (v.owner l) (y.num l) r z.2.1 ∧ y.Plays D v t l r ∧ r.step < 7)
    (steady : S → A.faults = false) : Reached D C z'.2 ∧ Still D S v good (fun _ => none) z.2.1 z'.2.1 ∧ Just S A good y.cast out ∧ ∀ l ∈ y.cast, good l = true → l ∉ out.map (·.1) →
      ∀ key ∈ (y.replay D v t l).early D (v.owner l) (y.num l) (v.side l.new) l.index, z'.2.1.Knows D key := by
  obtain ⟨r, z₁, e₁, e₂⟩ := e.bind
  obtain ⟨u, z₂, e₄, e₃⟩ := e₂.bind
  obtain ⟨rfl, rfl⟩ := e₃.now.memory.pure
  obtain ⟨a, -, c, -, done⟩ := e₁.doAllIf (S := S) hH h apart nd (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun l s => ∃ r, Alive D S (v.owner l) (y.num l) r s ∧ y.Plays D v t l r ∧ r.step < 7)
    (Q := fun i _ s => (∀ l ∈ y.cast, l ∈ v.peers i → s.Knows D (y.leaf i l).half) ∧
      ∀ key ∈ (y.replay D v t i).early D (v.owner i) (y.num i) (v.side i.new) i.index, s.Knows D key) (fun j hj g _ => runs j hj g)
    (fun _ _ _ k ⟨r, a, b⟩ => ⟨r, a.lasts k.lasts, b⟩) (fun _ _ _ _ k h => ⟨fun l a b => k.knows (h.1 l a b), fun l a => k.knows (h.2 l a)⟩)
    fun j _ _ _ _ _ tr ⟨r, a, b, w⟩ => ⟨fun p => sure_disclose (a.live p) b.two w, fun _ _ e => by
      cases Can.did e.can with | disclose sits run =>
      cases (a.resolve_right (·.2.not_live ⟨⟨_, _, sits⟩, run⟩)).run.symm.trans run
      cases sits.seat.symm.trans (tr.seat_of_run (.head run))
      refine ⟨fun l c p => show_knows (List.mem_append_right _ (List.mem_filterMap.2 ⟨l, (b.cast l).2 c, by rw [b.out l p]; rfl⟩)) rfl,
        fun key hk => show_knows (List.mem_append_left _ ?_) rfl⟩
      simp only [Run.early, b.invite, b.me, b.rid]; exact hk⟩
  obtain ⟨a', c'⟩ := e₄.gapMay hH a steady
  refine ⟨a', c.none.still.trans c'.none, .judge fun j hj g => ?_, fun l hl g met key hk => ?_⟩
  · obtain ⟨e, -, late⟩ | ⟨o, e, q, -⟩ := done j hj g
    · exact .inl ⟨by simp [g, e], late⟩
    · exact .inr ⟨fun l => (y.leaf j l).half, by simp [g, e], decide_eq_true fun l a b => ⟨c'.knows (q l a b), rfl⟩⟩
  · obtain ⟨x, e, -⟩ := (passes_judge hl).1 met
    obtain ⟨u, -⟩ | ⟨_, _, _, q⟩ := done l hl g
    · simp [g, u] at e
    · exact c'.knows (q key hk)

end KeyMoves
