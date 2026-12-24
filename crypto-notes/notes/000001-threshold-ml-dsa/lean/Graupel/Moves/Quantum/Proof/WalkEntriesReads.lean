import Graupel.Moves.Quantum.Proof.WalkEntriesTabs
/-! # The two worlds with entries: the needs of a store -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk.Entry
open Classical Finset Common Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct pickOne)
open Graupel.Reshare.Moves.Rare (more marks aim)
variable {L : Line} {kem : Kem} {α β : Type} {n : L.Place → ℕ} {σ : Seeded kem} {u : (box L σ n).State} {H H' : Tab (Val kem n)}
  {z : (box L σ n).Coins} {t : Shell kem n} {l l' : List (Mark L kem.CT)} {k : Key}

/-- The shell on the way there, which notes nothing. -/
def bare (t : Shell kem n) : Shell kem n := { t with noted := [] }
theorem symbol_str {x e} (q : u.symbol x 0 (.str k) = .inl e) : e ∈ u.seen ∧ sentIn x.input = some (u.pub.2 e) ∧ u.key e = k := by
  simp only [Box.State.symbol] at q
  cases o : pickOne fun e : Slot L n => e ∈ u.seen ∧ sentIn x.input = some (u.pub.2 e) ∧ u.key e = k <;> rw [o] at q <;> cases q
  exact pick_some (P := fun e : Slot L n => e ∈ u.seen ∧ sentIn x.input = some (u.pub.2 e) ∧ u.key e = k) o
variable (d : Distinct (shown σ z)) (b : Book u z t l)
include d b
theorem both_plain (k x) : Both u z t l (plain (shown σ z) (bare t) k x) (plain (shown σ z) t k x) := by
  change Both u z t l (hash (.str k) x) _
  unfold Steady.plain
  cases o : t.noted.find? fun y => y.2 = x ∧ ∃ c ∈ t.coins y.1, (kem.encaps ((shown σ z).1 y.1.1) c).2 = k with
  | some y =>
    obtain ⟨e, x'⟩ := y
    have w := List.find?_some o
    simp only [decide_eq_true_eq] at w
    obtain ⟨rfl, c, i, j⟩ := w
    have m := List.mem_of_find?_eq_some o
    have may := b.pub ▸ (b.noted e x' m).1
    refine both_moved d m (fun _ _ q => q.elim nofun nofun) ?_
    rcases q : u.symbol x' 0 (.str k) with e' | _
    · exact congrArg _ (d _ _ (b.pub ▸ Option.some.inj ((symbol_str q).2.1.symm.trans may)))
    · simp only [Box.State.symbol] at q
      cases w : pickOne fun e : Slot L n => e ∈ u.seen ∧ sentIn x'.input = some (u.pub.2 e) ∧ u.key e = k <;> rw [w] at q
      · exact absurd ⟨(b.coin e c i).2, may, by rw [b.key, ← j, (b.coin e c i).1]; rfl⟩ (pick_none w e)
      · cases q
  | none =>
    refine both_hash fun _ e q => ⟨fun m => ?_, .inl (symbol_str q).1⟩
    rcases i : t.coins e with _ | c
    · exact b.unseen i (b.noted e x m).2 (symbol_str q).1
    have w := List.find?_eq_none.1 o _ m
    simp only [decide_eq_true_eq] at w
    exact w ⟨trivial, c, i, by rw [← (symbol_str q).2.2, b.key, (b.coin e c i).1]; rfl⟩
theorem both_pub (k x) : Both u z t l ((shelled (shown σ z) (bare t)).pub k x) ((shelled (shown σ z) t).pub k x) := by
  cases x
  case pair => exact both_plain d b k (_, _, _, _, _)
  all_goals exact both_spot (.own (.inl (.inl k, _))) nofun
omit d b in
theorem both_early {h} (o : Early h) (v k x) : Both u z t l ((tabled spot).secret v h k x) ((tabled spot).secret v h k x) := by
  rw [tabled_secret]
  refine (both_spot _ fun c a b y q => ?_).map _
  rcases place_cases v.Inner h x with w | ⟨_, _, _, w⟩ | ⟨_, _, _, _, _, w⟩ | ⟨_, _, _, _, w⟩ | ⟨_, _, _, _, _, w⟩ <;> replace q := w.symm.trans q
  · cases q; exact o
  · exact signed_ne.1 _ q
  all_goals cases q
theorem both_reading (v k x r) : Both u z t l (reading (shelled (shown σ z) (bare t)) v k x r) (reading (shelled (shown σ z) t) v k x r) := by
  rcases r with _ | h
  · exact both_pub d b k x
  by_cases o : Early h
  · simp only [reading, shelled, Option.elim, if_pos o, bare]
    cases x <;> first | exact both_early o _ _ _ | (dsimp only; split; exacts [.pure _, both_early o _ _ _])
  · simp only [reading, shelled, Option.elim, if_neg o]
    exact both_pub d b k x
omit d b

/-! ## Needs -/
variable (u H H' z t l) in
def Inv : Prop := Book u z t l ∧ Tabs u H H' z t l
theorem Inv.mono (a : Inv u H H' z t l) (i : l ⊆ l') {v : Vault L kem} (f : v.fallen = t.v.fallen) : Inv u H H' z { t with v := v } l' :=
  ⟨⟨a.1.pub, a.1.key, a.1.coins, a.1.coin, f ▸ a.1.seen, f ▸ a.1.fell, fun e o => (a.1.used e o).imp fun _ => .imp fun _ => @i _, a.1.noted⟩,
    a.2.spot, a.2.str, a.2.moved, a.2.kept, a.2.fresh, fun e x m w => (a.2.early e x m w).imp_right (.imp_right (@i _))⟩
variable (z l) in
/-- Both sides end alike. -/
def Next (r r' : (α × Shell kem n × β) × (box L σ n).State × Tab (Val kem n)) : Prop :=
  r.1 = (r'.1.1, bare r'.1.2.1, r'.1.2.2) ∧ r.2.1 = r'.2.1 ∧ Inv r'.2.1 r.2.2 r'.2.2 z r'.1.2.1 l
theorem Both.next {p p' : Boxed σ n α} (w : Both u z t l p p') (a : Inv u H H' z t l) {v : Vault L kem} (f : v.fallen = t.v.fallen) (y : β) :
    Coupled (Next z l) 1 0 (lawWith (world n σ) ((·, { bare t with v := v }, y) <$> p) (u, H))
      (lawWith (world n σ) ((·, { t with v := v }, y) <$> p') (u, H')) := by
  rw [lawWith_map, lawWith_map]
  refine .map ((w H H' a.2).mono ?_ le_rfl le_rfl)
  rintro r r' ⟨e, i, j, q⟩
  exact ⟨by rw [e]; rfl, i.trans j.symm, j.symm ▸ Inv.mono ⟨a.1, q⟩ (List.Subset.refl _) f⟩
theorem named_next (d : Distinct (shown σ z)) (a : Inv u H H' z t l) {e p} (q : p = .sent e ∨ p = .got e)
    (o : Used t e ∨ .opened e.1 ((shown σ z).2 e) ∈ l) (x) (y : β) :
    Coupled (Next z l) 1 0 (lawWith (world n σ) ((fun r => (r.1, r.2, y)) <$> named (shown σ z) false (bare t) e p x) (u, H))
      (lawWith (world n σ) ((fun r => (r.1, r.2, y)) <$> named (shown σ z) true t e p x) (u, H')) := by
  have sym : u.symbol x 0 p = .inl e := by rcases q with rfl | rfl <;> rfl
  rw [named, if_neg (by simp), named]
  split
  · rename_i c
    obtain ⟨-, may, c⟩ := c
    have us : Used t e := c.elim (fun m => (a.1.noted e x m).2) (·.2)
    have one : H (pt (.inl e) x) = H' (cell z t e x) := by
      by_cases m : (e, x) ∈ t.noted
      · exact a.2.moved e x m
      have c := c.resolve_left m
      refine ((a.2.kept e x m).trans (c := none) (by_contra fun w => ?_)).trans (Eq.symm (by_contra fun w => ?_))
      · exact (a.2.early e x m w).elim (a.1.unseen c.1 us) (·.1 us)
      · obtain ⟨e', i, j⟩ := a.2.fresh _ _ _ x w
        exact m (d _ _ j ▸ i)
    have a' : Inv u H H' z { t with noted := (e, x) :: t.noted } l := ⟨{ a.1 with
      noted := fun e' x' m => (List.mem_cons.1 m).elim (fun w => by cases w; exact ⟨may, us⟩) (a.1.noted e' x') }, a.2.note one⟩
    rw [Functor.map_map, Functor.map_map]
    exact (both_moved d List.mem_cons_self (fun _ e' w => by
      rcases q with rfl | rfl <;> rcases w with w | w <;> cases w <;> exact a.1.pub ▸ may) sym).next a' rfl y
  · rename_i c
    rw [Functor.map_map, Functor.map_map]
    refine (both_hash fun al e' w => ?_).next a rfl y
    cases sym.symm.trans w
    have c := not_or.1 fun w => c ⟨rfl, a.1.pub ▸ al 0 e q, w⟩
    refine ⟨c.1, ?_⟩
    by_cases us : Used t e
    · rcases i : t.coins e with _ | _
      exacts [absurd ⟨i, us⟩ c.2, .inl (a.1.coin e _ i).2]
    · exact .inr ⟨us, o.resolve_left us⟩
variable (pub : (box L σ n).Public) (back : Bool) (s : Seat L) (ek : Seat L → kem.EK)
/-- A read that names no slot goes to the means. -/
theorem needs_prf {w : Under kem.CT} {x : PrfIn kem.CT} (o : ¬ Rare.Paired x ∨ (∀ r j c, w ≠ .sent r j c) ∧ ∀ c, w ≠ .got c) (last) :
    needs pub back s ek (.prf w k x) (t, last) = (·, { t with v := more t.v (marks t.v s w k x) }, x) <$>
      reading (shelled pub t) t.v k x (aim t.v s w k x) := by
  have : needs pub back s ek (.prf w k x) (t, last) =
      (fun r => (r.1, { t with v := r.2 }, x)) <$> supply (shelled pub t) s ek (.prf w k x) t.v := by
    cases w <;> cases x <;> first | rfl | exact (o.elim (· trivial) fun o => by first | exact o.1 _ _ _ rfl | exact o.2 _ rfl).elim
  rw [this, supply_eq _ _ _ _ _ _ (unlogged_shelled pub t), Functor.map_map]
variable (l) in
/-- The need makes no capsule, and each capsule that it opens stands in the ledger. -/
def Okay : Need L kem.CT → Prop | .prf (.got c) .. => .opened s c ∈ l | .wrap .. => False | _ => True
variable (l) in
def Reads : Prog (Need L kem.CT) Need.Ans α → Prop | .ret _ => True | .draw .. => False | .ask y k => Okay l s y ∧ ∀ a, Reads (k a)
theorem need_next (d : Distinct (shown σ z)) (a : Inv u H H' z t l) {y} (o : Okay l s y) (last) :
    Coupled (Next z l) 1 0 (lawWith (world n σ) (needs (shown σ z) false s ek y (bare t, last)) (u, H))
      (lawWith (world n σ) (needs (shown σ z) true s ek y (t, last)) (u, H')) := by
  rcases y with ⟨w, k, x⟩ | _ | _
  · by_cases c : ¬ Rare.Paired x ∨ (∀ r j c, w ≠ .sent r j c) ∧ ∀ c, w ≠ .got c
    · rw [needs_prf _ _ _ _ c, needs_prf _ _ _ _ c]
      exact (both_reading d a.1 t.v k x _).next a (v := more t.v (marks t.v s w k x)) rfl x
    rcases x with _ | ⟨i, j, tid, lo, hi⟩ | _ | _ | _ | _ | _ | _ <;> try exact absurd (.inl id) c
    rcases w with _ | _ | ⟨r, m, c'⟩ | c' | _
    case hk | held | made => exact absurd (.inr ⟨nofun, nofun⟩) c
    · simp only [needs]
      change Coupled _ _ _ (lawWith _ (match (t.v.dest s r m).bind fun d => t.used.find? fun y => y.1.1 = d ∧ (shown σ z).2 y.1 = c' with
        | some y => _ | none => _) _) _
      cases q : (t.v.dest s r m).bind fun d => t.used.find? fun y => y.1.1 = d ∧ (shown σ z).2 y.1 = c' with
      | none => exact (both_plain d a.1 _ _).next a rfl last
      | some y =>
        obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 q
        exact named_next d a (.inl rfl) (.inl ⟨y, List.mem_of_find?_eq_some q, rfl⟩) _ last
    · simp only [needs]
      rw [lawWith_call_seq, lawWith_call_seq, open_law, open_law, PMF.pure_bind, PMF.pure_bind]
      cases q : pickOne fun e : Slot L n => e.1 = s ∧ u.pub.2 e = c' with
      | none => exact (both_plain d a.1 _ _).next a rfl last
      | some e => exact named_next d a (.inr rfl) (.inr (by rw [← a.1.pub, (pick_some q).1, (pick_some q).2]; exact o)) _ last
  · exact o.elim
  · exact .pure ⟨rfl, rfl, a⟩
theorem serve_next (d : Distinct (shown σ z)) {p : Prog (Need L kem.CT) Need.Ans α} (o : Reads l s p) (a : Inv u H H' z t l) (last) :
    Coupled (Next z l) 1 0 (lawWith (world n σ) (p.serve (needs (shown σ z) false s ek) (bare t, last)) (u, H))
      (lawWith (world n σ) (p.serve (needs (shown σ z) true s ek) (t, last)) (u, H')) := by
  induction p generalizing u H H' t last with
  | ret c => exact .pure ⟨rfl, rfl, a⟩
  | draw => exact o.elim
  | ask y f ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, lawWith_seq, lawWith_seq]
    refine coupled_bind (need_next s ek d a o.1 last) ?_
    rintro ⟨_, _, _⟩ ⟨⟨c, _, _⟩, _, _⟩ ⟨e, e', a'⟩
    dsimp only at e e' a'
    subst e e'
    exact ih c (o.2 c) a' _
theorem reads_of {p : Prog (Need L kem.CT) Need.Ans α} (o : Only p) (f : α → β) : Reads l s (f <$> p) := by
  induction p with
  | ret => trivial
  | draw => exact o
  | ask y k ih =>
    refine ⟨?_, fun c => ih c (o.2 c)⟩
    have := o.1
    rcases y with ⟨_ | _ | _ | _ | _, _, _⟩ | _ | _ <;> trivial
end Graupel.Reshare.Moves.Steady.Walk.Entry
