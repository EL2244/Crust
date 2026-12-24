import Graupel.Moves.Quantum.Proof.WalkEagerDraw
/-! # The coins of a capsule, in the table of its sender or in the table of slots -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk.Late
open Classical Finset Function Common
open Graupel.Reshare.Moves.Rare (cell more marks aim coinAt keyAt)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α : Type} {R : Z → Type} {n : L.Place → ℕ} {β : Bool}

/-! ## A calm ledger gives coins one name -/
theorem calm_two {l : List (Mark L CT)} {e e'} (c : Calm β l) (m : e ∈ l) (m' : e' ∈ l) (o : ∀ t, e' ∈ t → Bad t e β)
    (o' : ∀ t, e ∈ t → Bad t e' β) : e = e' := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rcases List.mem_cons.1 m with u | m <;> rcases List.mem_cons.1 m' with u' | m'
    exacts [u.trans u'.symm, absurd (u ▸ o l m') c.head, absurd (u' ▸ o' l m) c.head, ih c.tail m m']
theorem bad_used {l : List (Mark L CT)} {h k x b} (w : ¬ Twofold x) (c : Clash l (.event (.used h k x b))) : Bad l (.event (.used h k x b)) β :=
  ⟨fun z => by cases x <;> first | exact z.2 | exact w trivial, .inl c⟩
theorem one_name {l : List (Mark L CT)} {h h' k k' x x'} (c : Calm β l) (m : .event (.used h k x true) ∈ l)
    (m' : .event (.used h' k' x' true) ∈ l) (t : tagOf x' = tagOf x) (w : ¬ Twofold x) : h = h' := by
  by_contra ne
  cases calm_two c m m' (fun _ i => bad_used w (.inr ⟨h, k, x, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨w, h', Ne.symm ne, k', x', t, _, i, .inl ⟨rfl, rfl, rfl⟩⟩⟩))
    fun _ i => bad_used (not_twofold w t) (.inr ⟨h', k', x', .inl ⟨rfl, rfl, rfl⟩, .inl ⟨not_twofold w t, h, ne, k, x, t.symm, _, i, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  exact ne rfl
/-- Coins that are read twice end a comparison. -/
theorem bad_again {l : List (Mark L CT)} {h h' k k' me fresh j tid} (m : .event (.used h' k' (.capsule me fresh j tid) true) ∈ l) :
    Bad l (.event (.used h k (.capsule me fresh j tid) true)) β := by
  refine bad_used id (.inr ⟨h, k, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩)
  by_cases e : h' = h
  · subst e
    by_cases e' : k' = k
    · exact .inr (.inr (.inr (.inr (.inl ⟨trivial, _, m, .inl ⟨rfl, e', rfl⟩⟩))))
    · exact .inr (.inr (.inl ⟨k', e', _, _, m, .inl ⟨rfl, rfl, rfl⟩⟩))
  · exact .inl ⟨id, h', e, k', _, rfl, _, m, .inl ⟨rfl, rfl, rfl⟩⟩

/-! ## The two pairs of tables -/
abbrev Used (kem : Kem) (n : L.Place → ℕ) := List (Slot L n × Seat L × PrfIn kem.CT)
abbrev Both (kem : Kem) (n : L.Place → ℕ) := Spots L kem × (Slot L n → Option Key)
/-- The input names the coins of a capsule. -/
def Tossed : PrfIn CT → Prop | .capsule .. => True | _ => False
/-- The cell may hold the coins of a slot. -/
def Taken (U : Used kem n) (z : Spot L kem.CT) : Prop := ∃ h, Early h ∧ ∃ y ∈ U, z = cell h y.2.2
/-- The coins of a used slot lie in the cell that its sender read, and all other cells are equal. -/
structure Inv (v : Vault L kem) (U : Used kem n) (c : Slot L n → Option Key) (H : Spots L kem) (P : Both kem n) : Prop where
  slots : ∀ e, P.2 e ≠ none → e.2.val < v.toward e.1
  used : ∀ y ∈ U, ∃ h k me fresh j tid u, Early h ∧ h.ends = (y.2.1, y.2.1) ∧ y.2.2 = .capsule me fresh j tid ∧
    .used h k (.capsule me fresh j tid) true ∈ v.log ∧ P.2 y.1 = some u ∧ H (cell h (.capsule me fresh j tid)) = some u
  shown : ∀ y ∈ U, y.2.1 ∈ v.fallen → c y.1 ≠ none
  coins : ∀ e u, c e = some u → P.2 e = some u
  same : ∀ z, ¬ Taken U z → H z = P.1 z
  fresh : ∀ h x, Tossed x → Early h → v.Hidden h → H (cell h x) ≠ none → ∃ k, .used h k x true ∈ v.log
variable {v w : Vault L kem} {U : Used kem n} {c : Slot L n → Option Key} {H : Spots L kem} {P : Both kem n} {t : Shell kem n}
  {l : List (Mark L kem.CT)} {k : Key} {x : PrfIn kem.CT} {i : ℕ}
theorem toward_le (a : v.log <:+ w.log) (s) : v.toward s ≤ w.toward s := a.sublist.countP_le
theorem Inv.grow (a : Inv v U c H P) (g : v.log <:+ w.log) (f : w.fallen = v.fallen) : Inv w U c H P :=
  ⟨fun e m => (a.slots e m).trans_le (toward_le g _), fun y m => let ⟨h, k, me, fr, j, tid, u, p, q, r, s, z⟩ := a.used y m
    ⟨h, k, me, fr, j, tid, u, p, q, r, g.subset s, z⟩, f ▸ a.shown, a.coins, a.same,
    fun h x p q o m => (a.fresh h x p q (by simpa only [Vault.Hidden, f] using o) m).imp fun _ z => g.subset z⟩
theorem Inv.more (a : Inv v U c H P) (g) : Inv (more v g) U c H P := a.grow (List.suffix_append ..) rfl
theorem cell_both (a : Inv v U c H P) {z} (nt : ¬ Taken U z)
    (lg : ∀ h x, z = cell h x → Tossed x → Early h → v.Hidden h → ∃ k, .used h k x true ∈ v.log) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv v U c r.2 r'.2) 1 0 (ro Spot.law z H) (paired Spot.law (.inl z) P) := fun G G' h1 h => by
  rw [paired, mean_map]
  refine ro_both id (PMF.map_id _) ((a.same z nt).trans Option.map_id_apply.symm) G _ h1 ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨e₁, e₂, e₃⟩
  dsimp only [id] at e₁ e₂ e₃; subst e₁ e₂ e₃
  refine h _ _ ⟨rfl, a.slots, fun u m => ?_, a.shown, a.coins, fun z' o => ?_, fun g x p q o m => ?_⟩
  · obtain ⟨g, k, me, fr, j, tid, b, p, q, r, s, u', z'⟩ := a.used u m
    exact ⟨g, k, me, fr, j, tid, b, p, q, r, s, u', (update_of_ne (fun e => nt ⟨g, p, u, m, r ▸ e.symm⟩) ..).trans z'⟩
  · by_cases e : z' = z
    · subst e; simp only [update_self]
    · simp only [update_of_ne e, a.same z' o]
  · by_cases e : cell g x = z
    exacts [lg g x e.symm p q o, a.fresh g x p q o (update_of_ne e _ H ▸ m)]
theorem reading_upTo (shut) (read : (z : Spot L kem.CT) → Prog Z R z.Ans) (r : Option (Label L kem.CT)) : reading (upTo shut read) v k x r =
    (Moves.spot v.Inner k x (r.filter shut)).2 <$> read (Moves.spot v.Inner k x (r.filter shut)).1 := by
  rcases r with _ | h
  · exact (id_map _).symm
  by_cases o : shut h
  · rw [Option.filter_some, if_pos (decide_eq_true o)]; exact (if_pos o).trans (tabled_secret ..)
  · rw [Option.filter_some, if_neg (by simpa using o)]; exact (if_neg o).trans (id_map _).symm
/-- The tables of the stores, and the coins of slots, as calls. -/
abbrev left (z : Spot L kem.CT) : Prog (Spot L kem.CT ⊕ Slot L n) (Two Spot.Ans fun _ => Key) z.Ans := call (Sum.inl z)
abbrev right (e : Slot L n) : Prog (Spot L kem.CT ⊕ Slot L n) (Two Spot.Ans fun _ => Key) Key := call (Sum.inr e)
theorem level_both (a : Inv w U c H P) {r} (nt : ∀ h ∈ r, Early h → ∀ y ∈ U, y.2.2 ≠ x)
    (lg : ∀ h ∈ r, Tossed x → Early h → w.Hidden h → ∃ k, .used h k x true ∈ w.log) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv w U c r.2 r'.2) 1 0 (lawWith (ro Spot.law) (reading (upTo (Shut i) call) v k x r) H)
      (lawWith (paired Spot.law) (reading (upTo (Shut i) left) v k x r) P) := by
  have sp {h y} (e : (Moves.spot v.Inner k x (r.filter fun h => Shut i h)).1 = cell h y) : h ∈ r ∧ x = y :=
    (Rare.spot_cell e).imp_left fun z => (Option.mem_filter_iff.1 (Option.mem_def.2 z)).1
  rw [reading_upTo, reading_upTo, lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  refine .map ((cell_both a ?_ fun h y e => ?_).mono (fun _ _ z => ⟨congrArg _ z.1, z.2⟩) le_rfl le_rfl)
  · rintro ⟨h, p, y, m, e⟩; exact nt h (sp e).1 p y m (sp e).2.symm
  · exact (sp e).2 ▸ lg h (sp e).1
/-- The coins that are shown for the input x. -/
def lookup (t : Shell kem n) (x : PrfIn kem.CT) : Option Key := (t.used.find? (·.2.2 = x)).bind (t.coins ·.1)
variable {read : (z : Spot L kem.CT) → Prog Z R z.Ans} {coin : Slot L n → Prog Z R Key}
theorem coined_plain {r} (o : ¬ Tossed x ∨ (∀ h ∈ r, ¬ Early h) ∨ lookup t x = none) :
    reading (coined i read coin t none) v k x r = reading (upTo (Shut i) read) v k x r := by
  rcases r with _ | h
  · rfl
  by_cases p : Early h
  swap; · exact if_neg p
  refine (if_pos p).trans ?_
  cases x <;> try rfl
  rcases o with o | o | o
  exacts [absurd trivial o, absurd p (o h rfl), congrArg (Option.elim · _ pure) o]
theorem not_used (a : Inv w U c H P) (o : ¬ Tossed x) : ∀ y ∈ U, y.2.2 ≠ x := fun y m e =>
  let ⟨_, _, _, _, _, _, _, _, _, z, _⟩ := a.used y m; o (e ▸ z ▸ trivial)
theorem early_shut {h : Label L kem.CT} (hi : 2 ≤ i) (p : Early h) : Shut i h := by
  rcases h with _ | ⟨_, _ | _⟩ | ⟨_, _ | _, _⟩ | _ | _ <;> first | exact p.elim | exact hi | exact one_le_two.trans hi
theorem early_secret {h me fresh j tid} (hi : 2 ≤ i) (p : Early h) :
    (upTo (Shut i) read).secret v h k (.capsule me fresh j tid) = read (cell h (.capsule me fresh j tid)) := by
  refine (if_pos (early_shut hi p)).trans ?_
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rfl
/-- A call of the PRF or a look gives one value. -/
theorem shown_both (hi : 2 ≤ i) (a : Inv v t.used t.coins H P) (cl : Calm β l) (lk : ∀ e ∈ v.log, .event e ∈ l) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv v t.used t.coins r.2 r'.2) 1 0
      (lawWith (ro Spot.law) (reading (upTo (Shut i) call) v k x (v.shown k x)) H)
      (lawWith (paired Spot.law) (reading (coined i left right t none) v k x (v.shown k x)) P) := by
  have lg : ∀ h ∈ v.shown k x, Tossed x → Early h → v.Hidden h → ∃ k, .used h k x true ∈ v.log := fun h m _ _ o => absurd o (Rare.shown_spec m).1
  by_cases o : ∀ h ∈ v.shown k x, Early h → ∀ y ∈ t.used, y.2.2 ≠ x
  · rw [coined_plain]; · exact level_both a o lg
    by_cases p : ∀ h ∈ v.shown k x, ¬ Early h
    · exact .inr (.inl p)
    simp only [not_forall, not_not] at p
    obtain ⟨h, m, p⟩ := p
    exact .inr (.inr (by rw [lookup, List.find?_eq_none.2 fun y j => by simpa using o h m p y j]; rfl))
  simp only [not_forall, not_not] at o
  obtain ⟨h, m, p, y', j, e⟩ := o
  obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := (·.2.2 = x))).2 ⟨y', j, decide_eq_true e⟩)
  obtain ⟨g, κ, me, fr, j, tid, u, -, q, e', s, z, z'⟩ := a.used y (List.mem_of_find?_eq_some f)
  obtain rfl : x = .capsule me fr j tid := (of_decide_eq_true (List.find?_some (p := fun y : Slot L n × Seat L × PrfIn kem.CT => decide (y.2.2 = x)) f)).symm.trans e'
  obtain ⟨nh, x', tg, s'⟩ := Rare.shown_spec m
  obtain rfl := one_name cl (lk _ s) (lk _ s') tg id
  obtain ⟨u', z''⟩ := Option.ne_none_iff_exists'.1 (a.shown y (List.mem_of_find?_eq_some f) (by simpa [Vault.Hidden, q] using nh))
  obtain rfl : u' = u := Option.some.inj ((a.coins _ _ z'').symm.trans z)
  have b : reading (coined i left right t none) v k (.capsule me fr j tid) (some g) = pure u' :=
    (if_pos p).trans (congrArg (Option.elim · _ pure) (show lookup t _ = some u' by rw [lookup, f]; exact z''))
  rw [show v.shown k _ = some g from m, b, reading, Option.elim, early_secret hi p, lawWith_call, ro_some _ z']
  exact .pure ⟨rfl, a⟩

/-! ## Calls that send no capsule -/
def Need.tosses : Need L CT → Bool | .prf _ _ (.capsule ..) => true | _ => false
theorem serve_both (s ek) {p : Prog (Need L kem.CT) Need.Ans α} (o : p.Calls Need.tosses 0) (a : Inv w U c H P) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.1.2 U c r.2 r'.2) 1 0 (lawWith (ro Spot.law) (p.serve (supply (upTo (Shut i) call) s ek) w) H)
      (lawWith (paired Spot.law) (p.serve (supply (coined i left right t none) s ek) w) P) := by
  induction p generalizing w H P with
  | ret b => exact .pure ⟨rfl, a⟩
  | draw q f ih => exact coupled_bind (.refl q) fun b _ e => e ▸ ih b (o b) a
  | ask y f ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, lawWith_seq, lawWith_seq]
    refine coupled_bind (Rel := fun r r' => r.1 = r'.1 ∧ Inv r.1.2 U c r.2 r'.2) ?_ fun _ ⟨_, _⟩ ⟨e, a'⟩ => e ▸ ih _ (by simpa using o.2 _) a'
    rcases y with ⟨u, k, x⟩ | _ | _
    · have p : ¬ Tossed x := fun p => by cases x <;> first | exact p | cases o.1
      rw [supply_eq _ _ _ _ _ _ (unlogged_upTo _ _), supply_eq _ _ _ _ _ _ (unlogged_coined _ _ _ _ _), coined_plain (.inl p), lawWith_map, lawWith_map]
      exact .map ((level_both (a.more (marks w s u k x)) (fun _ _ _ => not_used a p) fun _ _ z => absurd z p).mono
        (fun _ _ z => ⟨by rw [z.1], z.2⟩) le_rfl le_rfl)
    · exact .pure ⟨rfl, a.more [_]⟩
    · exact .pure ⟨rfl, a⟩
def Sends : KeyCall L CT → Prop | .send .. => True | _ => False
theorem store_tosses (F : Prims E L kem.CT) {x : KeyCall L kem.CT} (o : ¬ Sends x) (j g) : (store F j x g).Calls Need.tosses 0 := by
  rcases x with _ | me | _ | ⟨r, _, k⟩ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _
  case send => exact absurd trivial o
  case draw => by_cases h : me.val < 128 <;> simp only [store, h, ite_true, ite_false] <;> exact ⟨le_refl 0, fun _ => trivial⟩
  case link =>
    simp only [store]; cases g.sent r k
    exacts [trivial, ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => trivial⟩⟩⟩]
  case keep =>
    simp only [store]
    refine .bind (a := 128 * 0) (b := 0) (.each fun _ => ?_) fun _ => ⟨le_refl 0, fun _ => trivial⟩
    split; exacts [trivial, ⟨le_refl 0, fun _ => trivial⟩]
  all_goals exact ⟨le_refl 0, fun _ => trivial⟩
end Graupel.Reshare.Moves.Steady.Walk.Late
