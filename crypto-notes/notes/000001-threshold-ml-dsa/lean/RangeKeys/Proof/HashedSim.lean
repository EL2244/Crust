import RangeKeys.Proof.HashedPlan
import RangeKeys.Proof.ListsSim
import RangeKeys.Proof.ListsSplit
/-! # With names that show their corrupt places, the game is that of lists with the forger `toNamed` -/
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α β Q : Type} {R : Q → Type}

theorem bind_leaves {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (h : Leaves P p) (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
variable (c : Cut G) (F : Pads c) (a : Rho × Mat)
/-- The state of the game below. -/
def view (s : State B) : Lists.State (shown c F B) := ⟨fun κ => (s.opened κ).map fun x => B.mark κ x.1.bad, s.steps, s.passed⟩
/-- Opened lists are sound, and a record of a session has its string among the vouched ones. -/
structure Good (s : State B) : Prop where
  sure : ∀ L : Inner B, Inv (G := L.on) a (s.steps L).1
  sound : ∀ κ x, s.opened κ = some x → x.1.Sound
  noted : ∀ e ∈ s.signed, ∀ κ i, e.origin = some (κ, i) → ∃ x, s.opened κ = some x ∧
    (i, e.pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps (B.inner κ x.1.bad)).1.vouched
theorem good_empty : Good a (State.empty : State B) := ⟨fun _ => inv_empty, fun _ _ h => (by cases h), fun _ h => by cases h⟩
theorem host_keeps (x : Move B X) {s : State B} (h : Good a s) : Leaves (fun r => Good a r.2) (host a x s) := by
  cases x with
  | hash | commit | draw | name => exact RangeKeys.leaves_map _ fun _ => h
  | «open» x =>
    intro _ d
    show Good a { s with toFront := s.begin (B.index d) x, clash := _ }
    unfold Front.begin; split
    · rename_i z
      refine ⟨h.sure, fun κ y e => ?_, fun e he κ i o => ?_⟩
      · by_cases q : κ = B.index d
        · subst q; obtain rfl : x = y := by simpa using e
          exact z.2.1
        · exact h.sound κ y (by simpa [q] using e)
      · obtain ⟨y, y1, y2⟩ := h.noted e he κ i o
        have q : κ ≠ B.index d := by rintro rfl; rw [z.1] at y1; cases y1
        exact ⟨y, by simpa [q] using y1, y2⟩
    · exact ⟨h.sure, h.sound, h.noted⟩
  | turn κ S t =>
    simp only [host]; split
    · refine RangeKeys.leaves_bind (leaves_via (leaves_via (full_step a _ _ (h.sure _)) _) _) fun r hr =>
        ⟨fun L => ?_, h.sound, fun e he k i o => ?_⟩
      · by_cases q : L = B.inner κ S
        · subst q; simpa using hr.1
        · simpa [update_of_ne q] using h.sure L
      · obtain ⟨y, y1, y2⟩ := h.noted e he k i o
        refine ⟨y, y1, ?_⟩
        generalize B.inner k y.1.bad = L at y2 ⊢
        by_cases q : L = B.inner κ S
        · subst q; simpa using hr.2.vouched _ y2
        · simpa [update_of_ne q] using y2
    · exact h
  | vouch κ i pk =>
    simp only [host]; split
    · rename_i x j e; split
      · rename_i v
        obtain ⟨y, y1, y2⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, -, z⟩ := Option.map_eq_some_iff.1 y2
        obtain rfl : y = x := congrArg Prod.fst z
        refine fun d σ => ⟨h.sure, h.sound, fun e he k i' o => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · cases o; exact ⟨y, y1, v⟩
        · exact h.noted e he k i' o
      · exact h
    · exact h
  | other j x pk terms =>
    simp only [host]; split
    · refine fun d σ => ⟨h.sure, h.sound, fun e he k i' o => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · cases o
      · exact h.noted e he k i' o
    · exact h
  | sign j m => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => h, h]

/-! ## One move -/
abbrev OnCells (c : Cut G) (B : Book G) (X : Full.Dealing G) := Prog (Cell B X) (Cell.Ans c)
/-- The challenger below, on the cells. -/
def under : (y : Lists.Move (shown c F B) (bareDealing X) ⊕ Own B) → Lists.State (shown c F B) →
    OnCells c B X (Two Lists.Move.Reply (Own.Ans c) y × Lists.State (shown c F B)) := Full.lifted (served a fun _ => ())
def cellH (p : P α) : OnCells c B X α := p.via fun x => call (Sum.inl (Full.Point.h x))
theorem onH_showing (p : P α) : (onH p : Code B X α).via (showing c F) = cellH c p := by rw [onH, Common.via_via]; rfl
theorem lowH_under (p : P α) (t) : (lowH c F p : Lower c F B X α).serve (under c F a) t = (·, t) <$> cellH c p := by
  rw [lowH, serve_via, cellH, ← serve_still]; rfl
variable (sk : Fin B.n → G.Γ.SK)
def above (x : Move B X) (s : State B) : OnCells c B X (x.Reply × State B) := ((host a x s).via (below sk)).via (showing c F)
theorem lots_cells (p : Full.Code (bare G) (bareDealing X) α) :
    ((lots p : Upper B X α).via (below sk)).via (showing c F) = Full.onLeft p := by
  rw [lots, Common.via_via, Common.via_via]; rfl
theorem signs_both (s : State B) (j x pk terms o) :
    (signs (fun y => answer c F (.list y)) (fun j m => lowH c F (G.Γ.sign (sk j) m)) s.toFront j x pk terms o).serve
      (under (X := X) c F a) (view c F s) = (fun r => ((r.1, r.2.toFront), view c F r.2)) <$>
      (((fun y => (y.1, { s with toFront := y.2 })) <$> signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m)))
        s.toFront j x pk terms o : Upper B X _).via (below sk)).via (showing c F) := by
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  show Prog.serve _ (_ <$> lowH c F (G.Γ.sign (sk j) (B.str (digestAt c F (.list x) r) pk terms))) _ =
    _ <$> Prog.via _ (Prog.via _ (_ <$> _ <$> (call (Sum.inr (j, B.str (digestAt c F (.list x) r) pk terms)) : Upper B X _)))
  rw [serve_map, lowH_under]
  simp only [Common.via_map, via_call, below, onH_showing, Functor.map_map]; rfl
theorem may_iff (h : B.Fit E w) {s : State B} (g : Good a s) {κ x} (o : s.opened κ = some x) (i : Party G) (j) (hj : x.1.1 i = some j) (pk : PK) :
    (view c F s).MaySign i (pk.encode ++ B.code (B.mark κ x.1.bad)) ↔
      (i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps (B.inner κ x.1.bad)).1.vouched := by
  refine ⟨?_, fun v => .inl ⟨B.mark κ x.1.bad, i, by simp [Book.mark, Members.bad, hj], v⟩⟩
  rintro (⟨L, i', e, v⟩ | v)
  · obtain ⟨_, t, _, -, e'⟩ := (g.sure L).vouched _ v
    obtain rfl := ((pool_fit h (places c F B)).names (B.mark κ x.1.bad) pk L _ e').1
    obtain rfl : i' = i := by
      simp only [Book.mark] at e; split at e
      · cases e
      · exact Option.some.inj e
    exact v
  · exact absurd rfl (v (B.mark κ x.1.bad) pk (mark_sound κ (g.sound κ x o).1))
theorem under_turn (L : Listing (shown c F B)) (κ) (t : Turn L.on (dealing (bareDealing X) L)) (s) :
    under c F a (.inl (.turn L κ t)) s = if s.opened κ = some L then (fun y => (some y.1, s.after L κ t y.2)) <$>
      Full.onLeft ((Full.host a (fun _ => ()) (t.move κ) (s.steps L)).via (common L)) else pure (none, s) := by
  simp only [under, Full.lifted, Lists.served, Lists.host]; split
  · simp only [Common.via_map, Full.onLeft]; exact congrArg _ (congrArg _ (up_below ..))
  · rfl
theorem under_sign (i m s) : under (X := X) c F a (.inl (.sign i m : Lists.Move (shown c F B) _)) s =
    pure (if s.MaySign i m then some () else none, s) := by
  simp only [under, Full.lifted, Lists.served, Lists.host]; split <;> rfl
theorem move_eq (h : B.Fit E w) (x : Move B X) {s : State B} (g : Good a s) :
    (plays c F sk x s.toFront).serve (under c F a) (view c F s) =
      (fun r => ((r.1, r.2.toFront), view c F r.2)) <$> above c F a sk x s := by
  cases x with
  | hash | commit | draw | name => rfl
  | «open» x =>
    refine congrArg (Prog.ask _) (funext fun r => congrArg (Prog.ask _) (funext fun r' => ?_))
    have e := places_answer (B := B) c F x.1 x.2 r r'
    generalize hκ : B.index (digestAt (B := B) c F (.session (digestAt c F (.list (.inl x.1)) r, x.2)) r') = κ at e
    show Prog.serve _ (if x.1.Sound then (·, s.begin (B.index _) x) <$> send c F (.open (B.index _) (B.mark (B.index _) x.1.bad))
      else pure ((), s.toFront)) _ = pure (((), s.begin (B.index _) x), view c F { s with toFront := s.begin (B.index _) x, clash := _ })
    rw [hκ]; split
    · rename_i z
      show (pure (((), s.begin κ x), (view c F s).begin κ (B.mark κ x.1.bad)) : OnCells c B X _) = _
      congr 2
      have n : #{k | (view c F s).opened k ≠ none} = #{k | s.opened k ≠ none} := congrArg _ (filter_congr fun k _ => by simp [view])
      unfold Lists.State.begin Front.begin
      by_cases q : s.opened κ = none ∧ x.1.Sound ∧ #{k | s.opened k ≠ none} < B.most
      · rw [if_pos q, if_pos ⟨by simp [view, q.1], by rw [← e], mark_sound κ z.1, n ▸ q.2.2⟩]
        simp only [view]; congr 1; funext k
        by_cases d : k = κ
        · subst d; simp
        · simp [d]
      · rw [if_neg q, if_neg fun y => q ⟨by simpa [view] using y.1, z, n ▸ y.2.2.2⟩]; rfl
    · rename_i z
      rw [Front.begin, if_neg fun y => z y.2.1]; rfl
  | turn κ S t =>
    have e : (view c F s).opened κ = some (B.mark κ S) ↔ (s.opened κ).map (·.1.bad) = some S := by
      cases o : s.opened κ with
      | none => simp [view, o]
      | some x => simpa [view, o] using ⟨fun y => (mark_inj y).2, fun y => y ▸ rfl⟩
    refine ((serve_map ..).trans (congrArg _ ((serve_call ..).trans (under_turn c F a (B.mark κ S) κ t _)))).trans ?_
    simp only [above, host]
    by_cases o : (s.opened κ).map (·.1.bad) = some S
    · rw [if_pos o, if_pos (e.2 o)]
      simp only [Common.via_map, lots_cells, Functor.map_map]
      refine congr (congrArg _ (funext fun y => ?_)) (congrArg _ (congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl)))
      simp only [view, Lists.State.after]; congr
    · rw [if_neg o, if_neg fun y => o (e.1 y)]; rfl
  | vouch κ i pk =>
    simp only [plays, above, host]; split
    · rename_i x j e
      obtain ⟨y, y1, y2⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, hj, z⟩ := Option.map_eq_some_iff.1 y2
      obtain rfl : y = x := congrArg Prod.fst z
      have m := may_iff c F a h g y1 i _ hj pk
      simp only [send, serve_seq, serve_call, under_sign, pure_bind]
      by_cases v : (view c F s).MaySign i (pk.encode ++ B.code (B.mark κ y.1.bad))
      · rw [if_pos v, if_pos (m.1 v)]; exact signs_both ..
      · rw [if_neg v, if_neg fun z => v (m.2 z)]; rfl
    · rfl
  | other j x pk terms =>
    simp only [plays, above, host]; split
    exacts [signs_both .., rfl]
  | sign j m =>
    simp only [plays, above, host]; split
    · rw [serve_map, lowH_under]
      simp only [Common.via_map, via_call, below, onH_showing, Functor.map_map]
    · rfl
theorem serve_eq (h : B.Fit E w) (p : Prog (Move B X) Move.Reply α) {s : State B} (g : Good a s) :
    (p.serve (plays c F sk) s.toFront).serve (under c F a) (view c F s) =
      (fun r => ((r.1, r.2.toFront), view c F r.2)) <$> p.serve (above c F a sk) s := by
  induction p using Prog.induction_do generalizing s with
  | hp x => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih _ g]
  | hc x k ih =>
    simp only [serve_seq, serve_call, move_eq c F a sk h x g, bind_map_left, _root_.map_bind]
    exact bind_leaves (leaves_via (leaves_via (host_keeps a x g) _) _) fun r z => ih _ z

/-! ## The two runs -/
/-- The part that both sides share: the keys, the output and the last state. -/
def shared (𝒜 : Adversary B X) : OnCells c B X ((Fin B.n → G.Γ.PK × G.Γ.SK) × Forgery B × State B) := do
  let k ← cellH c (each B.n fun _ => G.Γ.keygen)
  (k, ·) <$> (𝒜 (a, fun j => (k j).1)).serve (above c F a fun j => (k j).2) .empty
theorem shared_good (𝒜 : Adversary B X) : Leaves (fun r => Good a r.2.2) (shared c F a 𝒜) :=
  leaves_any _ fun _ => RangeKeys.leaves_bind (leaves_serve_inv (I := Good a)
    (fun x _ g => leaves_via (leaves_via (host_keeps a x g) _) _) _ (good_empty a)) fun _ => id
def output (f : Forgery B) (u : Front B) : Lists.Forgery (shown c F B) :=
  ⟨B.mark (u.target f) f.L.bad, f.pk, f.who, fun _ => (), f.msg, f.sigs⟩
def lastLeft (r : (Fin B.n → G.Γ.PK × G.Γ.SK) × Forgery B × State B) : OnCells c B X Prop := do
  let d : Dig ← digestAt c F (.list (.inl r.2.1.L)) <$> call (Sum.inr (.list (.inl r.2.1.L)) : Cell B X)
  (fun ok => Ending.Kept ⟨a, r.2.1, d, ok, r.2.2⟩) <$> cellH c (passes a (fun j => (r.1 j).1) r.2.1 d)
def lastBelow (y : Lists.Forgery (shown c F B) × Lists.State (shown c F B)) : Full.Code (bare G) (bareDealing X) Prop :=
  (fun ok => Lists.Kept (a, y.1, ok, y.2)) <$> Lists.onH (Lists.passes a (fun _ => ()) y.1)
theorem left_eq (𝒜 : Adversary B X) : (Ending.Kept <$> run 𝒜).via (showing c F) =
    sample (unif (Rho × Mat)) >>= fun a => shared c F a 𝒜 >>= lastLeft c F a := by
  have e : (each B.n fun _ => onH (B := B) (X := X) G.Γ.keygen) = onH (each B.n fun _ => G.Γ.keygen) := (via_each ..).symm
  simp only [run, shared, e, _root_.map_bind, Common.via_bind, Common.via_sample, onH_showing, LawfulMonad.bind_assoc, bind_map_left,
    Common.via_serve, via_call, bind_pure_comp, Common.via_map, Functor.map_map]
  rfl
def playing (𝒜 : Adversary B X) : Lower c F B X (Lists.Forgery (shown c F B)) := do
  let k ← each B.n fun _ => lowH c F G.Γ.keygen
  let y ← (𝒜 (a, fun j => (k j).1)).serve (plays c F fun j => (k j).2) ⟨fun _ => none, []⟩
  pure (output c F y.1 y.2)
theorem playing_eq (h : B.Fit E w) (𝒜 : Adversary B X) : (playing c F a 𝒜).serve (under c F a) .empty =
    (fun r => (output c F r.2.1 r.2.2.toFront, view c F r.2.2)) <$> shared c F a 𝒜 := by
  have e : (each B.n fun _ => lowH (B := B) (X := X) c F G.Γ.keygen) = lowH c F (each B.n fun _ => G.Γ.keygen) := (via_each ..).symm
  simp only [playing, shared, e, serve_seq, lowH_under, bind_map_left, _root_.map_bind, Functor.map_map, serve_pure]
  refine congrArg _ (funext fun k => ?_)
  exact (congrArg (· >>= _) (serve_eq c F a _ h _ (good_empty a))).trans (bind_map_left ..)
theorem right_eq (h : B.Fit E w) (𝒜 : Adversary B X) : Lists.kept (toNamed c F 𝒜) =
    (lazy (laws Full.Point.law (Own.law c)) (sample (unif (Rho × Mat)) >>= fun a => shared c F a 𝒜 >>= fun r =>
      Full.onLeft (lastBelow c F a (output c F r.2.1 r.2.2.toFront, view c F r.2.2))) (fun _ => none) True).toReal := by
  have e : aside (Own.law c) (sample (unif (Rho × Mat)) >>= fun a => (playing c F a 𝒜).serve (under c F a) .empty >>= fun y =>
      Full.onLeft (lastBelow c F a y)) = Lists.Kept <$> Lists.run (toNamed c F 𝒜) := by
    refine (Full.aside_left (Own.law c) (sample _) _).trans ?_
    simp only [Lists.run, _root_.map_bind]
    refine congrArg _ (funext fun a => (Full.serve_keeps (Own.law c) _ _ (lastBelow c F a) _ _).trans ?_)
    rw [show (each (shown c F B).n fun _ => Lists.onH (X := bareDealing X) (bare G).Γ.keygen) = pure fun _ => ((), ())
      from each_pure _, pure_bind, Common.via_serve]
    simp only [map_pure, bind_pure_comp]
    rfl
  rw [Lists.kept, ← e, Reshare.lazy_aside]
  simp only [playing_eq c F _ h, bind_map_left]
theorem kept_of {s : State B} (g : Good a s) {f : Forgery B} {d : Dig} {ok ok' : Prop} (x : Ending.Kept ⟨a, f, d, ok, s⟩)
    (i : ok → (B.inner (s.target f) f.L.bad).Sound → ok') (sd : ok → f.L.Sound) :
    Lists.Kept (a, output c F f s.toFront, ok', view c F s) := by
  obtain ⟨x1, ⟨e₀, he₀, f₀⟩, x3⟩ := x
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun e => decide (s.toFront.Fits f e)).2 ⟨e₀, he₀, by simpa using f₀⟩)
  obtain ⟨κ, l, more, o1, o2, o3, o4⟩ : s.toFront.Fits f e := by simpa using List.find?_some he
  have t : s.target f = κ := by simp only [Front.target]; rw [he]; simp [o1]
  obtain ⟨y, y1, y2⟩ := g.noted e (List.mem_of_find?_eq_some he) κ l o1
  obtain rfl : y = (f.L, f.terms, more) := Option.some.inj (y1.symm.trans o2)
  refine ⟨i x1 (mark_sound _ (sd x1).1), ⟨l, ?_, ?_⟩, lt_of_le_of_lt (card_le_card fun z hz => ?_) x3⟩
  · rw [← t] at o3; unfold Listing.Filled Listing.perm at o3 ⊢; exact o3
  · show (l, f.pk.encode ++ B.code (B.inner (s.target f) f.L.bad)) ∈ (s.steps (B.inner (s.target f) f.L.bad)).1.vouched
    rw [t, ← o4]; exact y2
  · obtain ⟨z1, z2⟩ := mem_filter.1 hz
    have z1 : z ∈ (s.steps (B.inner (s.target f) f.L.bad)).1.heldOn a f.pk f.msg := z1
    rw [t] at z1
    exact mem_filter.2 ⟨(mem_filter.1 z1).1, z2, κ, more, o2, z1⟩
theorem passes_facts (H : Bytes → Out) (pub : Fin B.n → G.Γ.PK) (f : Forgery B) (d : Dig) :
    ∀ ok ∈ (fixed (V := fun _ => Out) H (passes a pub f d)).support, ok → f.L.Sound ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧
      f.sigs.Nodup ∧ ∀ b ∈ f.sigs.map (Valid H f.pk f.msg), b := fun ok hok z => by
  rw [passes, Hop.fixed_bind] at hok
  obtain ⟨card, -, hok⟩ := (PMF.mem_support_bind_iff _ _ _).1 hok
  rw [Hop.fixed_bind, fixed_mapM (φ := Valid H f.pk f.msg) _ (fun _ => rfl), PMF.pure_bind, Hop.fixed_pure,
    PMF.mem_support_pure_iff] at hok
  rw [hok] at z; exact ⟨z.1, z.2.2⟩
instance (z : Cell B X) : Countable (Cell.Ans c z) := by
  rcases z with z | z <;> (dsimp only [Cell.Ans, Two, Own.Ans]; infer_instance)
theorem simulates : Simulates := fun G B X c F E w h 𝒜 => by
  rw [keptAt, left_eq, right_eq c F h]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have key := averaged_sum (laws Full.Point.law (Own.law c)) (∅ : Finset Unit)
    (sample (unif (Rho × Mat)) >>= fun a => shared c F a 𝒜 >>= lastLeft c F a) (fun _ => pure True)
    (sample (unif (Rho × Mat)) >>= fun a => shared c F a 𝒜 >>= fun r =>
      Full.onLeft (lastBelow c F a (output c F r.2.1 r.2.2.toFront, view c F r.2.2))) (pure false) fun g => by
    refine le_add_right (le_add_left ?_)
    simp only [mean_fixed_bind, mean_fixed_sample]
    refine mean_mono _ fun a _ => mean_mono _ fun r hr => ?_
    have gd := fixed_leaves g (shared_good c F a 𝒜) r hr
    let H (x : Bytes) : Out := g (.inl (.h x))
    have e1 {γ : Type} (p : P γ) : fixed g (cellH c p) = fixed (V := fun _ => Out) H p := fixed_via' g _ _ (fun _ => rfl) p
    have e2 {γ : Type} (p : P γ) : fixed g (Full.onLeft (Lists.onH p)) = fixed (V := fun _ => Out) H p := by
      rw [Full.onLeft, Lists.onH, Common.via_via]; exact fixed_via' g _ _ (fun _ => rfl) p
    have e3 : fixed g (lastLeft c F a r) = fixed g ((fun ok => Ending.Kept ⟨a, r.2.1,
      digestAt c F (.list (.inl r.2.1.L)) (g (.inr (.list (.inl r.2.1.L)))), ok, r.2.2⟩) <$> cellH c (passes a (fun j => (r.1 j).1) r.2.1
        (digestAt c F (.list (.inl r.2.1.L)) (g (.inr (.list (.inl r.2.1.L))))))) := rfl
    rw [e3, mean_fixed_map, e1, lastBelow, Full.onLeft, Common.via_map, ← Full.onLeft, mean_fixed_map, e2, Lists.mean_passes]
    refine mean_le _ fun ok hok => le_mean _ fun card hc => ind_mono fun x => ?_
    have pf := passes_facts a H _ _ _ ok hok
    refine kept_of c F a gd x (fun z sd => ⟨sd, fun i => ?_, (pf z).2⟩) fun z => (pf z).1
    have : each (bare G).D (verdicts H (fun _ => ()) (output c F r.2.1 r.2.2.toFront)) = .pure fun _ => True := by
      refine Eq.trans (congrArg _ (funext fun i => ?_)) ((fixed_each' (V := fun _ : Bytes => Out) H fun _ => pure True).symm.trans
        (by rw [each_pure]; rfl))
      unfold verdicts; cases (output c F r.2.1 r.2.2.toFront).L.1 _ <;> rfl
    rw [this, PMF.mem_support_pure_iff] at hc
    rw [hc]; trivial
  simpa [lazy_pure] using key
end RangeKeys.Hashed
