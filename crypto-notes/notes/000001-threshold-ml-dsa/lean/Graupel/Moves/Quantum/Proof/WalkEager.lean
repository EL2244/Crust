import Graupel.Moves.Quantum.Proof.WalkEagerTie
/-! # Keys and the coins of capsules may be drawn at the start -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common
open Graupel.Reshare.Moves.Rare (cell more marks aim coinAt keyAt)
open scoped ENNReal
namespace Late
variable {E : Evaluator} {L : Line} {kem : Kem} {Z T : Type} {R : Z → Type} {n : L.Place → ℕ} {β : Bool} (F : Prims E L kem.CT)
  {v : Vault L kem} {H : Spots L kem} {P : Both kem n} {t : Shell kem n} {l : List (Mark L kem.CT)} {i : ℕ}

/-! ## A capsule is sent -/
section
variable (v) (s : Seat L) (ek : Seat L → kem.EK) (r : ℕ) (me : Number) (fr : Seed) (k : Number) (tid : Digest) (d : Seat L)
/-- The name of the key for coins, the read of the coins, and the capsule with the stores after the call. -/
def tosser : Label L kem.CT := if me.val < 128 then .coin s ((v.origin s).map (·.1)) else .hk s
def toss : Event L kem.CT := .used (tosser v s me) (keyAt (v.ring s) (coinAt s me)) (.capsule me fr k tid) true
def sent (u : Key) : kem.CT × Vault L kem :=
  let y := kem.encaps (if d ∈ v.fallen then ek d else v.keys d) u
  (y.1, v.after (more v [.wrapped y.1 y.2 s d (d ∉ v.fallen), toss v s me fr k tid]) s
    { v.ring s with sent := put (v.ring s).sent r k (some y) } (.send r me fr k tid d))
theorem tosser_early : Early (tosser v s me) ∧ (tosser v s me).ends = (s, s) ∧ v.label s (coinAt s me) = some (tosser v s me) := by
  by_cases o : me.val < 128 <;> simp [tosser, coinAt, o, Early, Label.ends, Vault.label]
variable {v s}
theorem send_eq {m : Means L kem R} (a : Unlogged m) (w : m.wrap = fun _ _ => kem.encaps) (o : s ∉ v.fallen) :
    stores F m (.key s ek (.send r me fr k tid d)) v =
      sent v s ek r me fr k tid d <$> m.secret v (tosser v s me) (keyAt (v.ring s) (coinAt s me)) (.capsule me fr k tid) := by
  have lb := (tosser_early v s me).2
  have hd : v.Hidden (tosser v s me) := by simp [Vault.Hidden, lb.1, o]
  have e : store F s.2 (.send r me fr k tid d) (v.ring s) = Rare.need (coinAt s me) (keyAt (v.ring s) (coinAt s me)) (.capsule me fr k tid) >>=
      fun u => (fun y => (y.1, { v.ring s with sent := put (v.ring s).sent r k (some y) })) <$> call (Need.wrap d u) := by
    unfold coinAt
    by_cases p : me.val < 128
    · rw [if_pos p]; simp only [store, p, if_true]; rfl
    · rw [if_neg p]; simp only [store, p, if_false]; rfl
  rw [stores, e, serve_seq, Rare.need, serve_call, supply_eq _ _ _ _ _ _ a, Rare.aim_shut lb.2 hd, Rare.marks_shut lb.2 hd id, bind_map_left, _root_.map_bind,
    ← bind_pure_comp]
  refine bind_congr fun u => ?_
  rw [serve_map, serve_call, supply, w]; rfl
end

/-! ## One call -/
/-- Both calls give one reply and keep the tables tied, or both log one read that ends the comparison. -/
def Next (l : List (Mark L kem.CT)) (v : Vault L kem) {α : Type} (r : (α × Vault L kem) × Spots L kem) (r' : (α × Shell kem n) × Both kem n) : Prop :=
  r.1.1 = r'.1.1 ∧ r'.1.2.v = r.1.2 ∧ Inv r.1.2 r'.1.2.used r'.1.2.coins r.2 r'.2 ∨
    ∃ e g g', r.1.2.log = g ++ e :: v.log ∧ r'.1.2.v.log = g' ++ e :: v.log ∧ ∀ l', l ⊆ l' → Bad l' (.event e) true
theorem send_both (hi : 2 ≤ i) (a : Inv t.v t.used t.coins H P) (lk : ∀ e ∈ t.v.log, .event e ∈ l) {s ek r me fr k tid d} (o : s ∉ t.v.fallen) :
    Coupled (Next l t.v) 1 0 (lawWith (ro Spot.law) (stores F (upTo (Shut i) call) (.key s ek (.send r me fr k tid d)) t.v) H)
      (lawWith (paired Spot.law) (slotted F i left right (.inl (.key s ek (.send r me fr k tid d))) t) P) := by
  obtain ⟨p, q, -⟩ := tosser_early t.v s me
  have hd : t.v.Hidden (tosser t.v s me) := by simp [Vault.Hidden, q, o]
  have grow {U c H P} (u) (b : Inv (more t.v [toss t.v s me fr k tid]) U c H P) : Inv (n := n) (sent t.v s ek r me fr k tid d u).2 U c H P :=
    b.grow (List.suffix_cons ..) rfl
  rw [send_eq F ek r me fr k tid d (unlogged_upTo _ _) rfl o, slotted]
  by_cases again : ∃ h κ, .used h κ (.capsule me fr k tid) true ∈ t.v.log
  · obtain ⟨h, κ, m⟩ := again
    refine coupled_all fun y j y' j' => .inr ?_
    obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 j
    by_cases h : d ∉ t.v.fallen ∧ t.v.toward d < if d.2.val < L.n d.1 then n d.1 else 0 <;> [rw [dif_pos h] at j'; rw [dif_neg h] at j'] <;>
      obtain ⟨_, j₁, rfl⟩ := mem_lawWith_map.1 j' <;> rw [send_eq F ek r me fr k tid d (unlogged_coined _ _ _ _ _) rfl o] at j₁ <;>
      obtain ⟨u', -, rfl⟩ := mem_lawWith_map.1 j₁ <;> exact ⟨toss t.v s me fr k tid, [_], [_], rfl, rfl, fun _ z => bad_again (z (lk _ m))⟩
  have new : ∀ y ∈ t.used, y.2.2 ≠ .capsule me fr k tid := fun y m e =>
    let ⟨h, κ, _, _, _, _, _, _, _, z, z', _⟩ := a.used y m; again ⟨h, κ, e ▸ z ▸ z'⟩
  by_cases h : d ∉ t.v.fallen ∧ t.v.toward d < if d.2.val < L.n d.1 then n d.1 else 0
  swap
  · rw [dif_neg h, send_eq F ek r me fr k tid d (unlogged_coined _ _ _ _ _) rfl o, Functor.map_map, lawWith_map, lawWith_map]
    have := level_both (v := t.v) (k := keyAt (t.v.ring s) (coinAt s me)) (i := i) (r := some (tosser t.v s me)) (a.more [toss t.v s me fr k tid])
      (fun _ _ _ => new) (by rintro _ ⟨⟩ - - -; exact ⟨_, List.mem_cons_self⟩)
    rw [← coined_plain (t := t) (coin := right) (.inr (.inr (by rw [lookup, List.find?_eq_none.2 fun y j => by simpa using new y j]; rfl)))] at this
    exact .map (this.mono (fun _ _ z => .inl ⟨by rw [z.1], by rw [z.1], grow _ z.2⟩) le_rfl le_rfl)
  let e : Slot L n := ⟨d, t.v.toward d, h.2⟩
  have b : (coined i left right t (some e)).secret t.v (tosser t.v s me) (keyAt (t.v.ring s) (coinAt s me)) (.capsule me fr k tid) = right e := if_pos p
  rw [dif_pos h]; dsimp only
  rw [send_eq F ek r me fr k tid d (unlogged_coined _ _ _ _ _) rfl o, Functor.map_map, b, early_secret hi p, lawWith_map, lawWith_map,
    lawWith_call, lawWith_call, paired, PMF.map_comp]
  have n₁ : H (cell (tosser t.v s me) (.capsule me fr k tid)) = none := by_contra fun z => again ⟨_, a.fresh _ _ trivial p hd z⟩
  have n₂ : P.2 e = none := by_contra fun z => (a.slots e z).false
  refine .map ((ro_both (ν := Spot.law) (ν' := fun _ => unif Key) (z := cell (tosser t.v s me) (.capsule me fr k tid)) (z' := e) id (PMF.map_id _)
    (n₁.trans (congrArg (Option.map id) n₂).symm)).mono ?_ le_rfl le_rfl)
  rintro ⟨u, _⟩ ⟨_, C⟩ ⟨e₁, e₂, e₃⟩
  dsimp only [id] at e₁ e₂ e₃; subst e₁ e₂
  have c₁ : C e = some u := by simp [e₃]
  have c₂ {e'} (z : e' ≠ e) : C e' = P.2 e' := by simp [e₃, z]
  have ne {y} (m : y ∈ t.used) : y.1 ≠ e := fun z => let ⟨_, _, _, _, _, _, _, _, _, _, _, z', _⟩ := a.used y m; by simp [z, n₂] at z'
  have up (s') : t.v.toward s' ≤ (sent t.v s ek r me fr k tid d u).2.toward s' := toward_le (.trans (List.suffix_cons ..) (List.suffix_cons ..)) _
  refine .inl ⟨rfl, rfl, fun e' m => ?_, fun y m => ?_, fun y m => ?_, fun e' u' m => ?_, fun z m => ?_, fun g x p' q' o' m => ?_⟩
  · by_cases z : e' = e
    · subst z; simp [e, sent, toss, Vault.toward, Vault.after, more]
    · exact (a.slots e' (c₂ z ▸ m)).trans_le (up _)
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, _, me, fr, k, tid, u, p, q, rfl, .tail _ (.head _), c₁, by simp⟩
    · obtain ⟨g, κ, me', fr', k', tid', u', p', q', z, z₁, z₂, z₃⟩ := a.used y m
      exact ⟨g, κ, me', fr', k', tid', u', p', q', z, .tail _ (.tail _ z₁), (c₂ (ne m)).trans z₂,
        (update_of_ne (fun w => new y m (by cases w; exact z)) ..).trans z₃⟩
  · exact (List.mem_cons.1 m).elim (fun z w => by subst z; exact absurd w o) (a.shown y)
  · exact (c₂ fun z => by cases (z ▸ a.coins e' u' m).symm.trans n₂).trans (a.coins e' u' m)
  · exact (update_of_ne (fun w => m ⟨_, p, _, .head _, w⟩) ..).trans (a.same z fun ⟨g, p', y, j, w⟩ => m ⟨g, p', y, .tail _ j, w⟩)
  · by_cases w : cell g x = cell (tosser t.v s me) (.capsule me fr k tid)
    · cases w; exact ⟨_, .tail _ (.head _)⟩
    · exact (a.fresh g x p' q' o' (update_of_ne w _ H ▸ m)).imp fun _ z => .tail _ (.tail _ z)
/-- A corruption reads coins that were drawn before. -/
theorem fold_law (s : Seat L) (U : Used kem n) (u : ∀ y ∈ U, P.2 y.1 ≠ none) (c : Slot L n → Option Key) (a : ∀ e k, c e = some k → P.2 e = some k) :
    ∃ c', lawWith (paired Spot.law) (U.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = s ∨ y.2.1 = s then
      (fun (k : Key) => update c y.1 (some k)) <$> right y.1 else pure c) c) P = .pure (c', P) ∧ (∀ e k, c' e = some k → P.2 e = some k) ∧
      (∀ e, c e ≠ none → c' e ≠ none) ∧ ∀ y ∈ U, y.2.1 = s → c' y.1 ≠ none := by
  induction U generalizing c with
  | nil => exact ⟨c, rfl, a, fun _ => id, nofun⟩
  | cons y U ih =>
    rw [List.foldlM_cons, lawWith_seq]
    by_cases o : y.1.1 = s ∨ y.2.1 = s
    · obtain ⟨k, z⟩ := Option.ne_none_iff_exists'.1 (u y (.head _))
      obtain ⟨c', p, q, r, w⟩ := ih (fun y m => u y (.tail _ m)) (update c y.1 (some k)) fun e k' j => by
        by_cases e' : e = y.1
        · subst e'; rw [z, ← j, update_self]
        · exact a e k' (update_of_ne e' _ c ▸ j)
      rw [if_pos o, lawWith_map, lawWith_call, paired, ro_some (V := fun _ => Key) _ z, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
      refine ⟨c', p, q, fun e j => r e ?_, fun y' m j => (List.mem_cons.1 m).elim (fun e => r _ (by simp [e])) (w y' · j)⟩
      by_cases e' : e = y.1 <;> simp [e', j]
    · obtain ⟨c', p, q, r, w⟩ := ih (fun y m => u y (.tail _ m)) c a
      rw [if_neg o, lawWith_pure, PMF.pure_bind]
      exact ⟨c', p, q, r, fun y' m j => (List.mem_cons.1 m).elim (fun e => absurd (.inr (e ▸ j)) o) (w y' · j)⟩
theorem door_both (hi : 2 ≤ i) (a : Inv t.v t.used t.coins H P) (cl : Calm β l) (lk : ∀ e ∈ t.v.log, .event e ∈ l) (x : Door L kem)
    (o : ∀ s ek y, x = .key s ek y → s ∉ t.v.fallen) : Coupled (Next l t.v) 1 0 (lawWith (ro Spot.law) (stores F (upTo (Shut i) call) x t.v) H)
      (lawWith (paired Spot.law) (slotted F i left right (.inl x) t) P) := by
  rcases x with ⟨s, ek, x⟩ | ⟨k, x⟩ | ⟨s, share⟩ | _ | _
  · by_cases b : Sends x
    · cases x <;> first | exact send_both F hi a lk (o _ _ _ rfl) | exact b.elim
    have e : slotted F i left right (.inl (.key s ek x)) t =
        (fun y => (y.1, { t with v := y.2 })) <$> stores F (coined i left right t none) (.key s ek x) t.v := by
      cases x <;> first | rfl | exact absurd trivial b
    rw [e, stores, stores, Functor.map_map, lawWith_map, lawWith_map]
    refine .map ((serve_both s ek (store_tosses F b _ _) a).mono (fun y _ z => .inl ⟨by rw [z.1], by rw [z.1], z.2.grow ?_ ?_⟩) le_rfl le_rfl)
    · obtain ⟨q, w⟩ := after_log (v := t.v) (w := y.1.2) (s := s) (x := x) y.1.1.2; exact ⟨q, w.symm⟩
    · cases x <;> first | rfl | (simp only [Vault.after]; split <;> rfl)
  · rw [slotted, stores, stores, ask_eq, ask_eq, Functor.map_map, lawWith_map, lawWith_map]
    · exact .map ((shown_both hi a cl lk).mono (fun _ _ z => .inl ⟨z.1, rfl, z.2.more _⟩) le_rfl le_rfl)
    all_goals nofun
  · obtain ⟨c', p, q, r, w⟩ := fold_law s t.used (fun y m => let ⟨_, _, _, _, _, _, _, _, _, _, _, z, _⟩ := a.used y m; z ▸ nofun) t.coins a.coins
    rw [slotted, lawWith_seq, p, PMF.pure_bind]
    have g : t.v.log <:+ ((t.v.origin s).elim t.v fun o => t.v.note (.used (.hk s) (t.v.ring s).hk
        (.coinKey o.2.1 (record F s.2 share o.2.2 (t.v.ring s).held)) true)).log := by
      cases t.v.origin s; exacts [List.suffix_refl _, List.suffix_cons ..]
    exact .pure (.inl ⟨rfl, rfl, fun e m => (a.slots e m).trans_le (toward_le g _),
      fun y m => let ⟨h, k, me, fr, j, tid, u, p, q, r, s, z⟩ := a.used y m; ⟨h, k, me, fr, j, tid, u, p, q, r, g.subset s, z⟩,
      fun y m j => (mem_insert.1 j).elim (w y m) fun j => r _ (a.shown y m j), q, a.same,
      fun h x p q o m => (a.fresh h x p q (o.imp (mt mem_insert_of_mem) (mt mem_insert_of_mem)) m).imp fun _ z => g.subset z⟩)
  all_goals exact .pure (.inl ⟨rfl, rfl, a.grow (List.suffix_refl _) rfl⟩)
theorem stores_grow (m : Means L kem R) (G : (z : Z) → T → PMF (R z × T)) (x : Door L kem) (v : Vault L kem) (u : T) :
    ∀ r ∈ (lawWith G (stores F m x v) u).support, (∃ g, r.1.2.log = g ++ v.log) ∧ ∀ a ∈ r.1.2.fallen, a ∈ v.fallen ∨ ∃ y, x = .fall a y := by
  intro r hr
  rcases x with ⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _
  · obtain ⟨y, j, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨g, e, -⟩ := serve_more m G s ek _ _ _ y j
    obtain ⟨q, w⟩ := after_log (v := v) (w := y.1.2) (s := s) (x := x) y.1.1.2
    refine ⟨⟨q ++ g, by rw [w, e, List.append_assoc]; rfl⟩, fun a j => .inl ?_⟩
    rw [e] at j
    cases x <;> first | exact j | (simp only [Vault.after] at j; split at j <;> exact j)
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨⟨[_], rfl⟩, fun _ => .inl⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨?_, fun a j => (mem_insert.1 j).symm.imp_right fun e => ⟨_, congrArg (Door.fall · _) e.symm⟩⟩
    dsimp only; cases v.origin s; exacts [⟨[], rfl⟩, ⟨[_], rfl⟩]
  all_goals obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨[], rfl⟩, fun _ => .inl⟩

/-! ## Whole runs -/
/-- Equal stores and ledgers, on tied tables. -/
def Tied (ρ : Room L) (s : (Vault L kem × List (Mark L kem.CT)) × Spots L kem) (u : St kem n × Both kem n) : Prop :=
  u.1.1.v = s.1.1 ∧ u.1.2 = s.1.2 ∧ (∀ a ∈ s.1.1.fallen, a ∈ ρ.C) ∧ (∀ e ∈ s.1.1.log, .event e ∈ s.1.2) ∧ Inv s.1.1 u.1.1.used u.1.1.coins s.2 u.2
theorem step (hi : 2 ≤ i) (β) (ρ : Room L) (x s) (u : St kem n × Both kem n) (o : ρ.Lets x) (a : Tied ρ s u) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Tied (ρ.next x) (r.1.2, r.2) (r'.1.2, r'.2) ∨ ∃ l, l <:+ r.1.2.2 ∧ l <:+ r'.1.2.2 ∧ ¬ Calm β l) 1 0
      (lawWith (ro Spot.law) (leveled F i x s.1) s.2) (lawWith (paired Spot.law) (booked F (slotted F i left right) x u.1) u.2) := by
  obtain ⟨⟨v, l⟩, H⟩ := s; obtain ⟨⟨t, l'⟩, P⟩ := u
  obtain ⟨rfl, rfl, f, lk, a⟩ : t.v = v ∧ l' = l ∧ _ := a
  by_cases cl : Calm β l'
  swap; · exact coupled_all fun r m r' m' => .inr ⟨l', leaves_law (grows_leveled i x _) _ r m, leaves_law (grows_booked _ x _) _ r' m', cl⟩
  rcases x with x | z
  swap
  · rw [leveled, booked, slotted, Functor.map_map, lawWith_map, lawWith_map, peek_eq, peek_eq]
    exact .map ((shown_both hi a cl lk).mono (fun _ _ w => .inl ⟨w.1, rfl, rfl, f, lk, w.2⟩) le_rfl le_rfl)
  rw [leveled, booked, lawWith_map, lawWith_map]
  refine .map ((coupled_support (door_both F hi a cl lk x ?_)).mono ?_ le_rfl le_rfl)
  · rintro s ek y rfl; exact mt (f s) o.1
  rintro ⟨⟨y, w⟩, H'⟩ ⟨⟨y', t'⟩, P'⟩ ⟨⟨rfl, z, a'⟩ | ⟨e, g, g', p, q, b⟩, m, -⟩
  · obtain rfl : t'.v = w := z
    obtain ⟨⟨g, p⟩, q⟩ := stores_grow F _ _ _ _ _ _ m
    refine .inl ⟨rfl, rfl, rfl, fun b j => ?_, fun e j => ?_, a'⟩
    · rcases q b j with j' | ⟨_, rfl⟩
      · cases x <;> first | exact f b j' | exact .tail _ (f b j')
      · exact .head _
    · dsimp only at p j ⊢
      rw [ledger_eq F p]; rw [p] at j
      exact List.mem_append_right _ ((List.mem_append.1 j).elim (fun j => List.mem_append_left _ (List.mem_map_of_mem j))
        fun j => List.mem_append_right _ (List.mem_append_right _ (lk e j)))
  · have sf {w : Vault L kem} {g} (y) (p : w.log = g ++ e :: t.v.log) : .event e :: (warned l' t.v x ++ l') <:+ ledger F l' t.v w x y := by
      rw [ledger_eq F (g := g ++ [e]) (by simpa using p), List.map_append, List.append_assoc]
      exact (List.suffix_append ..).trans (List.suffix_append ..)
    exact .inr ⟨_, sf y p, sf y' q, fun c => c.head (bad_seen (b _ (List.subset_append_right ..)) β)⟩
theorem late (hi : 2 ≤ i) (β) {p : Prog (Hatch L kem) Hatch.Reply Bool} (f : Fine (.first n) p) (ek g) :
    run Spot.law (leveled F i) p (.first ek g, []) (fun b s => Won F β b s.2) = mean (unif (Slot L n → Key)) fun c =>
      run Spot.law (booked F (slotted F i call fun e => pure (c e))) p (fresh (.first ek g)) fun b s => Won F β b s.2 := by
  have a : Tied (.first n) ((.first ek g, []), fun _ => none) (fresh (n := n) (.first ek g), fun _ => none, fun _ => none) :=
    ⟨rfl, rfl, nofun, nofun, fun _ z => absurd rfl z, nofun, nofun, nofun, fun _ _ => rfl, fun _ _ _ _ _ z => absurd rfl z⟩
  have out {l l' : List (Mark L kem.CT)} (z : ∃ j, j <:+ l ∧ j <:+ l' ∧ ¬ Calm β j) : Gained F β l' ∨ Lost F β l :=
    let ⟨_, u, w, c⟩ := z; (decided c).imp (·.mono w) (·.mono u)
  refine Eq.trans (le_antisymm
    (sim (grows_leveled i) (grows_booked _) Tied (fun _ _ _ _ z w => z.2.1 ▸ w)
      (fun ρ x s u o z => (step F hi β ρ x s u o z).mono (fun _ _ y => y.imp_right out) le_rfl le_rfl) f a)
    (sim (grows_booked _) (grows_leveled i) (fun ρ u s => Tied ρ s u) (fun _ _ _ _ z w => z.2.1 ▸ w)
      (fun ρ x u s o z => (coupled_symm (step F hi β ρ x s u o z)).mono (fun _ _ y => y.imp (.imp_left .symm)
        fun ⟨j, u, w, c⟩ => out ⟨j, w, u, c⟩) le_rfl le_rfl) f a)) ?_
  refine (paired_mean Spot.law (p.serve (booked F (slotted F i left right)) (fresh (.first ek g)))
    (fun r : Bool × St kem n => ind (Won F β r.1 r.2.2)) (fun _ => none) fun _ => none).trans (mean_congr _ fun c _ => ?_)
  simp only [via_serve, booked_via, slotted_via, via_call]
  rfl
end Late
theorem eager : Eager := fun _ L kem F σ B _ n _ a i β hi => by
  rw [level_eq, rings_seeds σ, mean_unif_prod]
  refine congrArg _ (funext fun z => ?_)
  rw [mean_comm]
  exact congrArg _ (funext fun k => Late.late F hi β (tame_fine a _) _ _)
end Graupel.Reshare.Moves.Steady.Walk
