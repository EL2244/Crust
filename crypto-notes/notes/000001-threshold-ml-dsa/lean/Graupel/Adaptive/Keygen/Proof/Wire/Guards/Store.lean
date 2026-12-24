import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Keys
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Quiet
/-! # From the game over three parts to the game over the tables: a party stores -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (honest)
open Graupel.Keygen.Links (Tools Seat Part Coins Peer Exact among prim)
open Plays (mem_honest pair_mem)
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k k' : Desk Λ} {B : Option (Finset Party)} {D : Finset Party} {g : Config (scheme F T N)} {i j : Party} {q : Prop}
  {x : Lower Λ} {y : Tables Λ} {V : Vault Λ}

/-! ## The stored keys -/
/-- From x and y to x' and y', only tables of streams change, and the cells of tags stay. -/
structure Calm (x x' : Lower Λ) (y y' : Tables Λ) : Prop where
  left : x'.1 = x.1 ∧ x'.2.1 = x.2.1
  right : y'.1 = y.1 ∧ ∀ z, y'.2 (.inl z) = y.2 (.inl z)
  tags : ∀ n i j z d, x'.2.2.1 (.inl (n, i, j, .tag z d)) = x.2.2.1 (.inl (n, i, j, .tag z d))
theorem Calm.refl : Calm x x y y := ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, fun _ _ _ _ _ => rfl⟩
theorem Calm.trans {x' x'' y' y''} (c : Calm x x' y y') (c' : Calm x' x'' y' y'') : Calm x x'' y y'' :=
  ⟨⟨c'.left.1.trans c.left.1, c'.left.2.trans c.left.2⟩, ⟨c'.right.1.trans c.right.1, fun z => (c'.right.2 z).trans (c.right.2 z)⟩,
    fun n i j z d => (c'.tags n i j z d).trans (c.tags n i j z d)⟩
/-- One stored key. -/
theorem stored_on (A : Agreed N k D) (sub : D ⊆ k.fallen) (all : q → D = k.fallen) (hi : i ∈ honest N k.fallen) (l : Peer N i j)
    (w : V.store = k.vault.store) (r : Cells T N h F e P a b k (some D) q g x.2.2.1 x.2.2.2 y.2) :
    Exact (fun u u' => u.1 = u'.1 ∧ u.2.1 = k.vault.store ∧ u'.2.1 = V ∧ Calm x u.2.2 y u'.2.2 ∧
        Cells T N h F e P a b k (some D) q g u.2.2.2.2.1 u.2.2.2.2.2 u'.2.2.2 ∧ (j ∉ k.fallen → u.1 = P.keys (min i j, max i j)))
      (lawWith (storeL T N h e P a b k.fallen D) (prim (.stored i j (k.seats i).hist.1)) (k.vault.store, x))
      (lawWith (storeR N h e P k.fallen) (prim (.stored i j (k.seats i).hist.1)) (V, y)) := by
  have cell : V.cell i j (k.seats i).hist.1 = k.vault.cell i j (k.seats i).hist.1 := by rw [Vault.cell, w]; rfl
  have m : Keyed N k (some D) (k.vault.cell i j (k.seats i).hist.1) :=
    ⟨D, rfl, i, mem_honest.2 ⟨(mem_honest.1 hi).1, fun c => (mem_honest.1 hi).2 (sub c)⟩, j, l, rfl⟩
  have shown := (cell_shown ((A.1 i).trans sub) l.2 (k.seats i).hist.1).trans (or_iff_right (mem_honest.1 hi).2)
  have hidden (c : j ∉ k.fallen) : (keyValue T N h e P a b D (min i j, max i j)).2.2 = P.keys (min i j, max i j) :=
    keyValue_hidden (fun u => ((pair_mem i j).1 u).elim (fun u => (mem_honest.1 hi).2 (sub u)) fun u => c (sub u)) (min_lt_max.2 l.2.symm).ne
  have key := r.keys D rfl _ m
  have read := fun t'' => r.read_key A m (d := fun _ _ => propDecidable _) (d' := fun _ _ => propDecidable _) (t'' := t'')
  rw [cell_input] at key read
  dsimp only at key read
  refine call_on (z := .inr (.stored i j (k.seats i).hist.1)) ?_
  have eL : laying N h k.fallen D (.inr (.stored i j (k.seats i).hist.1)) k.vault.store = (·.2.2, k.vault.store) <$>
      readAt ⟨.inl (k.vault.cell i j (k.seats i).hist.1), some (kind D (min i j, max i j))⟩ := rfl
  rw [eL, guarded_stored, cell, lawWith_map, readAt, show ∀ z, (Prog.ask z Prog.ret : Pieces Λ _) = call z from fun _ => rfl, lawWith_call,
    pieces_read]
  generalize k.vault.cell i j (k.seats i).hist.1 = z at *
  have tags {u U d} : Calm x (x.1, x.2.1, @update _ _ d x.2.2.1 (.inl z) u, U) y y := ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, fun _ _ _ _ _ =>
    put_ne (f := x.2.2.1) fun c => by obtain ⟨_, u⟩ := keyed_use m; cases c; cases u⟩
  have fill {u d} : Calm x x y (y.1, @update _ _ d y.2 (.inr (.inl z)) u) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => put_ne (f := y.2) Sum.inl_ne_inr⟩, fun _ _ _ _ _ => rfl⟩
  unfold Keygen.Links.Plant.planted
  dsimp only
  rcases c : x.2.2.1 (.inl z) with _ | u
  · obtain ⟨unused, filled⟩ := key.1 c
    dsimp only
    rw [if_neg unused, PMF.pure_map, PMF.pure_map]
    split_ifs with f
    · have val : (y.2 (.inr (.inl z))).getD (e.named (min i j, max i j)) = keyValue T N h e P a b D (min i j, max i j) := by
        rcases filled (shown.2 f) with u | ⟨u, u'⟩
        exacts [by rw [u]; rfl, by rw [u', keyValue_named ((pair_mem i j).2 (.inr (all u ▸ f)))]; rfl]
      rw [lawWith_map, note, lawWith_call, tables_fill, PMF.pure_map, val]
      refine .pure ⟨rfl, rfl, rfl, tags.trans ⟨⟨rfl, rfl⟩, fill.right, fun _ _ _ _ _ => rfl⟩, read _
        (fun _ n => ?_) ?_, fun n => (n f).elim⟩
      · dsimp only; exact put_ne fun c => n (Sum.inr.inj c)
      · rw [if_pos (shown.2 f)]; dsimp only; exact put_self ..
    · refine .pure ⟨hidden f, rfl, rfl, tags, read _ (fun _ _ => rfl) ?_, fun _ => hidden f⟩
      rw [if_neg (mt shown.1 f)]; exact r.blind _ (.inr (.inr m)) (mt shown.1 f)
  · have u' := key.2 u c
    dsimp only
    rw [PMF.pure_map, PMF.pure_map]
    split_ifs with f
    · rw [if_pos (shown.2 f)] at u'
      rw [lawWith_map, note, lawWith_call, tables_fill, PMF.pure_map, u']
      refine .pure ⟨rfl, rfl, rfl, fill, ?_, fun n => (n f).elim⟩
      have := r.fill_key m (shown.2 f) (d := fun _ _ => propDecidable _)
      rwa [u'] at this
    · rw [if_neg (mt shown.1 f)] at u'
      exact .pure ⟨u' ▸ hidden f, rfl, rfl, .refl, r, fun _ => u' ▸ hidden f⟩
theorem keys_on (A : Agreed N k D) (sub : D ⊆ k.fallen) (all : q → D = k.fallen) (hi : i ∈ honest N k.fallen)
    (w : V.store = k.vault.store) (r : Cells T N h F e P a b k (some D) q g x.2.2.1 x.2.2.2 y.2) :
    Exact (fun u u' => u.1 = u'.1 ∧ u.2.1 = k.vault.store ∧ u'.2.1 = V ∧ Calm x u.2.2 y u'.2.2 ∧
        Cells T N h F e P a b k (some D) q g u.2.2.2.2.1 u.2.2.2.2.2 u'.2.2.2 ∧ u.1 i = 0 ∧
        ∀ j ∈ honest N k.fallen, j ≠ i → u.1 j = P.keys (min i j, max i j))
      (lawWith (storeL T N h e P a b k.fallen D) (among (Peer N i) fun j => prim (.stored i j (k.seats i).hist.1)) (k.vault.store, x))
      (lawWith (storeR N h e P k.fallen) (among (Peer N i) fun j => prim (.stored i j (k.seats i).hist.1)) (V, y)) := by
  let I (u : (Store Λ × Lower Λ) × Vault Λ × Tables Λ) := u.1.1 = k.vault.store ∧ u.2.1 = V ∧ Calm x u.1.2 y u.2.2 ∧
    Cells T N h F e P a b k (some D) q g u.1.2.2.2.1 u.1.2.2.2.2 u.2.2.2
  have := each_on (H := storeL T N h e P a b k.fallen D) (H' := storeR N h e P k.fallen) (ε := 0)
    (f := fun j => if Peer N i j then prim (.stored i j (k.seats i).hist.1) else pure 0)
    (f' := fun j => if Peer N i j then prim (.stored i j (k.seats i).hist.1) else pure 0)
    (Post := fun j u _ => if Peer N i j then j ∉ k.fallen → u = P.keys (min i j, max i j) else u = 0) (Le := fun u v => I u → I v)
    (Pre := fun _ => I) (fun _ => id) (fun l l' => l' ∘ l) (fun _ _ _ _ _ => id) ?_ (s := ((k.vault.store, x), V, y)) fun _ => ⟨rfl, rfl, .refl, r⟩
  · rw [mul_zero] at this
    refine this.mono (fun u u' ⟨c, l, p⟩ => ?_) le_rfl le_rfl
    obtain ⟨l₁, l₂, l₃, l₄⟩ := l ⟨rfl, rfl, .refl, r⟩
    refine ⟨c, l₁, l₂, l₃, l₄, (if_neg fun m => m.2 rfl).mp (p i), fun j hj n => (if_pos ⟨(mem_honest.1 hj).1, n⟩).mp (p j) (mem_honest.1 hj).2⟩
  rintro j ⟨⟨w', x'⟩, V', y'⟩ ⟨l₁, l₂, c, r⟩
  dsimp only at l₁ l₂ c r
  subst l₁ l₂
  by_cases m : Peer N i j
  · simp only [if_pos m]
    exact (stored_on A sub all hi m w r).imp fun u _ u' _ ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ =>
      have : I (u.2, u'.2) := ⟨a₂, a₃, c.trans a₄, a₅⟩; ⟨a₁, fun _ => this, a₆, fun _ _ _ => this⟩
  · simp only [if_neg m]
    exact Coupled.pure ⟨rfl, id, rfl, fun _ _ => id⟩

/-! ## The coin key -/
theorem Cells.stored {s : Seat Λ} {t U t'} (r : Cells T N h F e P a b k B q g t U t') (u : Turned k k' i s) (nb : B ≠ none)
    (l : (k.seats i).round = 31) (l' : s.round = 32) (dealt : k'.dealt = k.dealt) (given : k'.vault.given = k.vault.given)
    (d : s.dealt = (k.seats i).dealt) (hi : i ∉ k.fallen) {p : Secrets} {keys : Party → Key} (pk : p.keys = update keys i (P.keys (i, i)))
    (zero : keys i = 0) (rest : ∀ j ∈ honest N k.fallen, j ≠ i → keys j = P.keys (min i j, max i j)) {c c'} :
    Cells T N h F e P a b k' B q (stores T N F g i p)
      (@update _ _ c t (.inr (.coinKey i s.hist (Λ.record (p.share, keys)))) (some (values T N h e P a b (.coin i))))
      (@update _ _ c' U (.coin i) True) t' := by
  have up (n j) (ln : n ≤ 31) (m : Upto k' n j) : Upto k n j := by
    by_cases c : j = i
    exacts [by rw [Upto, c, u.self] at m; omega, by rwa [Upto, u.other c] at m]
  have self : secretsOf T N F (stores T N F g i p) i = p := congrArg (·.1.secrets) (update_self i (holding p) g.state)
  have other {j} (n : j ≠ i) : secretsOf T N F (stores T N F g i p) j = secretsOf T N F g j :=
    congrArg (fun z : State E × List (State E) => z.1.secrets) (Plays.stores_other (g := g) n p)
  have cls {n} (m : n ≠ .coin i) : @update _ _ c' U (.coin i) True n = U n := put_ne m
  have back : update p.keys i 0 = keys := by rw [pk, update_idem, ← zero, update_eq_self]
  refine ⟨fun z m => (put_ne ?_).trans (r.same z (u.apart ▸ m)), u.apart ▸ u.fallen ▸ r.blind,
    fun m => ⟨by rw [cls (by simp)]; exact (r.masks (up _ _ (by omega) m)).1, fun z => (put_ne (by simp)).trans ((r.masks (up _ _ (by omega) m)).2 z)⟩,
    fun m => ⟨by rw [cls (by simp)]; exact (r.errors (up _ _ (by omega) m)).1, fun z w => (put_ne (by simp)).trans
      ((r.errors (up _ _ (by omega) m)).2 z w)⟩, fun j m => ?_, fun j m => ?_, fun B' m z w => ?_,
    fun z w w' => (put_ne Sum.inl_ne_inr).trans (r.blank z (u.sealed ▸ w) (u.keyed ▸ w')), fun m => (nb m).elim, fun j m w => ?_⟩
  · rintro rfl; exact m (show i ∉ k'.fallen from u.fallen ▸ hi)
  · obtain ⟨a₁, a₂⟩ := r.coins j (u.fallen ▸ m)
    by_cases n : j = i
    · subst n
      rw [u.self, self, back]
      refine ⟨fun w => (w l').elim, fun d z => ?_⟩
      split_ifs with w
      · obtain ⟨-, rfl, rfl⟩ := w; exact put_self ..
      · rw [put_ne fun c => w (by cases c; exact ⟨l', rfl, rfl⟩), a₂, if_neg fun w => by omega]
    · rw [u.other n, other n, cls fun c => n (Class.coin.inj c)]
      exact ⟨a₁, fun d z => (put_ne fun c => n (by cases c; rfl)).trans (a₂ d z)⟩
  · obtain ⟨a₁, a₂⟩ := r.deals j (u.fallen ▸ m)
    rw [cls (by simp), dealt]
    refine ⟨a₁, fun z w => (put_ne Sum.inl_ne_inr).trans ((a₂ z w).trans ?_)⟩
    rw [dealValue, dealValue, given, dealCell, dealCell, u.names_eq, u.field (·.dealt) d]
  · rw [put_ne Sum.inl_ne_inr, cls (by rcases kind_cases (D := B') (z.2.1, z.2.2.1) with c | c <;> rw [c] <;> nofun), u.fallen]
    exact r.keys B' m z (u.keyed ▸ w)
  · rw [u.fallen]
    by_cases n : j = i
    · subst n
      rw [self, pk]
      exact ⟨update_self .., fun j' hj n => (update_of_ne n ..).trans (rest j' hj n)⟩
    · rw [other n]; exact r.secrets j (u.fallen ▸ m) (u.other n ▸ w)
theorem coin_on {d z} (fresh : x.2.2.1 (.inr (.coinKey i d z)) = none) (unused : ¬ x.2.2.2 (.coin i)) {w} :
    Exact (fun u u' => u = (P.keys (i, i), w, x.1, x.2.1, @update _ _ (fun _ _ => propDecidable _) x.2.2.1 (.inr (.coinKey i d z))
        (some (values T N h e P a b (.coin i))), @update _ _ (fun _ _ => propDecidable _) x.2.2.2 (.coin i) True) ∧ u' = (P.keys (i, i), V, y))
      (lawWith (storeL T N h e P a b k.fallen D) (prim (.coinKey i d z)) (w, x)) (lawWith (storeR N h e P k.fallen) (prim (.coinKey i d z)) (V, y)) := by
  refine call_on (z := .inr (.coinKey i d z)) ?_
  have eL : laying N h k.fallen D (.inr (.coinKey i d z)) w = (·.2.2.2, w) <$>
      call (R := Piece.Ans Λ) (.inr (.inr ⟨.inr (.coinKey i d z), some ⟨.coin i, .refl _⟩⟩)) := rfl
  rw [eL, lawWith_map, lawWith_call, pieces_read]
  unfold Keygen.Links.Plant.planted
  dsimp only
  rw [fresh]
  dsimp only
  rw [if_neg unused, PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, rfl⟩

/-! ## What the passed tests give at round 31 -/
section
variable {X : Secret Λ → Prop} {n : ℕ} {r : Party → Digest} (c : Midway T N h F e P a b k B g i X n x V y)
  (heard : Heard N k i (.openings r) V x.2.1.1) (ι : (k.seats i).round = 31)
include c heard ι
theorem said_all (hj : j ∈ honest N k.fallen) : k.said j 31 = some ((k.seats i).hist, (k.seats i).view) := by
  by_cases m : j = i
  exacts [by rw [m, ← ι]; exact c.order.now i (by omega), ι ▸ (heard.echo (.inr (by omega)) j hj m).1]
omit c in
theorem opening_all (hj : j ∈ honest N k.fallen) : r j = (k.seats j).opening := by
  by_cases m : j = i
  exacts [m ▸ heard.own r rfl, (heard.echo (.inr (by omega)) j hj m).2.2.2 r rfl]
theorem vows_all (hj : j ∈ honest N k.fallen) : (k.seats j).vows = (k.seats i).vows := by
  have u := (c.order.sent _ _ _ _ (said_all c heard ι hj)).vows rfl
  have v := (c.order.sent _ _ _ _ (said_all c heard ι c.mem)).vows rfl
  exact Part.vows.inj (Sum.inr.inj (Option.some.inj (u.symm.trans v)))
theorem agreed : Agreed N k (B.getD k.fallen) := by
  have said : ∃ d w, ∀ j ∈ honest N (B.getD k.fallen), k.said j 31 = some (d, w) := by
    rcases B with _ | B
    exacts [⟨_, _, fun j => said_all c heard ι⟩, let ⟨d, w, _, u, _⟩ := c.prints.stored B rfl; ⟨d, w, u⟩]
  obtain ⟨d, w, u⟩ := said
  refine ⟨fun j => ?_, fun j hj j' hj' n => ⟨(c.order.pact j' j (by rw [u j' hj']; rfl) hj n.symm).2,
    (c.order.sent _ _ _ _ (u j hj)).name.symm.trans (c.order.sent _ _ _ _ (u j' hj')).name⟩⟩
  rcases B with _ | B
  exacts [c.order.out j, c.order.early B rfl j]
/-- The handle and the committed values are those that the layer holds. -/
theorem last_sound (hh : h ∈ honest N k.fallen) (cut : ∀ j : Party, N ≤ j.val → r j = 0) :
    (∀ d ∈ k.handle, Λ.group (Λ.digest ((k.seats i).hist.1, .inr (.openings r) :: (k.seats i).hist.2), (k.seats i).view.table.toPublished) = d) ∧
    ∀ j, Peer N h j → (partialInv MoulinUnaided.shareBits (((k.seats i).vows j).2 - (V.opened j).2)).getD 0 = k.commits j := by
  have vows := vows_all c heard ι hh
  refine ⟨fun d m => ?_, fun j l => ?_⟩
  · obtain ⟨B', rfl⟩ := Option.isSome_iff_exists.1 (c.order.base.2 (by rw [m]; rfl))
    obtain ⟨d', w, r', a₁, a₂, a₃, a₄, a₅⟩ := c.prints.stored B' rfl
    cases (a₁ i (mem_honest.2 ⟨(mem_honest.1 c.mem).1, fun u => (mem_honest.1 c.mem).2 (c.order.within B' rfl u)⟩)).symm.trans
      (said_all c heard ι c.mem)
    obtain rfl : r = r' := funext fun j => by
      by_cases u : N ≤ j.val
      · rw [cut j u, a₃ j u]
      by_cases v : j = h
      · rw [v, a₄, opening_all heard ι hh]
      obtain ⟨z, b₁, b₂⟩ := a₅ j ⟨not_le.1 u, v⟩
      obtain ⟨b₃, b₄⟩ := heard.opened r rfl j (not_le.1 u)
      exact c.prints.apart _ j _ _ _ _ v b₃ b₁ (b₄.trans (vows ▸ b₂.symm))
    exact Option.some.inj (a₂.symm.trans m)
  · obtain ⟨b₃, b₄⟩ := heard.opened r rfl j l.1
    have said := said_all c heard ι hh
    rw [← vows]
    exact c.prints.bound (by rw [said]; rfl) j _ _ l ((c.order.sent _ _ _ _ said).name ▸ b₃) (vows ▸ b₄)
end
theorem cut_zero {p : Part} {r} (c : p.cut N = .openings r) (j : Party) (l : N ≤ j.val) : r j = 0 := by
  cases p <;> cases c
  exact if_neg (not_lt.2 l)

/-! ## The store -/
theorem store_eq {s : Seat Λ} (me : s.me = i) : s.store T N = (among (Peer N i) fun j => prim (.stored i j s.hist.1)) >>= fun keys =>
    prim (.coinKey i s.hist (Λ.record (coefficientElement fun m => s.view.opened (.ok m) + s.points.1 m, keys))) >>= fun coin =>
      s.tagsTo N (.stored s.group) >>= fun t => pure ({ tags := t }, ⟨i, T, N, s.view.table, s.group,
        coefficientElement fun m => s.view.opened (.ok m) + s.points.1 m, update keys i coin⟩) := by subst me; rfl
theorem storing : Speaks (· = 31) := by
  intro Λ T N h loads E F e P a b fit _ _ k i ι B g l n x V y p sealed tags z v c heard takes pass
  obtain ⟨r, hr⟩ := (takes_low takes).2.2.2.2 ι
  obtain rfl : v = (k.seats i).view := (ι ▸ takes).last.1
  have hh := Plays.lead_honest fit c.order.safe
  have w := c.order; have me := w.me i; have hi := (mem_honest.1 c.mem).2
  have sub : B.getD k.fallen ⊆ k.fallen := by
    cases B
    exacts [Subset.rfl, w.within _ rfl]
  have given : V.given = k.vault.given := by rw [c.vault]
  have pad : V.pad = k.vault.pad := by rw [c.vault]
  have heard' : Heard N k i (.openings r) V x.2.1.1 := hr ▸ heard
  let s₀ := Seat.after { k.seats i with points := z } (p.cut N) sealed (k.seats i).view
  let s : Seat Λ := { s₀ with round := 32 }
  have next : Next (k.seats i) s (p.cut N) (k.seats i).view :=
    ⟨rfl, by rw [ι], rfl, rfl, rfl, rfl, after_vows _ _ sealed (k.seats i).view,
    fun _ => rfl, fun _ => rfl⟩
  have sound : k.Sound N h i (.reply p sealed tags) s V := heard.sound (by rw [c.store]) fun _ => by
    have := last_sound c heard' ι hh (cut_zero hr)
    rw [← hr] at this
    exact this
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 pass), if_pos ι]
  refine Coupled.mono (k := 1) (ε := 0 + (0 + (0 + 0))) (map_on ?_) (fun _ _ => id) le_rfl (by simp)
  rw [store_eq (s := s₀) me]
  refine seq_on (keys_on (q := B = none) (agreed c heard' ι) sub (fun u => by rw [u]; rfl) c.mem c.store c.cells.opened) ?_
  rintro ⟨keys, w₁, x₁⟩ ⟨keys', V₁, y₁⟩ ⟨e₁, e₂, e₃, calm, cells, zero, rest⟩
  dsimp only at e₁ e₂ e₃ calm cells zero rest ⊢
  subst e₁ e₂
  obtain rfl : V = V₁ := e₃.symm
  obtain ⟨unused, fresh⟩ := cells.coins i hi
  refine seq_on (coin_on ((fresh ..).trans (if_neg fun u => by omega)) (unused (by omega))) ?_
  rintro _ _ ⟨rfl, rfl⟩
  dsimp only
  generalize hp : (⟨i, T, N, s₀.view.table, s₀.group, coefficientElement fun m => s₀.view.opened (.ok m) + s₀.points.1 m,
    update keys i (P.keys (i, i))⟩ : Secrets) = p'
  have share : p'.share = coefficientElement fun m => s₀.view.opened (.ok m) + s₀.points.1 m := by rw [← hp]
  rw [← share]
  let k' : Desk Λ := { sent k i s V with handle := some (k.handle.getD p'.handle) }
  have m : Moved x.1 k k' i s (p.cut N) (k.seats i).view :=
    ⟨⟨rfl, rfl, rfl, by rw [← c.store]; rfl, by rw [← c.store]; rfl, rfl⟩, next, rfl, takes⟩
  have cells' := cells.stored m.turned (Option.some_ne_none _) ι rfl rfl given (next.dealt.trans (if_neg (by omega))) hi (p := p')
    (by rw [← hp]) zero rest (c := fun _ _ => propDecidable _) (c' := fun _ _ => propDecidable _)
  have o₁ : y₁.1 = x₁.1 := calm.right.1.trans (c.answers.trans calm.left.1.symm)
  rw [← c.store]
  refine seq_on (tags_on s₀ _ o₁ fun z u => cells'.same z (tagging_free u)) ?_
  rintro ⟨t, w₂, x₂⟩ ⟨t', V₂, y₂⟩ ⟨e₁, e₂, e₄, q⟩
  dsimp only at e₁ e₂ e₄ q ⊢
  subst e₁ e₂
  obtain rfl : V = V₂ := e₄.symm
  refine Coupled.pure fun u (hu : u ∈ (lawWith tables (endR T N h F e k g l i _ (some { tags := t }, some p', s) V) y₂).support) => ?_
  have cells₂ := cells'.gain q.gains fun _ => tagging_free
  have G : x₂.2.1 = x.2.1 := (Prod.ext q.left q.gains.vowed).trans calm.left.2
  have grow : ∀ z u, x.1 z = some u → x₂.1 z = some u := fun z u e => q.gains.answers.2 z u (calm.left.1 ▸ e)
  have core {y₃ : Tables Λ} (a₁ : y₃.1 = y₂.1) (a₂ : ∀ z, y₃.2 (.inl z) = y₂.2 (.inl z))
      (a₃ : Cells T N h F e P a b k' (some (B.getD k.fallen)) False (stores T N F g i p') x₂.2.2.1 x₂.2.2.2 y₃.2) :
      Core T N h F e P a b k' (some (B.getD k.fallen)) (stores T N F g i p') (n + 128) x₂ y₃ := by
    refine ⟨a₁.trans q.gains.answers.1, fun z => (a₂ z).trans ((q.right z).trans ((calm.right.2 z).trans (G ▸ c.hashes z))),
      G ▸ c.size.trans (by exact_mod_cast Nat.le_add_right ..), (m.order w c.prints c.mem heard ?_ (iff_of_true rfl rfl) (if_pos ι).symm).gain grow,
      m.tags w (X := fun z => Tested k i z ∨ Tagging V i (.stored s₀.group) s₀.hist z) (TagsBut.gain ?_ q.gains fun _ _ _ _ _ u => .inr (me ▸ u))
        fun n j j' z d u => u.imp id fun u => ?_, G ▸ ?_, a₃⟩
    · rw [m.said_old (.inr (show 24 ≠ 32 by decide))]; exact w.dealt
    · intro n j j' z d u u' v
      dsimp only at v
      rw [put_ne Sum.inl_ne_inr, calm.tags] at v
      exact (c.tags n j j' z d u u' v).imp_left .inl
    · obtain ⟨rfl, b₁, rfl, rfl⟩ := u.name
      exact ⟨by rw [b₁, c.store]; rfl, by rw [Made, show k'.said j' 32 = _ from m.said_new]; rfl⟩
    rcases B with _ | B
    swap
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (w.base.1 rfl)
      exact m.prints w c.prints (.inr (by omega)) pad rfl (by simp only [k', hd, Option.getD_some])
    have hd : k.handle = none := Option.not_isSome_iff_eq_none.1 (mt w.base.2 nofun)
    have old := Moved.prints (k' := sent k i s V) ⟨⟨rfl, rfl, rfl, m.turned.names, m.turned.out, rfl⟩, next, rfl, takes⟩ w c.prints
      (.inr (by omega)) pad rfl rfl
    refine ⟨old.apart, old.bound, old.unvowed, old.vowed, fun _ f => ?_⟩
    cases f
    refine ⟨(k.seats i).hist, (k.seats i).view, r,
      fun j hj => m.said_keeps w (said_all c heard' ι hj), ?_, cut_zero hr, (opening_all heard' ι hh).trans
        (m.turned.field (·.opening) rfl h).symm, fun j u => ⟨_, (heard.opened r hr j u.1).1, ?_⟩⟩
    · show some (k.handle.getD p'.handle) = _
      rw [hd, ← hp, ← hr]; rfl
    · rw [m.vows (by omega), vows_all c heard' ι hh]; exact (heard.opened r hr j u.1).2
  rw [endR, if_neg fun u => u.2 sound] at hu
  dsimp only at hu
  split_ifs at hu with f
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 f
    obtain ⟨B', rfl⟩ := Option.isSome_iff_exists.1 (w.base.2 f)
    have same : sent k i s V = k' := by simp only [k', sent, hd, Option.getD_some]
    rw [mem_lawWith_pure.1 hu, same]
    exact ⟨rfl, rfl, c.fell, core rfl (fun _ => rfl) (by simpa only [reduceCtorEq] using cells₂)⟩
  · obtain rfl : B = none := Option.not_isSome_iff_eq_none.1 (mt w.base.1 f)
    obtain ⟨u', hu', rfl⟩ := mem_lawWith_map.1 hu
    obtain ⟨a₁, a₂, a₃⟩ := keys_fill m.turned w.out cells₂ u' hu'
    have same : ({ sent k i s V with handle := p'.handle } : Desk Λ) = k' := by
      simp only [k', Option.not_isSome_iff_eq_none.1 f, Option.getD_none]
    dsimp only
    rw [same]
    exact ⟨rfl, rfl, c.fell, core a₁ a₂ a₃⟩
end Graupel.Adaptive.Keygen.Wire.Guard
