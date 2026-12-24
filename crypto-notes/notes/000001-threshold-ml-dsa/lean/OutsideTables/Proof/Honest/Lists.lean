import OutsideTables.Proof.Honest.Rounds
import MoulinTables.Proof.Honest.Point

/-! # Both lists -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal signature Valid commitment)
open MoulinTables (Name Item Position Plus Fp Result firstRank chalAt hashAt statistic offset committed digitError Admitted)
open MoulinTables.Honest (still quiet quiet_rank quiet_chal quiet_formed)
variable {p : Profile} {H : Bytes → Out} {key : Key} {V : Vault p} {Y : Name → Vec 5 Fq} {help : Name → Pair} {noise : Name → Vec 5 Fq × Vec 6 Fq}
  {o : Served p} {B B₀ : Book p} {r T : ℕ} {Cs : Finset p.Holder} {C : Finset p.Helper} {v : Choices p} {w : ℕ → Moulin.Digits} {s : Sealed p}

/-! ## From what a list tells to the claims -/
theorem at_eq {l : Listing p} {i x} (h : l.positions[i]? = some x) : l.at i = x := by simp [Listing.at, List.getD_eq_getElem?_getD, h]
theorem at_get {l : Listing p} {i} (h : i < l.positions.length) : l.positions[i]? = some (l.at i) := by
  rw [at_eq (List.getElem?_eq_getElem h), List.getElem?_eq_getElem h]
variable (H key o) in
def pickOf (x : Position) (y : Plus) (j : Fin 16) : Pick :=
  ⟨hashAt H key (p := p.helpers) ⟨∅, o.list.msg, 0, []⟩ x y j, p.helpers.chosen key.1.2 x.commit y j, o.chal H key x y j⟩
theorem pickOf_chal (x y j) : (pickOf H key o x y j).chal = o.chal H key x y j := by rw [pickOf]
theorem Drawn.picked {i y π} (h : Drawn H key o.list o.seeds V.shifts i y π) (hi : i < o.list.positions.length) :
    ∃ j, Picked H key V o i (o.list.at i) y j ∧ π = pickOf H key o (o.list.at i) y j :=
  let ⟨j, a, b⟩ := Option.map_eq_some_iff.1 h.2; ⟨j, ⟨at_get hi, h.1, a⟩, b.symm⟩
theorem drawn_of {i x y j} (h : Picked H key V o i x y j) : x = o.list.at i ∧ Drawn H key o.list o.seeds V.shifts i y (pickOf H key o x y j) := by
  obtain rfl := at_eq h.1
  exact ⟨rfl, h.2.1, congrArg (Option.map _) h.2.2⟩
theorem Drawn.same {l : Listing p} {e} {S : Shifts p} {i y π y' π'} (a : Drawn H key l e S i y π) (b : Drawn H key l e S i y' π') : y = y' ∧ π = π' := by
  obtain rfl := Option.some.inj (a.1.symm.trans b.1)
  exact ⟨rfl, Option.some.inj (a.2.symm.trans b.2)⟩
theorem refusedBefore {i} (h : ∀ i' < i, Refuses H key V.items o.list o.seeds V.shifts i') : RefusedBefore H key V o i := fun i' hi x y j pk pa => by
  obtain ⟨rfl, d⟩ := drawn_of pk
  obtain ⟨y', π, a, b⟩ := h i' hi
  obtain ⟨-, rfl⟩ := a.same d
  exact b (pickOf_chal .. ▸ pa)
variable (key Y help noise r T) in
/-- The commitment of a position comes from `T` terms with the true sum. -/
def Forms (x : Position) : Prop := (noise x.attempt).1 = Y x.attempt + modq (help x.attempt).1 ∧
  ∃ d : List (Vec 6 Fq), d.length = T ∧ d.sum = key.1.2.app (noise x.attempt).1 + (noise x.attempt).2 ∧ x.commit = committed r key.1.2 0 d
theorem made_eq {i y j} (f : Forms key Y help noise r T (o.list.at i)) :
    made key Y help o.list i y (pickOf H key o (o.list.at i) y j) = o.sig H key noise (o.list.at i) y j := by
  simp only [made, Served.sig, MoulinTables.Profile.assemble, f.1, pickOf]
  exact congrArg (signature _ _ _ _) (by simp only [Key.pub]; abel)
/-- A vault of Frazil whose masks are `μ`. -/
def masked (p : Profile) (μ : Vec 5 Fq) : MoulinTables.Vault p.helpers := { nonces _ := ⟨⟨0, 0⟩, 0, 0, μ⟩ }
theorem valid_of {x y j} (f : Forms key Y help noise r T x) (fm : Formed H key noise (digitError r T) o x y j) :
    Valid H key.pub.pk o.list.msg (o.sig H key noise x y j) := by
  obtain ⟨-, d, rfl, a, b⟩ := f
  refine MoulinTables.completes p.helpers H key (masked p (noise x.attempt).1) ⟨∅, o.list.msg, 0, []⟩ x y j (0, d.sum) r d rfl b ⟨fm.1, ?_, fm.2.2⟩
  have := fm.2.1
  rwa [show (noise x.attempt).2 = d.sum - key.1.2.app (noise x.attempt).1 by rw [a, add_sub_cancel_left]] at this
theorem Told.serves (h : Told H key V.items Y help o.list o.seeds V.shifts o.result) (sg : o.list.msg ∈ B.signed)
    (f : ∀ x ∈ o.list.positions, Forms key Y help noise r T x) : Serves H key V noise (digitError r T) o B := by
  refine ⟨sg, fun all i hi no => ?_⟩
  have refuses {i} (hi : i < o.list.positions.length) (a : Refuses H key V.items o.list o.seeds V.shifts i) (P : Position → Plus → Fin 16 → Prop) :
      ∃ x y j, Picked H key V o i x y j ∧ (V.items.Passes key x (o.chal H key x y j) → P x y j) := by
    obtain ⟨y, π, a, b⟩ := a
    obtain ⟨j, c, rfl⟩ := a.picked hi
    exact ⟨_, y, j, c, fun pa => absurd (pickOf_chal .. ▸ pa) b⟩
  rcases h with ⟨-, ⟨k, -, y, a, b⟩ | a⟩ | ⟨k, done, y, π, a, b, c, d, pa, e⟩
  · obtain ⟨x, j, pk⟩ := all k y a
    exact absurd ((drawn_of pk).2.2.symm.trans b) nofun
  · exact refuses hi (a i hi) _
  · obtain ⟨j, pk, rfl⟩ := b.picked (by omega)
    rcases lt_trichotomy i k with lt | rfl | lt
    · exact refuses hi (a i lt) _
    · have fx := f _ (List.mem_of_getElem? pk.1)
      rw [made_eq fx] at e
      exact ⟨_, y, j, pk, fun _ => ⟨_, e, rfl, rfl, fun fm => ⟨if_pos (valid_of fx fm), valid_of fx fm⟩⟩⟩
    · exact absurd (pickOf_chal .. ▸ pa) (no k lt _ y j pk)
/-- At the quiet point a list ends at its first kit that passes. -/
theorem Told.met (h : Told H key V.items Y help o.list o.seeds V.shifts o.result) (tidy : Tidy V.shifts) (st : ∀ z y, V.shifts z = some y → y = still)
    (hp : p.rank = Moulin.ranked) (hr : 11 ≤ r) (hT : T ≤ 25) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk o.list.msg 0))))
    (f : ∀ x ∈ o.list.positions, Forms key Y help noise r T x ∧ noise x.attempt = (-offset 0, 0)) {n : ℕ} (hn : n < o.list.positions.length)
    (pa : ∀ k ≤ n, V.items.Passes key (o.list.at k) (sampleInBall (H (commitment H key.pub.pk o.list.msg 0))) ↔ k = n) :
    Met H key V noise (digitError r T) o n := by
  have point (k) (hk : k < o.list.positions.length) : let x := o.list.at k
      firstRank (chalAt H key (p := p.helpers) ⟨∅, o.list.msg, 0, []⟩ x still) = some 0 ∧
      o.chal H key x still 0 = sampleInBall (H (commitment H key.pub.pk o.list.msg 0)) ∧ Formed H key noise (digitError r T) o x still 0 := by
    intro x
    obtain ⟨⟨-, d, rfl, a, b⟩, e⟩ := f x (List.mem_of_getElem? (at_get hk))
    have q : quiet key.1.2 ((masked p (-offset 0)).nonces x.attempt).mask = (0, key.1.2.app (-offset 0)) := Prod.ext (sub_self _) rfl
    have hd : d.sum = (quiet key.1.2 ((masked p (-offset 0)).nonces x.attempt).mask).2 := by rw [q, a, e, add_zero]
    have hw : x.commit = committed r key.1.2 (quiet key.1.2 ((masked p (-offset 0)).nonces x.attempt).mask).1 d := by rw [q, b]
    have fm := quiet_formed (p := p.helpers) (H := H) (l := ⟨∅, o.list.msg, 0, []⟩) hp hr hT hd hw h1 h2
    rw [q] at fm
    refine ⟨quiet_rank (p := p.helpers) hp hr hT hd hw hc, quiet_chal (p := p.helpers) hp hr hT hd hw, ?_⟩
    unfold Formed Served.sig
    rw [e]
    exact ⟨fm.1, by simpa [masked, Served.chal] using fm.2.1, fm.2.2⟩
  have chal {k y π} (hk : k < o.list.positions.length) (d : Drawn H key o.list o.seeds V.shifts k y π) :
      y = still ∧ π = pickOf H key o (o.list.at k) still 0 := by
    obtain rfl := st _ _ d.1
    obtain ⟨j, a, rfl⟩ := d.picked hk
    obtain rfl := Option.some.inj (a.2.2.symm.trans (point k hk).1)
    exact ⟨rfl, rfl⟩
  have no {k} (hk : k < o.list.positions.length) (a : Refuses H key V.items o.list o.seeds V.shifts k) : k ≠ n := by
    rintro rfl
    obtain ⟨y, π, a, b⟩ := a
    obtain ⟨-, rfl⟩ := chal hk a
    exact b (by rw [pickOf_chal, (point k hk).2.1]; exact (pa k le_rfl).2 rfl)
  rcases h with ⟨-, ⟨k, hk, y, a, b⟩ | a⟩ | ⟨k, done, y, π, a, b, c, d, ps, e⟩
  · obtain rfl := st _ _ a
    exact absurd (b.symm.trans (congrArg (Option.map _) (point k hk).1)) nofun
  · exact absurd rfl (no hn (a n hn))
  have hk : k < o.list.positions.length := by omega
  obtain ⟨rfl, rfl⟩ := chal hk b
  obtain rfl : k = n := (pa k (not_lt.1 fun lt => no hn (a n lt) rfl)).1 (by rwa [pickOf_chal, (point k hk).2.1] at ps)
  have fx := (f _ (List.mem_of_getElem? (at_get hk))).1
  rw [made_eq fx] at e
  have val := valid_of fx (point k hk).2.2
  refine ⟨fun i y hy => ?_, refusedBefore a, _, _, 0, ⟨at_get hk, b.1, (point k hk).1⟩, pickOf_chal .. ▸ ps, (point k hk).2.2, _, e, rfl, if_pos val, val⟩
  obtain rfl := st _ _ hy
  have lt := tidy _ _ _ (by rw [hy]; nofun)
  exact ⟨_, 0, at_get lt, hy, (point i lt).1⟩

/-! ## The book before each list -/
theorem mem_items {l : Listing p} {y : Item} : y ∈ l.items ↔ ∃ x ∈ l.positions, y = .attempt x.attempt ∨ y = .kit x.kit := by simp [Listing.items]
theorem name_inj {i j : ℕ} : nameOf 0 i = nameOf 0 j ↔ i = j := by simp [Nat.pair_eq_pair]
theorem items_nodup {as : List ℕ} (h : as.Nodup) {c : ℕ → Moulin.Digits} {f : ℕ → ℕ} (hf : ∀ a ∈ as, ∀ b ∈ as, f a = f b → a = b) (S m n g) :
    (⟨S, m, n, g, as.map fun a => ⟨nameOf 0 a, c a, nameOf 0 (f a)⟩⟩ : Listing p).items.Nodup := by
  simp only [Listing.items, List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun a _ => by simp, h.pairwise_of_forall_ne fun a ha b hb e => ?_⟩
  simp [onFun, name_inj, e, e.symm, mt (hf a ha b hb) e, mt (hf b hb a ha) e.symm]
theorem honest_some {Q} (h : Stands C Cs Q v key) : (v.signers \ Cs).Nonempty := by
  have a : #v.signers = p.T := h.2.2.2.1.1
  have b := h.2.2.1; have c := le_card_sdiff Cs v.signers
  exact card_pos.1 (by omega)
theorem ready_of {Q} (h : Stands C Cs Q v key) (st : Stocked key Cs v w s B₀) (fr : Frame B₀ B) {c : ℕ} {msg} {as : List ℕ} {f : ℕ → ℕ} (ne : as ≠ [])
    (le : as.length ≤ 16) (nd : as.Nodup) (hf : ∀ a ∈ as, ∀ b ∈ as, f a = f b → a = b) (free : ∀ j ∈ v.signers \ Cs, B.mark j (.coin (nameOf 0 c)) = .free ∧
      ∀ a ∈ as, B.mark j (.attempt (nameOf 0 a)) = .free ∧ B.mark j (.kit (nameOf 0 (f a))) = .free) :
    Ready key Cs ⟨v.signers, msg, nameOf 0 c, s.2 c, as.map fun a => ⟨nameOf 0 a, w a, nameOf 0 (f a)⟩⟩ B := by
  refine ⟨fr.key.trans st.key, ⟨by simpa using ne, by simpa using le, items_nodup nd hf ..⟩, honest_some h, fun y hy => ?_, fun j hj => ⟨(free j hj).1, fun y hy => ?_, ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := mem_items.1 hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rcases e with rfl | rfl <;> simp [Book.setOf, batch, named]
  · obtain ⟨x, hx, e⟩ := mem_items.1 hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rcases e with rfl | rfl
    exacts [((free j hj).2 a ha).1, ((free j hj).2 a ha).2]
  · obtain ⟨-, a, b⟩ := st.held j hj
    simp [Book.listing, Book.setOf, batch, named, fr.orders, fr.kept, fr.took, st.order, a, b, Choices.order, Function.comp_def]
theorem has_iff {y : Item} {i : ℕ} (e : named y = nameOf 0 i) : v.order.Has 0 y ↔
    i < match y with | .attempt _ => v.stock | .kit _ => 2 * v.stock | .coin _ => 2 := by
  cases y <;> simp_all [Order.Has, batch, Choices.order]
theorem ready_first {Q} (h : Stands C Cs Q v key) (st : Stocked key Cs v w s B) (msg) : Ready key Cs (v.first w s msg) B := by
  have := h.2.2.2.2.1; have := h.2.2.2.2.2.1
  refine ready_of (f := id) h st (.refl _) (by simp; omega) (by simpa) List.nodup_range (fun _ _ _ _ => id) fun j hj => ?_
  have a := (st.held j hj).1
  exact ⟨a _ ((has_iff rfl).2 two_pos), fun n hn => have := List.mem_range.1 hn
    ⟨a _ ((has_iff rfl).2 this), a _ ((has_iff rfl).2 (by simp only [id]; omega))⟩⟩
theorem ready_second {Q} (h : Stands C Cs Q v key) (st : Stocked key Cs v w s B₀) {msg} (msg') {x : Result} (hi : x.position + 1 < v.stock)
    (en : Ended Cs (v.first w s msg) x.position x.masked B₀ B) : Ready key Cs (v.second w s x msg') B := by
  have := h.2.2.2.2.2.1
  refine ready_of h st en.1 (by simp; omega) (by simp; omega) List.nodup_range' (fun a ha b hb e => ?_) fun j hj => ?_
  · simp only [List.mem_range'_1] at ha hb; split_ifs at e <;> omega
  obtain ⟨keep, fr⟩ := en.2 j hj
  have a := (st.held j hj).1
  refine ⟨keep _ (by simp [mem_items]) (by simp [Choices.first, name_inj]) (a _ ((has_iff rfl).2 one_lt_two)), fun n hn => ?_⟩
  simp only [List.mem_range'_1] at hn
  have hn' : n < v.stock := by omega
  obtain ⟨b, c⟩ := fr n ⟨nameOf 0 n, w n, nameOf 0 n⟩ (by simp [Choices.first, hn']) (by omega)
  refine ⟨b, ?_⟩
  split_ifs with lt
  · exact keep (.kit (nameOf 0 (v.stock + n))) (by simp [mem_items, Choices.first, name_inj]) nofun
      (a _ ((has_iff (i := v.stock + n) rfl).2 (by dsimp only; omega)))
  · exact c (not_lt.1 lt)
theorem batch_first (msg) : OfBatch v s (v.first w s msg) := ⟨rfl, ⟨0, two_pos, rfl, rfl⟩, fun x hx => by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  exact ⟨n, List.mem_range.1 hn, n, by have := List.mem_range.1 hn; omega, rfl, rfl⟩⟩
theorem batch_second (x : Result) (msg) : OfBatch v s (v.second w s x msg) := ⟨rfl, ⟨1, one_lt_two, rfl, rfl⟩, fun y hy => by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
  simp only [List.mem_range'_1] at hn
  exact ⟨n, by omega, _, by split_ifs <;> omega, rfl, rfl⟩⟩

/-! ## The run -/
theorem listsRun : ListsRun := by
  intro p Q σ τ A w hs H key I Y C Cs Q₀ v s₀ terms noise msg msg' s m h sums inv none' st
  set c := fun i => committed v.digits key.1.2 0 (terms i) with hc
  have form (n) (hn : n < v.stock) (κ) : Forms key Y (v.helped C) noise v.digits p.T₂ ⟨nameOf 0 n, c n, κ⟩ :=
    ⟨(sums n hn).2.2, terms n, (sums n hn).1, (sums n hn).2.1, rfl⟩
  have f₁ (x) (hx : x ∈ (v.first c s₀ msg).positions) : ∃ n < v.stock, x = ⟨nameOf 0 n, c n, nameOf 0 n⟩ :=
    let ⟨n, hn, e⟩ := List.mem_map.1 hx; ⟨n, List.mem_range.1 hn, e.symm⟩
  have f₂ (z) (x) (hx : x ∈ (v.second c s₀ z msg').positions) : ∃ n < v.stock, ∃ κ, x = ⟨nameOf 0 n, c n, κ⟩ :=
    let ⟨n, hn, e⟩ := List.mem_map.1 hx; ⟨n, by simp only [List.mem_range'_1] at hn; omega, _, e.symm⟩
  have len : (v.first c s₀ msg).positions.length = v.stock := by simp [Choices.first]
  have met₁ {a : Served p} (e : a.list = v.first c s₀ msg) {V : Vault p} (t : Told H key V.items Y (v.helped C) a.list a.seeds V.shifts a.result)
      (tidy : Tidy V.shifts) {i} (tm : Tame v H key msg msg') (hi : i + 1 < v.stock) (q : Quiet H key v msg msg' i V noise) :
      Met H key V noise (digitError v.digits p.T₂) a i := by
    refine t.met tidy q.still tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1 tm.2.2.2.2.1 (e ▸ tm.2.2.2.2.2 msg (by simp)) (fun x hx => ?_) (by rw [e, len]; omega) fun k hk => ?_
    · obtain ⟨n, hn, rfl⟩ := f₁ x (e ▸ hx); exact ⟨form n hn _, q.noise n hn⟩
    · have := q.kits k (by omega)
      simp only [if_pos hk] at this
      rw [e, at_eq (x := ⟨nameOf 0 k, c k, nameOf 0 k⟩) (by simp [Choices.first, show k < v.stock by omega])]
      exact this.trans (by omega)
  unfold Hands.lists
  refine (serve_run m (batch_first msg) v.lead inv (fun _ _ _ x => by simp [none'] at x) (ready_first h st msg)).bind fun a t ⟨e, base, sg, told, en⟩ => ?_
  rw [← e] at told sg
  cases res : a.result with
  | none =>
    refine .pure ⟨base.inv, rfl, fun V vi vs => ⟨⟨a, rfl, e ▸ rfl, e ▸ len, Told.serves (vi ▸ vs ▸ told) sg fun x hx => ?_, by simp [res]⟩, fun i tm hi q => ?_⟩⟩
    · obtain ⟨n, hn, rfl⟩ := f₁ x (e ▸ hx); exact form n hn _
    · obtain ⟨-, -, _, _, _, -, -, -, _, x, -⟩ := met₁ e (vi ▸ vs ▸ told) (vs ▸ base.tidy) tm hi q
      simp [res] at x
  | some x =>
    dsimp only
    split_ifs with hi
    · refine .map ((serve_run m (batch_second x msg') v.lead' base.inv base.tidy (ready_second h st msg' hi (en x res))).mono
        fun b u ⟨e', base', sg', told', _⟩ => ⟨base'.inv, rfl, fun V vi vs => ?_⟩)
      rw [← e'] at told' sg'
      have told := told.grow base'.grows
      rw [← vi, ← vs] at told told'
      have len' : b.list.positions.length + x.position + 1 = v.stock := by rw [e']; simp [Choices.second]; omega
      refine ⟨⟨a, rfl, e ▸ rfl, e ▸ len, told.serves (base'.frame.signed sg) fun y hy => ?_, fun y hy _ => ?_⟩, fun i tm hi' q => ?_⟩
      · obtain ⟨n, hn, rfl⟩ := f₁ y (e ▸ hy); exact form n hn _
      · obtain rfl : x = y := Option.some.inj (res.symm.trans hy)
        refine ⟨b, rfl, e' ▸ rfl, len', told'.serves sg' fun y hy => ?_⟩
        obtain ⟨n, hn, κ, rfl⟩ := f₂ x y (e' ▸ hy); exact form n hn _
      · have m₁ := met₁ e told (vs ▸ base'.tidy) tm hi' q
        obtain rfl : x.position = i := by
          obtain ⟨-, -, _, _, _, -, -, -, y, hy, z, -⟩ := m₁
          rwa [Option.some.inj (res.symm.trans hy)]
        refine ⟨a, rfl, b, rfl, m₁, told'.met (vs ▸ base'.tidy) q.still tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1 tm.2.2.2.2.1 (e' ▸ tm.2.2.2.2.2 msg' (by simp))
          (fun y hy => ?_) (by omega) fun k hk => ?_⟩
        · obtain ⟨n, hn, κ, rfl⟩ := f₂ x y (e' ▸ hy); exact ⟨form n hn _, q.noise n hn⟩
        · obtain rfl : k = 0 := by omega
          have big : ¬ (if x.position + 1 < x.masked then v.stock + (x.position + 1) else x.position + 1) ≤ x.position := by split_ifs <;> omega
          have := q.kits (if x.position + 1 < x.masked then v.stock + (x.position + 1) else x.position + 1) (by split_ifs <;> omega)
          simp only [if_neg big] at this
          rw [e', at_eq (x := ⟨nameOf 0 (x.position + 1), c (x.position + 1),
            nameOf 0 (if x.position + 1 < x.masked then v.stock + (x.position + 1) else x.position + 1)⟩) (by simp [Choices.second, hi])]
          exact this.trans (iff_of_true (by omega) rfl)
    · refine .pure ⟨base.inv, rfl, fun V vi vs => ⟨⟨a, rfl, e ▸ rfl, e ▸ len, Told.serves (vi ▸ vs ▸ told) sg fun x hx => ?_, fun y hy lt => ?_⟩,
        fun i tm hi' q => ?_⟩⟩
      · obtain ⟨n, hn, rfl⟩ := f₁ x (e ▸ hx); exact form n hn _
      · exact absurd (Option.some.inj (res.symm.trans hy) ▸ lt) hi
      · obtain ⟨-, -, _, _, _, -, -, -, y, hy, z, -⟩ := met₁ e (vi ▸ vs ▸ told) (vs ▸ base.tidy) tm hi' q
        exact absurd (by rwa [Option.some.inj (res.symm.trans hy), z]) hi

end OutsideTables.Honest
