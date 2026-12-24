import LargeTables.Proof.Signer.Honest.List
import LargeTables.Proof.Signer.Honest.Stock
import MoulinTables.Proof.Honest.Format

/-! # The whole run -/
noncomputable section
namespace LargeTables.Signer
namespace Honest
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {H : Bytes → Out} {key : Key} {G : Guide p} {V W : Vault p} {l : Listing p}
  {C : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ B : Book p} {v : Choices p} {sums : List Sums} {o : Option Result}

/-- The format makes the stock verifier accept. -/
theorem completes' (x : Position) (y : Plus) (j : Fin 16) (s : Sums) (r : ℕ) (d : List (Vec 6 Fq)) (hd : d.sum = s.2) (hx : x.commit = committed r key.1.2 s.1 d)
    (h : Formed key V (digitError r d.length) x (chalAt H key l x y j) s (sigAt H key V l x y j s)) : Valid H key.pub.pk l.msg (sigAt H key V l x y j s) :=
  completes p.base H key { nonces := fun a => ⟨⟨0, 0⟩, 0, 0, V.masks a⟩ } l x y j s r d hd hx h

variable (H key G V l sums o W) in
/-- What stays true of a list that was served. -/
def Told : Prop := (¬ Full H key G V l ∧ o = none ∧ ∀ i < l.positions.length, Drawn V l W i) ∨
  (Full H key G V l ∧ (∀ i < l.positions.length, Drawn V l W i) ∧ ((o = none ∧ ∀ i < l.positions.length, ¬ PassAt H key G V l i) ∨
    ∃ i x j, Chosen H key G V l i x j ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
    let σ := sigAt H key V l x (plusAt G V l i) j (sums.getD x.attempt 0)
    o = some ⟨i, σ, if Valid H key.pub.pk l.msg σ then some σ else none⟩))
theorem Served.later {t u} (h : Served H key G V l C B₀ sums o t) (k : Keeps G t u) : Told H key G V u.2 l sums o :=
  h.imp (fun ⟨a, b, c⟩ => ⟨a, b, fun i hi => k.drawn _ (c i hi)⟩) fun ⟨a, b, c⟩ => ⟨a, fun i hi => k.drawn _ (b i hi), c.imp_right fun ⟨i, x, j, a, b, c, _, _, f⟩ => ⟨i, x, j, a, b, c, f⟩⟩
theorem Told.move (h : Told H key G V W l sums o) (n : W.nonces = V.nonces) (m : W.masks = V.masks) (k : W.kits = V.kits) (c : W.coins = V.coins) :
    Told H key G W W l sums o := by
  obtain ⟨_, _, _, _, _⟩ := V; obtain ⟨_, _, _, _, _⟩ := W
  obtain rfl := n; obtain rfl := m; obtain rfl := k; obtain rfl := c
  exact h
theorem picks_iff (e : Ext G W) {i x y j} : Picks H key W W.shifts l i x y j ↔ Drawn W l W i ∧ y = plusAt G W l i ∧ Chosen H key G W l i x j :=
  ⟨fun ⟨a, b, c⟩ => have : y = plusAt G W l i := (e _ y b).symm; ⟨by simp [Drawn, b], this, a, this ▸ c⟩, fun ⟨a, b, c⟩ => by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 a
    exact ⟨c.1, by rw [b, plusAt, e _ z hz]; exact hz, b ▸ c.2⟩⟩
theorem full_of (e : Ext G W) (h : AllPicked H key W W.shifts l) : Full H key G W l := fun i hi c => by
  obtain ⟨x, y, j, d⟩ := h i hi
  obtain ⟨-, -, d⟩ := (picks_iff e).1 d
  simp [pickAt, d.1, firstAdmitted_eq, d.2] at c
theorem Chosen.pass {i x j} (h : Chosen H key G W l i x j) : PassAt H key G W l i ↔ W.Passes key x (chalAt H key l x (plusAt G W l i) j) := by
  simp only [PassAt, h.1, Option.mem_def, Option.some.injEq, exists_eq_left', h.c]
theorem Told.serves (h : Told H key G W W l sums o) (e : Ext G W) {signed : List Bytes} (sg : l.msg ∈ signed) {r T : ℕ}
    (form : ∀ x ∈ l.positions, ∃ d : List (Vec 6 Fq), d.length = T ∧ d.sum = (sums.getD x.attempt 0).2 ∧
      x.commit = committed r key.1.2 (sums.getD x.attempt 0).1 d) : Serves H key W W.shifts l (digitError r T) sums signed o := by
  refine ⟨sg, h.elim (·.2.2) (·.2.1), fun no => ?_, fun all i x y j ⟨no, pk, pa⟩ => ?_⟩
  · rcases h with h | ⟨full, dr, ⟨h, -⟩ | ⟨k, x', j', a, b, -⟩⟩
    exacts [h.2.1, h, absurd (a.pass.1 b) (no (fun i hi => let ⟨y, j, c⟩ := chosen_of (full i hi); ⟨y, _, j, (picks_iff e).2 ⟨dr i hi, rfl, c⟩⟩) k x' _ j'
      ((picks_iff e).2 ⟨dr k (List.getElem?_eq_some_iff.1 a.1).1, rfl, a⟩))]
  obtain ⟨-, rfl, ch⟩ := (picks_iff e).1 pk
  have hi : i < l.positions.length := (List.getElem?_eq_some_iff.1 ch.1).1
  rcases h with h | ⟨-, dr, ⟨-, h⟩ | ⟨k, x', j', a, b, c, rfl⟩⟩
  · exact absurd (full_of e all) h.1
  · exact absurd (ch.pass.2 pa) (h i hi)
  · obtain rfl : k = i := le_antisymm (not_lt.1 fun lt => c i lt (ch.pass.2 pa))
      (not_lt.1 fun lt => no k lt x' _ j' ((picks_iff e).2 ⟨dr k (by omega), rfl, a⟩) (a.pass.1 b))
    obtain rfl : x' = x := Option.some.inj (a.1.symm.trans ch.1)
    obtain rfl : j' = j := Option.some.inj (a.2.symm.trans ch.2)
    refine ⟨_, rfl, rfl, rfl, fun fm => ?_⟩
    obtain ⟨ds, rfl, s, m⟩ := form x' (List.mem_of_getElem? a.1)
    have := completes' x' _ j' _ r ds s m fm
    exact ⟨if_pos this, this⟩

theorem honest_signers (ok : p.Ok) (hC : #C ≤ p.f) {S : Finset p.Party} (h : #S = p.T) : (S \ C).Nonempty := by
  have a := ok.overlap; have b : #S ≤ p.N := by simpa using card_le_univ S
  have c := le_card_sdiff C S
  exact card_pos.1 (by omega)
theorem mem_all {y : Item} : y ∈ l.all ↔ y = .coin l.coin ∨ ∃ x ∈ l.positions, y = .attempt x.attempt ∨ y = .kit x.kit := by
  simp [Listing.all, MoulinTables.Listing.items]
theorem mem_listing {A S m n i} {y : Item} : y ∈ (v.listing A sums S m n i).all ↔
    y = .coin n ∨ ∃ a, i ≤ a ∧ a < v.stock ∧ (y = .attempt a ∨ y = .kit (n * v.stock + a)) := by
  rw [mem_all]
  refine or_congr_right ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨a, h1, h2, e⟩ => ⟨_, List.mem_map.2 ⟨a, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩, e⟩⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range'_1.1 ha
  exact ⟨a, this.1, by omega, e⟩
theorem ready_of (h : Runs C Q v key) {S : Finset p.Party} (hS : #S = p.T) (msg) {n i : ℕ} (hi : i < v.stock) (hk : B.key = some key.pub)
    (free : ∀ j ∉ C, B.mark j (.coin n) = some .free ∧ ∀ a, i ≤ a → a < v.stock → B.mark j (.attempt a) = some .free ∧
      B.mark j (.kit (n * v.stock + a)) = some .free ∧ B.took j a = v.commit key.1.2 a (sums.getD a 0)) :
    Ready key (v.listing key.1.2 sums S msg n i) C B := by
  obtain ⟨ok, hC, -, -, -, most, -⟩ := h
  refine ⟨hk, ⟨hS, by simp [Choices.listing]; omega, by simp [Choices.listing]; omega, ?_⟩, honest_signers ok hC hS, fun j hj => ?_⟩
  · simp only [Choices.listing, MoulinTables.Listing.items, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun a _ => by simp, (show (List.range' i (v.stock - i)).Nodup from List.nodup_range').pairwise_of_forall_ne fun a ha b hb e => ?_⟩
    simp [onFun, e, e.symm]
  · obtain ⟨a, b⟩ := free j (mem_sdiff.1 hj).2
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · rcases mem_listing.1 hy with rfl | ⟨c, h1, h2, rfl | rfl⟩
      exacts [a, (b c h1 h2).1, (b c h1 h2).2.1]
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range'_1.1 hc
      exact (b c this.1 (by omega)).2.2
theorem ready_first (h : Runs C Q v key) (s : Stocked C v key.pub sums B) (msg) : Ready key (v.listing key.1.2 sums v.signers msg 0 0) C B :=
  ready_of h h.2.2.1 msg h.2.2.2.2.1 s.1 fun j hj => let ⟨a, b, c⟩ := s.2.2 j (mem_compl.2 hj)
    ⟨a 0 two_pos, fun n _ hn => ⟨(c n hn).1, b _ (by omega), (c n hn).2⟩⟩
theorem ready_second (h : Runs C Q v key) (s : Stocked C v key.pub sums B₀) {msg} (msg') {i : ℕ} (hi : i + 1 < v.stock) (fr : Frame (v.signers \ C) B₀ B)
    (m : ∀ j ∈ v.signers \ C, B.mark j = after (v.listing key.1.2 sums v.signers msg 0 0) i (B₀.mark j)) :
    Ready key (v.listing key.1.2 sums v.signers' msg' 1 (i + 1)) C B := by
  refine ready_of h h.2.2.2.1 msg' hi (fr.key.trans s.1) fun j hj => ?_
  obtain ⟨a, b, c⟩ := s.2.2 j (mem_compl.2 hj)
  have keep (y : Item) (h0 : B₀.mark j y = some .free) (hy : y ∉ (v.listing key.1.2 sums v.signers msg 0 0).all ∨
      ∃ n, i < n ∧ n < v.stock ∧ y = .attempt n) : B.mark j y = some .free := by
    by_cases e : j ∈ v.signers \ C
    swap; · rw [fr.mark j e, h0]
    rw [m j e]
    rcases hy with hy | ⟨n, x, z, rfl⟩
    · simp [after, marks, hy, h0]
    · have : marks (v.listing key.1.2 sums v.signers msg 0 0) (B₀.mark j) (.attempt n) = some (.listed 0) :=
        if_pos (mem_listing.2 (.inr ⟨n, Nat.zero_le _, z, .inl rfl⟩))
      have dr : (⟨n, v.commit key.1.2 n (sums.getD n 0), 0 * v.stock + n⟩ : Position) ∈
          (v.listing key.1.2 sums v.signers msg 0 0).positions.drop (i + 1) := by
        rw [Choices.listing, ← List.map_drop]
        exact List.mem_map.2 ⟨n, by rw [List.drop_range']; simp; omega, rfl⟩
      rw [after, this, if_pos (by rfl), if_pos ⟨_, dr, rfl⟩]
  refine ⟨keep _ (a 1 one_lt_two) (.inl (by simp [mem_listing])), fun n h1 h2 => ⟨keep _ (c n h2).1 (.inr ⟨n, h1, h2, rfl⟩),
    keep _ (b _ (by omega)) (.inl ?_), fr.took ▸ (c n h2).2⟩⟩
  simp only [mem_listing, reduceCtorEq, false_or, Item.kit.injEq, not_exists, not_and]
  intro x _ _ (e : @Eq ℕ (1 * v.stock + n) (0 * v.stock + x)); omega

theorem shifts_stay (hg : Possible key g) {α : Type} {c : OnVault p α} (hc : Only (fun x => ∀ κ l i, x ≠ .plus κ l i) c) (V : Vault p) :
    ∀ r ∈ (lawWith (fun x => steered H key G g (.inr x)) c V).support, r.2.shifts = V.shifts := by
  induction c generalizing V with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b hb) V r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine (ih _ (hc.2 _) _ r hr).trans ?_
    rcases plus_or (H := H) (key := key) (.inr x) with ⟨κ, l, i, c⟩ | o
    · exact absurd (Sum.inr.inj c) (hc.1 κ l i)
    · exact (o V).2 z (by cases x <;> first | exact hg _ _ hz | exact hz | exact (o V).1 G ▸ hz)
theorem stock_shifts (hg : Possible key g) : ∀ r ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support, r.2.shifts = fun _ => none :=
  shifts_stay hg (only_bind (only_forM (fun _ => only_call nofun) _) fun _ => only_bind (only_forM (fun _ => only_bind (only_call nofun) fun _ => only_pure ()) _)
    fun _ => only_mapM (fun _ => only_bind (only_call nofun) fun _ => only_map _ (only_call nofun)) _) _
theorem sum_cut (n : ℕ) (plan : List ℕ) : (cut n plan).sum = n := by
  induction plan generalizing n with
  | nil => simp [cut]
  | cons a plan ih => simp only [cut, List.sum_cons, ih]; omega
/-- Each end of the part after the stock. -/
theorem after_all (h : Runs C Q v key) (s : Stocked C v key.pub sums B₀) (msg msg' : Bytes) (V : Vault p) :
    All H key C Q G g (afterStock C v key.pub sums msg msg') (B₀, V) fun o t => o.sums = sums ∧ Keeps G (B₀, V) t ∧ msg ∈ t.1.signed ∧
      Told H key G t.2 t.2 (v.listing key.1.2 sums v.signers msg 0 0) sums o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock →
        msg' ∈ t.1.signed ∧ Told H key G t.2 t.2 (v.listing key.1.2 sums v.signers' msg' 1 (x.position + 1)) sums o.second := by
  have len : v.plan.sum = (v.listing key.1.2 sums v.signers msg 0 0).positions.length := by simp [Choices.listing, h.2.2.2.2.2.2.2.1]
  rw [afterStock]
  refine ((serve_run (V := V) (ready_first h s msg) sums v.plan len).and (.late (serve_late ..) _)).bind fun o t ⟨⟨sg, sv⟩, kp⟩ => ?_
  have first {u} (k : Keeps G t u) : Told H key G u.2 u.2 (v.listing key.1.2 sums v.signers msg 0 0) sums o :=
    (sv.later k).move (kp.trans k).nonces (kp.trans k).masks (kp.trans k).kits (kp.trans k).coins
  rcases o with _ | r
  · exact .pure ⟨rfl, kp, sg, first (.refl _), nofun⟩
  refine All.bind (M := fun o' u => Keeps G t u ∧ (r.position + 1 < v.stock →
    msg' ∈ u.1.signed ∧ Told H key G u.2 u.2 (v.listing key.1.2 sums v.signers' msg' 1 (r.position + 1)) sums o')) ((All.late (serve_late ..) _).and ?_)
    fun o' u ⟨k, x⟩ => .pure ⟨rfl, kp.trans k, k.signed sg, first k, fun y hy hi => Option.some.inj hy ▸ x (Option.some.inj hy ▸ hi)⟩
  intro z hz hi
  rcases sv with ⟨-, b, -⟩ | ⟨-, -, ⟨b, -⟩ | ⟨i, x, j, -, -, -, fr, m, e⟩⟩
  · cases b
  · cases b
  obtain rfl : i = r.position := by rw [Option.some.inj e]
  have ch : p.chain := by
    have := h.2.2.2.2.2.1
    by_contra no
    simp only [Profile.most, no] at this
    simp at this; omega
  obtain ⟨⟨sg', sv'⟩, k⟩ := (serve_run (V := t.2) (ready_second h s msg' hi fr (m ch)) sums _ (sum_cut ..)).and (.late (serve_late ..) _) z hz
  exact ⟨sg', (sv'.later (.refl _)).move k.nonces k.masks k.kits k.coins⟩
/-- Each end of the run, under a function for the shifts. -/
theorem run_all (hg : Possible key g) (h : Runs C Q v key) (msg msg' : Bytes) : All H key C Q G g (coordinate C v msg msg') ({}, {}) fun o t =>
    (∃ V, (o.sums, V) ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support ∧
      t.2.nonces = V.nonces ∧ t.2.masks = V.masks ∧ t.2.kits = V.kits) ∧ Ext G t.2 ∧ msg ∈ t.1.signed ∧
    Told H key G t.2 t.2 (v.listing key.1.2 o.sums v.signers msg 0 0) o.sums o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock →
      msg' ∈ t.1.signed ∧ Told H key G t.2 t.2 (v.listing key.1.2 o.sums v.signers' msg' 1 (x.position + 1)) o.sums o.second := by
  rw [coordinate]
  refine All.bind (M := fun k s => k = some key.pub ∧ s = ({ key := some key.pub, keyed := True }, {})) (fun r hr => ?_) ?_
  · rw [LargeTables.ask, lawWith_call] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [parties, Book.step, if_false] at hz
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    simp only [steered, beside, Vault.answer, if_pos h.2.2.2.2.2.2.2.2.2] at hy
    rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨law, st⟩ := stock_run (w := steered H key G g) (k := key.pub) h.2.2.2.2.2.2.1 (fun a => (h.2.2.2.2.2.2.2.2.1 a).1)
    { key := some key.pub, keyed := True } {} ⟨rfl, fun _ _ => ⟨funext fun _ => by simp [free], rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
  refine All.bind (M := fun sums s => (sums, s.2) ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support ∧
    Stocked C v key.pub sums s.1) (fun r hr => ⟨law ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩, st r hr⟩) fun sums ⟨B₀, V⟩ ⟨mem, s⟩ => ?_
  have none' : V.shifts = fun _ => none := stock_shifts hg _ mem
  refine (after_all h s msg msg' V).mono fun o t ⟨e, kp, x⟩ => ?_
  subst e
  exact ⟨⟨V, mem, kp.nonces, kp.masks, kp.kits⟩, kp.ext fun _ _ e => by simp [none'] at e, x⟩

theorem sum_terms (a : List (Vec 6 Fq)) (s : Vec 6 Fq) : (a ++ [s - a.sum]).sum = s := by simp
theorem forms (h : Runs C Q v key) (a : Name) (s : Sums) : ∃ d : List (Vec 6 Fq), d.length = p.T₂ ∧ d.sum = s.2 ∧
    v.commit key.1.2 a s = committed v.digits key.1.2 s.1 d := ⟨_, by simpa using (h.2.2.2.2.2.2.2.2.1 a).2, sum_terms .., rfl⟩

end Honest
open Honest in
theorem signsWhen : SignsWhen := by
  intro p C Q v H key msg msg' h r hr
  obtain ⟨G, hr⟩ := (mem_honestRun C Q).1 hr
  obtain ⟨-, e, sg, a, b⟩ := run_all (fun _ _ => subset_rfl) h msg msg' _ hr
  refine ⟨a.serves e sg fun x hx => ?_, fun x hx hi => ?_⟩
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact forms h ..
  · obtain ⟨sg', c⟩ := b x hx hi
    exact c.serves e sg' fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact forms h ..

end LargeTables.Signer
