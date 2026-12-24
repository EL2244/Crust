import MoulinTables.Proof.Two.Honest.Rounds
import MoulinTables.Proof.Two.Honest.Stock

/-! # The whole run in two rounds -/
noncomputable section
namespace MoulinTables.Two
namespace Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
open MoulinTables.Honest (only_bind only_call only_forM only_mapM only_map)
variable {p : Profile} {H : Bytes → Out} {key : Key} {G : Guide p} {V W : Vault p} {l : Listing p}
  {C C' : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ B : Book p} {v : Choices p} {sums : List Sums} {o : Option Result}

variable (H key G V l sums o W) in
/-- What stays true of a list that was served. -/
def Told : Prop := Bad H key G V l W ∨
  (o = none ∧ ∀ i < l.positions.length, ¬ PassAt H key G V l i ∧ Drawn V l W i ∧ pickAt H key G V l i ≠ none) ∨
  ∃ i x j, Chosen H key G V l i x j ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
    (∀ i' ≤ i, Drawn V l W i' ∧ pickAt H key G V l i' ≠ none) ∧
    let σ := sigAt H key V.masks l x (plusAt G V l i) j (sums.getD x.attempt 0)
    o = some ⟨i, σ, if Valid H key.pub.pk l.msg σ then some σ else none⟩
theorem Served.later {t u} (h : Served H key G V l C B₀ sums o t) (k : Keeps G t u) : Told H key G V u.2 l sums o := by
  rcases h with ⟨i, a, b, c⟩ | ⟨a, b⟩ | ⟨i, x, j, a, b, c, e, -, -, f⟩
  · exact .inl ⟨i, a, k.drawn _ b, c⟩
  · exact .inr (.inl ⟨a, fun i hi => ⟨(b i hi).1, k.drawn _ (b i hi).2.1, (b i hi).2.2⟩⟩)
  · exact .inr (.inr ⟨i, x, j, a, b, c, fun i hi => ⟨k.drawn _ (e i hi).1, (e i hi).2⟩, f⟩)
theorem Told.move (h : Told H key G V W l sums o) (n : W.attempts = V.attempts) (c : W.coins = V.coins) : Told H key G W W l sums o := by
  obtain ⟨_, _, _⟩ := V; obtain ⟨_, _, _⟩ := W
  obtain rfl := n; obtain rfl := c
  exact h
theorem drawn_iff (e : Ext G W) {i} : Drawn W l W i ↔ W.masks.shift l i = some (plusAt G W l i) :=
  ⟨fun h => by obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h; rw [plusAt, e _ y hy]; exact hy,
    fun h x => by rw [show W.masks.shift l i = none from x] at h; cases h⟩
theorem picked_iff (e : Ext G W) {i x y j} : Picked H key W.masks l i x y j ↔ Drawn W l W i ∧ y = plusAt G W l i ∧ Chosen H key G W l i x j :=
  ⟨fun ⟨a, b, c⟩ => have : y = plusAt G W l i := (e _ y b).symm; ⟨(drawn_iff e).2 (this ▸ b), this, a, this ▸ c⟩,
    fun ⟨a, b, c⟩ => ⟨c.1, b ▸ (drawn_iff e).1 a, b ▸ c.2⟩⟩
theorem not_bad (e : Ext G W) (h : AllPicked H key W.masks l) : ¬ Bad H key G W l W :=
  fun ⟨i, _, b, c⟩ => by
    obtain ⟨x, j, d⟩ := h i _ ((drawn_iff e).1 b)
    obtain ⟨-, -, d⟩ := (picked_iff e).1 d
    simp [pickAt, d.1, firstAdmitted_eq, d.2] at c
theorem Chosen.pass {i x j} (h : Chosen H key G W l i x j) : PassAt H key G W l i ↔ W.Passes x (chalAt H key l x (plusAt G W l i) j) := by
  simp only [PassAt, h.1, Option.mem_def, Option.some.injEq, exists_eq_left', h.c]
theorem Told.serves (h : Told H key G W W l sums o) (e : Ext G W) (sg : l.msg ∈ B.signed) {r T : ℕ}
    (form : ∀ x ∈ l.positions, ∃ d : List (Vec 6 Fq), d.length = T ∧ d.sum = (sums.getD x.attempt 0).2 ∧
      x.commit = committed r key.1.2 (sums.getD x.attempt 0).1 d) : Serves H key W l (digitError r T) sums B o := by
  refine ⟨sg, fun all i hi no => ?_⟩
  have get {i} (h : Drawn W l W i ∧ pickAt H key G W l i ≠ none) : ∃ x j, Chosen H key G W l i x j ∧ Picked H key W.masks l i x (plusAt G W l i) j :=
    let ⟨x, j, c⟩ := chosen_of h.2; ⟨x, j, c, (picked_iff e).2 ⟨h.1, rfl, c⟩⟩
  rcases h with h | ⟨-, h⟩ | ⟨k, x, j, a, b, c, f, rfl⟩
  · exact absurd h (not_bad e all)
  · obtain ⟨x, j, c, d⟩ := get (h i hi).2
    exact ⟨x, _, j, d, fun pa => absurd (c.pass.2 pa) (h i hi).1⟩
  · have le : i ≤ k := not_lt.1 fun lt => no k lt x _ j ((picked_iff e).2 ⟨(f k le_rfl).1, rfl, a⟩) (a.pass.1 b)
    rcases le.lt_or_eq with lt | rfl
    · obtain ⟨x, j, c', d⟩ := get (f i le)
      exact ⟨x, _, j, d, fun pa => absurd (c'.pass.2 pa) (c i lt)⟩
    · refine ⟨x, _, j, (picked_iff e).2 ⟨(f i le_rfl).1, rfl, a⟩, fun _ => ⟨_, rfl, rfl, rfl, fun fm => ?_⟩⟩
      obtain ⟨ds, rfl, s, m⟩ := form x (List.mem_of_getElem? a.1)
      have := completes p.toProfile H key W.masks l x _ j _ r ds s m fm
      exact ⟨if_pos this, this⟩

theorem honest_signers (ok : p.Ok) (hC : #C ≤ p.f) {S : Finset p.Party} (h : S ⊆ p.preparers ∧ #S = p.T) : (S \ C).Nonempty := by
  have a := ok.overlap; have b := card_le_card h.1; have c := le_card_sdiff C S
  exact card_pos.1 (by omega)
theorem names_from (A S m n i) : (v.from A sums S m n i).positions.map (·.attempt) = List.range' i (v.stock - i) := by
  simp [Choices.from, Function.comp_def]
theorem mem_from {A S m n i x} (h : x ∈ (v.from A sums S m n i).positions) :
    ∃ a : ℕ, i ≤ a ∧ a < v.stock ∧ x = ⟨a, v.commit A a (sums.getD a 0), a⟩ := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  simp only [List.mem_range'_1] at ha
  exact ⟨a, ha.1, by omega, rfl⟩
/-- A list on the attempts from `i` on may start, if its coin and these attempts are free. -/
theorem ready_from (h : Runs C Q v key) {S} (hS : S ∈ [v.signers, v.signers']) (msg) {n i : ℕ} (hi : i < v.stock) (hk : B.key = some key.pub)
    (free : ∀ j ∈ S \ C, B.mark j (.coin n) = some .free ∧ ∀ a : ℕ, i ≤ a → a < v.stock →
      B.mark j (.attempt a) = some .free ∧ B.took j a = v.commit key.1.2 a (sums.getD a 0))
    (new : ∀ j, ∀ x ∈ B.called j, x.list.coin ≠ n) : Ready key (v.from key.1.2 sums S msg n i) C B := by
  obtain ⟨ok, hC, S', h1, h16, -⟩ := h
  have S' := S' S hS
  refine ⟨hk, ⟨S'.1, S'.2, ?_, ?_, ?_⟩, honest_signers ok hC S', fun j hj => ⟨(free j hj).1, fun x hx => ?_⟩, new⟩
  iterate 2 rw [names_from]; simp; omega
  · rw [names_from]; exact List.nodup_range'
  · obtain ⟨a, b, c, rfl⟩ := mem_from hx
    exact ⟨rfl, (free j hj).2 a b c⟩
theorem stocked_at (h : Runs C Q v key) (s : Stocked C v key.pub sums B) {S} (hS : S ∈ [v.signers, v.signers']) {j} (hj : j ∈ S \ C) :
    (∀ n < 2, B.mark j (.coin n) = some .free) ∧ ∀ a < v.stock, B.mark j (.attempt a) = some .free ∧ B.took j a = v.commit key.1.2 a (sums.getD a 0) :=
  s.2.2 j (mem_sdiff.2 ⟨(h.2.2.1 S hS).1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)
theorem ready_first (h : Runs C Q v key) (s : Stocked C v key.pub sums B) (msg) : Ready key (v.from key.1.2 sums v.signers msg 0 0) C B :=
  ready_from h (by simp) msg h.2.2.2.1 s.1 (fun _ hj => ⟨(stocked_at h s (by simp) hj).1 0 two_pos, fun a _ => (stocked_at h s (by simp) hj).2 a⟩)
    fun j x hx => by simp [s.2.1 j] at hx
theorem ready_second (h : Runs C Q v key) (s : Stocked C v key.pub sums B₀) {msg} (msg') {i : ℕ} (hi : i + 1 < v.stock)
    (fr : Frame (v.from key.1.2 sums v.signers msg 0 0) (v.signers \ C) B₀ B)
    (m : ∀ j ∈ v.signers \ C, B.mark j = after (v.from key.1.2 sums v.signers msg 0 0) i (B₀.mark j)) :
    Ready key (v.from key.1.2 sums v.signers' msg' 1 (i + 1)) C B := by
  refine ready_from h (by simp) msg' hi (fr.key.trans s.1) (fun j hj => ?_) fun j x hx =>
    (fr.called j x hx).elim (fun e => by simp [s.2.1 j] at e) fun e => by rw [e]; simp [Choices.from]
  obtain ⟨a, c⟩ := stocked_at h s (by simp) hj
  by_cases e : j ∈ v.signers \ C
  swap; · rw [fr.mark j e, fr.took]; exact ⟨a 1 one_lt_two, fun n _ => c n⟩
  rw [m j e, fr.took]
  refine ⟨by simp [after, marks, a 1 one_lt_two, Choices.from], fun n x z => ⟨?_, (c n z).2⟩⟩
  have : marks (v.from key.1.2 sums v.signers msg 0 0) (B₀.mark j) (.attempt n) = some (.listed 0) := by
    rw [marks, if_neg nofun, if_pos ⟨n, by rw [names_from]; simpa using z, rfl⟩]; rfl
  rw [after, this, if_pos (show some (Mark.listed 0) = some (.listed (v.from key.1.2 sums v.signers msg 0 0).coin) from rfl), if_pos]
  refine ⟨⟨n, v.commit key.1.2 n (sums.getD n 0), n⟩, ?_, rfl⟩
  rw [Choices.from, ← List.map_drop]
  exact List.mem_map.2 ⟨n, by rw [List.drop_range']; simp; omega, rfl⟩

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
  shifts_stay hg (only_bind (only_forM (fun _ => only_call nofun) _) fun _ =>
    only_mapM (fun _ => only_bind (only_call nofun) fun _ => only_map _ (only_call nofun)) _) _
/-- Each end of the run, under a function for the shifts. -/
theorem run_all (hg : Possible key g) (h : Runs C Q v key) (msg msg' : Bytes) : All H key C C' Q G g (coordinate C v msg msg') ({}, {}) fun o t =>
    (∃ V, (o.sums, V) ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support ∧ t.2.attempts = V.attempts) ∧ (Ext G t.2 ∧ Tidy t.2) ∧
    msg ∈ t.1.signed ∧ Told H key G t.2 t.2 (v.from key.1.2 o.sums v.signers msg 0 0) o.sums o.first ∧
    ∀ x ∈ o.first, x.position + 1 < v.stock → ¬ Bad H key G t.2 (v.from key.1.2 o.sums v.signers msg 0 0) t.2 →
      msg' ∈ t.1.signed ∧ Told H key G t.2 t.2 (v.from key.1.2 o.sums v.signers' msg' 1 (x.position + 1)) o.sums o.second := by
  rw [coordinate]
  refine All.bind (M := fun k s => k = some key.pub ∧ s = ({ key := some key.pub, keyed := True }, {})) (fun r hr => ?_) ?_
  · rw [Two.ask, lawWith_call] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [parties, Book.step, if_false] at hz
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    simp only [steered, beside, Vault.answer, if_pos h.2.2.2.2.2.2.2.2] at hy
    rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨law, st⟩ := stock_run (w := steered H key G g) (C' := C') (k := key.pub) h.2.2.2.2.2.1 (fun a => (h.2.2.2.2.2.2.2.1 a).1)
    { key := some key.pub, keyed := True } {} ⟨rfl, fun _ _ => ⟨funext fun _ => by simp [free], rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
  refine All.bind (M := fun sums s => (sums, s.2) ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support ∧
    Stocked C v key.pub sums s.1) (fun r hr => ⟨law ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩, st r hr⟩) fun sums ⟨B₀, V⟩ ⟨mem, s⟩ => ?_
  have none' : V.shifts = fun _ => none := stock_shifts hg _ mem
  have ext : Ext G V := fun _ _ e => by simp [none'] at e
  have tidy : Tidy V := fun _ _ _ e => by simp [none'] at e
  have len : v.plan.sum = (v.from key.1.2 sums v.signers msg 0 0).positions.length := by simp [Choices.from, h.2.2.2.2.2.2.1]
  refine ((serve_run (V := V) (ready_first h s msg) sums v.plan len).and (.late (serve_late ..) _)).bind fun o t ⟨⟨sg, sv⟩, kp⟩ => ?_
  have first {u} (k : Keeps G t u) : Told H key G u.2 u.2 (v.from key.1.2 sums v.signers msg 0 0) sums o :=
    (sv.later k).move (kp.trans k).attempts (kp.trans k).coins
  rcases o with _ | r
  · exact .pure ⟨⟨V, mem, kp.attempts⟩, ⟨kp.ext ext, kp.tidy tidy⟩, sg, first (.refl _), nofun⟩
  refine All.bind (M := fun o' u => Keeps G t u ∧ (r.position + 1 < v.stock → ¬ Bad H key G V (v.from key.1.2 sums v.signers msg 0 0) t.2 →
    msg' ∈ u.1.signed ∧ Told H key G u.2 u.2 (v.from key.1.2 sums v.signers' msg' 1 (r.position + 1)) sums o')) ((All.late (serve_late ..) _).and ?_)
    fun o' u ⟨k, x⟩ => .pure ⟨⟨V, mem, (kp.trans k).attempts⟩, ⟨(kp.trans k).ext ext, (kp.trans k).tidy tidy⟩, k.signed sg, first k, fun y hy hi nb => ?_⟩
  swap
  · obtain rfl := Option.some.inj hy
    refine x hi fun ⟨i, a, b, c⟩ => nb ?_
    obtain ⟨_, _, _⟩ := V; obtain ⟨_, ⟨_, _, _⟩⟩ := u
    obtain rfl := (kp.trans k).attempts; obtain rfl := (kp.trans k).coins
    exact ⟨i, a, k.drawn _ b, c⟩
  intro z hz hi nb
  rcases sv with b | ⟨b, -⟩ | ⟨i, x, j, -, -, -, -, fr, m, e⟩
  · exact absurd b nb
  · cases b
  obtain rfl : i = r.position := by rw [Option.some.inj e]
  have len' : [v.stock - (r.position + 1)].sum = (v.from key.1.2 sums v.signers' msg' 1 (r.position + 1)).positions.length := by simp [Choices.from]
  obtain ⟨⟨sg', sv'⟩, k⟩ := (serve_run (V := t.2) (ready_second h s msg' hi fr m) sums _ len').and (.late (serve_late ..) _) z hz
  exact ⟨sg', (sv'.later (.refl _)).move k.attempts k.coins⟩

theorem forms (h : Runs C Q v key) (a : Name) (s : Sums) : ∃ d : List (Vec 6 Fq), d.length = p.T₂ ∧ d.sum = s.2 ∧
    v.commit key.1.2 a s = committed v.digits key.1.2 s.1 d := ⟨_, by simpa using (h.2.2.2.2.2.2.2.1 a).2, by simp, rfl⟩
end Honest
open Honest
theorem signsWhen : SignsWhen := by
  intro p C C' Q v H key msg msg' h r hr o err
  obtain ⟨G, hr⟩ := (mem_honestRun C C' Q).1 hr
  obtain ⟨-, ⟨e, -⟩, sg, a, b⟩ := run_all (fun _ _ => subset_rfl) h msg msg' _ hr
  refine ⟨a.serves e sg fun x hx => ?_, fun x hx hi all => ?_⟩
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact forms h ..
  · obtain ⟨sg', c⟩ := b x hx hi (not_bad e all)
    exact c.serves e sg' fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact forms h ..

end MoulinTables.Two
