import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinHelped.Sealed.OnBytes.Proof.CountsGains
/-! # The calls of one step of a machine, with key runs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

theorem pay_ite {Q : Type} {R : Q → Type} {w : Q → ℕ} {c : Prop} [Decidable c] {p q : Prog Q R α} {n P} (h₁ : c → Pay w p n P) (h₂ : ¬ c → Pay w q n P) :
    Pay w (if c then p else q) n P := by split_ifs with v; exacts [h₁ v, h₂ v]
/-! ## The inner steps of a key run -/
section
variable {o s t c : ℕ} {i : Party G} {τ : Task G} {m : Memory G}
theorem pay_asking (own : OutputShares) (p : PostCommit G β) : ∀ n, Fine p n (fun _ _ => True) → Pay (fun _ => 1) (asking own p) n fun q =>
    match q.1 with | .send _ k => ∀ r l, MoulinHelped.Tame (k r l) | _ => True := by
  induction p with
  | ask x k ih =>
    intro n h
    have e (x : Ask) : Pay (fun _ => 1) (answered x) x.cost fun _ => True := by
      have := pay_asked (G := G) (β := Unit) (.ask x fun _ => .done ()) x.cost ⟨le_rfl, fun _ => trivial⟩
      have b : asked (G := G) (.ask x fun _ => .done ()) = answered x >>= fun _ => pure (.done ()) := rfl
      rw [b] at this
      generalize answered x = q at this ⊢
      generalize x.cost = n at this ⊢
      induction q generalizing n with
      | ret => trivial
      | draw d f ih => exact fun b hb => ih b _ (this b hb)
      | ask z f ih => exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
    cases x with
    | store key share => exact Pay.map _ ((ih () _ (h.2 ())).up (Nat.sub_le ..))
    | _ => exact (Pay.bind (e _) fun y _ => ih y _ (h.2 y)).up (by have := h.1; omega)
  | send m k => exact fun _ h => h
  | _ => exact fun _ _ => trivial
theorem pay_onward (h : Calmed m) (a : Phase G) {p} (hp : MoulinHelped.Tame p) (e : a.wait = none) :
    Pay (Need.w o s t c) (onward τ m a p) (1024 * o + G.n * t) fun y => Calmed y.2.1 := by
  have scale {γ} {p : X γ} {n P} (h : Pay (fun _ => 1) p n P) : Pay (fun _ => o) p (n * o) P := by
    induction p generalizing n with
    | ret => exact h
    | draw q k ih => exact fun b hb => ih b (h b hb)
    | ask x k ih => exact ⟨by have := h.1; dsimp only at *; nlinarith, fun r => (ih r (h.2 r)).up (by simp [Nat.sub_mul])⟩
  refine Pay.bind ((scale (pay_asking a.own p 1024 hp)).via fun z => .ask (Need.ora z) id le_rfl fun _ => trivial) fun q hq =>
    Pay.bind (m := 0) (pay_send ..) fun y u => .ret (h.set 0 (fun κ v => ?_) _)
  obtain ⟨q, q'⟩ := q
  cases q <;> simp only [u, e] at v <;> first | cases v; exact hq | cases v
theorem pay_dealt : Pay (Need.w o s t c) (dealt i τ) (G.n * (2 * s) + G.n * t) fun y => Calmed y.2 ∧ y.2 ≠ {} := by
  refine Pay.bind (.each fun j => ?_) fun _ _ => Pay.bind (m := 0) (pay_send ..) fun _ _ => .ret ⟨nofun, nofun⟩
  refine Pay.up (n := s + (s + 0)) ?_ (by omega)
  exact Pay.bind (P := fun _ => True) (.ask (Need.stream _ j true) id le_rfl fun _ => trivial) fun _ _ => Pay.bind (P := fun _ => True)
    (.ask (Need.stream _ j false) id le_rfl fun _ => trivial) fun _ _ => .ret trivial
theorem pay_replied (h : Calmed m) (share rid w r handed tags) :
    Pay (Need.w o s t c) (replied i τ m share rid w r handed tags) (G.n * c + (1024 * o + G.n * t)) fun y => Calmed y.2.1 := by
  unfold replied; split
  · rename_i a _ e
    refine Pay.bind (pay_hear ..) fun y u => ?_
    rcases y with _ | y | p
    exacts [.ret h, .ret h, by obtain ⟨κ, w, l', rfl⟩ := u _ rfl; exact pay_onward h _ (by split; exacts [by unfold lingers; split; exacts [fun _ _ => trivial, trivial], h _ _ e _ w _ _]) rfl]
  · refine Pay.bind (pay_hear ..) fun y _ => ?_
    rcases y with _ | y | p
    · exact .ret h
    · exact .ret h
    cases p with
    | done κ =>
      show Pay _ (entered ..) _ _; unfold entered; dsimp only; split
      exacts [pay_onward (by exact h) _ (fine_map (calm_keying _ _ _ _ _)) rfl, pay_onward (by exact h) _ (fine_map (calm_handing _ _ _ _ _)) rfl, .ret h]
    | _ => exact Pay.map _ ((pay_send ..).mono (by omega) fun _ _ => h)
  · exact .ret h
end

/-! ## The step of a process -/
/-- Bounds on the weight of each kind of call, for names of keys that meet K. -/
structure Prices (i : Party G) (w : Wish G → ℕ) (K : Party G → Option (Handle G) → Prop) (o a p d k t c s u e y z f pd vd : ℕ) : Prop where
  (blank : ∀ j, K j none) (old : ∀ κ : Ring G, (∀ j, K j (κ j)) → Rates i (fun x => w (.old κ x)) o a p d k t c s u e pd vd)
  close : ∀ κ : Ring G, (∀ j, K j (κ j)) → ∀ l v S last m, #S ≤ 256 → 48 + m.length ≤ 2 ^ 25 → w (.old κ (.close l v S last m)) ≤ s
  due : ∀ κ : Ring G, (∀ j, K j (κ j)) → ∀ v S x, #S ≤ 256 → w (.old κ (.due v S x)) ≤ u
  (cts : ∀ x, w (.cts x) ≤ y) (send : ∀ x τ j, w (.send x τ j) ≤ z) (flow : ∀ j h r b R, K j h → w (.flow j h r b R) ≤ f) (wide : ∀ x v, w (.wide x v) ≤ d)
  (context : ∀ x ρ ρ', w (.context x ρ ρ') ≤ a) (cohort : ∀ x ρ, w (.cohort x ρ) ≤ a)
def price (G : Setup) (o a p d k t c s u e y z f pd vd : ℕ) : ℕ := rate G o a p d k t c s u e pd vd + y + 256 * z + (G.n * (2 * f) - (2 * (G.n * p) + 2 * (G.n * k)))
/-- The process is fit, and in a batch so are its phases of four rounds. -/
def Sized (i : Party G) (a : Proc G) : Prop := a.t.Ok ∧ Calmed a.memory ∧ (a.t matches .batch .. → Quick i a.t a.quick a.memory)
/-- The names that a process holds, or may form from the ciphertexts that it sent, meet K. -/
def Seat.Fit (K : Party G → Option (Handle G) → Prop) (i : Party G) (a : Seat G) : Prop := Sized i a.proc ∧ (∀ j, K j (a.ring j)) ∧
  ∀ j ∈ mates i a.proc.t, ∀ n c x, j ∈ G.corrupt ∨ c = a.sent j → K j (some (if i < j then (n, c, x) else (n, x, c)))
def Given.First : Given G → Prop
  | .layer x => (x matches .first ..) = true
  | .greet .. => True
/-- What a step keeps of a process. -/
def Stays (K : Party G → Option (Handle G) → Prop) (i : Party G) (a : Seat G) (x : Given G) (y : Result G) : Prop := ∀ z ∈ y, z.2.1.Fit K i ∧
  z.2.1.proc.t = a.proc.t ∧ ((x.First ∨ a.proc.memory ≠ {} ∧ ∀ i, z.2.1.proc.sown i = a.proc.sown i) ∨ z.2.1.proc.memory = {} ∧ z.1 = .nothing) ∧
    ∀ r ∈ z.2.2, ∀ j, K j (r.2.2 j)
variable {w : Wish G → ℕ} {K : Party G → Option (Handle G) → Prop} {o a p d k t c s u e y z f pd vd : ℕ} {i : Party G}
  (h : Prices i w K o a p d k t c s u e y z f pd vd) (hG : G.Ok) {W : Wire G} {b : Seat G}
theorem pay_wish (x : Wish G) {n} (h : w x ≤ n) : Pay w (wish x) n fun _ => True := .ask x id h fun _ => trivial
theorem pay_old {κ : Ring G} {q : Steps G α} {n P} (h : Pay (fun x => w (.old κ x)) q n P) : Pay w (old κ q) n P := h.via fun x => pay_wish _ le_rfl
theorem pay_one {κ : Ring G} (x : Want G) {n} (h : w (.old κ x) ≤ n) : Pay w (old κ (want x)) n fun _ => True := pay_old (pay_want x h)
include hG in
theorem everyone_le {τ : Task G} (ht : τ.Ok) : #(everyone τ) ≤ 256 := by
  have : #τ.receivers ≤ 128 := by cases τ; exacts [Nat.zero_le _, Nat.zero_le _, Packed.card_on_le hG _]
  exact (card_union_le ..).trans (by have := parties_le hG ht; omega)
theorem tagging_sub (τ : Task G) (n) : tagging τ n ⊆ everyone τ := by
  unfold tagging; split
  · split_ifs; exacts [subset_union_right, Subset.refl _]
  · exact (taggers_sub ..).trans subset_union_left
theorem mates_sub (τ : Task G) : mates i τ ⊆ everyone τ := by
  unfold mates; split
  exacts [empty_subset _, (erase_subset ..).trans subset_union_left, by split_ifs; exacts [erase_subset .., subset_union_right]]
include hG in
theorem tagging_le {τ : Task G} (ht : τ.Ok) (n) : #(tagging τ n) ≤ 256 := (card_le_card (tagging_sub τ n)).trans (everyone_le hG ht)
include h in
theorem pay_needs (hb : ∀ j, K j (b.ring j)) (v) (x : Need G) : Pay w (b.needs i W v x) (Need.w o f 0 c x) fun _ => True := by
  cases x with
  | ora z => exact pay_one _ ((h.old _ hb).ora z)
  | stream => exact pay_wish _ (h.flow _ _ _ _ _ (hb _))
  | tag => exact .ret trivial
  | check => exact pay_one _ ((h.old _ hb).check ..)
include h in
theorem pay_tags (hb : ∀ j, K j (b.ring j)) (g v m) : Pay w (b.tags i W g v m) (G.n * t) fun _ => True := by
  unfold Seat.tags; split_ifs
  exacts [.each fun _ => pay_one _ ((h.old _ hb).tag ..), .ret trivial]
include h in
theorem pay_read (hb : ∀ j, K j (b.ring j)) (x) : Pay w (b.reads i W x) a fun _ => True := by
  unfold Seat.reads; dsimp only
  exact pay_ite (fun _ => Pay.map _ (pay_old (pay_reads (h.old _ hb) x))) fun _ => .ret trivial
include h in
theorem pay_context (τ parts) : Pay w (contextOf τ parts) a fun _ => True := by
  unfold contextOf; exact pay_ite (fun _ => Pay.map _ (pay_wish _ (h.context ..))) fun _ => .ret trivial
include h hG in
theorem pay_seat (hb : b.Fit K i) (armed x) : Pay w (b.take i W armed x) (price G o a p d k t c s u e y z f pd vd) (Stays K i b x) := by
  have no {n} : Pay w (pure none : Acts G _) n (Stays K i b x) := .ret fun _ u => by cases u
  have r := h.old _ hb.2.1
  have rr : rate G o a p d k t c s u e pd vd = 1024 * o + 3 * a + (2 * (G.n * p) + 192 * p) + 2 * d + (2 * (G.n * k) + 128 * k) + G.n * t + G.n * c + s + u + 128 * e + pd + vd := by
    unfold rate; ring
  unfold price
  cases x with
  | greet nonces cts list own =>
    rw [Seat.take]; split_ifs with kr
    swap; · exact no
    refine Pay.up (n := y + (a + (a + (a + (G.n * (2 * f) + G.n * 0 + 0))))) (Pay.bind (pay_wish _ (h.cts _)) fun _ _ => ?_) (by omega)
    beta_reduce; split
    · exact .ret fun _ m => by cases m; exact ⟨hb, rfl, .inl (.inl trivial), nofun⟩
    have ring (x : Made) (j) : K j (let z := W.sealed (listing b.proc.t b.about j) j (b.sent j); let n : Made := { x with own := z.2 }
        if j ∈ mates i b.proc.t then some (if i < j then (n, z.1, cts j) else (n, cts j, z.1)) else b.ring j) := by
      dsimp only
      by_cases v : j ∈ mates i b.proc.t
      exacts [by rw [if_pos v]; exact hb.2.2 j v _ _ _ ((Classical.em _).imp_right fun c => by rw [Wire.sealed, if_neg c]), by rw [if_neg v]; exact hb.2.1 j]
    exact Pay.bind (pay_one _ (r.hash _)) fun _ _ => Pay.bind (pay_one _ (r.hash _)) fun _ _ => Pay.bind (pay_context h ..) fun _ _ =>
      Pay.bind (pay_dealt.via (pay_needs h (by exact ring _) _)) fun q hq => .ret fun _ m => by
        cases m; exact ⟨⟨⟨hb.1.1, hq.1, fun v => absurd v kr.2.2.1⟩, ring _, hb.2.2⟩, rfl, .inl (.inl trivial), nofun⟩
  | layer x =>
    unfold Seat.take; dsimp only
    refine pay_ite (fun bt => ?_) fun kr => ?_
    · refine Pay.map _ ((pay_old (pay_take r hG ⟨hb.1.1, hb.1.2.1, hb.1.2.2 bt⟩ armed x)).mono (by omega) fun q hq _ m => ?_)
      obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
      obtain ⟨v₁, v₂, v₃⟩ := hq q rfl
      exact ⟨⟨⟨v₁.1, v₁.2.1, fun _ => v₁.2.2⟩, hb.2.1, by simpa only [v₂] using hb.2.2⟩, v₂, v₃.imp_left (Or.imp_left fun n => by cases x <;> exact n), nofun⟩
    split
    rotate_left
    · refine pay_ite (fun _ => .ret fun _ m => ?_) fun _ => no
      cases m
      by_cases v : b.proc.memory = {}
      exacts [⟨hb, rfl, .inr ⟨v, rfl⟩, nofun⟩, ⟨hb, rfl, .inl (.inr ⟨v, fun _ => rfl⟩), nofun⟩]
    · exact no
    rename_i q handed tags sum list own
    split_ifs with v
    swap; · exact no
    have busy : b.proc.memory ≠ {} := fun e => by simp [Proc.waits, e] at v
    have drop {n} : Pay w b.drop n (Stays K i b (.layer (.reply q handed tags sum list own))) := .ret fun _ m => by cases m; exact ⟨hb, rfl, .inl (.inr ⟨busy, fun _ => rfl⟩), nofun⟩
    refine Pay.up (n := a + (u + (a + (d + (G.n * c + (1024 * o + G.n * 0) + (G.n * t + (s + 0))))))) (Pay.bind (pay_one _ (r.hash _)) fun _ _ => ?_) (by omega)
    refine pay_ite (fun _ => drop) fun _ => ?_
    have rest (x : Bool) : Pay w (if ¬ x = true then b.drop else do
        let th ← old b.ring (want (.hash (.view b.proc.th q { list with of := only (tagging b.proc.t b.proc.depth) list })))
        let v ← if b.proc.t matches .keygen _ ∧ commits b.proc.memory then wish (.wide b.proc.source th) else pure 0
        let y ← (replied i b.proc.t b.proc.memory b.share b.proc.rid v q handed tags).via (b.needs i W b.proc.th)
        let p := { b.proc with th := th, past := q :: b.proc.past, memory := y.2.1 }
        let .sent m := y.1.1 | b.ends y.2.1
        let last := Departs i p.t ∧ p.depth = 5
        let z ← old b.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) m 0 (← b.tags i W (faceOf p.memory 0) th m))))
        pure (some (.sealed z, { b with proc := { p with live := ¬ last } },
          y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then b.ring j else none, ∅⟩))))
        (a + (d + (G.n * c + (1024 * o + G.n * 0) + (G.n * t + (s + 0))))) (Stays K i b (.layer (.reply q handed tags sum list own))) := by
      refine pay_ite (fun _ => drop) fun _ => Pay.bind (pay_one _ (r.hash _)) fun th _ => ?_
      have tail (v : Vals) : Pay w (do
          let y ← (replied i b.proc.t b.proc.memory b.share b.proc.rid v q handed tags).via (b.needs i W b.proc.th)
          let p := { b.proc with th := th, past := q :: b.proc.past, memory := y.2.1 }
          let .sent m := y.1.1 | b.ends y.2.1
          let last := Departs i p.t ∧ p.depth = 5
          let z ← old b.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) m 0 (← b.tags i W (faceOf p.memory 0) th m))))
          pure (some (.sealed z, { b with proc := { p with live := ¬ last } },
            y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then b.ring j else none, ∅⟩))))
          (G.n * c + (1024 * o + G.n * 0) + (G.n * t + (s + 0))) (Stays K i b (.layer (.reply q handed tags sum list own))) := by
        refine Pay.bind ((pay_replied hb.1.2.1 ..).via (pay_needs h hb.2.1 _)) fun y hy => ?_
        dsimp only; split
        swap; · exact .ret fun _ m => by cases m; exact ⟨hb, rfl, .inl (.inr ⟨busy, fun _ => rfl⟩), nofun⟩
        refine Pay.bind (pay_tags h hb.2.1 ..) fun _ _ => Pay.bind (pay_one _ (h.close _ hb.2.1 _ _ _ _ _ (tagging_le hG hb.1.1 _) ?_)) fun _ _ => .ret fun _ m => ?_
        · rw [Proc.bytes, List.length_ofFn]; exact W.fits ..
        cases m
        refine ⟨⟨⟨hb.1.1, hy, fun v => absurd v kr⟩, hb.2⟩, rfl, .inl (.inr ⟨busy, fun _ => rfl⟩), fun x m j => ?_⟩
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 m
        dsimp only; split_ifs
        exacts [hb.2.1 j, h.blank j]
      exact pay_ite (fun _ => Pay.bind (pay_wish _ (h.wide ..)) fun v _ => tail v) fun _ => Pay.bind (P := fun _ => True) (.ret trivial) fun v _ => tail v
    refine pay_ite (fun _ => ?_) fun _ => ?_
    · exact Pay.bind (P := fun _ => True) (.ret trivial) fun x _ => rest x
    · refine Pay.bind (P := fun _ => True) ?_ fun x _ => rest x
      cases sum
      exacts [.ret trivial, pay_one _ (h.due _ hb.2.1 _ _ _ (tagging_le hG hb.1.1 _))]
def Desk.Fit (K : Party G → Option (Handle G) → Prop) (i : Party G) (q : Desk G) : Prop :=
  (∀ p, ∀ a ∈ q.procs p, a.Fit K i) ∧ ∀ r ∈ q.named, ∀ j, K j (r.2.2.2 j)
/-- Each process is new, a copy, unchanged, or the result of this input. -/
def Desk.After (q : Desk G) (x : Command (types G Unit) ⊕ Order G) (q' : Desk G) : Prop := ∀ p, ∀ a' ∈ q'.procs p,
  a'.proc.memory = {} ∨ (∃ r, q.procs r = some a') ∧ (∀ z, x = .inr (.give p z) → q.procs p = some a') ∨
    ∃ z a, x = .inr (.give p z) ∧ q.procs p = some a ∧ (z.First ∨ a.proc.memory ≠ {} ∧ ∀ i, a'.proc.sown i = a.proc.sown i)
theorem Desk.Fit.holds {q : Desk G} (hq : q.Fit K i) (blank : ∀ j, K j none) {τ parts x} (v : q.holds i W τ parts = some x) (j) : K j (x.2 j) := by
  obtain ⟨y, -, v⟩ := Option.bind_eq_some_iff.1 v
  split_ifs at v <;> split at v
  · obtain ⟨r, e, v⟩ := Option.bind_eq_some_iff.1 v
    split_ifs at v; cases v; exact hq.2 _ (pair_mem e) j
  all_goals cases v; exact blank j
theorem placed_le (τ : Task G) (S : Finset (Party G)) : (placed τ S).length ≤ #S := by
  rw [placed, List.length_append, length_sort, length_sort, card_sdiff_add_card_inter]
theorem mem_placed {τ : Task G} {S : Finset (Party G)} {j} : j ∈ placed τ S ↔ j ∈ S := by
  simp only [placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto
include h in
theorem pay_admits (τ about parts) : Pay w (admits τ about parts) (a + a) fun _ => True := by
  unfold admits
  exact Pay.bind (pay_wish _ (h.cohort ..)) fun _ _ => Pay.bind (m := 0) (pay_wish _ (h.cohort ..)) fun _ _ => .ret trivial
theorem Desk.Fit.put {q : Desk G} (hq : q.Fit K i) (p) {x : Option (Seat G)} (hx : ∀ a ∈ x, a.Fit K i) {l : List (Bytes × Record G)} (hl : ∀ r ∈ l, ∀ j, K j (r.2.2.2 j)) :
    Desk.Fit K i { q with named := q.named ++ l, procs := update q.procs p x } :=
  ⟨fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hx a m
    · simp only [update_of_ne e] at m; exact hq.1 p' a m, fun r m => (List.mem_append.1 m).elim (hq.2 r) (hl r)⟩
theorem Desk.Fit.erase {q : Desk G} (hq : q.Fit K i) (p) : (q.erase p).Fit K i := by
  simpa [Desk.erase] using hq.put p (x := (q.procs p).map ({ · with proc.live := false })) (l := []) (fun a m => by
    obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact hq.1 p b e) nofun
/-- What the step of a desk gives. A start is fit if K holds of the names on each ciphertext. -/
def Stepped (K : Party G → Option (Handle G) → Prop) (i : Party G) (q : Desk G) (x : Command (types G Unit) ⊕ Order G) (r : Said G × Desk G) : Prop :=
  (((∀ p τ s l n, x ≠ .inr (.start p τ s l n)) ∨ ∀ j h, K j h) → r.2.Fit K i) ∧ q.After x r.2 ∧ (∀ key ∈ r.1.stored, True) ∧
    ∀ p z, x = .inr (.give p z) → r.1.word = .nothing ∨ ∃ a a', q.procs p = some a ∧ r.2.procs p = some a' ∧
      (z.First ∨ a.proc.memory ≠ {} ∧ ∀ i, a'.proc.sown i = a.proc.sown i)
include h hG in
theorem pay_desk {q : Desk G} (hq : q.Fit K i) (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) : Pay w (q.step i W x) (price G o a p d k t c s u e y z f pd vd) (Stepped K i q x) := by
  have same {x : Command (types G Unit) ⊕ Order G} : q.After x q := fun p a m => .inr (.inl ⟨⟨p, m⟩, fun _ _ => m⟩)
  have put {x : Command (types G Unit) ⊕ Order G} {p v l} (hy : ∀ a' ∈ v, a'.proc.memory = {} ∨ (∃ r, q.procs r = some a') ∧ (∀ z, x = .inr (.give p z) → q.procs p = some a') ∨
      ∃ z a, x = .inr (.give p z) ∧ q.procs p = some a ∧ (z.First ∨ a.proc.memory ≠ {} ∧ ∀ i, a'.proc.sown i = a.proc.sown i)) :
      q.After x { q with named := l, procs := update q.procs p v } := fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hy a m
    · simp only [update_of_ne e] at m; exact same p' a m
  have idle {x n} : Pay w (pure ({}, q) : Acts G _) n (Stepped K i q x) := .ret ⟨fun _ => hq, same, fun _ _ => trivial, fun _ _ _ => .inl rfl⟩
  rcases x with x | ⟨p', τ, v, parts, about⟩ | ⟨p', p''⟩ | ⟨p', v⟩ | ⟨p', v⟩
  · cases x <;> first | exact idle | exact .ret ⟨fun _ => hq, same, fun _ _ => trivial, nofun⟩
  · unfold Desk.step; dsimp only; split
    swap; · exact idle
    rename_i x hx
    refine pay_ite (fun m => ?_) fun _ => idle
    refine Pay.up (n := a + a + (d + (256 * z + 0))) (Pay.bind (pay_admits h ..) fun _ _ => pay_ite (fun _ => idle) fun _ =>
      Pay.bind (pay_wish _ ((h.old _ (hq.holds h.blank hx)).nonce _)) fun _ _ =>
      Pay.bind (.mapM' _ ((placed_le ..).trans ((card_le_card (mates_sub τ)).trans (everyone_le hG m.2.1))) fun _ _ => pay_wish _ (h.send ..)) fun _ _ =>
      .ret ⟨fun all => ?_, put fun a n => by cases n; exact .inl rfl, fun _ _ => trivial, nofun⟩) (by unfold price rate; omega)
    have all := all.resolve_left fun n => n _ _ _ _ _ rfl
    simpa using hq.put p' (l := []) (fun a n => by cases n; exact ⟨⟨m.2.1, nofun, fun v => ⟨v, nofun⟩⟩, fun _ => all .., fun _ _ _ _ _ _ => all ..⟩) nofun
  · rw [Desk.step]; refine .ret ?_; split_ifs
    exacts [⟨fun _ => by simpa using hq.put p'' (l := []) (hq.1 p') nofun, put fun a m => .inr (.inl ⟨⟨_, m⟩, nofun⟩), fun _ _ => trivial, nofun⟩,
      ⟨fun _ => hq, same, fun _ _ => trivial, nofun⟩]
  · rw [Desk.step, Desk.give]; split
    swap; · exact idle
    rename_i b e
    refine Pay.bind (m := 0) (pay_seat h hG (hq.1 _ _ e) ..) fun r hr => ?_
    rcases r with _ | ⟨r, b', x⟩
    · exact idle
    obtain ⟨v₁, -, v₃, v₄⟩ := hr _ rfl
    have kept (r) (m : r ∈ (x.map (List.ofFn b'.proc.th, ·)).toList) (j) : K j (r.2.2.2 j) := by
      obtain ⟨r', m', rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); exact v₄ r' m' j
    obtain v₃ | v₃ := v₃
    · exact .ret ⟨fun _ => hq.put p' (fun a m => by cases m; exact v₁) kept, put fun a m => by cases m; exact .inr (.inr ⟨v, b, rfl, e, v₃⟩),
        fun _ _ => trivial, fun _ _ m => by cases m; exact .inr ⟨b, _, e, update_self .., v₃⟩⟩
    · exact .ret ⟨fun _ => hq.put p' (fun a m => by cases m; exact v₁) kept, put fun a m => by cases m; exact .inl v₃.1, fun _ _ => trivial, fun _ _ _ => .inl v₃.2⟩
  · exact (nf _ _ rfl).elim
include h hG in
theorem pay_desk_fit {q : Desk G} (hq : q.Fit K i) (x) : Pay w (q.step i W x) (price G o a p d k t c s u e y z f pd vd + a) fun r =>
    ((∀ p τ s l n, x ≠ .inr (.start p τ s l n)) ∨ ∀ j h, K j h) → r.2.Fit K i := by
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · exact (pay_desk h hG hq x nf).mono (Nat.le_add_right ..) fun _ hy => hy.1
  simp only [not_forall, not_not] at nf
  obtain ⟨p', v, rfl⟩ := nf
  rw [Desk.step]
  refine Pay.up (n := a + (price G o a p d k t c s u e y z f pd vd + 0)) (Pay.bind (P := fun _ => True) ?_ fun x _ =>
    Pay.bind (pay_desk (W := W) (i := i) h hG hq (.inr (.give p' x)) nofun) fun _ hy => .ret fun _ => by
      dsimp only; split_ifs; exacts [(hy.1 (.inl nofun)).erase _, hy.1 (.inl nofun)]) (by omega)
  cases e : q.procs p'
  exacts [.ret trivial, pay_read h (hq.1 _ _ e).2.1 v]
end MoulinHelped.Sealed.OnBytes.ChosenMoves
