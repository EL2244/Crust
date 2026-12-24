import MoulinMajority.Sealed.Adaptive.Keys.Proof.Plan
import MoulinMajority.Sealed.Adaptive.Proof.CountsGains
/-! # The calls of one step of a machine, with key runs -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

theorem pay_ite {Q : Type} {R : Q → Type} {w : Q → ℕ} {c : Prop} [Decidable c] {p q : Prog Q R α} {n P} (h₁ : c → Pay w p n P) (h₂ : ¬ c → Pay w q n P) :
    Pay w (if c then p else q) n P := by split_ifs with v; exacts [h₁ v, h₂ v]
theorem pay_less {Q : Type} {R : Q → Type} {w w' : Q → ℕ} {p : Prog Q R α} {n P} (h : Pay w p n P) (l : ∀ x, w' x ≤ w x) : Pay w' p n P := by
  induction p generalizing n with
  | ret => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨(l x).trans h.1, fun r => (ih r (h.2 r)).up (Nat.sub_le_sub_left (l x) _)⟩
theorem pay_each {Q : Type} {R : Q → Type} {w : Q → ℕ} {k : ℕ} {f : Fin k → Prog Q R α} {n : Fin k → ℕ} (h : ∀ j, Pay w (f j) (n j) fun _ => True) :
    Pay w (each k f) (∑ j, n j) fun _ => True := by
  induction k with
  | zero => trivial
  | succ k ih => exact ((h 0).bind fun _ _ => (ih fun j => h j.succ).bind (m := 0) fun _ _ => .ret trivial).up (by simp [Fin.sum_univ_succ])
theorem sum_flat (c : ℕ) : ∑ _j : Party G, c = G.n * c := by simp
/-- Weights with a bound for the streams toward each party. -/
def toward (o : ℕ) (f : Party G → ℕ) (t c : ℕ) : Need G → ℕ | .stream _ j _ => f j | x => Need.w o 0 t c x
theorem toward_le (o : ℕ) (f : Party G → ℕ) (t c : ℕ) (x) : toward o f t c x ≤ Need.w o (∑ j, f j) t c x := by
  cases x <;> first | exact le_rfl | exact single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ _)
/-! ## The inner steps of a key run -/
section
variable {o s t c : ℕ} {i : Party G} {τ : Task G} {m : Memory G}
theorem pay_asking (own : OutputShares) (p : PostCommit G β) : ∀ n, Fine p n (fun _ _ => True) → Pay (fun _ => 1) (asking own p) n fun q =>
    match q.1 with | .send _ k => ∀ r l, Adaptive.Tame (k r l) | _ => True := by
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
theorem pay_onward (h : Calmed m) (a : Phase G) {p} (hp : Adaptive.Tame p) (e : a.wait = none) :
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
theorem pay_dealt {f : Party G → ℕ} : Pay (toward o f t c) (dealt i τ) (2 * ∑ j, f j + G.n * t) fun y => Calmed y.2 ∧ y.2 ≠ {} := by
  rw [mul_sum]
  refine Pay.bind (pay_each fun j => ?_) fun _ _ => Pay.bind (m := 0) (pay_less (pay_send ..) (toward_le _ _ _ _)) fun _ _ => .ret ⟨nofun, nofun⟩
  refine Pay.up (n := f j + (f j + 0)) ?_ (by omega)
  exact Pay.bind (P := fun _ => True) (.ask (Need.stream _ j true) id le_rfl fun _ => trivial) fun _ _ => Pay.bind (P := fun _ => True)
    (.ask (Need.stream _ j false) id le_rfl fun _ => trivial) fun _ _ => .ret trivial
theorem pay_replied (h : Calmed m) (share rid w r handed tags) :
    Pay (Need.w o s t c) (replied i τ m share rid w r handed tags) (G.n * c + (1024 * o + G.n * t)) fun y => Calmed y.2.1 := by
  let _ : Bad := ⟨fun _ => False⟩
  unfold replied; split
  · rename_i a _ e
    refine Pay.bind (pay_hear ..) fun y u => ?_
    rcases y with _ | y | p
    exacts [.ret h, .ret h, by obtain ⟨κ, w, l', rfl⟩ := u _ rfl; exact pay_onward h _ (h _ _ e _ w _ _) rfl]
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
/-- A condition on the names that a process holds (true), and on those that it may form from the ciphertexts that it sent (false). -/
abbrev Known (G : Setup) := Bool → Party G → Option (Handle G) → Prop
abbrev anyName (G : Setup) : Known G := fun _ _ _ => True
/-- Bounds on the weight of each kind of call, for names of keys that meet K. Under L all names do, and ciphertexts are bounded too. -/
structure Prices (w : Wish G → ℕ) (K : Known G) (L : Prop) (o a p d k t c s u e y z : ℕ) (f : Party G → ℕ) : Prop where
  (blank : ∀ j, K true j none) (old : ∀ κ : Ring G, (∀ j, K true j (κ j)) → Rates (fun x => w (.old κ x)) o a p d k t c s u e)
  close : ∀ κ : Ring G, (∀ j, K true j (κ j)) → ∀ l v S last m, #S ≤ 256 → 48 + m.length ≤ 2 ^ 25 → w (.old κ (.close l v S last m)) ≤ s
  due : ∀ κ : Ring G, (∀ j, K true j (κ j)) → ∀ v S x, #S ≤ 256 → w (.old κ (.due v S x)) ≤ u
  (cts : ∀ x, w (.cts x) ≤ y) (send : L → ∀ x τ j, w (.send x τ j) ≤ z) (flow : ∀ j h r b, K true j h → w (.flow j h r b) ≤ f j) (wide : ∀ x v, w (.wide x v) ≤ d)
  all : L → ∀ b j h, K b j h
/-- The weight of one step, where f bounds the sum of the weights of streams over all parties. -/
def price (G : Setup) (o a p d k t c s u e y z f : ℕ) : ℕ := rate G o a p d k t c s u e + y + 256 * z + (2 * f - (2 * (G.n * p) + 2 * (G.n * k)))
/-- The names that a process holds, or may form from the ciphertexts that it sent, meet K. -/
def Seat.Fit (K : Known G) (i : Party G) (a : Seat G) : Prop := a.proc.Fit ∧ (∀ j, K true j (a.ring j)) ∧
  ∀ j ∈ mates i a.proc.t, ∀ x, K false j (some (if i < j then (a.proc.t, a.sent j, x) else (a.proc.t, x, a.sent j)))
def Given.First : Given G → Prop
  | .layer x => (x matches .first ..) = true
  | .greet .. => True
/-- What a step keeps of a process. -/
def Stays (K : Known G) (i : Party G) (a : Seat G) (x : Given G) (y : Result G) : Prop := ∀ z ∈ y, z.2.1.Fit K i ∧
  z.2.1.proc.t = a.proc.t ∧ (x.First ∨ a.proc.memory ≠ {} ∧ ∀ i, z.2.1.proc.sown i = a.proc.sown i) ∧ ∀ r ∈ z.2.2, ∀ j, K true j (r.2.2 j)
variable {w : Wish G → ℕ} {K : Known G} {L : Prop} {o a p d k t c s u e y z : ℕ} {f : Party G → ℕ} (h : Prices w K L o a p d k t c s u e y z f) (hG : G.Fit)
  {W : Gear G} {i : Party G} {b : Seat G}
theorem pay_wish (x : Wish G) {n} (h : w x ≤ n) : Pay w (wish x) n fun _ => True := .ask x id h fun _ => trivial
theorem pay_old {κ : Ring G} {q : Steps G α} {n P} (h : Pay (fun x => w (.old κ x)) q n P) : Pay w (old κ q) n P := h.via fun _ => pay_wish _ le_rfl
theorem pay_one {κ : Ring G} (x : Want G) {n} (h : w (.old κ x) ≤ n) : Pay w (old κ (want x)) n fun _ => True := pay_old (pay_want x h)
include hG in
theorem everyone_le {τ : Task G} (ht : τ.Ok) : #(everyone τ) ≤ 256 := by
  have : #τ.receivers ≤ 128 := by cases τ; exacts [Nat.zero_le _, Nat.zero_le _, @Packed.card_on_le (Bad.of (G := G) ∅) G hG _]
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
theorem pay_needs (hb : ∀ j, K true j (b.ring j)) (v v') (x : Need G) : Pay w (b.needs i v v' x) (toward o f t c x) fun _ => True := by
  cases x with
  | ora z => exact pay_one _ ((h.old _ hb).ora z)
  | stream => exact pay_wish _ (h.flow _ _ _ _ (hb _))
  | tag => exact pay_one _ ((h.old _ hb).tag ..)
  | check => exact pay_one _ ((h.old _ hb).check ..)
include h hG in
theorem pay_seat (hb : b.Fit K i) (armed x) (easy : ¬ x matches .greet .. ∨ L) : Pay w (b.take W i armed x) (price G o a p d k t c s u e y z (∑ j, f j)) (Stays K i b x) := by
  have no {n} : Pay w (pure none : Acts G _) n (Stays K i b x) := .ret fun _ u => by cases u
  have r := h.old _ hb.2.1
  have rr : rate G o a p d k t c s u e = 1024 * o + 3 * a + (2 * (G.n * p) + 192 * p) + 2 * d + (2 * (G.n * k) + 128 * k) + G.n * t + G.n * c + s + u + 128 * e := by
    unfold rate; ring
  unfold price
  cases x with
  | greet nonces cts list =>
    rw [Seat.take]; split_ifs
    swap; · exact no
    refine Pay.up (n := y + (a + (a + (2 * ∑ j, f j + G.n * t + 0)))) (Pay.bind (pay_wish _ (h.cts _)) fun _ _ => ?_) (by omega)
    split
    · exact .ret fun _ m => by cases m; exact ⟨hb, rfl, .inl trivial, nofun⟩
    have ring (j) : K true j (if j ∈ mates i b.proc.t then some (if i < j then (b.proc.t, b.sent j, cts j) else (b.proc.t, cts j, b.sent j)) else b.ring j) :=
      h.all (easy.resolve_left fun n => n rfl) ..
    exact Pay.bind (pay_one _ (r.hash _)) fun _ _ => Pay.bind (pay_one _ (r.hash _)) fun _ _ =>
      Pay.bind (pay_dealt.via (pay_needs h (by exact ring) _ _)) fun q hq => .ret fun _ m => by cases m; exact ⟨⟨⟨hb.1.1, hq.1⟩, ring, hb.2.2⟩, rfl, .inl trivial, nofun⟩
  | layer x =>
    unfold Seat.take; dsimp only
    refine pay_ite (fun _ => ?_) fun _ => ?_
    · refine Pay.map _ ((pay_old (pay_take r hG hb.1 armed x)).mono (by omega) fun q hq _ m => ?_)
      obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
      obtain ⟨v₁, v₂, v₃⟩ := hq q rfl
      exact ⟨⟨v₁, hb.2.1, by simpa only [v₂] using hb.2.2⟩, v₂, v₃.imp_left fun n => by cases x <;> exact n, nofun⟩
    split
    swap; · exact no
    rename_i q handed tags sum list
    split_ifs with v
    swap; · exact no
    have busy : b.proc.memory ≠ {} := fun e => by simp [Proc.waits, e] at v
    have drop {n} : Pay w b.drop n (Stays K i b (.layer (.reply q handed tags sum list))) := .ret fun _ m => by cases m; exact ⟨hb, rfl, .inr ⟨busy, fun _ => rfl⟩, nofun⟩
    refine Pay.up (n := a + (u + (a + (d + (G.n * c + (1024 * o + G.n * t) + (s + 0)))))) (Pay.bind (pay_one _ (r.hash _)) fun _ _ => ?_) (by omega)
    refine pay_ite (fun _ => drop) fun _ => ?_
    have rest (x : Bool) : Pay w (if ¬ x = true then b.drop else do
        let th ← old b.ring (want (.hash (.view b.proc.th q (only (tagging b.proc.t b.proc.depth) list))))
        let v ← if b.proc.t matches .keygen _ ∧ commits b.proc.memory then wish (.wide b.proc.source th) else pure 0
        let y ← (replied i b.proc.t b.proc.memory b.share b.proc.rid v q handed tags).via (b.needs i b.proc.th th)
        let p := { b.proc with th := th, past := q :: b.proc.past, memory := y.2.1 }
        let .sent m := y.1.1 | b.drop
        let last := p.t matches .reshare .. ∧ i ∉ p.t.receivers ∧ p.depth = 5
        let z ← old b.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) m 0 y.1.2)))
        pure (some (.sealed z, { b with proc := { p with live := ¬ last } },
          y.2.2.map fun x => (x.1, x.2, fun j => if j ∈ G.members x.1.committee then b.ring j else none))))
        (a + (d + (G.n * c + (1024 * o + G.n * t) + (s + 0)))) (Stays K i b (.layer (.reply q handed tags sum list))) := by
      refine pay_ite (fun _ => drop) fun _ => Pay.bind (pay_one _ (r.hash _)) fun th _ => ?_
      have tail (v : Vals) : Pay w (do
          let y ← (replied i b.proc.t b.proc.memory b.share b.proc.rid v q handed tags).via (b.needs i b.proc.th th)
          let p := { b.proc with th := th, past := q :: b.proc.past, memory := y.2.1 }
          let .sent m := y.1.1 | b.drop
          let last := p.t matches .reshare .. ∧ i ∉ p.t.receivers ∧ p.depth = 5
          let z ← old b.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) m 0 y.1.2)))
          pure (some (.sealed z, { b with proc := { p with live := ¬ last } },
            y.2.2.map fun x => (x.1, x.2, fun j => if j ∈ G.members x.1.committee then b.ring j else none))))
          (G.n * c + (1024 * o + G.n * t) + (s + 0)) (Stays K i b (.layer (.reply q handed tags sum list))) := by
        refine Pay.bind ((pay_less (pay_replied hb.1.2 ..) (toward_le _ _ _ _)).via (pay_needs h hb.2.1 _ _)) fun y hy => ?_
        dsimp only; split
        swap; · exact drop
        refine Pay.bind (pay_one _ (h.close _ hb.2.1 _ _ _ _ _ (tagging_le hG hb.1.1 _) ?_)) fun _ _ => .ret fun _ m => ?_
        · rw [Proc.bytes, List.length_ofFn]; exact W.fits ..
        cases m
        refine ⟨⟨⟨hb.1.1, hy⟩, hb.2⟩, rfl, .inr ⟨busy, fun _ => rfl⟩, fun x m j => ?_⟩
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 m
        dsimp only; split_ifs
        exacts [hb.2.1 j, h.blank j]
      exact pay_ite (fun _ => Pay.bind (pay_wish _ (h.wide ..)) fun v _ => tail v) fun _ => Pay.bind (P := fun _ => True) (.ret trivial) fun v _ => tail v
    refine pay_ite (fun _ => ?_) fun _ => ?_
    · exact Pay.bind (P := fun _ => True) (.ret trivial) fun x _ => rest x
    · refine Pay.bind (P := fun _ => True) ?_ fun x _ => rest x
      cases sum
      exacts [.ret trivial, pay_one _ (h.due _ hb.2.1 _ _ _ (tagging_le hG hb.1.1 _))]
def Desk.Fit (K : Known G) (i : Party G) (q : Desk G) : Prop :=
  (∀ p, ∀ a ∈ q.procs p, a.Fit K i) ∧ ∀ r ∈ q.records, ∀ j, K true j (r.2.2 j)
/-- Each process is new, a copy, unchanged, or the result of this input. -/
def Desk.After (q : Desk G) (x : Command (types G Unit) ⊕ Order G) (q' : Desk G) : Prop := ∀ p, ∀ a' ∈ q'.procs p,
  a'.proc.memory = {} ∨ (∃ r, q.procs r = some a') ∧ (∀ z, x = .inr (.give p z) → q.procs p = some a') ∨
    ∃ z a, x = .inr (.give p z) ∧ q.procs p = some a ∧ (z.First ∨ a.proc.memory ≠ {} ∧ ∀ i, a'.proc.sown i = a.proc.sown i)
theorem Desk.Fit.holds {q : Desk G} (hq : q.Fit K i) (blank : ∀ j, K true j none) {τ x} (v : q.holds i τ = some x) (j) : K true j (x.2 j) := by
  unfold Desk.holds at v; split_ifs at v
  · cases e : keyIn τ <;> rw [e] at v
    · cases v; exact blank j
    · exact hq.2 _ (pair_mem v) j
  · cases v; exact blank j
theorem Desk.Fit.put {q : Desk G} (hq : q.Fit K i) (p) {x : Option (Seat G)} (hx : ∀ a ∈ x, a.Fit K i) {l} (hl : ∀ r ∈ l, ∀ j, K true j (r.2.2 j)) :
    Desk.Fit K i { q with records := q.records ++ l, procs := update q.procs p x } :=
  ⟨fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hx a m
    · simp only [update_of_ne e] at m; exact hq.1 p' a m, fun r m => (List.mem_append.1 m).elim (hq.2 r) (hl r)⟩
/-- The input makes no ciphertext and no name. -/
def Easy : Command (types G Unit) ⊕ Order G → Prop | .inr (.start ..) | .inr (.give _ (.greet ..)) => False | _ => True
/-- What the step of a desk gives. -/
def Stepped (K : Known G) (i : Party G) (q : Desk G) (x : Command (types G Unit) ⊕ Order G) (r : Said G × Desk G) : Prop :=
  r.2.Fit K i ∧ q.After x r.2 ∧
    ∀ p z, x = .inr (.give p z) → r.1.word = .nothing ∨ ∃ a a', q.procs p = some a ∧ r.2.procs p = some a' ∧
      (z.First ∨ a.proc.memory ≠ {} ∧ ∀ i, a'.proc.sown i = a.proc.sown i)
include h hG in
theorem pay_desk {q : Desk G} (hq : q.Fit K i) (x) (easy : Easy x ∨ L) : Pay w (q.step W i x) (price G o a p d k t c s u e y z (∑ j, f j)) (Stepped K i q x) := by
  have same {x : Command (types G Unit) ⊕ Order G} : q.After x q := fun p a m => .inr (.inl ⟨⟨p, m⟩, fun _ _ => m⟩)
  have put {x : Command (types G Unit) ⊕ Order G} {p v l} (hy : ∀ a' ∈ v, a'.proc.memory = {} ∨ (∃ r, q.procs r = some a') ∧ (∀ z, x = .inr (.give p z) → q.procs p = some a') ∨
      ∃ z a, x = .inr (.give p z) ∧ q.procs p = some a ∧ (z.First ∨ a.proc.memory ≠ {} ∧ ∀ i, a'.proc.sown i = a.proc.sown i)) :
      q.After x { q with records := l, procs := update q.procs p v } := fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hy a m
    · simp only [update_of_ne e] at m; exact same p' a m
  have idle {x n} : Pay w (pure ({}, q) : Acts G _) n (Stepped K i q x) := .ret ⟨hq, same, fun _ _ _ => .inl rfl⟩
  rcases x with x | ⟨p', τ, v⟩ | ⟨p', p''⟩ | ⟨p', v⟩
  · cases x <;> first | exact idle | exact .ret ⟨hq, same, nofun⟩
  · rw [Desk.step]; split
    swap; · exact idle
    rename_i x hx
    split_ifs with m
    swap; · exact idle
    have all := easy.resolve_left id
    refine Pay.up (n := d + (256 * z + 0)) (Pay.bind (pay_wish _ ((h.old _ (hq.holds h.blank hx)).nonce _)) fun _ _ =>
      Pay.bind (.mapM' _ (by rw [length_sort]; exact (card_le_card (mates_sub τ)).trans (everyone_le hG m.2.1)) fun _ _ => pay_wish _ (h.send all ..)) fun _ _ =>
      .ret ⟨?_, put fun a n => by cases n; exact .inl rfl, nofun⟩) (by unfold price rate; omega)
    simpa using hq.put p' (l := []) (fun a n => by cases n; exact ⟨⟨m.2.1, nofun⟩, fun _ => h.all all .., fun _ _ _ => h.all all ..⟩) nofun
  · rw [Desk.step]; refine .ret ?_; split_ifs
    exacts [⟨by simpa using hq.put p'' (l := []) (hq.1 p') nofun, put fun a m => .inr (.inl ⟨⟨_, m⟩, nofun⟩), nofun⟩, ⟨hq, same, nofun⟩]
  · rw [Desk.step]; split
    swap; · exact idle
    rename_i b e
    refine Pay.bind (m := 0) (pay_seat h hG (hq.1 _ _ e) _ _ (easy.imp_left fun n => by cases v <;> first | exact n.elim | nofun)) fun r hr => ?_
    rcases r with _ | ⟨r, b', x⟩
    · exact idle
    obtain ⟨v₁, -, v₃, v₄⟩ := hr _ rfl
    exact .ret ⟨hq.put p' (fun a m => by cases m; exact v₁) (fun r m => v₄ r (by simpa using m)), put fun a m => by cases m; exact .inr (.inr ⟨v, b, rfl, e, v₃⟩),
      fun _ _ m => by cases m; exact .inr ⟨b, _, e, update_self .., v₃⟩⟩
end MoulinMajority.Adaptive.Sealed.Keys
