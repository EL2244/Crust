import Gyre.Keyed.Witness.TypedCourier
import Gyre.Keyed.Witness.Follow
/-! # The honest members with typed inputs follow a true path of the engine's plan, on the real service -/
noncomputable section
namespace Gyre.Keyed.Typed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
open Gyre.Keyed.Witness (Plans Simple polysOf)
variable {p : Setup} {π : Primitives} {α β : Type} {g : (x : In p π) → x.Out} {z : Seeds p.N π} {enc : Use × Digest → Bytes}
  {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {keys : Public p.N π} {bk : Book p.N π}

theorem is_tags {S} (x : Proc p π) (sid y) : ∃ τ, Is S g z (tagsOn x sid y) bk τ :=
  ⟨_, .each (v := fun l => (x.keys l).map fun k => g (.tag (g (.tagKey k sid l x.party)) sid l x.party y)) fun l => by
    cases x.keys l; exacts [.pure _, (Is.ask _).bind ((Is.ask _).map _)]⟩
/-- Signatures from all honest parties. -/
def sigs (σ : π.sig.Sig) : Proofs p π := fun i => if i ∈ p.C then none else some (.inr σ)
theorem is_valid (all : ∀ vk m s, π.checks vk m s) (x : Proc p π) {b : Batch p π} (hC : ∀ l, (b.M l).isSome ↔ l ∉ p.C) (y σ) :
    Is False g z (valid enc x b y (sigs σ)) bk p.Cᶜ := by
  have := (Is.each (S := False) (g := g) (z := z) (b := bk) (v := fun i => i ∉ p.C) (f := fun i => match sigs σ i with
      | some (.inl a) => do (fun (t : Key) => a = t) <$> ask (.tag (← ask (.tagKey (x.out i) b.sid x.party i)) b.sid x.party i (y i))
      | some (.inr s) => checked enc i .statement (y i) (some s)
      | none => pure False) fun i => by
    by_cases hi : i ∈ p.C
    · simp only [sigs, hi, if_true, not_true]; exact .pure _
    · simp only [sigs, hi, if_false]
      refine (lawWith_call _ _ _).trans ?_
      simp [host, fixedly, service, serveWith, hi, all]).map fun v => univ.filter fun i => (b.M i).isSome ∧ v i
  refine (congrArg (Is False g z _ bk) (?_ : _ = p.Cᶜ)).mp this
  ext i; simp [hC]
/-- The statements that a member makes at its place. -/
def echoOf (g : (x : In p π) → x.Out) (l : Bool) (sid V : Digest) : Digest := g (.hash (.statement (if l then 3 else 1) sid V 0))
def showOf (g : (x : In p π) → x.Out) (l : Bool) (n : ℕ) (sid V : Digest) (v : List Fq) : Digest :=
  g (.hash (.statement (if l then 3 + n else 2) sid V (g (.hash (.body v)))))
/-- A live member with batch `b` and view `V`. -/
structure Live (s : State p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (V : Seen p) : Prop where
  (record : s.record.isSome) (at_ : s.procs[n]? = some x) (batch : x.batch = some b) (seen : x.seen = some V) (live : x.halted = false)
/-- The count of openings and of their attempts. -/
def load (s : State p π) : ℕ := (s.first.map (·.2.2.2 + 1)).sum
/-- The move changes process `n` to `y` and adds `w` to the disk and at most `c` to the load. -/
def Puts (s : State p π) (n : ℕ) (y : Proc p π) (w : List (Share p)) (c : ℕ) (t : State p π) : Prop :=
  t.record = s.record ∧ t.procs = s.procs.set n y ∧ t.disk = s.disk ++ w ∧ t.approved = s.approved ∧ load t ≤ load s + c
variable {s : State p π} {n : ℕ} {x : Proc p π} {b : Batch p π} {V : Seen p}
def after (g : (x : In p π) → x.Out) (x : Proc p π) (V : Seen p) (e : Event p) : Proc p π :=
  { x with seen := some ⟨V.D, V.rest ++ [e], g (.hash (.next V.V e))⟩ }
theorem step_sums (r : Live s n x b V) {v k l} (hp : place Γ H E x = (.sum v k, l)) (o : List Fq) (ho : o.length = v.length) :
    Sure False g z (drive enc mat Γ H E keys (.sums n o) s) bk fun y _ => Puts s n (after g x V (.sums o)) [] 0 y.2 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 r.record
  simp only [drive, Move.proc, hc, r.at_, r.batch, Option.elim_some, step, hp, r.live, r.seen, if_pos ho]
  exact (((Is.hash _).map _).map _).sure ⟨hc.symm, by simp only [after, r.batch, r.live], by simp, rfl, le_rfl⟩
theorem step_coin (r : Live s n x b V) {k l} (hp : place Γ H E x = (.coin k, l)) :
    Sure False g z (drive enc mat Γ H E keys (.coin n) s) bk fun y _ => Puts s n (after g x V (.coin (g (.coin V.V)))) [] 0 y.2 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 r.record
  simp only [drive, Move.proc, hc, r.at_, r.batch, Option.elim_some, step, hp, r.live, r.seen]
  exact ((Is.ask _).bind (((Is.hash _).map _).map _)).sure ⟨hc.symm, by simp only [after, r.batch, r.live], by simp, rfl, le_rfl⟩
theorem step_vouch (r : Live s n x b V) {k l} (hp : place Γ H E x = (.echo k, l)) :
    Sure False g z (drive enc mat Γ H E keys (.vouch n) s) bk fun y _ => Puts s n { x with said := echoOf g l b.sid V.V :: x.said } [] 0 y.2 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 r.record
  obtain ⟨τ, hτ⟩ := is_tags (S := False) (g := g) (z := z) (bk := bk) x b.sid (echoOf g l b.sid V.V)
  simp only [drive, Move.proc, hc, r.at_, r.batch, Option.elim_some, step, hp, r.live, r.seen]
  exact ((Is.hash _).bind (hτ.map _)).sure ⟨hc.symm, by simp only [echoOf, r.batch, r.live, r.seen], by simp, rfl, le_rfl⟩
theorem step_pass (all : ∀ vk m s, π.checks vk m s) (hC : ∀ l, (b.M l).isSome ↔ l ∉ p.C) (hT : p.T ≤ #p.Cᶜ) (r : Live s n x b V) {k l}
    (hp : place Γ H E x = (.echo k, l)) (σ) (hv : echoOf g l b.sid V.V ∈ x.said) :
    Sure False g z (drive enc mat Γ H E keys (.pass n (sigs σ)) s) bk fun y _ => Puts s n (after g x V .echoed) [] 0 y.2 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 r.record
  simp only [drive, Move.proc, hc, r.at_, r.batch, Option.elim_some, step, hp, r.live, r.seen]
  refine (Is.hash _).then ((is_valid all x hC _ σ).then ?_)
  rw [if_pos ⟨hv, hT.trans (card_le_card (subset_insert _ _))⟩]
  exact (((Is.hash _).map _).map _).sure ⟨hc.symm, by simp only [after, r.batch, r.live], by simp, rfl, le_rfl⟩
theorem step_release (r : Live s n x b V) {v note k l} (hp : place Γ H E x = (.show v note k, l)) :
    Sure False g z (drive enc mat Γ H E keys (.release n) s) bk fun y _ =>
      Puts s n { x with said := showOf g l (opens (x.plan Γ H E b V) V.rest) b.sid V.V v :: x.said } [] (note.length + 1) y.2 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 r.record
  obtain ⟨τ, hτ⟩ := is_tags (S := False) (g := g) (z := z) (bk := bk) x b.sid (showOf g l (opens (x.plan Γ H E b V) V.rest) b.sid V.V v)
  simp only [drive, Move.proc, hc, r.at_, r.batch, Option.elim_some, step, hp, r.live, r.seen]
  refine ((Is.hash _).bind (Is.hash _)).then (hτ.then (.pure ?_))
  dsimp only; split <;> exact ⟨hc.symm, by simp only [showOf, r.batch, r.live, r.seen], by simp, rfl, by simp [load, add_comm]⟩
theorem step_take (all : ∀ vk m s, π.checks vk m s) (hC : ∀ l, (b.M l).isSome ↔ l ∉ p.C) (hT : 2 * p.f + 1 ≤ #p.Cᶜ) (r : Live s n x b V)
    {note k l} (P : List (Engine.Poly p)) (hp : place Γ H E x = (.show (P.map (·.at x.party)) note k, l)) (σ)
    (hv : showOf g l (opens (x.plan Γ H E b V) V.rest) b.sid V.V (P.map (·.at x.party)) ∈ x.said) :
    Sure False g z (drive enc mat Γ H E keys (.take n P (sigs σ)) s) bk fun y _ => ∃ w, Puts s n (after g x V (.shown (P.map (· 0)))) w 0 y.2 ∧
      (∀ rho t s1, k (P.map (· 0)) = .store rho t s1 → ∃ name, w = [⟨x.party, name, rho, t, s1⟩]) ∧
      ((∀ rho t s1, k (P.map (· 0)) ≠ .store rho t s1) → w = []) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 r.record
  simp only [drive, Move.proc, hc, r.at_, r.batch, Option.elim_some, step, hp, r.live, r.seen]
  refine (Is.each (v := fun i => showOf g l (opens (x.plan Γ H E b V) V.rest) b.sid V.V (P.map (·.at i))) fun i =>
    (Is.hash _).bind (Is.hash _)).then ((is_valid all x hC _ σ).then ?_)
  rw [if_neg (not_not.2 ⟨by simp, hv, hT.trans (card_le_card (subset_insert _ _))⟩)]
  refine ((Is.hash _).map _).then ?_
  split <;> rename_i e
  · refine (Is.hash _).then ((Is.hash _).then (.pure ⟨_, ⟨hc.symm, ?_, rfl, rfl, le_rfl⟩, fun _ _ _ e' => by cases e.symm.trans e'; exact ⟨_, rfl⟩,
      fun n => (n _ _ _ e).elim⟩))
    simp only [after, r.batch, r.live]
  · exact .pure ⟨[], ⟨hc.symm, by simp only [after, r.batch, r.live], by simp, rfl, le_rfl⟩, fun _ _ _ e' => (e _ _ _ e').elim, fun _ => rfl⟩

/-! ## All honest members move -/
/-- The moves in turn. -/
def orders : List (Move p π) → Outside p π Unit | [] => pure () | x :: l => order x >>= fun _ => orders l
theorem orders_append (l l' : List (Move p π)) : orders (l ++ l') = orders l >>= fun _ => orders l' := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, orders, ih, LawfulMonad.bind_assoc]
variable (g z enc mat Γ H E) in
/-- From the state `s` the moves end in `Q`. -/
def Leads (l : List (Move p π)) (s : State p π) (Q : State p π → Prop) : Prop :=
  ∀ bk, ∀ r ∈ (lawWith (under (host False g z) (answer enc mat Γ H E z.public)) (orders l) (s, bk)).support, Q r.2.1
theorem Leads.nil {Q} (h : Q s) : Leads g z enc mat Γ H E [] s Q := fun _ _ hr => by cases mem_lawWith_pure.1 hr; exact h
theorem Leads.cons {Q R : State p π → Prop} {mv l} (h : ∀ bk, Sure False g z (drive enc mat Γ H E z.public mv s) bk fun y _ => R y.2)
    (k : ∀ t, R t → Leads g z enc mat Γ H E l t Q) : Leads g z enc mat Γ H E (mv :: l) s Q := fun bk r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact k _ (order_sure (P := fun y => R y.2.1) (u := (s, bk)) (h bk) y hy) _ r hr
theorem Leads.append {Q R : State p π → Prop} {l l'} (h : Leads g z enc mat Γ H E l s R) (k : ∀ t, R t → Leads g z enc mat Γ H E l' t Q) :
    Leads g z enc mat Γ H E (l ++ l') s Q := fun bk r hr => by
  rw [orders_append] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact k _ (h bk y hy) _ r hr
theorem Leads.imp {Q R : State p π → Prop} {l} (h : Leads g z enc mat Γ H E l s R) (k : ∀ t, R t → Q t) : Leads g z enc mat Γ H E l s Q :=
  fun bk r hr => k _ (h bk r hr)
/-- Each member of `L` meets `A`. -/
def All (L : List (Party p)) (A : Party p → Proc p π → Prop) (s : State p π) : Prop :=
  s.record.isSome ∧ ∀ j ∈ L, ∃ x, s.procs[j.val]? = some x ∧ A j x
/-- The disk grows by shares in `W`, and the load by at most `c`. -/
def Adds (W : Share p → Prop) (c : ℕ) (s t : State p π) : Prop :=
  (∃ w, t.disk = s.disk ++ w ∧ ∀ k ∈ w, W k) ∧ t.approved = s.approved ∧ load t ≤ load s + c
theorem Adds.trans {W c c'} {s t u : State p π} (h : Adds W c s t) (h' : Adds W c' t u) : Adds W (c + c') s u := by
  obtain ⟨⟨w, e, a⟩, b, d⟩ := h; obtain ⟨⟨w', e', a'⟩, b', d'⟩ := h'
  exact ⟨⟨w ++ w', by rw [e', e, List.append_assoc], fun k hk => (List.mem_append.1 hk).elim (a k) (a' k)⟩, b'.trans b, by omega⟩
theorem group {L : List (Party p)} (nd : L.Nodup) {A B : Party p → Proc p π → Prop} {W : Share p → Prop} {c : ℕ} {F : Prop} (mv : Party p → Move p π)
    (step : ∀ j ∈ L, ∀ (s : State p π) x bk, s.record.isSome → s.procs[j.val]? = some x → A j x → Sure False g z (drive enc mat Γ H E z.public (mv j) s) bk
      fun r _ => ∃ y w, Puts s j y w c r.2 ∧ B j y ∧ (∀ k ∈ w, W k) ∧ (F → ∃ k ∈ w, k.party = j)) (hs : All L A s) :
    Leads g z enc mat Γ H E (L.map mv) s fun t => All L B t ∧ Adds W (L.length * c) s t ∧ (F → ∀ j ∈ L, ∃ k ∈ t.disk, k.party = j) ∧
      ∀ m : Party p, m ∉ L → t.procs[m.val]? = s.procs[m.val]? := by
  induction L generalizing s with
  | nil => exact .nil ⟨⟨hs.1, by simp⟩, ⟨⟨[], by simp, by simp⟩, rfl, by simp⟩, by simp, fun _ _ => rfl⟩
  | cons j L ih =>
    obtain ⟨x, e, hA⟩ := hs.2 j (.head _)
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    have ne {i : Party p} (h : j ≠ i) : j.val ≠ i.val := fun e => h (Fin.ext e)
    refine .cons (R := fun t => ∃ y w, Puts s j y w c t ∧ B j y ∧ (∀ k ∈ w, W k) ∧ (F → ∃ k ∈ w, k.party = j)) (fun bk => step j (.head _) s x bk hs.1 e hA) fun s₁ ⟨y, w, ⟨p1, p2, p3, p4, p5⟩, hB, hW, hF⟩ => ?_
    refine (ih nd (fun i hi => step i (.tail _ hi)) ⟨p1 ▸ hs.1, fun i hi => ?_⟩).imp fun t ⟨a1, a2, a3, a4⟩ => ⟨⟨a1.1, fun i hi => ?_⟩, ?_, fun f i hi => ?_, fun m hm => ?_⟩
    · rw [p2, List.getElem?_set_ne (ne fun e => nj (e ▸ hi))]; exact hs.2 i (.tail _ hi)
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨y, by rw [a4 _ nj, p2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1], hB⟩
      · exact a1.2 i hi
    · rw [List.length_cons, Nat.succ_mul, add_comm]; exact Adds.trans ⟨⟨w, p3, hW⟩, p4, p5⟩ a2
    · rcases List.mem_cons.1 hi with rfl | hi
      · obtain ⟨⟨w', e', -⟩, -⟩ := a2; obtain ⟨k, hk, e⟩ := hF f; exact ⟨k, by simp [e', p3, hk], e⟩
      · exact a3 f i hi
    · rw [a4 m fun h => hm (.tail _ h), p2, List.getElem?_set_ne (ne fun e => hm (e ▸ .head _))]

/-- Member `j` stands after the events `U`, and its places follow `plc`. -/
def Stands (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (plc : Party p → List (Event p) → Plan Fq × Bool) (U : List (Event p)) (j : Party p)
    (x : Proc p π) (b : Batch p π) (V : Seen p) : Prop :=
  x.party = j ∧ x.batch = some b ∧ (∀ l, (b.M l).isSome ↔ l ∉ p.C) ∧ x.seen = some V ∧ V.rest = U ∧ x.halted = false ∧
    ∀ W, (x.plan Γ H E b V).run W = plc j W
variable {plc : Party p → List (Event p) → Plan Fq × Bool} {U : List (Event p)} {j : Party p} {L : List (Party p)}
theorem Stands.place (h : Stands Γ H E plc U j x b V) : place Γ H E x = plc j U := by
  obtain ⟨-, a, -, c, rfl, -, d⟩ := h; simp only [Typed.place, a, c, d]
theorem Stands.next (h : Stands Γ H E plc U j x b V) (e) : ∃ V', Stands Γ H E plc (U ++ [e]) j (after g x V e) b V' :=
  ⟨_, h.1, h.2.1, h.2.2.1, rfl, by rw [← h.2.2.2.2.1], h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem Stands.live (h : Stands Γ H E plc U j x b V) (r : s.record.isSome) (e : s.procs[j.val]? = some x) : Live s j x b V :=
  ⟨r, e, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
abbrev At (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (plc : Party p → List (Event p) → Plan Fq × Bool) (L : List (Party p))
    (U : List (Event p)) (s : State p π) : Prop := All L (fun j x => ∃ b V, Stands Γ H E plc U j x b V) s
variable (nd : L.Nodup) (all : ∀ vk m s, π.checks vk m s) {W : Share p → Prop}
include nd
theorem ev_sums (hs : At Γ H E plc L U s) (o) (hp : ∀ j ∈ L, ∃ v k l, plc j U = (.sum v k, l) ∧ o.length = v.length) :
    Leads g z enc mat Γ H E (L.map fun j => .sums j.val o) s fun t => At Γ H E plc L (U ++ [.sums o]) t ∧ Adds W 0 s t :=
  (group nd (c := 0) (F := False) (W := W) (B := fun j x => ∃ b V, Stands Γ H E plc (U ++ [.sums o]) j x b V) _ (fun j hj s x bk r e ⟨b, V, h⟩ => by
    obtain ⟨v, k, l, e1, e2⟩ := hp j hj
    exact fun y hy => ⟨_, [], step_sums (h.live r e) (h.place.trans e1) o e2 y hy, ⟨b, h.next _⟩, by simp, False.elim⟩) hs).imp
    fun _ h => ⟨h.1, h.2.1⟩
theorem ev_coin {γ} (hg : ∀ d, g (.coin d) = γ) (hs : At Γ H E plc L U s) (hp : ∀ j ∈ L, ∃ k l, plc j U = (.coin k, l)) :
    Leads g z enc mat Γ H E (L.map fun j => .coin j.val) s fun t => At Γ H E plc L (U ++ [.coin γ]) t ∧ Adds W 0 s t :=
  (group nd (c := 0) (F := False) (W := W) (B := fun j x => ∃ b V, Stands Γ H E plc (U ++ [.coin γ]) j x b V) _ (fun j hj s x bk r e ⟨b, V, h⟩ => by
    obtain ⟨k, l, e1⟩ := hp j hj
    exact fun y hy => ⟨_, [], hg V.V ▸ step_coin (h.live r e) (h.place.trans e1) y hy, ⟨b, h.next _⟩, by simp, False.elim⟩) hs).imp
    fun _ h => ⟨h.1, h.2.1⟩
include all
theorem ev_echo (hT : p.T ≤ #p.Cᶜ) (σ) (hs : At Γ H E plc L U s) (hp : ∀ j ∈ L, ∃ k l, plc j U = (.echo k, l)) :
    Leads g z enc mat Γ H E ((L.map fun j => .vouch j.val) ++ L.map fun j => .pass j.val (sigs σ)) s
      fun t => At Γ H E plc L (U ++ [.echoed]) t ∧ Adds W 0 s t :=
  .append (group nd (c := 0) (F := False) (W := W) (B := fun j x => ∃ b V, Stands Γ H E plc U j x b V ∧ echoOf g (plc j U).2 b.sid V.V ∈ x.said) _
    (fun j hj s x bk r e ⟨b, V, h⟩ => by
      obtain ⟨k, l, e1⟩ := hp j hj
      exact fun y hy => ⟨_, [], step_vouch (h.live r e) (h.place.trans e1) y hy, ⟨b, V, h, by rw [e1]; exact .head _⟩, by simp, False.elim⟩) hs)
    fun _ h₁ => (group nd (c := 0) (F := False) (W := W) (B := fun j x => ∃ b V, Stands Γ H E plc (U ++ [.echoed]) j x b V) _ (fun j hj s x bk r e ⟨b, V, h, sd⟩ => by
      obtain ⟨k, l, e1⟩ := hp j hj
      rw [e1] at sd
      exact fun y hy => ⟨_, [], step_pass all h.2.2.1 hT (h.live r e) (h.place.trans e1) σ sd y hy, ⟨b, h.next _⟩, by simp, False.elim⟩) h₁.1).imp
      fun _ h₂ => ⟨h₂.1, h₁.2.1.trans h₂.2.1⟩
theorem ev_show (hT : 2 * p.f + 1 ≤ #p.Cᶜ) (σ) (hs : At Γ H E plc L U s) (P : List (Engine.Poly p)) (note l) (k : Party p → List Fq → Plan Fq)
    (hp : ∀ j ∈ L, plc j U = (.show (P.map (·.at j)) note (k j), l))
    (hW : ∀ j ∈ L, ∀ rho t s1 name, k j (P.map (· 0)) = .store rho t s1 → W ⟨j, name, rho, t, s1⟩) :
    Leads g z enc mat Γ H E ((L.map fun j => .release j.val) ++ L.map fun j => .take j.val P (sigs σ)) s
      fun t => At Γ H E plc L (U ++ [.shown (P.map (· 0))]) t ∧ Adds W (L.length * (note.length + 1)) s t ∧
        ((∀ j ∈ L, ∃ rho t s1, k j (P.map (· 0)) = .store rho t s1) → ∀ j ∈ L, ∃ u ∈ t.disk, u.party = j) :=
  .append (group nd (F := False) (W := W) (B := fun j x => ∃ b V, Stands Γ H E plc U j x b V ∧
      showOf g l (opens (x.plan Γ H E b V) V.rest) b.sid V.V (P.map (·.at j)) ∈ x.said) _
    (fun j hj s x bk r e ⟨b, V, h⟩ y hy =>
      ⟨_, [], step_release (h.live r e) (h.place.trans (hp j hj)) y hy, ⟨b, V, h, .head _⟩, by simp, False.elim⟩) hs)
    fun _ h₁ => (group nd (c := 0) (F := ∀ j ∈ L, ∃ rho t s1, k j (P.map (· 0)) = .store rho t s1) (W := W)
      (B := fun j x => ∃ b V, Stands Γ H E plc (U ++ [.shown (P.map (· 0))]) j x b V) _ (fun j hj s x bk r e ⟨b, V, h, sd⟩ y hy => by
      obtain rfl := h.1
      obtain ⟨w, a, c, c'⟩ := step_take all h.2.2.1 hT (h.live r e) P (h.place.trans (hp _ hj)) σ sd y hy
      refine ⟨_, w, a, ⟨b, h.next _⟩, fun u hu => ?_, fun f => ?_⟩
      · by_cases f : ∃ rho t s1, k x.party (P.map (· 0)) = .store rho t s1
        · obtain ⟨rho, t, s1, e'⟩ := f
          obtain ⟨name, rfl⟩ := c _ _ _ e'; exact List.mem_singleton.1 hu ▸ hW _ hj _ _ _ _ e'
        · rw [c' fun _ _ _ e' => f ⟨_, _, _, e'⟩] at hu; cases hu
      · obtain ⟨rho, t, s1, e'⟩ := f _ hj
        obtain ⟨name, rfl⟩ := c _ _ _ e'; simp) h₁.1).imp
      fun _ h₂ => ⟨h₂.1, h₁.2.1.trans h₂.2.1, h₂.2.2.1⟩
end Gyre.Keyed.Typed.Witness
