import Sylvanite.Spec.Ind.ShippedExchange
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Machine
import Sylvanite.Proof.Math.Ind.Swap
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! The claims of Spec/Ind/ShippedExchange.lean. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Tok Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {g : Config} {D Leak : Type}

namespace Exchange

section act
variable (d : Ideal g) (v : ℕ) (k : Link) (e : Host) (goes ok : Bool) (c : Call)

theorem act_inputs : (d.act v k e goes ok c).inputs = d.inputs ∧ (d.act v k e goes ok c).period = d.period := by
  cases c <;> simp only [Ideal.act] <;> (try split) <;> (try split) <;> simp

theorem act_link {u} (h : u ≠ v) : (d.act v k e goes ok c).link u = d.link u := by
  cases c <;> simp only [Ideal.act] <;> (try split) <;> (try split) <;> simp [h]

theorem act_job {j} (h : j ∉ jobs c) : (d.act v k e goes ok c).job j = d.job j := by
  cases c <;> simp only [Ideal.act] <;> simp only [jobs, List.mem_singleton] at h <;> (try split) <;> (try split) <;> simp [h]

theorem act_sent {j u r t} (h : (d.act v k e goes ok c).job j = .sent u r t) : u = v ∨ d.job j = .sent u r t := by
  by_cases m : j ∈ jobs c
  · cases c <;> simp only [jobs, List.mem_singleton, List.not_mem_nil] at m <;> subst m <;> simp only [Ideal.act] at h
    · simp only [update_self] at h
      split at h
      · split at h <;> cases h; exact .inl rfl
      · exact .inr h
    · split at h
      · split at h
        · exact .inr h
        · simp only [update_self] at h
          split at h
          · cases h; exact .inr ‹_›
          · split at h <;> cases h
      · exact .inr (by simpa using h)
    · simp only [update_self] at h
      generalize d.job _ = x at h ⊢
      cases x <;> simp only [Stage.close] at h <;> first | exact .inr h | (split at h; cases h; exact .inr h)
  · exact .inr (act_job d v k e goes ok c m ▸ h)

abbrev eff (p : ℕ) (k : Link) : ℕ := k.added p

theorem act_count (l : d.link v = some (some k)) : ∃ k' up, (d.act v k e goes ok c).link v = some (some k') ∧
    (d.act v k e goes ok c).count.val = d.count + up ∧ up ≤ checks c ∧ eff d.period k' = eff d.period k + up ∧
    (up ≠ 0 → eff d.period k < g.burst.val ∧ ¬ (ok ∧ e.first.saved ∧ e.second.wrote)) := by
  have z : eff d.period (if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k) =
      eff d.period k := by unfold eff Link.added; split <;> simp_all
  cases c <;> simp only [Ideal.act]
  · exact ⟨k, 0, l, rfl, le_rfl, rfl, nofun⟩
  · exact ⟨k, 0, l, rfl, le_rfl, rfl, nofun⟩
  · exact ⟨_, 0, update_self .., rfl, le_rfl, z, nofun⟩
  · split
    · rename_i h
      split
      · exact ⟨k, 0, l, rfl, Nat.zero_le _, rfl, nofun⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨-, r⟩, -⟩, b⟩ := h
        refine ⟨_, _, update_self .., rfl, Bool.toNat_le _, ?_, fun u => ⟨?_, ?_⟩⟩
        · unfold eff Link.added; by_cases x : k.era < d.period <;> simp [r, x]
        · unfold eff Link.added; by_cases x : k.era < d.period <;> simpa [r, x] using b
        · rintro ⟨x, y, w⟩; simp [x, y, w] at u
    · exact ⟨_, 0, update_self .., rfl, Nat.zero_le _, z, nofun⟩
  · exact ⟨_, 0, update_self .., rfl, le_rfl, rfl, nofun⟩

theorem act_fin (j y t) : let k' : Link := if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k
    let G := goes && e.read && decide (d.count.val < g.limit.val) && decide (k'.due < g.burst.val)
    let up := (e.first.wrote && !(e.first.saved && ok && e.second.wrote)).toNat
    ((d.act v k e goes ok (.Finalize j y t)).link v, (d.act v k e goes ok (.Finalize j y t)).job j.val,
      (d.act v k e goes ok (.Finalize j y t)).count.val - d.count.val) = match d.job j.val, G with
      | .sent w r t, true => if w ≠ v then (d.link v, .sent w r t, 0) else (some (some { k' with due := k'.due + up }),
          if !e.first.saved then .sent w r t else if ok then .got r t () else .over, up)
      | x, _ => (some (some k'), x, 0) := by
  simp only [Ideal.act]
  split
  · rename_i w _ _ a h
    conv_rhs => rw [a, h]
    dsimp only; by_cases q : w = v <;> simp [a, q]
  · rename_i n
    symm
    generalize (goes && _ && _ && _) = G at n
    cases G <;> cases a : d.job j.val <;> simp [a]
    exact (n _ _ _ a rfl).elim

variable {d} {d' : Ideal g} {c}
theorem act_congr (p : d.period = d'.period) (a : decide (d.count.val < g.limit.val) = decide (d'.count.val < g.limit.val))
    (j : ∀ x ∈ jobs c, d.job x = d'.job x) (l : d.link v = d'.link v) :
    (d.act v k e goes ok c).link v = (d'.act v k e goes ok c).link v ∧
    (∀ x ∈ jobs c, (d.act v k e goes ok c).job x = (d'.act v k e goes ok c).job x) ∧
    (d.act v k e goes ok c).count.val - d.count = (d'.act v k e goes ok c).count.val - d'.count := by
  cases c <;> simp only [jobs, List.mem_singleton, forall_eq, List.not_mem_nil] at j ⊢
  · simp [Ideal.act, l]
  · simp [Ideal.act, l]
  · simp [Ideal.act, p, j]
  · rename_i x y t
    have A := act_fin d v k e goes ok x y t
    have B := act_fin d' v k e goes ok x y t
    simp only [← p, ← a, ← j, ← l] at B
    have C := A.trans B.symm
    simp only [Prod.mk.injEq] at C
    exact C
  · simp [Ideal.act, j]

theorem see_congr (p : d.period = d'.period) (a : decide (d.count.val < g.limit.val) = decide (d'.count.val < g.limit.val))
    (j : ∀ x ∈ jobs c, d.peek.lens x = d'.peek.lens x) : d.see k c = d'.see k c := by
  cases c <;> simp only [Ideal.see, p, a]
  have := j _ (List.mem_singleton_self _)
  simp only [Ideal.peek] at this
  generalize d.inputs _ = x, d'.inputs _ = y at this
  cases x <;> cases y <;> simp_all
end act

def rem (w : Window) (x : Ideal g) : ℕ := match x.link w.v with
  | none => g.burst.val | some none => 0 | some (some k) => g.burst.val - eff x.period k

structure Fine (w : Window) (s : ℕ) (x : Ideal g) : Prop where
  period : x.period = w.period
  room : x.count.val + rem w x + s < g.limit.val
  inside : ∀ c ∈ w.jobs, ∀ u r t, x.job c = .sent u r t → u = w.v
  outside : ∀ c ∉ w.jobs, ∀ r t, x.job c ≠ .sent w.v r t

/-- What runs under the own name. -/
structure Own (w : Window) (x y : Ideal g) : Prop where
  inputs : x.inputs = y.inputs
  job : ∀ c ∉ w.jobs, x.job c = y.job c
  link : ∀ u ≠ w.v, x.link u = y.link u

/-- What follows the alias. -/
structure Hid (w : Window) (x y : Ideal g) : Prop where
  job : ∀ c ∈ w.jobs, x.job c = y.job c
  link : x.link w.v = y.link w.v
  lens : ∀ c ∈ w.jobs, x.peek.lens c = y.peek.lens c

theorem Own.refl (w) (x : Ideal g) : Own w x x := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Hid.refl (w) (x : Ideal g) : Hid w x x := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
theorem Own.symm {w} {x y : Ideal g} (h : Own w x y) : Own w y x := ⟨h.1.symm, fun c m => (h.2 c m).symm, fun u m => (h.3 u m).symm⟩
theorem Hid.symm {w} {x y : Ideal g} (h : Hid w x y) : Hid w y x := ⟨fun c m => (h.1 c m).symm, h.2.symm, fun u m => (h.3 u m).symm⟩
theorem Own.trans {w} {x y z : Ideal g} (h : Own w x y) (k : Own w y z) : Own w x z :=
  ⟨h.1.trans k.1, fun c m => (h.2 c m).trans (k.2 c m), fun u m => (h.3 u m).trans (k.3 u m)⟩
theorem Hid.trans {w} {x y z : Ideal g} (h : Hid w x y) (k : Hid w y z) : Hid w x z :=
  ⟨fun c m => (h.1 c m).trans (k.1 c m), h.2.trans k.2, fun u m => (h.3 u m).trans (k.3 u m)⟩
theorem Fine.lt {w s} {x : Ideal g} (h : Fine w s x) : decide (x.count.val < g.limit.val) = true := by
  have := h.room; simp; omega

abbrev _root_.Sylvanite.Ind.Shipped.Window.π (w : Window) := Equiv.swap w.n w.n'
theorem _root_.Sylvanite.Ind.Shipped.Window.has.π {w : Window} {a} (h : w.has a) : w.has (w.π a) := by
  rcases h with rfl | rfl <;> simp [Window.has]

structure Twin (w : Window) (d d' : ℕ → Ideal g) : Prop where
  ne : w.n ≠ w.n'
  lt : g.burst.val < g.limit.val
  free : ∀ m, ¬ w.has m → d m = d' m
  own : ∀ a, w.has a → Own w (d a) (d' a)
  hid : ∀ a, w.has a → Hid w (d a) (d' (w.π a))
  fine : ∀ a, w.has a → Fine w (w.budget a) (d a) ∧ Fine w (w.budget a) (d' a)

namespace Twin
variable {w : Window} {d d' : ℕ → Ideal g} (h : Twin w d d')
include h

theorem other {m} (o : ¬ w.has m) (x) : Twin w (update d m x) (update d' m x) := by
  have ne : ∀ {a}, w.has a → a ≠ m := fun p q => o (q ▸ p)
  refine ⟨h.ne, h.lt, fun k p => ?_, fun a p => ?_, fun a p => ?_, fun a p => ?_⟩
  · by_cases q : k = m <;> simp [q, update_apply, h.free k p]
  · simpa [ne p] using h.own a p
  · simpa [ne p, ne p.π] using h.hid a p
  · simpa [ne p] using h.fine a p

theorem named {a x x'} (p : w.has a) {s} (o : Own w x x') (k : Hid w (d a) x) (k' : Hid w (d' a) x')
    (f : Fine w s x) (f' : Fine w s x') :
    Twin { w with budget := update w.budget a s } (update d a x) (update d' a x') := by
  have low : ∀ {y : Ideal g} {s b}, Fine w s y → Fine { w with budget := b } s y := fun q => ⟨q.1, q.2, q.3, q.4⟩
  refine ⟨h.ne, h.lt, fun m q => ?_, fun m q => ?_, fun m q => ?_, fun m q => ?_⟩
  · have : m ≠ a := fun e => q (e ▸ p)
    simpa [this] using h.free m q
  · by_cases e : m = a
    · subst e; simpa using ⟨o.1, o.2, o.3⟩
    · simpa [e] using ⟨(h.own m q).1, (h.own m q).2, (h.own m q).3⟩
  · have A : Hid w (d m) (update d a x m) := by by_cases e : m = a; exacts [by subst e; simpa, by simpa [e] using .refl ..]
    have B : Hid w (d' (w.π m)) (update d' a x' (w.π m)) := by
      by_cases e : w.π m = a; exacts [by rw [e]; simpa, by simpa [e] using .refl ..]
    have := (A.symm.trans (h.hid m q)).trans B
    exact ⟨this.1, this.2, this.3⟩
  · by_cases e : m = a
    · subst e; simpa using ⟨low f, low f'⟩
    · simpa [e] using (h.fine m q).imp low low

theorem aliased {a x y} (p : w.has a) (k : Hid w x y) (o : Own w (d a) x) (o' : Own w (d' (w.π a)) y)
    (f : Fine w (w.budget a) x) (f' : Fine w (w.budget (w.π a)) y) : Twin w (update d a x) (update d' (w.π a) y) := by
  refine ⟨h.ne, h.lt, fun m q => ?_, fun m q => ?_, fun m q => ?_, fun m q => ?_⟩
  · have : m ≠ a := fun e => q (e ▸ p)
    have : m ≠ w.π a := fun e => q (e ▸ p.π)
    simpa [*] using h.free m q
  · have A : Own w (d m) (update d a x m) := by by_cases e : m = a; exacts [by subst e; simpa, by simpa [e] using .refl ..]
    have B : Own w (d' m) (update d' (w.π a) y m) := by
      by_cases e : m = w.π a; exacts [by rw [e]; simpa, by simpa [e] using .refl ..]
    exact (A.symm.trans (h.own m q)).trans B
  · by_cases e : m = a
    · subst e; simpa
    · simpa [e] using h.hid m q
  · constructor
    · by_cases e : m = a; exacts [by subst e; simpa, by simpa [e] using (h.fine m q).1]
    · by_cases e : m = w.π a; exacts [by rw [e]; simpa, by simpa [e] using (h.fine m q).2]
end Twin

section moves
variable {w : Window} {s : ℕ} {x : Ideal g} (f : Fine w s x)
include f

theorem act_in {k e goes ok c} (l : x.link w.v = some (some k)) (j : ∀ i ∈ jobs c, i ∈ w.jobs) :
    Own w x (x.act w.v k e goes ok c) ∧ Fine w s (x.act w.v k e goes ok c) := by
  have out : ∀ i ∉ w.jobs, (x.act w.v k e goes ok c).job i = x.job i := fun i m => act_job _ _ _ _ _ _ _ fun q => m (j i q)
  refine ⟨⟨(act_inputs ..).1.symm, fun i m => (out i m).symm, fun u m => (act_link _ _ _ _ _ _ _ m).symm⟩,
    (act_inputs ..).2.trans f.1, ?_, fun i m u r t q => (act_sent _ _ _ _ _ _ _ q).elim id (f.3 i m u r t),
    fun i m r t => out i m ▸ f.4 i m r t⟩
  obtain ⟨k', up, a, b, le, c', z⟩ := act_count x w.v k e goes ok c l
  have := f.room
  simp only [rem, a, l, (act_inputs x w.v k e goes ok c).2, b, c'] at this ⊢
  by_cases q : up = 0
  · omega
  · have := (z q).1; have : up ≤ 1 := le.trans (by cases c <;> simp [checks])
    omega

theorem act_out {u k e goes ok c} (n : u ≠ w.v) (l : x.link u = some (some k)) (j : ∀ i ∈ jobs c, i ∉ w.jobs)
    (z : checks c ≤ s) :
    Hid w x (x.act u k e goes ok c) ∧ Fine w (s - ((x.act u k e goes ok c).count.val - x.count)) (x.act u k e goes ok c) := by
  have ins : ∀ i ∈ w.jobs, (x.act u k e goes ok c).job i = x.job i := fun i m => act_job _ _ _ _ _ _ _ fun q => j i q m
  have lk := act_link x u k e goes ok c n.symm
  refine ⟨⟨fun i m => (ins i m).symm, lk.symm, fun i _ => by simp [Ideal.peek, (act_inputs ..).1]⟩,
    (act_inputs ..).2.trans f.1, ?_, fun i m u' r t q => f.3 i m u' r t (ins i m ▸ q),
    fun i m r t q => (act_sent _ _ _ _ _ _ _ q).elim (fun z => n z.symm) (f.4 i m r t)⟩
  obtain ⟨k', up, -, b, le, -⟩ := act_count x u k e goes ok c l
  have := f.room
  simp only [rem, lk, (act_inputs x u k e goes ok c).2, b] at this ⊢
  omega

theorem close_in : let y : Ideal g := { x with link := update x.link w.v (some none), job := fun c => (x.job c).close w.v }
    Own w x y ∧ Fine w s y := by
  refine ⟨⟨rfl, fun c m => ?_, fun u m => by simp [m]⟩, f.1, ?_, fun c m u r t q => ?_, fun c m r t q => ?_⟩
  · have := f.4 c m; dsimp only; generalize x.job c = z at this ⊢
    cases z <;> simp only [Stage.close]; split <;> simp_all
  · have := f.2; simp only [rem, update_self] at this ⊢; omega
  all_goals
    dsimp only at q; have := f.3 c; generalize x.job c = z at this q
    cases z <;> simp only [Stage.close] at q <;> first | cases q | (split at q <;> simp_all)

theorem close_out {u} (n : u ≠ w.v) : let y : Ideal g := { x with link := update x.link u (some none), job := fun c => (x.job c).close u }
    Hid w x y ∧ Fine w s y := by
  have sub : ∀ {c a r t}, (x.job c).close u = .sent a r t → x.job c = .sent a r t := fun {c a r t} q => by
    generalize x.job c = z at q ⊢
    cases z <;> simp only [Stage.close] at q <;> first | cases q | (split at q <;> simp_all)
  refine ⟨⟨fun c m => ?_, by simp [n.symm], fun _ _ => rfl⟩, f.1, ?_, fun c m a r t q => f.3 c m a r t (sub q),
    fun c m r t q => f.4 c m r t (sub q)⟩
  · have := f.3 c m; dsimp only; generalize x.job c = z at this ⊢
    cases z <;> simp only [Stage.close]
    rw [if_neg fun (q : _ = u) => n (q.symm.trans (this _ _ _ rfl))]
  · simpa [rem, n.symm] using f.2

theorem Fine.over (c : ℕ) : Fine w s { x with job := update x.job c .over } :=
  ⟨f.1, f.2, fun i m u r t q => f.3 i m u r t (by by_cases z : i = c <;> simp_all),
    fun i m r t q => f.4 i m r t (by by_cases z : i = c <;> simp_all)⟩
end moves

variable {shows : Bool} {one : D} {Y : Keeper M D Leak}
abbrev Wd (g : Config) (Y : Keeper M D Leak) := (ℕ → Ideal g) × (Option Bytes × ℕ) × Y.σ
abbrev Ans (Φ : Wd g Y → Wd g Y → Prop) {α} (o o' : α × Wd g Y) : Prop := o.1 = o'.1 ∧ Φ o.2 o'.2
def Tw (w : Window) (a a' : Wd g Y) : Prop := Twin w a.1 a'.1 ∧ a.2 = a'.2

section steps
variable {w : Window} {d d' : ℕ → Ideal g} (h : Twin w d d') (z : Option Bytes × ℕ) (s : Y.σ)
include h

theorem step_other {m} (o : ¬ w.has m) (i) : Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step m i) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step m i) (d', z, s)) := by
  have e := h.free m o
  cases i <;> simp only [Ideal.world] <;> rw [← e] <;> (try split) <;> (try split) <;>
    first | exact .pure ⟨rfl, h, rfl⟩ | exact .pure ⟨rfl, h.other o _, rfl⟩ |
      exact (Bis.refl _).map (by rintro _ _ rfl; exact ⟨rfl, h.other o _, rfl⟩)

theorem named' {a x x'} (p : w.has a) (o : Own w x x') (k : Hid w (d a) x) (k' : Hid w (d' a) x')
    (f : Fine w (w.budget a) x) (f' : Fine w (w.budget a) x') : Twin w (update d a x) (update d' a x') := by
  simpa using h.named p o k k' f f'

theorem open_in {a} (p : w.has a) : Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step a (.open w.v)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step (w.π a) (.open w.v)) (d', z, s)) := by
  have H := h.hid a p
  have F := (h.fine a p).1; have F' := (h.fine _ p.π).2
  simp only [Ideal.world, ← H.link]
  split
  · rename_i l _
    have l' := H.link ▸ l
    refine .pure ⟨rfl, h.aliased p ⟨H.1, by simp [F.1, F'.1], H.3⟩ ⟨rfl, fun _ _ => rfl, fun u m => by simp [m]⟩
      ⟨rfl, fun _ _ => rfl, fun u m => by simp [m]⟩ ⟨F.1, ?_, F.3, F.4⟩ ⟨F'.1, ?_, F'.3, F'.4⟩, rfl⟩
    · simpa [rem, l, Link.added] using F.2
    · simpa [rem, l', Link.added] using F'.2
  · exact .pure ⟨rfl, h, rfl⟩

theorem open_out {a u} (p : w.has a) (n : u ≠ w.v) :
    Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step a (.open u)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step a (.open u)) (d', z, s)) := by
  have O := h.own a p
  obtain ⟨F, F'⟩ := h.fine a p
  simp only [Ideal.world, ← O.link u n]
  split
  · refine .pure ⟨rfl, named' h p ⟨O.1, O.2, fun u' m => ?_⟩ ⟨fun _ _ => rfl, by simp [n.symm], fun _ _ => rfl⟩
      ⟨fun _ _ => rfl, by simp [n.symm], fun _ _ => rfl⟩ ⟨F.1, ?_, F.3, F.4⟩ ⟨F'.1, ?_, F'.3, F'.4⟩, rfl⟩
    · simp [update_apply, F.1, F'.1, O.3 u' m]
    · simpa [rem, n.symm] using F.2
    · simpa [rem, n.symm] using F'.2
  · exact .pure ⟨rfl, h, rfl⟩

theorem close_alias {a} (p : w.has a) : Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step a (.close w.v)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step (w.π a) (.close w.v)) (d', z, s)) := by
  have H := h.hid a p
  have F := close_in (h.fine a p).1; have F' := close_in (h.fine _ p.π).2
  simp only [Ideal.world, ← H.link]
  split
  · exact .pure ⟨rfl, h, rfl⟩
  · exact .pure ⟨rfl, h.aliased p ⟨fun c m => congrArg (Stage.close _) (H.1 c m), by simp, H.3⟩ F.1 F'.1 F.2 F'.2, rfl⟩

theorem close_named {a u} (p : w.has a) (n : u ≠ w.v) :
    Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step a (.close u)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step a (.close u)) (d', z, s)) := by
  have O := h.own a p
  have F := close_out (h.fine a p).1 n; have F' := close_out (h.fine a p).2 n
  simp only [Ideal.world, ← O.link u n]
  split
  · exact .pure ⟨rfl, h, rfl⟩
  · exact .pure ⟨rfl, named' h p ⟨O.1, fun c m => congrArg (Stage.close _) (O.2 c m), fun u' m => by
      simp [update_apply, O.3 u' m]⟩ F.1 F'.1 F.2 F'.2, rfl⟩

omit h in
theorem barred_congr {x y : ℕ → Stage Unit} {u c} (j : ∀ i ∈ jobs c, x i = y i) : Barred x u c = Barred y u c := by
  cases c <;> simp only [Barred]; rw [j _ (List.mem_singleton_self _)]

omit h in
theorem join_some {α} {o : Option (Option α)} {k} (e : o.join = some k) : o = some (some k) := by
  rcases o with _ | _ | _ <;> simp_all

theorem on_alias {a c e} (p : w.has a) (j : ∀ i ∈ jobs c, i ∈ w.jobs) :
    Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step a (.on w.v c e)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step (w.π a) (.on w.v c e)) (d', z, s)) := by
  have H := h.hid a p
  have F := (h.fine a p).1; have F' := (h.fine _ p.π).2
  have J := fun i m => H.1 i (j i m)
  have P := F.1.trans F'.1.symm
  have L := F.lt.trans F'.lt.symm
  simp only [Ideal.world, ← H.link]
  split
  · exact .pure ⟨rfl, h, rfl⟩
  rename_i k l
  replace l := join_some l
  by_cases B : Barred (d a).job w.v c
  · rw [if_pos B, if_pos (barred_congr J ▸ B)]; exact .pure ⟨rfl, h, rfl⟩
  rw [if_neg B, if_neg (barred_congr J ▸ B)]
  rw [← see_congr k P L fun i m => H.3 i (j i m)]
  refine (Bis.refl _).map ?_
  rintro o _ rfl
  have A := act_in (e := e) (goes := o.2.1.1) (ok := o.2.1.2) F l j
  have B := act_in (e := e) (goes := o.2.1.1) (ok := o.2.1.2) F' (H.link ▸ l) j
  have C := act_congr w.v k e o.2.1.1 o.2.1.2 P L J H.link
  refine ⟨rfl, h.aliased p ⟨fun i m => ?_, C.1, fun i m => ?_⟩ A.1 B.1 A.2 B.2, rfl⟩
  · by_cases q : i ∈ jobs c
    · exact C.2.1 i q
    · rw [act_job _ _ _ _ _ _ _ q, act_job _ _ _ _ _ _ _ q, H.1 i m]
  · simpa [Ideal.peek, (act_inputs ..).1] using H.3 i m

theorem on_named {a u c e} (p : w.has a) (n : u ≠ w.v) (j : ∀ i ∈ jobs c, i ∉ w.jobs) (b : checks c ≤ w.budget a) :
    Bis (Ans fun t t' => (t.1 a).count.val - (d a).count = (t'.1 a).count.val - (d' a).count ∧
      Tw { w with budget := update w.budget a (w.budget a - ((t.1 a).count.val - (d a).count)) } t t')
      ((Ideal.world (g := g) shows one Y) (.step a (.on u c e)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step a (.on u c e)) (d', z, s)) := by
  have O := h.own a p
  obtain ⟨F, F'⟩ := h.fine a p
  have J := fun i m => O.2 i (j i m)
  have P := F.1.trans F'.1.symm
  have L := F.lt.trans F'.lt.symm
  simp only [Ideal.world, ← O.link u n]
  split
  · exact .pure ⟨rfl, by simp, by simpa using h, rfl⟩
  rename_i k l
  replace l := join_some l
  by_cases B : Barred (d a).job u c
  · rw [if_pos B, if_pos (barred_congr J ▸ B)]; exact .pure ⟨rfl, by simp, by simpa using h, rfl⟩
  rw [if_neg B, if_neg (barred_congr J ▸ B)]
  rw [← see_congr k P L fun i _ => by simp [Ideal.peek, O.1]]
  refine (Bis.refl _).map ?_
  rintro o _ rfl
  have A := act_out (e := e) (goes := o.2.1.1) (ok := o.2.1.2) F n l j b
  have B := act_out (e := e) (goes := o.2.1.1) (ok := o.2.1.2) F' n (O.link u n ▸ l) j b
  have C := act_congr u k e o.2.1.1 o.2.1.2 P L J (O.link u n)
  refine ⟨rfl, by simpa using C.2.2, ?_, rfl⟩
  simp only [update_self]
  refine h.named p ⟨by simp [(act_inputs ..).1, O.1], fun i m => ?_, fun i m => ?_⟩ A.1 B.1 A.2 (C.2.2 ▸ B.2)
  · by_cases q : i ∈ jobs c
    · exact C.2.1 i q
    · rw [act_job _ _ _ _ _ _ _ q, act_job _ _ _ _ _ _ _ q, O.2 i m]
  · by_cases q : i = u
    · exact q ▸ C.1
    · rw [act_link _ _ _ _ _ _ _ q, act_link _ _ _ _ _ _ _ q, O.3 i m]

theorem collect_named {a} {c : U64} (p : w.has a) (j : c.val ∉ w.jobs) :
    Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.step a (.collect c)) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.step a (.collect c)) (d', z, s)) := by
  have O := h.own a p
  obtain ⟨F, F'⟩ := h.fine a p
  have ne : ∀ i ∈ w.jobs, i ≠ c.val := fun i m q => j (q ▸ m)
  simp only [Ideal.world, ← O.2 _ j, ← O.1]
  split
  · refine (Bis.refl _).map ?_
    rintro o _ rfl
    exact ⟨rfl, named' h p ⟨rfl, fun i m => by simp [update_apply, O.2 i m], O.3⟩
      ⟨fun i m => by simp [ne i m], rfl, fun _ _ => rfl⟩ ⟨fun i m => by simp [ne i m], rfl, fun _ _ => by simp [Ideal.peek, O.1]⟩
      (F.over _) (O.1 ▸ F'.over _), rfl⟩
  · exact .pure ⟨rfl, h, rfl⟩

theorem tell_any {a c x} (j : ¬ (w.has a ∧ c.val ∈ w.jobs)) :
    Bis (Ans (Tw w)) ((Ideal.world (g := g) shows one Y) (.tell a c x) (d, z, s)) ((Ideal.world (g := g) shows one Y) (.tell a c x) (d', z, s)) := by
  refine .pure ⟨rfl, ?_, rfl⟩
  by_cases p : w.has a
  · have O := h.own a p
    obtain ⟨F, F'⟩ := h.fine a p
    have ne : ∀ i ∈ w.jobs, i ≠ c.val := fun i m q => j ⟨p, q ▸ m⟩
    simp only [← O.1]
    split
    · exact h
    · exact named' h p ⟨rfl, O.2, O.3⟩ ⟨fun _ _ => rfl, rfl, fun i m => by simp [Ideal.peek, ne i m]⟩
        ⟨fun _ _ => rfl, rfl, fun i m => by simp [Ideal.peek, ne i m, O.1]⟩ ⟨F.1, F.2, F.3, F.4⟩ ⟨F'.1, F'.2, F'.3, F'.4⟩
  · simp only [← h.free a p]
    split
    exacts [h, h.other p _]

theorem clocks (t : U64) : let f (x : Ideal g) : Ideal g := { x with period := t.val / g.period.val, count := 0 }
    Twin { w with period := t.val / g.period.val, budget := fun _ => g.limit.val - g.burst.val - 1 }
      (update (update d w.n (f (d w.n))) w.n' (f (d w.n'))) (update (update d' w.n (f (d' w.n))) w.n' (f (d' w.n'))) := by
  intro f
  have at' : ∀ (d : ℕ → Ideal g) a, w.has a → update (update d w.n (f (d w.n))) w.n' (f (d w.n')) a = f (d a) := by
    rintro d a (rfl | rfl) <;> simp [h.ne]
  have fine : ∀ {s x}, Fine w s x → Fine { w with period := t.val / g.period.val, budget := fun _ => g.limit.val - g.burst.val - 1 }
      (g.limit.val - g.burst.val - 1) (f x) := fun {s x} q => ⟨rfl, by
    have : rem w (f x) ≤ g.burst.val := by unfold rem; split <;> omega
    have := h.lt
    change 0 + rem w (f x) + _ < _; omega, q.3, q.4⟩
  refine ⟨h.ne, h.lt, fun m q => ?_, fun a p => ?_, fun a p => ?_, fun a p => ?_⟩
  · have := not_or.1 q; simp [this.1, this.2, h.free m q]
  · rw [at' d a p, at' d' a p]; exact ⟨(h.own a p).1, (h.own a p).2, (h.own a p).3⟩
  · erw [at' d a p, at' d' _ (Window.has.π (w := w) p)]; exact ⟨(h.hid a p).1, (h.hid a p).2, (h.hid a p).3⟩
  · rw [at' d a p, at' d' a p]; exact (h.fine a p).imp fine fine

theorem both_over (c : ℕ) : let f (x : Ideal g) : Ideal g := { x with job := update x.job c .over }
    Twin w (update (update d w.n (f (d w.n))) w.n' (f (d w.n'))) (update (update d' w.n (f (d' w.n))) w.n' (f (d' w.n'))) := by
  intro f
  have at' : ∀ (d : ℕ → Ideal g) a, w.has a → update (update d w.n (f (d w.n))) w.n' (f (d w.n')) a = f (d a) := by
    rintro d a (rfl | rfl) <;> simp [h.ne]
  refine ⟨h.ne, h.lt, fun m q => ?_, fun a p => ?_, fun a p => ?_, fun a p => ?_⟩
  · have := not_or.1 q; simp [this.1, this.2, h.free m q]
  · rw [at' d a p, at' d' a p]; exact ⟨(h.own a p).1, fun i m => by simp [f, update_apply, (h.own a p).2 i m], (h.own a p).3⟩
  · rw [at' d a p, at' d' _ p.π]; exact ⟨fun i m => by simp [f, update_apply, (h.hid a p).1 i m], (h.hid a p).2, (h.hid a p).3⟩
  · rw [at' d a p, at' d' a p]; exact (h.fine a p).imp (·.over c) (·.over c)

theorem handed {c : ℕ} (j : c ∈ w.jobs) (x x' : alloc.vec.Vec V) (l : x.val.map (·.length) = x'.val.map (·.length)) :
    let f (y : alloc.vec.Vec V) (z : Ideal g) : Ideal g := { z with inputs := update z.inputs c (some (y.val.map b)) }
    Twin w (update (update d w.n (f x (d w.n))) w.n' (f x' (d w.n'))) (update (update d' w.n (f x (d' w.n))) w.n' (f x' (d' w.n'))) := by
  intro f
  have at' : ∀ (d : ℕ → Ideal g) a, w.has a → update (update d w.n (f x (d w.n))) w.n' (f x' (d w.n')) a =
      f (if a = w.n then x else x') (d a) := by
    rintro d a (rfl | rfl) <;> simp [h.ne, h.ne.symm]
  have len : ∀ a, ((if a = w.n then x else x').val.map b).map List.length = x.val.map (·.length) := fun a => by
    split
    · simp [b, bytesV]
    · rw [l]; simp [b, bytesV]
  refine ⟨h.ne, h.lt, fun m q => ?_, fun a p => ?_, fun a p => ?_, fun a p => ?_⟩
  · have := not_or.1 q; simp [this.1, this.2, h.free m q]
  · rw [at' d a p, at' d' a p]; exact ⟨by simp [f, (h.own a p).1], (h.own a p).2, (h.own a p).3⟩
  · rw [at' d a p, at' d' _ p.π]
    refine ⟨(h.hid a p).1, (h.hid a p).2, fun i m => ?_⟩
    by_cases q : i = c
    · simp only [Ideal.peek, f, q, update_self, Option.map_some, len]
    · simpa [Ideal.peek, f, q] using (h.hid a p).3 i m
  · rw [at' d a p, at' d' a p]; exact (h.fine a p).imp (fun q => ⟨q.1, q.2, q.3, q.4⟩) fun q => ⟨q.1, q.2, q.3, q.4⟩
end steps

def Paired : Option Window → Wd g Y → Wd g Y → Prop | none, a, a' => a = a' | some w, a, a' => Tw w a a'

theorem peek_eq (n a) : Ideal.world (g := g) shows one Y (.peek n) a = pure ((a.1 n).peek, a) := rfl

theorem turned_step (q : Turned) (o : Option Window) {a a' : Wd g Y} (h : Paired o a a') :
    Bis (fun x y => x.1 = y.1 ∧ Paired x.1.2 x.2 y.2)
      (wrap (Ideal.world shows one Y) (turned g false q o) a) (wrap (Ideal.world shows one Y) (turned g true q o) a') := by
  rcases o with _ | w
  · obtain rfl : a = a' := h
    rcases q with q | ⟨n, n', v, js⟩ | _ | c <;> simp only [turned]
    · simp only [wrap_map, wrap_call]; exact (Bis.refl _).map fun _ _ e => e ▸ ⟨rfl, rfl⟩
    · simp only [wrap_bind, wrap_call, peek_eq, pure_bind]
      refine .pure ⟨rfl, ?_⟩
      split
      · rename_i c
        obtain ⟨ne, p, z, l⟩ := c
        have A := z _ (.head _); have B := z _ (.tail _ (.head _))
        simp only [Ideal.peek, Option.map_eq_none_iff] at A B p
        have F : ∀ m, m = n ∨ m = n' → Fine (g := g) ⟨n, n', v, js, (a.1 n).period, fun m => g.limit.val - g.burst.val - 1 -
            (if m = n then (a.1 n).peek else (a.1 n').peek).count⟩ (g.limit.val - g.burst.val - 1 -
            (if m = n then (a.1 n).peek else (a.1 n').peek).count) (a.1 m) := by
          rintro m (rfl | rfl)
          · exact ⟨rfl, by simp only [rem, A.2.1, Ideal.peek, if_true]; omega, fun c m u r t q => by simp [A.2.2.2 c m] at q,
              fun c _ => A.2.2.1 c⟩
          · exact ⟨p.symm, by simp only [rem, B.2.1, Ideal.peek, if_neg ne.symm]; omega,
              fun c m u r t q => by simp [B.2.2.2 c m] at q, fun c _ => B.2.2.1 c⟩
        have H : Hid (g := g) ⟨n, n', v, js, (a.1 n).period, fun m => g.limit.val - g.burst.val - 1 -
            (if m = n then (a.1 n).peek else (a.1 n').peek).count⟩ (a.1 n) (a.1 n') :=
          ⟨fun c m => (A.2.2.2 c m).trans (B.2.2.2 c m).symm, A.2.1.trans B.2.1.symm, l⟩
        refine ⟨⟨ne, by omega, fun _ _ => rfl, fun _ _ => .refl .., ?_, fun m q => ⟨F m q, F m q⟩⟩, rfl⟩
        rintro m (rfl | rfl)
        · simpa [Ideal.peek] using H
        · simpa [Ideal.peek] using H.symm
      · rfl
    · exact .pure ⟨rfl, rfl⟩
    · exact .pure ⟨rfl, rfl⟩
  obtain ⟨d, z, s⟩ := a
  obtain ⟨d', _, _⟩ := a'
  obtain ⟨t, ⟨⟩⟩ := h
  dsimp only at t
  have no : ∀ {α} (x : α), Bis (fun x y : (α × Option Window) × Wd g Y => x.1 = y.1 ∧ Paired x.1.2 x.2 y.2)
      (pure ((x, some w), d, z, s) : Sim M D Leak _) (pure ((x, some w), d', z, s)) := fun _ => .pure ⟨rfl, t, rfl⟩
  have go : ∀ {α} {c c' : Sim M D Leak (α × Wd g Y)}, Bis (Ans (Tw w)) c c' →
      Bis (fun x y : (Option α × Option Window) × Wd g Y => x.1 = y.1 ∧ Paired x.1.2 x.2 y.2)
        ((fun o => ((some o.1, some w), o.2)) <$> c) ((fun o => ((some o.1, some w), o.2)) <$> c') :=
    fun b => b.map fun _ _ e => ⟨by rw [e.1], e.2⟩
  have n0 : w.has w.n := .inl rfl
  have n1 : w.has w.n' := .inr rfl
  rcases q with (⟨m, i⟩ | ⟨m, c, x⟩ | x | m) | _ | ⟨c, x, x'⟩ | c <;> simp only [turned]
  · split
    · simp only [wrap_map, wrap_call]; exact go (step_other t z s ‹_› i)
    rename_i p
    replace p := not_not.1 p
    rcases i with u | u | ⟨u, c, e⟩ | k | _ | c <;> dsimp only
    · simp only [wrap_map, wrap_call]
      by_cases q : u = w.v
      · subst u; rw [if_pos rfl, if_pos rfl]; exact go (open_in t z s p)
      · rw [if_neg q, if_neg q]; exact go (open_out t z s p q)
    · simp only [wrap_map, wrap_call]
      by_cases q : u = w.v
      · subst u; rw [if_pos rfl, if_pos rfl]; exact go (close_alias t z s p)
      · rw [if_neg q, if_neg q]; exact go (close_named t z s p q)
    · split
      · subst u
        split
        · simp only [wrap_map, wrap_call]; exact go (on_alias t z s p ‹_›)
        · exact no _
      · split
        · rename_i n c'
          simp only [wrap_bind, wrap_map, wrap_call, peek_eq, pure_bind, map_pure]
          refine (on_named t z s p n c'.1 c'.2).bind fun o o' e => .pure ⟨?_, e.2.2⟩
          simp only [Ideal.peek, e.1, e.2.1]
        · exact no _
    · have P := (t.fine _ n0); have P' := (t.fine _ n1)
      simp only [wrap_bind, wrap_map, wrap_call, Ideal.world, pure_bind, map_pure, P.1.1, P.2.1]
      by_cases c : k.val / g.period.val ≤ w.period
      · simp only [c, if_true, P'.1.1, P'.2.1]; exact no _
      · simp only [c, if_false, update_of_ne t.ne.symm, P'.1.1, P'.2.1]
        exact .pure ⟨rfl, clocks t k, rfl⟩
    · exact no _
    · split
      · exact no _
      · simp only [wrap_map, wrap_call]; exact go (collect_named t z s p ‹_›)
  · split
    · exact no _
    · simp only [wrap_map, wrap_call]; exact go (tell_any t z s ‹_›)
  · simp only [wrap_map, wrap_call, Ideal.world]
    exact go ((Bis.refl _).map fun _ _ e => e ▸ ⟨rfl, t, rfl⟩)
  · split
    · exact no _
    · simp only [wrap_map, wrap_call, peek_eq, map_pure, t.free m ‹_›]; exact no _
  · exact no _
  · split
    · rename_i q
      have A := congrArg Option.isSome ((t.hid _ n0).3 _ q.2)
      simp only [Equiv.swap_apply_left, Ideal.peek, Option.isSome_map, ← (t.own _ n1).1] at A
      simp only [wrap_bind, wrap_map, wrap_call, Ideal.world, pure_bind, map_pure, ← (t.own _ n0).1]
      by_cases u : ((d w.n).inputs c.val).isSome
      · simp only [u, if_true, ← (t.own _ n1).1, ← A]; exact no _
      · simp only [u, Bool.false_eq_true, if_false, update_of_ne t.ne.symm, ← (t.own _ n1).1, ← A]
        exact .pure ⟨rfl, by simpa [(t.own _ n0).1, (t.own _ n1).1] using handed t q.2 x x' q.1, rfl⟩
    · exact no _
  · simp only [wrap_bind, wrap_call, peek_eq, pure_bind, Ideal.peek]
    by_cases j : c.val ∈ w.jobs
    · have A := (t.hid _ n0).1 _ j; have B := (t.hid _ n1).1 _ j
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at A B
      by_cases q : ∃ r t, (d w.n).job c.val = .got r t () ∧ (d w.n').job c.val = .got r t ()
      · obtain ⟨r, k, x, y⟩ := q
        rw [if_pos ⟨j, r, k, x, y⟩, if_pos ⟨j, r, k, B ▸ y, A ▸ x⟩]
        simp only [wrap_bind, wrap_map, wrap_call, Ideal.world, x, ← B, y, bind_map_left, update_of_ne t.ne.symm, ← A,
          ← (t.own _ n0).1, ← (t.own _ n1).1, Functor.map_map]
        refine Bis.same _ fun _ => (Bis.refl _).map ?_
        rintro o _ rfl
        exact ⟨rfl, by simpa [(t.own _ n0).1, (t.own _ n1).1] using both_over t c.val, rfl⟩
      · rw [if_neg fun z => q z.2, if_neg fun z => q (z.2.imp fun _ => Exists.imp fun _ u => ⟨A ▸ u.2, B ▸ u.1⟩)]
        exact no _
    · simp only [j, false_and, if_false]; exact no _

theorem play_exchanged {α} (A : M.Adv Turned Turned.Ans α) :
    Ideal.play shows one Y g (exchanged g false A) = Ideal.play shows one Y g (exchanged g true A) := by
  simp only [Ideal.play, exchanged, wrap_map, wrap_wrap, Functor.map_map]
  refine ((Bis.wrap (fun (x y : Option Window × Wd g Y) => x.1 = y.1 ∧ Paired x.1 x.2 y.2) ?_ A
    (s := (none, fun _ => {}, (none, 0), Y.init)) (t := (none, fun _ => {}, (none, 0), Y.init)) ⟨rfl, rfl⟩).map fun _ _ e => e.1).eq
  rintro q ⟨o, a⟩ ⟨_, a'⟩ ⟨rfl, h⟩
  exact (turned_step q o h).map fun x y e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩

def Alike (a a' : Wd g Y) : Prop := (∀ n, (a.1 n).peek = (a'.1 n).peek ∧ (a.1 n).link = (a'.1 n).link) ∧ a.2 = a'.2

theorem alike_update {d d' : ℕ → Ideal g} (h : ∀ n, (d n).peek = (d' n).peek ∧ (d n).link = (d' n).link) (n) {x y : Ideal g}
    (p : x.peek = y.peek ∧ x.link = y.link) (m) : (update d n x m).peek = (update d' n y m).peek ∧
      (update d n x m).link = (update d' n y m).link := by
  by_cases q : m = n <;> simp [q, h, p]

theorem alike_step (q : Wire) (nc : ∀ n c, q ≠ .step n (.collect c)) {a a' : Wd g Y} (h : Alike a a') :
    Bis (Ans Alike) (Ideal.world shows one Y q a) (Ideal.world shows one Y q a') := by
  obtain ⟨d, z, s⟩ := a
  obtain ⟨d', _, _⟩ := a'
  obtain ⟨h, ⟨⟩⟩ := h
  dsimp only at h
  rcases q with ⟨n, i⟩ | ⟨n, c, x⟩ | x | n
  · obtain ⟨p, l⟩ := h n
    have p' := p
    simp only [Ideal.peek, Peek.mk.injEq] at p'
    obtain ⟨P, C, I, J, -⟩ := p'
    have C' : (d n).count = (d' n).count := Fin.ext C
    rcases i with u | u | ⟨u, c, e⟩ | k | _ | c <;> simp only [Ideal.world, ← l, ← J, ← P, ← C']
    · split
      exacts [.pure ⟨rfl, alike_update h n (by simp [Ideal.peek, I]), rfl⟩, .pure ⟨rfl, h, rfl⟩]
    · split
      exacts [.pure ⟨rfl, h, rfl⟩, .pure ⟨rfl, alike_update h n (by simp [Ideal.peek, I]), rfl⟩]
    · split
      · exact .pure ⟨rfl, h, rfl⟩
      rename_i k _
      by_cases B : Barred (d n).job u c
      · rw [if_pos B, if_pos (J ▸ B)]; exact .pure ⟨rfl, h, rfl⟩
      rw [if_neg B, if_neg (J ▸ B)]
      rw [← see_congr k P (by rw [C]) fun i _ => congrFun I i]
      refine (Bis.refl _).map ?_
      rintro o _ rfl
      have A := act_congr u k e o.2.1.1 o.2.1.2 (c := c) P (by rw [C]) (fun i _ => congrFun J i) (congrFun l u)
      have L : ((d n).act u k e o.2.1.1 o.2.1.2 c).link = ((d' n).act u k e o.2.1.1 o.2.1.2 c).link := funext fun i => by
        by_cases q : i = u
        · exact q ▸ A.1
        · rw [act_link _ _ _ _ _ _ _ q, act_link _ _ _ _ _ _ _ q, l]
      have m : ∀ d : Ideal g, d.count.val ≤ (d.act u k e o.2.1.1 o.2.1.2 c).count.val := fun d => by
        cases c <;> simp only [Ideal.act] <;> (try split) <;> (try split) <;> simp
      refine ⟨rfl, alike_update h n ⟨?_, L⟩, rfl⟩
      simp only [Ideal.peek, Peek.mk.injEq, (act_inputs ..).1, (act_inputs ..).2, L]
      refine ⟨P, by have := m (d n); have := m (d' n); have := A.2.2; omega, I, funext fun i => ?_, trivial⟩
      by_cases q : i ∈ jobs c
      · exact A.2.1 i q
      · rw [act_job _ _ _ _ _ _ _ q, act_job _ _ _ _ _ _ _ q, J]
    · split
      exacts [.pure ⟨rfl, h, rfl⟩, .pure ⟨rfl, alike_update h n (by simp [Ideal.peek, I]), rfl⟩]
    · exact .pure ⟨rfl, alike_update h n ⟨rfl, rfl⟩, rfl⟩
    · exact (nc _ _ rfl).elim
  · obtain ⟨p, l⟩ := h n
    simp only [Ideal.peek, Peek.mk.injEq] at p
    obtain ⟨P, C, I, J, N⟩ := p
    have : ((d n).inputs c.val).isSome = ((d' n).inputs c.val).isSome := by simpa using congrArg Option.isSome (congrFun I c.val)
    refine .pure ⟨rfl, ?_, rfl⟩
    simp only [← this]
    split
    · exact h
    · refine alike_update h n ⟨?_, l⟩
      simp only [Ideal.peek, Peek.mk.injEq]
      refine ⟨P, C, funext fun i => ?_, J, N⟩
      by_cases q : i = c.val
      · simp [q]
      · simpa [q] using congrFun I i
  · exact (Bis.refl _).map fun _ _ e => e ▸ ⟨rfl, h, rfl⟩
  · exact .pure ⟨(h n).1, h, rfl⟩

end Exchange
open Exchange

theorem private_holds (g : Config) (M : Model Q R) (D Leak : Type) : Private g M D Leak where
  exchange _ _ _ A := play_exchanged A
  inputs shows one Y A d d' s h := by
    simp only [unshown, wrap_map, wrap_wrap, Functor.map_map]
    refine ((Bis.wrap (fun (x y : Unit × Wd g Y) => Alike x.2 y.2) ?_ A (s := ((), d, s)) (t := ((), d', s)) ⟨h, rfl⟩).map fun _ _ e => e.1).eq
    rintro q ⟨_, a⟩ ⟨_, a'⟩ h
    by_cases n : ∃ m c, q = .step m (.collect c)
    · obtain ⟨m, c, rfl⟩ := n; exact .pure ⟨rfl, h⟩
    · have := (alike_step (shows := shows) (one := one) q (fun m c e => n ⟨m, c, e⟩) h).map
        (Ψ := fun (x y : q.Ans × Unit × Wd g Y) => x.1 = y.1 ∧ Alike x.2.2 y.2.2)
        (f := fun o => (o.1, (), o.2)) (g := fun o => (o.1, (), o.2)) fun _ _ e => e
      rcases q with ⟨m, _ | _ | _ | _ | _ | c⟩ | _ | _ | _ <;>
        first | exact (n ⟨_, _, rfl⟩).elim | (simp only [wrap_map, wrap_call, Functor.map_map]; exact this) | (erw [wrap_map, wrap_map, wrap_call, wrap_call, Functor.map_map, Functor.map_map]; exact this)
  stop _ _ _ _ _ _ := rfl
  rises d v k e goes ok c l := act_count d v k e goes ok c l

end Sylvanite.Ind.Shipped
