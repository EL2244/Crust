import Gyre.Keyed.Proof.TypedTop
import Gyre.Keyed.Proof.TypedAlgebra
import Gyre.Keyed.Proof.ServiceBase
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Proof.Lift
import Gyre.Engine.Witness.Controls
import Common.Ladder.Proof.Each
/-! # Runs of the party with typed inputs on fixed tables: the honest parties start, deal and test -/
noncomputable section
namespace Gyre.Keyed.Typed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- A run beside oracles that are drawn as they are read ends with a table of possible values, and is a run on each whole table over it. -/
theorem lazily_support {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ))
    (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T : Tab V) : ∀ r ∈ (lawWith (lazily ν h) P (s, T)).support,
      (∀ z, (T z).elim (∀ v ∈ r.2.2 z, v ∈ (ν z).support) (r.2.2 z = some ·)) ∧
      ∀ g : (z : Z) → V z, (∀ z, ∀ v ∈ r.2.2 z, g z = v) → (r.1, r.2.1) ∈ (lawWith (fixedly g h) P s).support := by
  induction P generalizing s T with
  | ret a =>
    intro r hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨fun z => ?_, fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
    dsimp only
    cases T z
    exacts [nofun, rfl]
  | draw l k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih a s T r hr).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, (ih a s T r hr).2 g hg⟩⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases x with x | x
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ⟨(ih u.1 u.2 T r hr).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨u, hu, (ih u.1 u.2 T r hr).2 g hg⟩⟩
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      obtain ⟨h₁, h₂⟩ := ih u.1 s u.2 r hr
      have e := (mem_ro ν hu).1
      have rx : r.2.2 x = some u.1 := by have := h₁ x; rwa [e, Function.update_self] at this
      refine ⟨fun y => ?_, fun g hg => (PMF.mem_support_bind_iff _ _ _).2
        ⟨(g x, s), (PMF.mem_support_pure_iff _ _).2 rfl, hg x _ rx ▸ h₂ g hg⟩⟩
      by_cases hy : y = x
      · subst hy
        rcases hT : T y with _ | v
        · rw [show ro ν y (s, T).2 = _ from ro_none ν hT] at hu
          obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
          intro w hw
          cases rx.symm.trans hw; exact hv
        · exact rx.trans (congrArg some ((mem_ro ν hu).2 v hT))
      · have := h₁ y; rwa [e, Function.update_of_ne hy] at this
/-- A loop in which step `i` leaves a fact that the later steps keep. -/
theorem each_support {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {I : ℕ → σ → Prop} {P : ℕ → α → σ → Prop} {n : ℕ}
    (f : Fin n → Prog Q R α) (k : ℕ) (step : ∀ (i : Fin n) u, I (k + i) u → ∀ r ∈ (lawWith h (f i) u).support,
      I (k + i + 1) r.2 ∧ P (k + i) r.1 r.2 ∧ ∀ j < k + i, ∀ a, P j a u → P j a r.2) (u : σ) (hu : I k u) :
    ∀ r ∈ (lawWith h (each n f) u).support, I (k + n) r.2 ∧ (∀ i : Fin n, P (k + i) (r.1 i) r.2) ∧ ∀ j < k, ∀ a, P j a u → P j a r.2 := by
  induction n generalizing k u with
  | zero => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨hu, fun i => i.elim0, fun _ _ _ h => h⟩
  | succ n ih =>
    intro r hr
    rw [each_succ] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    obtain ⟨a₁, a₂, a₃⟩ := step 0 u hu x hx
    have e (i : Fin n) : k + 1 + i = k + (i.succ : ℕ) := by simp; omega
    obtain ⟨b₁, b₂, b₃⟩ := ih (fun i => f i.succ) (k + 1) (fun i u hu => by rw [e i] at hu ⊢; exact step i.succ u hu) x.2 a₁ y hy
    refine ⟨by rwa [Nat.add_right_comm] at b₁, fun i => Fin.cases (b₃ k (by omega) _ a₂) (fun i => ?_) i,
      fun j hj a h => b₃ j (by omega) a (a₃ j hj a h)⟩
    exact e i ▸ b₂ i

section Fixed
variable (S : Prop) (g : (x : In p π) → x.Out) (z : Seeds p.N π)
/-- The real or the ideal service beside a fixed table. -/
def host := fixedly g fun x b => dist (service p.C S S z x b)
/-- The code gives the value `a` and leaves the book as it is. -/
def Is (c : Code p π α) (b : Book p.N π) (a : α) : Prop := lawWith (host S g z) c b = .pure (a, b)
/-- Each run of the code ends in `P`. -/
def Sure (c : Code p π α) (b : Book p.N π) (P : α → Book p.N π → Prop) : Prop := ∀ r ∈ (lawWith (host S g z) c b).support, P r.1 r.2
variable {S g z} {b : Book p.N π} {c : Code p π α} {P : β → Book p.N π → Prop}
theorem Is.pure (a : α) : Is S g z (pure a) b a := rfl
theorem Is.ask (x : In p π) : Is S g z (ask x) b (g x) := lawWith_call ..
theorem Is.map (f : α → β) {a} (h : Is S g z c b a) : Is S g z (f <$> c) b (f a) := by rw [Is, lawWith_map, h, PMF.pure_map]
theorem Is.bind {f : α → Code p π β} {a a'} (h : Is S g z c b a) (h' : Is S g z (f a) b a') : Is S g z (c >>= f) b a' := by
  rw [Is, lawWith_seq, h, PMF.pure_bind]; exact h'
theorem Is.each {n} {f : Fin n → Code p π α} {v} (h : ∀ i, Is S g z (f i) b (v i)) : Is S g z (each n f) b v :=
  lawWith_each _ f v b h
theorem Sure.pure {a : β} (h : P a b) : Sure S g z (pure a) b P := fun _ hr => by cases mem_lawWith_pure.1 hr; exact h
theorem Is.sure {c : Code p π β} {a} (h : Is S g z c b a) (k : P a b) : Sure S g z c b P := fun _ hr => by
  rw [h] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact k
theorem Sure.bind {f : α → Code p π β} {P₀} (h : Sure S g z c b P₀) (k : ∀ a b', P₀ a b' → Sure S g z (f a) b' P) :
    Sure S g z (c >>= f) b P := fun r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  exact k _ _ (h x hx) r hr
theorem Is.then {f : α → Code p π β} {a} (h : Is S g z c b a) (k : Sure S g z (f a) b P) : Sure S g z (c >>= f) b P :=
  (h.sure (P := fun a' b' => a' = a ∧ b' = b) ⟨rfl, rfl⟩).bind fun _ _ e => e.1 ▸ e.2 ▸ k
theorem Sure.closed {f : α → Code p π β} (c : Prog Empty Nil α) (k : ∀ a, Sure S g z (f a) b P) : Sure S g z (closed c >>= f) b P :=
  Sure.bind (P₀ := fun _ b' => b' = b) (fun r hr => by
    rw [lawWith_closed] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl) fun a _ e => e ▸ k a
theorem Sure.sample {f : α → Code p π β} (l : PMF α) (k : ∀ a, Sure S g z (f a) b P) : Sure S g z (sample l >>= f) b P := fun r hr => by
  obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact k a r hr

/-- The keys of this run sign and decapsulate with no failure. -/
structure Sound (z : Seeds p.N π) : Prop where
  sig : ∀ i m, ∀ σ ∈ (dist (π.sig.sign (z.id i).2 m)).support, ∃ a, σ = some a ∧ π.checks (z.id i).1 m a
  kem : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2
variable (enc : Use × Digest → Bytes)
/-- A signature on the digest of a node that passes on either service. -/
def Valid (g : (x : In p π) → x.Out) (z : Seeds p.N π) (b : Book p.N π) (i : Party p) (u : Use) (x : Node p π) (σ : Option π.sig.Sig) : Prop :=
  ∃ a, σ = some a ∧ if i ∈ p.C then ∃ k ∈ b.enrolled i, π.checks k.1 (enc (u, g (.hash x))) a
    else π.checks (z.id i).1 (enc (u, g (.hash x))) a ∧ (i, enc (u, g (.hash x))) ∈ b.signed
variable {enc}
theorem Valid.cons {i u x σ} (h : Valid enc g z b i u x σ) (y) : Valid enc g z { b with signed := y :: b.signed } i u x σ :=
  h.imp fun _ k => ⟨k.1, by have := k.2; split_ifs at this ⊢; exacts [this, ⟨this.1, List.mem_cons_of_mem _ this.2⟩]⟩
theorem Is.hash (x : Node p π) : Is S g z (hash x) b (g (.hash x)) := .ask _
theorem Is.signedBy {i u x σ} (h : Valid enc g z b i u x σ) : Is S g z (signedBy enc i u x σ) b True := by
  obtain ⟨a, rfl, h⟩ := h
  refine (Is.hash x).bind ((lawWith_call _ _ _).trans ?_)
  split_ifs at h with hi
  · simp only [host, fixedly, service, serveWith, hi, if_true, dist_pure, eq_true h]
  · simp [host, fixedly, service, serveWith, hi, h.1, h.2]
theorem Is.mapM {γ : Type} {f : γ → Code p π α} {v : γ → α} (h : ∀ i, Is S g z (f i) b (v i)) (l : List γ) :
    Is S g z (l.mapM f) b (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (ih.bind (.pure _))
theorem Sure.sign (hz : Sound z) {i} (hi : i ∉ p.C) (u x) {f : Option π.sig.Sig → Code p π β}
    (k : ∀ σ y, Valid enc g z { b with signed := y :: b.signed } i u x σ → Sure S g z (f σ) { b with signed := y :: b.signed } P) :
    Sure S g z (signOn enc i u x >>= f) b P := by
  rw [signOn, LawfulMonad.bind_assoc]
  refine (Is.hash x).then (Sure.bind (P₀ := fun σ b' => b' = { b with signed := (i, enc (u, g (.hash x))) :: b.signed } ∧
    Valid enc g z b' i u x σ) (fun r hr => ?_) fun σ _ e => by obtain ⟨rfl, e⟩ := e; exact k σ _ e)
  rw [use, lawWith_call] at hr
  simp only [host, fixedly, service, serveWith, hi, if_false, dist_map, closed_self] at hr
  obtain ⟨σ, hσ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨a, rfl, ha⟩ := hz.sig i _ σ hσ
  exact ⟨rfl, a, rfl, by rw [if_neg hi]; exact ⟨ha, List.mem_cons_self⟩⟩
variable (S z) in
/-- The link between two honest parties. -/
def link (i l : Party p) : π.kem.CT × Key := ((z.link i l).1, (uniformKey p.C S z l (z.link i l).1).getD (z.link i l).2)
theorem Is.link {i} (hi : i ∉ p.C) (l) :
    Is S g z (use (.link i l)) b (if l ∈ p.C then (b.links l).map (· i) else some (link S z i l)) := by
  refine (lawWith_call _ _ _).trans ?_
  by_cases hl : l ∈ p.C <;> simp [host, fixedly, service, serveWith, Witness.link, hi, hl]
theorem Is.decaps (hz : Sound z) {l} (hl : l ∉ p.C) (i) : Is S g z (use (.decaps l (Witness.link S z i l).1)) b (Witness.link S z i l).2 := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [host, fixedly, service, serveWith, hl, if_false, Witness.link]
  cases uniformKey p.C S z l (z.link i l).1
  · rw [Option.elim_none, hz.kem]; rfl
  · rfl
theorem Sure.map {c : Code p π α} {b P₀} {P : β → Book p.N π → Prop} (h : Sure S g z c b P₀) (f : α → β)
    (k : ∀ a b', P₀ a b' → P (f a) b') : Sure S g z (f <$> c) b P := h.bind fun a b' e => .pure (k a b' e)
end Fixed

section Moves
variable (S : Prop) (g : (x : In p π) → x.Out) (z : Seeds p.N π) (task : Digest) (M : Hellos p π)
def sidOf : Digest := g (.hash (.list task M ∅))
variable (i : Party p) (k : Party p → Key)
def stream (l : Party p) : Rows p Fq := spread (rows .keygen M) (g (.stream (k l) (sidOf g task M) i l))
/-- The polynomials, parcels and header of dealer `i` on the keys `k`. -/
def polys : Rows p (Poly p) := fun t => through (listed M) i (stream g task M i k · t)
def kappa (l : Party p) : Digest := g (.kappa (k l) (sidOf g task M) i l)
def parcel (l : Party p) : Parcel π :=
  ⟨(link S z i l).1, k l + g (.mask false (link S z i l).2 (link S z i l).1 (sidOf g task M) i l (kappa g task M i k l)), kappa g task M i k l,
    if l ∈ seeded (listed M) i then [] else flat (rows .keygen M) fun t => (polys g task M i k t).at l - stream g task M i k l t⟩
def parcels (l : Party p) : Option (Parcel π) := if l ∉ p.C ∧ l ≠ i then some (parcel S g z task M i k l) else none
def digests : List Digest := (roll (listed M)).map fun l => g (.hash (.parcel (parcels S g z task M i k l)))
def gammaOf : Ext Fq := g (.coin (g (.hash (.gamma (sidOf g task M) i (digests S g z task M i k)))))
def headOf : Head p :=
  ⟨digests S g z task M i k, values (listed M) i (header (rows .keygen M) (polys g task M i k) (gammaOf S g z task M i k)).sigma⟩
/-- A process of key generation that has not tested yet. -/
structure Ready (x : Proc p π) (i : Party p) : Prop where
  (party : x.party = i) (job : x.job = .keygen) (task : x.task = task) (objected : x.objected = ∅) (seen : x.seen = none)
  (halted : x.halted = false)
/-- A parcel with its item moved. -/
def moved (δ : Rows p Fq) (a : Parcel π) : Parcel π := { a with item := a.item.mapIdx fun c v => v + nth δ c }
/-- What a dealer holds. -/
def Dealt (x : Proc p π) : Prop := x.batch = some ⟨sidOf g task M, M, ∅⟩ ∧
  x.own = some (headOf S g z task M i k, parcels S g z task M i k) ∧ x.mine = fun t => (polys g task M i k t).at i
/-- Where member `j` ends: it passes, on the moved points, exactly if no move changes the digest of a parcel. -/
def Tested (K : Party p → Party p → Key) (δ : Party p → Party p → Ext Fq → Rows p Fq) (x : Proc p π) (j : Party p) : Prop :=
  x.party = j ∧ Dealt S g z task M j (K j) x ∧
    if ∀ i ∉ p.C, i ≠ j → g (.hash (.parcel (some (moved (δ i j (gammaOf S g z task M i (K i))) (parcel S g z task M i (K i) j))))) =
      g (.hash (.parcel (some (parcel S g z task M i (K i) j)))) then
    x.seen.isSome ∧ ∀ i ∉ p.C, x.points i = (fun t => (polys g task M i (K i) t).at j) + δ i j (gammaOf S g z task M i (K i))
    else x.seen = none
variable {S g z task M i k} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {b : Book p.N π} {s : State p π} {c : Record p π}

theorem sure_start (hz : Sound z) (hi : i ∉ p.C) (hn : s.procs.length < p.procs) (hc : s.record = some c) {keys}
    (inj : Function.Injective fun l => (c.keys l).1) (hv : ∀ l, Valid enc g z b l .link (.link c.purpose (c.keys l).2) (c.sigs l)) :
    Sure S g z (drive enc mat Γ H E keys (.start i .keygen) s) b fun o b' => ∃ x, o.2.procs = s.procs ++ [x] ∧ o.2.record = some c ∧
      Ready (g (.hash (.task .keygen c.name none))) x i ∧ x.batch = none ∧ o.1.hello = some (x.nonce, x.spare.1) ∧
      Valid enc g z b' i .hello (.hello (g (.hash (.task .keygen c.name none))) i x.nonce x.spare.1) (o.1.sigs i) ∧
      ∃ y, b' = { b with signed := y :: b.signed } := by
  simp only [drive, hc]
  refine Is.then (.each (v := fun _ => True) fun l => .signedBy (hv l)) ?_
  rw [if_neg (not_not.2 ⟨hi, hn, fun _ => trivial, inj⟩)]
  exact Is.then (.map _ (.hash _)) (.closed _ fun e => (Is.ask _).then (.sign hz hi _ _ fun σ y h =>
    .pure ⟨_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h, y, rfl⟩))
theorem sure_deal (hz : Sound z) (hi : i ∉ p.C) {x : Proc p π} {hs : Sigs p π} (hx : Ready task x i)
    (hx' : x.batch = none) (hM : M i = some (x.nonce, x.spare.1)) (hC : ∀ l, (M l).isSome ↔ l ∉ p.C)
    (hT : p.T ≤ #p.Cᶜ ∧ #p.Cᶜ ≤ p.T + p.f) (hv : ∀ l, ∀ m ∈ M l, Valid enc g z b l .hello (.hello task l m.1 m.2) (hs l)) :
    Sure S g z (deal enc c x M hs fun _ _ => none) b fun o b' => ∃ k, Ready task o.2 i ∧ Dealt S g z task M i k o.2 ∧ o.1.head = o.2.own ∧
      Valid enc g z b' i .header (.head (sidOf g task M) i (headOf S g z task M i k)) (o.1.sigs i) ∧
      ∃ y, b' = { b with signed := y :: b.signed } := by
  obtain ⟨rfl, hj, rfl, h₃, h₄, h₅⟩ := hx
  have card : #{l | (M l).isSome} = #p.Cᶜ := congrArg card (by ext l; simp [hC])
  unfold deal vetted
  rw [hj]
  refine Is.then (.bind (.each (v := fun _ => True) fun l => ?_) (.bind (.each fun l => .each fun _ => .pure True) (.pure _))) ?_
  · rcases hl : M l with _ | m
    · exact .pure _
    · exact .signedBy (hv l m hl)
  rw [if_neg (not_not.2 ⟨hx', hM, fun _ => trivial, fun _ _ => trivial⟩)]
  rw [show ({y | ((fun _ _ => none : Party p → Sigs p π) y.1 y.2).isSome} : Finset (Party p × Party p)) = ∅ by simp]
  refine Is.then (a := sidOf g x.task M) (.ask _) (.sample _ fun ⟨k, coins⟩ => ?_)
  refine Is.then (.each fun l => by cases M l <;> exact .link hi l) ?_
  rw [if_neg (not_not.2 ⟨card ▸ hT.1, card ▸ hT.2, fun l hl => by simp [(hC l).1 hl]⟩)]
  refine Is.then (a := kappa g x.task M x.party k) (.each fun l => .ask _) ?_
  refine Is.then (a := stream g x.task M x.party k) (.each fun l => .map _ (.ask _)) ?_
  refine Is.then (a := parcels S g z x.task M x.party k) (.each fun l => ?_) ?_
  · unfold parcels
    dsimp only
    by_cases hl : l ∉ p.C ∧ l ≠ x.party
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((hC l).2 hl.1)
      rw [if_pos hl, if_neg hl.1, show (M l).filter (fun _ => decide (l ≠ x.party)) = some m by simp [hm, hl.2]]
      exact .map _ (.map _ (.ask _))
    · rw [if_neg hl, show (M l).filter (fun _ => decide (l ≠ x.party)) = none by
        rcases hm : M l with _ | m
        · rfl
        · simpa [(hC l).1 (by rw [hm]; rfl)] using hl]
      exact .pure _
  refine Is.then (a := digests S g z x.task M x.party k) (.mapM (fun l => .hash _) _) ?_
  exact Is.then (.bind (.hash _) (.ask _)) (.sign hz hi _ _ fun σ y h =>
    .pure ⟨k, ⟨rfl, rfl, rfl, h₃, h₄, h₅⟩, ⟨rfl, rfl, rfl⟩, rfl, h, y, rfl⟩)
theorem is_unmask (hz : Sound z) {x : Proc p π} (hj : x.party ∉ p.C) (ho : x.objected = ∅) (sid i) (k : Key) (item) {κ : Digest}
    (hκ : κ = g (.kappa k sid i x.party)) :
    Is S g z (unmask x ⟨sid, M, ∅⟩ i ⟨(link S z i x.party).1, k + g (.mask false (link S z i x.party).2 (link S z i x.party).1 sid i x.party κ),
      κ, item⟩ none) b (some k) := by
  unfold unmask
  rw [if_neg (by simp [ho])]
  dsimp only
  rw [decide_eq_false (by simp), if_neg (by simp)]
  refine Is.bind (Is.decaps hz hj i) (Is.bind (Is.ask _) ?_)
  rw [add_sub_cancel_right]
  refine Is.bind (Is.ask _) ?_
  rw [if_pos hκ.symm]
  exact .pure _
theorem embed_moved (δ v : Rows p Fq) : embed p.rows ((flat p.rows v).mapIdx fun c u => u + nth δ c) = v + δ := by
  have len : (flat p.rows v).length = p.rows + 16 := by simp [flat]
  have e := embed_flat (r := p.rows) (v := v) fun t a b => by omega
  funext t
  have e := congrFun e t
  have ht := t.isLt
  have n : nth δ t = δ t := nth_lt _ _ ht
  simp only [embed] at e ⊢
  split_ifs at e ⊢ with h₁ h₂
  · rw [List.getD_eq_getElem _ _ (by omega)] at e
    rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; omega), List.getElem_mapIdx, e, n]; rfl
  · rw [show p.rows + (t.val - p.rows) = t by omega] at e ⊢
    rw [List.getD_eq_getElem _ _ (by omega)] at e
    rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; omega), List.getElem_mapIdx, e, n]; rfl
  · omega
theorem sure_test (ok : p.Ok) (hz : Sound z) {j} (hj : j ∉ p.C) {x : Proc p π} (hx : Ready task x j) {K : Party p → Party p → Key}
    {h : Party p → Option (Head p)} {w : Party p → Option (Parcel π)} {σ : Sigs p π} {δ : Party p → Party p → Ext Fq → Rows p Fq}
    (hC : ∀ l, (M l).isSome ↔ l ∉ p.C) (hT : p.T ≤ #p.Cᶜ) (hr : rows .keygen M = p.rows) (own : Dealt S g z task M j (K j) x)
    (hh : ∀ i, h i = if i ∈ p.C then none else some (headOf S g z task M i (K i)))
    (hw : ∀ i, w i = if i ∉ p.C ∧ i ≠ j then some (moved (δ i j (gammaOf S g z task M i (K i))) (parcel S g z task M i (K i) j)) else none)
    (hv : ∀ i ∉ p.C, Valid enc g z b i .header (.head (sidOf g task M) i (headOf S g z task M i (K i))) (σ i))
    (hδ : ∀ i γ, total γ (δ i j γ) = 0 ∧ (j = i ∨ j ∈ seeded (listed M) i → δ i j γ = 0)) :
    Sure S g z (test enc mat c x ⟨sidOf g task M, M, ∅⟩ p.Cᶜ h w σ fun _ => none) b fun o b' => b' = b ∧ Tested S g z task M K δ o.2 j := by
  obtain ⟨rfl, hjob, -, h₃, h₄, h₅⟩ := hx
  have card : p.f + 1 ≤ #{l | (listed M l).isSome} := by
    rw [show #{l | (listed M l).isSome} = #p.Cᶜ from congrArg card (by ext l; simp [listed, hC])]
    have := ok.2.1; omega
  have place (i) (hi : i ≠ x.party) : (headOf S g z task M i (K i)).digests[(roll (listed M)).idxOf x.party]? =
      some (g (.hash (.parcel (some (parcel S g z task M i (K i) x.party))))) := by
    have : x.party ∈ roll (listed M) := by simp [roll, listed, hC, hj]
    simp only [headOf, digests, List.getElem?_map, List.getElem?_idxOf this, Option.map_some, parcels]
    rw [if_pos ⟨hj, hi.symm⟩]
  unfold test signed opened
  rw [hjob, hr]
  refine Is.then (.map _ (.each (v := fun _ => True) fun i => ?_)) ?_
  · rw [hh i]; split_ifs with hi
    exacts [.pure _, .signedBy (hv i hi)]
  rw [if_neg (not_not.2 fun _ => trivial)]
  refine Is.then (.bind (.each fun i => .hash _)
    (.bind (.each (v := fun i => if i ∈ p.C then 0 else gammaOf S g z task M i (K i)) fun i => ?_) (.pure _))) ?_
  · rw [hh i]; split_ifs
    exacts [.pure _, .bind (.hash _) (.ask _)]
  dsimp only
  by_cases hg : ∀ i ∉ p.C, i ≠ x.party → g (.hash (.parcel (some (moved (δ i x.party (gammaOf S g z task M i (K i)))
      (parcel S g z task M i (K i) x.party))))) = g (.hash (.parcel (some (parcel S g z task M i (K i) x.party))))
  swap
  · rw [if_pos fun k => hg fun i hi ne => by
      have := k.1.2.2.2 i
      rw [hh i, if_neg hi] at this
      obtain ⟨_, -, -, e⟩ := this.2.2.resolve_left ne
      rw [place i ne, hw i, if_pos ⟨hi, ne⟩] at e
      exact (Option.some.inj e).symm]
    exact .pure ⟨rfl, rfl, own, by rw [if_neg hg]; exact h₄⟩
  rw [if_neg (not_not.2 ⟨⟨mem_compl.2 hj, hT, by rw [hw, if_neg fun q => q.2 rfl], fun i => by
    rw [hh i, hw i]
    by_cases hi : i ∈ p.C
    · rw [if_pos hi, if_neg fun q => q.1 hi]; exact ⟨by simpa using hi, rfl⟩
    rw [if_neg hi]
    refine ⟨mem_compl.2 hi, by simp [listed, hC, hi], (eq_or_ne i x.party).imp id fun ne => ?_⟩
    rw [if_pos ⟨hi, ne⟩]
    refine ⟨_, rfl, ?_, by rw [place i ne, hg i hi ne]⟩
    simp only [moved, parcel, List.length_mapIdx, hr]; split_ifs <;> simp [flat]⟩, by rw [own.2.1, hh, if_neg hj]; rfl⟩)]
  refine Is.then (.each (v := fun i => if i ∉ p.C ∧ i ≠ x.party then some (K i x.party) else none) fun i => ?_) ?_
  · rw [hw i]; split_ifs
    exacts [is_unmask hz hj h₃ _ i _ _ rfl, .pure _]
  rw [if_neg (by
    rintro ⟨i, hi⟩
    obtain ⟨h₁, hu, -⟩ := (mem_filter.1 hi).2
    rw [hw i] at hu
    dsimp only at h₁
    split_ifs at h₁ hu
    cases hu)]
  refine Is.then (.each (v := fun i => if i ∈ p.C then 0 else (fun t => (polys g task M i (K i) t).at x.party) +
    δ i x.party (gammaOf S g z task M i (K i))) fun i => ?_) ?_
  · dsimp only; rw [hw i]
    by_cases hi : i ∈ p.C
    · rw [if_neg fun q => q.1 hi, if_neg fun q => q.1 hi, if_pos hi, if_neg (by rintro rfl; exact hj hi)]; exact .pure _
    by_cases e : i = x.party
    · subst e
      rw [if_neg fun q => q.2 rfl, if_neg fun q => q.2 rfl, if_neg hi, if_pos rfl, (hδ _ _).2 (.inl rfl), add_zero, own.2.2]; exact .pure _
    rw [if_pos ⟨hi, e⟩, if_pos ⟨hi, e⟩, if_neg hi]
    have := (Is.ask (S := S) (g := g) (z := z) (b := b) (.stream (K i x.party) (sidOf g task M) i x.party)).map fun v : Long =>
      spread (p := p) p.rows v + embed p.rows (moved (δ i x.party (gammaOf S g z task M i (K i))) (parcel S g z task M i (K i) x.party)).item
    rwa [show spread (p := p) p.rows _ + embed p.rows (moved (δ i x.party (gammaOf S g z task M i (K i))) (parcel S g z task M i (K i) x.party)).item =
        (fun t => (polys g task M i (K i) t).at x.party) + δ i x.party (gammaOf S g z task M i (K i)) by
      simp only [moved, parcel, hr]
      split_ifs with q
      · rw [(hδ _ _).2 (.inr q)]; funext t; simp [embed, polys, through_at ok q, stream, hr]
      · rw [embed_moved]; funext t; simp [stream, hr]; ring] at this
  rw [if_pos fun i hi => ?_]
  · exact (Is.bind (.pure _) (.map _ (.hash _))).sure ⟨rfl, rfl, own, by rw [if_pos hg]; exact ⟨rfl, fun i hi => if_neg hi⟩⟩
  · have hi := mem_compl.1 hi
    refine ⟨by by_cases e : i = x.party <;> simp [hi, e], ?_⟩
    simp only [hi, if_false, hh i, Option.mem_def, Option.some.injEq, forall_eq', total_add, (hδ _ _).1, add_zero]
    have : trim p.rows (polys g task M i (K i)) = polys g task M i (K i) := funext fun t => if_neg (by omega)
    simp only [headOf, coefficients_values ok card, header, hr, this]
    exact Engine.Witness.total_at ..
end Moves

/-! ## The courier -/
/-- The honest parties come first, their list fits, and a dealing uses all rows. -/
structure Tidy (p : Setup) : Prop where
  ok : p.Ok
  first : ∀ i : Party p, i ∈ p.C ↔ #p.Cᶜ ≤ i.val
  size : p.T ≤ #p.Cᶜ ∧ #p.Cᶜ ≤ p.T + p.f
  procs : #p.Cᶜ ≤ p.procs
  rows : p.rows ≤ p.used none #p.Cᶜ
abbrev Outside (p : Setup) (π : Primitives) := Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π)
def order (x : Move p π) : Outside p π (Sent p π) := call (R := Two In.Out fun _ => Sent p π) (.inr x)
def query (x : In p π) : Outside p π x.Out := call (R := Two In.Out fun _ => Sent p π) (.inl x)
/-- The keys of the record: the courier's own for the corrupt parties. -/
def mixed (z₀ : Seeds p.N π) (keys : Public p.N π) : Public p.N π := fun i => if i ∈ p.C then z₀.public i else keys i
/-- The identity keys of the record differ, and no corrupt party has the link key of an honest one. -/
def Apart (z₀ : Seeds p.N π) (keys : Public p.N π) : Prop :=
  Function.Injective (fun i => (mixed z₀ keys i).1) ∧ ∀ i ∈ p.C, ∀ j ∉ p.C, (keys j).2 ≠ (z₀.public i).2
/-- The list of the honest parties. -/
def honest (p : Setup) : Members p := fun i => if i ∈ p.C then none else some 0
/-- It signs the link keys of the corrupt parties with the keys `z₀`, sets the record, has all parties start, deal and test, and
carries their messages. It reads each challenge `γ` and then moves the item from `i` to `j` by `δ i j γ`. -/
def courier (enc : Use × Digest → Bytes) (z₀ : Seeds p.N π) (δ : Party p → Party p → Ext Fq → Rows p Fq) : Adversary p π := fun keys => do
  let σ ← each p.N fun i => if i ∈ p.C then do closed (π.sig.sign (z₀.id i).2 (enc (.link, ← query (.hash (.link [] (z₀.kem i).1)))))
    else (·.sigs i) <$> order (.link i [])
  let _ ← order (.record ⟨mixed z₀ keys, [], σ, 0⟩)
  let a ← each p.N fun i => order (.start i .keygen)
  let M : Hellos p π := fun i => (a i).hello
  let d ← each p.N fun i => order (.deal i M (fun l => (a l).sigs l) fun _ _ => none)
  let sid : Digest ← query (.hash (.list (← query (.hash (.task .keygen 0 none))) M ∅))
  let γ ← each p.N fun i => (d i).head.elim (pure 0) fun h => do query (.coin (← query (.hash (.gamma sid i h.1.digests))))
  let _ ← each p.N fun j => order (.test j p.Cᶜ (fun i => (d i).head.map (·.1))
    (fun i => ((d i).head.bind (·.2 j)).map (moved (δ i j (γ i)))) (fun i => (d i).sigs i) fun _ => none)
  pure (0, [], ⟨[], 0, fun _ => false⟩)

section Run
variable {S : Prop} {g : (x : In p π) → x.Out} {z z₀ : Seeds p.N π} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {keys : Public p.N π}
theorem mixed_pos {i} (h : i ∈ p.C) : mixed z₀ keys i = z₀.public i := if_pos h
theorem mixed_neg {i} (h : i ∉ p.C) : mixed z₀ keys i = keys i := if_neg h
theorem listed_honest {M : Hellos p π} (hC : ∀ l, (M l).isSome ↔ l ∉ p.C) : listed M = honest p := funext fun l => by
  have := hC l
  unfold listed honest; split_ifs with q <;> cases e : M l <;> simp_all
theorem order_sure {x : Move p π} {u : State p π × Book p.N π} {P : Sent p π × State p π × Book p.N π → Prop}
    (h : Sure S g z (drive enc mat Γ H E keys x u.1) u.2 fun o b => P (o.1, o.2, b)) :
    ∀ r ∈ (lawWith (under (host S g z) (answer enc mat Γ H E keys)) (order x) u).support, P r := fun r hr => by
  rw [order, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h y hy
theorem query_is {x : In p π} (u : State p π × Book p.N π) (hx : answer enc mat Γ H E keys (.inl x) u.1 = (·, u.1) <$> ask x := by rfl) :
    lawWith (under (host S g z) (answer enc mat Γ H E keys)) (query x) u = .pure (g x, u) := by
  refine (lawWith_call _ _ _).trans ?_
  rw [under, hx, (Is.ask x).map]
  exact PMF.pure_map _ _
/-- After the record is set, each link key is signed. -/
theorem recorded (hz : Sound z) (hz₀ : Sound z₀) (ha : Apart z₀ z.public) :
    ∀ r ∈ (lawWith (under (host S g z) (answer enc mat Γ H E z.public)) (each p.N fun i => if i ∈ p.C then do
        closed (π.sig.sign (z₀.id i).2 (enc (.link, ← query (.hash (.link [] (z₀.kem i).1))))) else (·.sigs i) <$> order (.link i []))
        (⟨∅, none, [], [], [], [], false⟩, .empty)).support,
      ∀ r' ∈ (lawWith (under (host S g z) (answer enc mat Γ H E z.public)) (order (.record ⟨mixed z₀ z.public, [], r.1, 0⟩)) r.2).support,
        r'.2.1.procs = [] ∧ r'.2.1.record = some ⟨mixed z₀ z.public, [], r.1, 0⟩ ∧
          ∀ l, Valid enc g z r'.2.2 l .link (.link [] (mixed z₀ z.public l).2) (r.1 l) := by
  intro r hr
  obtain ⟨⟨i₁, i₂, i₃, -⟩, p₁, -⟩ := each_support (I := fun k u => u.1.procs = [] ∧ u.1.record = none ∧ u.2.enrolled = (fun _ => none) ∧
      ∀ i ∈ u.1.linked, i.val < k)
    (P := fun j (σ : Option π.sig.Sig) u => ∀ i : Party p, i.val = j → ∃ a, σ = some a ∧
      π.checks (mixed z₀ z.public i).1 (enc (.link, g (.hash (.link [] (mixed z₀ z.public i).2)))) a ∧
      (i ∉ p.C → (i, enc (.link, g (.hash (.link [] (mixed z₀ z.public i).2)))) ∈ u.2.signed))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hu
      intro r hr
      split_ifs at hr with hi
      · rw [lawWith_seq, query_is, PMF.pure_bind, lawWith_closed] at hr
        obtain ⟨σ, hσ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        obtain ⟨a, rfl, ha⟩ := hz₀.sig i _ σ (by rwa [Env.closed, Env.law_fixed] at hσ)
        exact ⟨⟨a₁, a₂, a₃, fun l hl => (a₄ l hl).trans (Nat.lt_succ_self _)⟩, fun i' e => by
          cases Fin.ext e; exact ⟨a, rfl, by rw [mixed_pos hi]; exact ha, fun k => absurd hi k⟩, fun _ _ _ k => k⟩
      · obtain ⟨r', hr', e⟩ := mem_lawWith_map.1 hr
        subst e
        clear hr
        revert r'
        refine order_sure ?_
        simp only [drive]
        rw [if_pos ⟨hi, fun k => lt_irrefl _ (a₄ i k)⟩, ← bind_pure_comp]
        refine .sign hz hi _ _ fun σ y ⟨a, e, v⟩ => .pure ⟨⟨a₁, a₂, a₃, fun l hl => ?_⟩, fun i' e' => ?_, fun j _ σ k i' e' =>
          (k i' e').imp fun _ q => ⟨q.1, q.2.1, fun n => List.mem_cons_of_mem _ (q.2.2 n)⟩⟩
        · rcases mem_insert.1 hl with rfl | hl
          exacts [Nat.lt_succ_self _, (a₄ l hl).trans (Nat.lt_succ_self _)]
        · cases Fin.ext e'
          rw [if_neg hi] at v
          rw [mixed_neg hi]
          exact ⟨a, e, v.1, fun _ => v.2⟩) _ ⟨rfl, rfl, rfl, nofun⟩ r hr
  simp only [zero_add] at p₁
  refine order_sure ?_
  simp only [drive, i₂]
  rw [if_pos fun i hi => by rw [mixed_neg hi]]
  intro r₁ hr₁
  obtain ⟨r', hr', e₁⟩ := mem_lawWith_map.1 hr₁
  subst e₁
  obtain ⟨⟨j₁, -⟩, p₂, -⟩ := each_support (I := fun k b => b.signed = r.2.2.signed ∧ ∀ i : Party p, k ≤ i.val → b.enrolled i = none)
    (P := fun j (_ : Unit) b => ∀ i : Party p, i.val = j → i ∈ p.C → b.enrolled i = some (z₀.public i))
    _ 0 (fun i b hb => by
      rw [zero_add] at hb ⊢
      intro a ha'
      replace ha' : a ∈ (dist (service p.C S S z (.enrol i (mixed z₀ z.public i).1 (mixed z₀ z.public i).2) b)).support := by
        erw [lawWith_call] at ha'; exact ha'
      simp only [service, serveWith] at ha'
      split_ifs at ha' with q
      · obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (dist_map _ _ ▸ ha')
        refine ⟨⟨hb.1, fun l hl => (Function.update_of_ne (by rintro rfl; omega) _ _).trans (hb.2 l (by omega))⟩, fun i' e _ => ?_,
          fun j hj _ k i' e hi' => (Function.update_of_ne (by rintro rfl; omega) _ _).trans (k i' e hi')⟩
        cases Fin.ext e
        rw [mixed_pos q.1]; exact Function.update_self ..
      · cases (PMF.mem_support_pure_iff _ _).1 ha'
        refine ⟨⟨hb.1, fun l hl => hb.2 l (by omega)⟩, fun i' e hi' => ?_, fun _ _ _ k => k⟩
        cases Fin.ext e
        exact absurd ⟨hi', hb.2 i le_rfl, fun j hj => by rw [mixed_pos hi']; exact ha.2 i hi' j hj⟩ q)
    _ ⟨rfl, fun i _ => congrFun i₃ i⟩ r' hr'
  simp only [zero_add] at p₂
  refine ⟨i₁, rfl, fun l => ?_⟩
  obtain ⟨a, e, v, m⟩ := p₁ l l rfl
  refine ⟨a, e, ?_⟩
  split_ifs with hl
  · refine ⟨_, p₂ l l rfl hl, ?_⟩
    rw [← mixed_pos (keys := z.public) hl]; exact v
  · refine ⟨?_, j₁ ▸ m hl⟩
    have := v
    rw [mixed_neg hl] at this ⊢; exact this
theorem courier_runs (hp : Tidy p) (hz : Sound z) (hz₀ : Sound z₀) (ha : Apart z₀ z.public) {δ : Party p → Party p → Ext Fq → Rows p Fq}
    (hδ : ∀ i j γ, total γ (δ i j γ) = 0 ∧ (j = i ∨ j ∈ seeded (honest p) i → δ i j γ = 0)) :
    Sure S g z (served enc mat Γ H E (courier enc z₀ δ) z.public) .empty fun o _ => o.2.procs.length = #p.Cᶜ ∧
      ∃ task M K, listed M = honest p ∧ ∀ j ∉ p.C, ∃ x, o.2.procs[j.val]? = some x ∧ Tested S g z task M K δ x j := by
  intro r₀ hr₀
  rw [served, lawWith_serve] at hr₀
  obtain ⟨r, hr, e₀⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₀
  subst e₀
  clear hr₀
  change r ∈ (lawWith (under (host S g z) (answer enc mat Γ H E z.public)) _ _).support at hr
  have lt {i : Party p} (hi : i ∉ p.C) : i.val < #p.Cᶜ := not_le.1 (mt (hp.first i).2 hi)
  obtain ⟨⟨σ, u⟩, h₀, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨_, u₀⟩, h₀', hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨n₀, c₀, v₀⟩ := recorded hz hz₀ ha _ h₀ _ h₀'
  dsimp only at n₀ c₀ v₀ hr
  generalize ht : g (.hash (.task .keygen 0 none)) = task
  generalize hc : (⟨mixed z₀ z.public, [], σ, 0⟩ : Record p π) = c at c₀
  obtain ⟨⟨a, u₁⟩, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨n₁, c₁, -⟩, p₁, -⟩ := each_support (I := fun k u => u.1.procs.length = min k #p.Cᶜ ∧ u.1.record = some c ∧
      ∀ l, Valid enc g z u.2 l .link (.link [] (mixed z₀ z.public l).2) (σ l))
    (P := fun j (a : Sent p π) u => ∀ i : Party p, i.val = j → (i ∈ p.C → a.hello = none) ∧ (i ∉ p.C → ∃ x, u.1.procs[j]? = some x ∧
      Ready task x i ∧ x.batch = none ∧ a.hello = some (x.nonce, x.spare.1) ∧
      Valid enc g z u.2 i .hello (.hello task i x.nonce x.spare.1) (a.sigs i)))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      subst hc ht
      refine order_sure ?_
      dsimp only
      by_cases hi : i ∈ p.C
      · have := (hp.first i).1 hi
        simp only [drive, hu.2.1]
        refine Is.then (.each (v := fun _ => True) fun l => .signedBy (hu.2.2 l)) ?_
        rw [if_pos fun k => k.1 hi]
        exact .pure ⟨⟨by rw [hu.1]; omega, rfl, hu.2.2⟩, fun i' e => by cases Fin.ext e; exact ⟨fun _ => rfl, fun k => absurd hi k⟩,
          fun _ _ _ k => k⟩
      · have := lt hi
        have hl : u.1.procs.length = i := by rw [hu.1]; omega
        intro r hr
        obtain ⟨x, e, a₀, a₁, a₂, a₃, a₄, y, a₅⟩ := sure_start hz hi (by have := hp.procs; omega) hu.2.1 ha.1 hu.2.2 r hr
        refine ⟨⟨by rw [e, List.length_append, hl, List.length_singleton]; omega, a₀, fun l => a₅ ▸ (hu.2.2 l).cons y⟩, fun i' e' => ?_,
          fun j hj a k i' e' => ⟨(k i' e').1, fun hi' => ?_⟩⟩
        · cases Fin.ext e'
          exact ⟨fun k => absurd k hi, fun _ => ⟨x, by rw [e, ← hl]; exact List.getElem?_concat_length, a₁, a₂, a₃, a₄⟩⟩
        · obtain ⟨x', b₁, b₂, b₃, b₄, b₅⟩ := (k i' e').2 hi'
          exact ⟨x', by rw [e, List.getElem?_append_left (by omega), b₁], b₂, b₃, b₄, a₅ ▸ b₅.cons y⟩)
    _ ⟨by simp [n₀], c₀, v₀⟩ _ h₁
  simp only [zero_add] at n₁ c₁ p₁ hr
  have hN : #p.Cᶜ ≤ p.N := (card_le_univ _).trans (by simp)
  generalize hM : (fun i => (a i).hello) = M at hr
  have hM (i) : M i = (a i).hello := (congrFun hM i).symm
  have hC (l) : (M l).isSome ↔ l ∉ p.C := by
    rw [hM]
    by_cases hl : l ∈ p.C
    · simp [(p₁ l l rfl).1 hl, hl]
    · obtain ⟨x, -, -, -, e, -⟩ := (p₁ l l rfl).2 hl
      simp [e, hl]
  obtain ⟨⟨d, u₂⟩, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨n₂, c₂, -⟩, p₂, -⟩ := each_support (I := fun k u => u.1.procs.length = #p.Cᶜ ∧ u.1.record = some c ∧
      (∀ l, ∀ m ∈ M l, Valid enc g z u.2 l .hello (.hello task l m.1 m.2) ((a l).sigs l)) ∧
      ∀ i ∉ p.C, k ≤ i.val → ∃ x, u.1.procs[i.val]? = some x ∧ Ready task x i ∧ x.batch = none ∧ M i = some (x.nonce, x.spare.1))
    (P := fun j (o : Sent p π) u => ∀ i : Party p, i.val = j → (i ∈ p.C → o.head = none) ∧ (i ∉ p.C → ∃ x k, u.1.procs[j]? = some x ∧
      Ready task x i ∧ Dealt S g z task M i k x ∧ o.head = x.own ∧
      Valid enc g z u.2 i .header (.head (sidOf g task M) i (headOf S g z task M i k)) (o.sigs i)))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨i₁, i₂, i₃, i₄⟩ := hu
      refine order_sure ?_
      dsimp only
      by_cases hi : i ∈ p.C
      · have := (hp.first i).1 hi
        simp only [drive, Move.proc, List.getElem?_eq_none (i₁.trans_le this), i₂]
        exact .pure ⟨⟨i₁, i₂, i₃, fun l hl k => i₄ l hl (by omega)⟩,
          fun i' e => by cases Fin.ext e; exact ⟨fun _ => rfl, fun k => absurd hi k⟩, fun _ _ _ k => k⟩
      · obtain ⟨x, hx, a₁, a₂, a₃⟩ := i₄ i hi le_rfl
        simp only [drive, Move.proc, hx, i₂]
        refine (sure_deal hz hi a₁ a₂ a₃ hC hp.size i₃).map _ fun o b' ⟨k, b₁, b₂, b₄, b₅, y, b₆⟩ => ?_
        refine ⟨⟨by simpa using i₁, rfl, fun l m hm => b₆ ▸ (i₃ l m hm).cons y, fun l hl k => ?_⟩, fun i' e' => ?_,
          fun j hj a k i' e' => ⟨(k i' e').1, fun hi' => ?_⟩⟩
        · rw [List.getElem?_set_ne (by omega)]; exact i₄ l hl (by omega)
        · cases Fin.ext e'
          exact ⟨fun k => absurd k hi, fun _ => ⟨_, k, List.getElem?_set_self (i₁ ▸ lt hi), b₁, b₂, b₄, b₅⟩⟩
        · obtain ⟨x', k', c₁, c₂, c₃, c₅, c₆⟩ := (k i' e').2 hi'
          exact ⟨x', k', by rw [List.getElem?_set_ne (by omega), c₁], c₂, c₃, c₅, b₆ ▸ c₆.cons y⟩)
    _ ⟨by rw [n₁]; omega, c₁, fun l m hm => by
      obtain ⟨x, -, -, -, e, v⟩ := (p₁ l l rfl).2 ((hC l).1 (by rw [Option.mem_def.1 hm]; rfl))
      rw [hM, e] at hm; cases hm; exact v, fun l hl _ => by
      obtain ⟨x, a₁, a₂, a₃, e, -⟩ := (p₁ l l rfl).2 hl
      exact ⟨x, a₁, a₂, a₃, (hM l).trans e⟩⟩ _ h₂
  simp only [zero_add] at n₂ c₂ p₂ hr
  have hK (i : Party p) : ∃ k, i ∉ p.C → ∃ x, u₂.1.procs[i.val]? = some x ∧ Ready task x i ∧ Dealt S g z task M i k x ∧
      (d i).head = x.own ∧ Valid enc g z u₂.2 i .header (.head (sidOf g task M) i (headOf S g z task M i k)) ((d i).sigs i) := by
    by_cases hi : i ∈ p.C
    · exact ⟨0, fun k => absurd hi k⟩
    · obtain ⟨x, k, e⟩ := (p₂ i i rfl).2 hi
      exact ⟨k, fun _ => ⟨x, e⟩⟩
  obtain ⟨K, hK⟩ := axiomOfChoice hK
  have hd (i) : (d i).head = if i ∈ p.C then none else some (headOf S g z task M i (K i), parcels S g z task M i (K i)) := by
    split_ifs with hi
    · exact (p₂ i i rfl).1 hi
    · obtain ⟨x, -, -, e, e', -⟩ := hK i hi
      exact e'.trans e.2.1
  rw [lawWith_seq, query_is, PMF.pure_bind, lawWith_seq, query_is, PMF.pure_bind, ht, lawWith_seq,
    lawWith_each _ _ (fun i => if i ∈ p.C then 0 else gammaOf S g z task M i (K i)) _ fun i => by
      rw [hd i]; split_ifs
      exacts [rfl, by rw [Option.elim_some, lawWith_seq, query_is, PMF.pure_bind]; exact query_is _], PMF.pure_bind] at hr
  obtain ⟨⟨o, u₃⟩, h₃, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  obtain ⟨⟨n₃, -⟩, p₃, -⟩ := each_support (I := fun k u => u.1.procs.length = #p.Cᶜ ∧ u.1.record = some c ∧ u.2 = u₂.2 ∧
      ∀ i ∉ p.C, k ≤ i.val → u.1.procs[i.val]? = u₂.1.procs[i.val]?)
    (P := fun n (_ : Sent p π) u => ∀ j : Party p, j.val = n → j ∉ p.C → ∃ x, u.1.procs[n]? = some x ∧ Tested S g z task M K δ x j)
    _ 0 (fun j u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨i₁, i₀, i₂, i₃⟩ := hu
      refine order_sure ?_
      dsimp only
      by_cases hj : j ∈ p.C
      · have := (hp.first j).1 hj
        simp only [drive, Move.proc, List.getElem?_eq_none (i₁.trans_le this), i₀]
        exact .pure ⟨⟨i₁, i₀, i₂, fun l hl k => i₃ l hl (by omega)⟩, fun i' e k => by cases Fin.ext e; exact absurd hj k,
          fun _ _ _ k => k⟩
      · obtain ⟨x, hx, a₁, a₂, -⟩ := hK j hj
        simp only [drive, Move.proc, (i₃ j hj le_rfl).trans hx, i₀, a₂.1, Option.elim_some, step, a₁.halted, a₁.seen, Option.isSome_none,
          Bool.false_eq_true, or_self, if_false]
        refine (sure_test (K := K) (δ := δ) hp.ok hz hj a₁ hC hp.size.1 ?_ a₂ (fun i => by rw [hd i]; split_ifs <;> rfl) (fun i => ?_)
          (fun i hi => by obtain ⟨_, -, -, -, -, v⟩ := hK i hi; exact i₂ ▸ v) fun i γ => ?_).map _
          fun o b' ⟨b₁, b₂⟩ => ⟨⟨by simpa using i₁, rfl, b₁.trans i₂, fun l hl k => ?_⟩, fun i' e' _ => ?_, fun n hn a k i' e' hi' => ?_⟩
        · refine min_eq_left (hp.rows.trans_eq (congrArg _ (congrArg card ?_)))
          ext l; simp [listed, hC]
        · rw [hd i]
          by_cases hi : i ∈ p.C
          · simp [hi]
          · simp only [if_neg hi, Option.bind_some, parcels]
            by_cases e : i = j
            · rw [if_neg fun q => q.2 e.symm, if_neg fun q => q.2 e]; rfl
            · rw [if_pos ⟨hj, Ne.symm e⟩, if_pos ⟨hi, e⟩]; rfl
        · rw [listed_honest hC]
          exact hδ ..
        · rw [List.getElem?_set_ne (by omega)]; exact i₃ l hl (by omega)
        · cases Fin.ext e'
          exact ⟨_, List.getElem?_set_self (i₁ ▸ lt hj), b₂⟩
        · rw [List.getElem?_set_ne (by omega)]; exact k i' e' hi')
    _ ⟨n₂, c₂, rfl, fun _ _ _ => rfl⟩ _ h₃
  simp only [zero_add] at p₃
  exact ⟨n₃, task, M, K, listed_honest hC, fun j hj => p₃ j j rfl hj⟩
end Run
end Gyre.Keyed.Typed.Witness
