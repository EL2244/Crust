import Gyre.Links.Proof.HashTop
import Gyre.Links.Proof.ServiceBase
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Proof.Lift
import Gyre.Engine.Witness.Controls
import Common.Ladder.Proof.Each
/-! # Runs of the game with real digests on fixed tables: the honest parties start, deal and test -/
noncomputable section
namespace Gyre.Links.Hashed.Witness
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
variable (enc : Text p π → Bytes)
/-- A signature that passes on either service. -/
def Valid (z : Seeds p.N π) (b : Book p.N π) (i : Party p) (m : Text p π) (σ : Option π.sig.Sig) : Prop :=
  ∃ a, σ = some a ∧ π.checks (z.id i).1 (enc m) a ∧ (i, enc m) ∈ b.signed
variable {enc}
theorem Valid.cons {i m σ} (h : Valid enc z b i m σ) (y) : Valid enc z { b with signed := y :: b.signed } i m σ :=
  h.imp fun _ k => ⟨k.1, k.2.1, List.mem_cons_of_mem _ k.2.2⟩
theorem Is.signedBy {i m σ} (hi : i ∉ p.C) (h : Valid enc z b i m σ) : Is S g z (signedBy enc i m σ) b True := by
  obtain ⟨a, rfl, h₁, h₂⟩ := h
  refine (lawWith_call _ _ _).trans ?_
  simp [host, fixedly, service, serveWith, hi, h₁, h₂]
theorem Sure.sign (hz : Sound z) {i} (hi : i ∉ p.C) (m) {f : Option π.sig.Sig → Code p π β}
    (k : ∀ σ, Valid enc z { b with signed := (i, enc m) :: b.signed } i m σ → Sure S g z (f σ) { b with signed := (i, enc m) :: b.signed } P) :
    Sure S g z (use (.sign i (enc m)) >>= f) b P :=
  Sure.bind (P₀ := fun σ b' => b' = { b with signed := (i, enc m) :: b.signed } ∧ Valid enc z b' i m σ) (fun r hr => by
    rw [use, lawWith_call] at hr
    simp only [host, fixedly, service, serveWith, hi, if_false, dist_map, closed_self] at hr
    obtain ⟨σ, hσ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨a, rfl, ha⟩ := hz.sig i _ σ hσ
    exact ⟨rfl, a, rfl, ha, List.mem_cons_self⟩) fun σ _ e => by obtain ⟨rfl, e⟩ := e; exact k σ e
variable (S z) in
/-- The link from `i` to `l`, where no corrupt party has enrolled. -/
def link (i l : Party p) : Option (π.kem.CT × Key) :=
  if l ∈ p.C then none else some ((z.link i l).1, (uniformKey p.C S z l (z.link i l).1).getD (z.link i l).2)
theorem Is.link {i} (hi : i ∉ p.C) (hb : b.enrolled = fun _ => none) (l) : Is S g z (use (.link i l)) b (link S z i l) := by
  refine (lawWith_call _ _ _).trans ?_
  by_cases hl : l ∈ p.C <;> simp [host, fixedly, service, serveWith, Witness.link, hi, hl, hb]
theorem Is.decaps (hz : Sound z) {l} (hl : l ∉ p.C) (i) : Is S g z (use (.decaps l (z.link i l).1)) b
    ((uniformKey p.C S z l (z.link i l).1).getD (z.link i l).2) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [host, fixedly, service, serveWith, hl, if_false]
  cases uniformKey p.C S z l (z.link i l).1
  · rw [Option.elim_none, hz.kem]; rfl
  · rfl
end Fixed

section Moves
variable (S : Prop) (g : (x : In p π) → x.Out) (z : Seeds p.N π) (M : Hellos p π)
def sidOf : Digest := g (.hash (.list .keygen M ∅))
variable (i : Party p) (k : Party p → Key)
def stream (l : Party p) : Rows p Fq := trim (rows .keygen M) (g (.stream (k l) (sidOf g M) i l))
/-- The polynomials, parcels and header of dealer `i` on the keys `k`. -/
def polys : Rows p (Poly p) := fun t => through (listed M) i (stream g M i k · t)
def kappa (l : Party p) : Digest := g (.kappa (k l) (sidOf g M) i l)
def parcels : Wires p π.bare := fun l => ((M l).bind fun _ => link S z i l).map fun e =>
  ⟨false, e.1, k l + g (.mask false e.2 e.1 (sidOf g M) i l (kappa g M i k l)), kappa g M i k l,
    fun t => (polys g M i k t).at l - stream g M i k l t⟩
def digests : Digests p := fun l => (parcels S g z M i k l).map fun a => g (.hash (.parcel a))
def gamma : Ext Fq := g (.deal (sidOf g M) i (digests S g z M i k))
def headOf : Head p := ⟨digests S g z M i k, (header (rows .keygen M) (polys g M i k) (gamma S g z M i k)).sigma⟩
/-- A process of key generation that has not tested yet. -/
structure Ready (x : Proc p π) (i : Party p) : Prop where
  (party : x.party = i) (job : x.job = .keygen) (objected : x.objected = ∅) (seen : x.seen = none) (halted : x.halted = false)
/-- A parcel with its item moved. -/
def moved (δ : Rows p Fq) (a : Parcel p π) : Parcel p π := { a with item := a.item + δ }
/-- Where member `j` ends: it passes, on the moved points, exactly if no move changes the digest of a parcel. -/
def Tested (K : Party p → Party p → Key) (δ : Party p → Party p → Ext Fq → Rows p Fq) (x : Proc p π) (j : Party p) : Prop :=
  x.party = j ∧ x.batch = some (sidOf g M, M) ∧ x.own = some (headOf S g z M j (K j), parcels S g z M j (K j)) ∧
    if ∀ i ∉ p.C, ∀ a ∈ parcels S g z M i (K i) j,
      g (.hash (.parcel (moved (δ i j (gamma S g z M i (K i))) a))) = g (.hash (.parcel a)) then
    x.seen.isSome ∧ ∀ i ∉ p.C, x.points i = (fun t => (polys g M i (K i) t).at j) + δ i j (gamma S g z M i (K i)) else x.seen = none
variable {S g z M i k} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {b : Book p.N π} {s : State p π}

theorem sure_start (hz : Sound z) (hi : i ∉ p.C) (hn : s.procs.length < p.procs) :
    Sure S g z (drive enc Γ H E (.start i .keygen) s) b fun o b' => ∃ x, o.2.procs = s.procs ++ [x] ∧ Ready x i ∧ x.batch = none ∧
      o.1.hello = some (x.nonce, x.spare.1) ∧ Valid enc z b' i (.hello .keygen x.nonce x.spare.1) (o.1.sigs i) ∧
      ∃ y, b' = { b with signed := y :: b.signed } := by
  simp only [drive]
  rw [if_pos ⟨hi, hn, trivial⟩]
  exact .closed _ fun e => (Is.ask _).then (.sign hz hi _ fun σ h => .pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h, _, rfl⟩)
theorem sure_deal (hz : Sound z) (hi : i ∉ p.C) (hb : b.enrolled = fun _ => none) {x : Proc p π} {hs : Sigs p π} (hx : Ready x i)
    (hx' : x.batch = none) (hM : M i = some (x.nonce, x.spare.1)) (hC : ∀ l, (M l).isSome ↔ l ∉ p.C)
    (hT : p.T ≤ #p.Cᶜ ∧ #p.Cᶜ ≤ p.T + p.f) (hv : ∀ l, ∀ m ∈ M l, Valid enc z b l (.hello .keygen m.1 m.2) (hs l)) :
    Sure S g z (deal enc x M hs fun _ _ => none) b fun o b' => ∃ k, Ready o.2 i ∧ o.2.batch = some (sidOf g M, M) ∧
      o.2.own = some (headOf S g z M i k, parcels S g z M i k) ∧ o.1.head = o.2.own ∧
      Valid enc z b' i (.head (sidOf g M) (headOf S g z M i k)) (o.1.sigs i) ∧ ∃ y, b' = { b with signed := y :: b.signed } := by
  obtain ⟨rfl, hj, h₃, h₄, h₅⟩ := hx
  have card : #{l | (M l).isSome} = #p.Cᶜ := congrArg card (by ext l; simp [hC])
  unfold deal vetted
  rw [hj]
  refine Is.then (.bind (.each (v := fun _ => True) fun l => ?_) (.bind (.each fun l => .each fun _ => .pure True) (.pure _))) ?_
  · rcases hl : M l with _ | m
    · exact .pure _
    · exact .signedBy ((hC l).1 (by rw [hl]; rfl)) (hv l m hl)
  rw [if_neg (not_not.2 ⟨hx', hM, fun _ => trivial, fun _ _ => trivial⟩)]
  rw [show ({y | ((fun _ _ => none : Party p → Sigs p π) y.1 y.2).isSome} : Finset (Party p × Party p)) = ∅ by simp]
  refine Is.then (a := sidOf g M) (.ask _) ?_
  refine Is.then (.each (v := link S z x.party) fun l => by cases M l <;> exact .link hi hb l) ?_
  rw [if_neg (not_not.2 ⟨card ▸ hT.1, card ▸ hT.2, fun l hl => by simp [link, (hC l).1 hl]⟩)]
  refine .sample _ fun k => ?_
  refine Is.then (a := kappa g M x.party k) (.each fun l => .ask _) ?_
  refine Is.then (a := stream g M x.party k) (.each fun l => .map _ (.ask _)) ?_
  refine Is.then (a := parcels S g z M x.party k) (.each fun l => ?_) ?_
  · unfold parcels
    cases (M l).bind fun _ => link S z x.party l
    · exact .pure _
    · exact .map _ (.map _ (.ask _))
  refine Is.then (a := digests S g z M x.party k) (.each fun l => ?_) ?_
  · unfold digests
    cases parcels S g z M x.party k l
    · exact .pure _
    · exact .map _ (.ask _)
  exact (Is.ask _).then (.sign hz hi _ fun σ h => .pure ⟨k, ⟨rfl, rfl, h₃, h₄, h₅⟩, rfl, rfl, rfl, h, _, rfl⟩)
theorem is_unmask (hz : Sound z) {x : Proc p π} (hj : x.party ∉ p.C) (ho : x.objected = ∅) (sid i) (k : Key) (item) {K : Key} {κ : Digest}
    (hK : K = (uniformKey p.C S z x.party (z.link i x.party).1).getD (z.link i x.party).2) (hκ : κ = g (.kappa k sid i x.party)) :
    Is S g z (unmask x sid i ⟨false, (z.link i x.party).1, k + g (.mask false K (z.link i x.party).1 sid i x.party κ), κ, item⟩ none) b
      (some k) := by
  subst hK
  unfold unmask
  rw [if_neg (by simp [ho])]
  dsimp only
  rw [decide_eq_false (by simp), if_neg (by simp)]
  refine Is.bind (Is.decaps hz hj i) (Is.bind (Is.ask _) ?_)
  rw [add_sub_cancel_right]
  refine Is.bind (Is.ask _) ?_
  rw [if_pos hκ.symm]
  exact .pure _
theorem sure_test (hz : Sound z) {j} (hj : j ∉ p.C) {x : Proc p π} (hx : Ready x j) {K : Party p → Party p → Key}
    {h : Party p → Option (Head p)} {w : Wires p π.bare} {σ : Sigs p π} {δ : Party p → Rows p Fq}
    (hC : ∀ l, (M l).isSome ↔ l ∉ p.C) (hT : p.T ≤ #p.Cᶜ) (hr : rows .keygen M = p.rows)
    (own : x.own.map (·.1) = some (headOf S g z M j (K j))) (hh : ∀ i, h i = if i ∈ p.C then none else some (headOf S g z M i (K i)))
    (hw : ∀ i, w i = if i ∈ p.C then none else (parcels S g z M i (K i) j).map (moved (δ i)))
    (hv : ∀ i ∉ p.C, Valid enc z b i (.head (sidOf g M) (headOf S g z M i (K i))) (σ i))
    (hδ : ∀ i, total (gamma S g z M i (K i)) (δ i) = 0) :
    Sure S g z (test enc x (sidOf g M) M p.Cᶜ h w σ fun _ => none) b fun o b' => b' = b ∧ o.2.party = j ∧ o.2.batch = x.batch ∧
      o.2.own = x.own ∧ if ∀ i ∉ p.C, ∀ a ∈ parcels S g z M i (K i) j, g (.hash (.parcel (moved (δ i) a))) = g (.hash (.parcel a)) then
        o.2.seen.isSome ∧ ∀ i ∉ p.C, o.2.points i = (fun t => (polys g M i (K i) t).at j) + δ i else o.2.seen = none := by
  obtain ⟨rfl, hjob, h₃, h₄, h₅⟩ := hx
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((hC _).2 hj)
  let e (i : Party p) : π.kem.CT × Key := ((z.link i x.party).1, (uniformKey p.C S z x.party (z.link i x.party).1).getD (z.link i x.party).2)
  let a (i : Party p) : Parcel p π := ⟨false, (e i).1, K i x.party + g (.mask false (e i).2 (e i).1 (sidOf g M) i x.party
    (kappa g M i (K i) x.party)), kappa g M i (K i) x.party, fun t => (polys g M i (K i) t).at x.party - stream g M i (K i) x.party t⟩
  have ha (i) : parcels S g z M i (K i) x.party = some (a i) := by simp only [parcels, hm, link, hj, if_false]; rfl
  simp only [ha, Option.map_some] at hw
  simp only [ha, Option.mem_def, Option.some.injEq, forall_eq']
  unfold test signed opened
  refine Is.then (.map _ (.each (v := fun _ => True) fun i => ?_)) ?_
  · rw [hh i]; split_ifs with hi
    exacts [.pure _, .signedBy hi (hv i hi)]
  rw [if_neg (not_not.2 fun _ => trivial)]
  refine Is.then (.bind (.each (v := fun i => if i ∈ p.C then none else some (g (.hash (.parcel (moved (δ i) (a i)))))) fun i => ?_)
    (.bind (.each (v := fun i => if i ∈ p.C then 0 else gamma S g z M i (K i)) fun i => ?_) (.pure _))) ?_
  · rw [hw i]; split_ifs
    exacts [.pure _, .map _ (.ask _)]
  · rw [hh i]; split_ifs
    exacts [.pure _, .ask _]
  dsimp only
  by_cases hg : ∀ i ∉ p.C, g (.hash (.parcel (moved (δ i) (a i)))) = g (.hash (.parcel (a i)))
  swap
  · rw [if_pos fun k => hg fun i hi => by
      have := k.1.2.2 i
      rw [hh i, if_neg hi, if_neg hi] at this
      simpa only [headOf, digests, ha, Option.map_some, Option.some.injEq] using this.2.2.2]
    exact .pure ⟨rfl, rfl, rfl, rfl, by rw [if_neg hg]; exact h₄⟩
  rw [if_neg (not_not.2 ⟨⟨mem_compl.2 hj, hT, fun i => by
    rw [hh i, hw i]
    split_ifs with hi
    · exact ⟨by simpa using hi, rfl⟩
    · exact ⟨mem_compl.2 hi, (hC i).2 hi, rfl, by simp only [headOf, digests, ha, hg i hi]; rfl⟩⟩, by rw [own, hh, if_neg hj]⟩)]
  refine Is.then (.each (v := fun i => if i ∈ p.C then none else some (K i x.party)) fun i => ?_) ?_
  · rw [hw i]; split_ifs
    · exact .pure _
    · exact is_unmask hz hj h₃ _ i _ _ rfl rfl
  rw [if_neg (by
    rintro ⟨i, hi⟩
    obtain ⟨h₁, u, hu, -⟩ := (mem_filter.1 hi).2
    rw [hw i] at hu
    dsimp only at h₁
    split_ifs at h₁ hu
    cases hu)]
  refine Is.then (.each (v := fun i => if i ∈ p.C then 0 else (fun t => (polys g M i (K i) t).at x.party) + δ i) fun i => ?_) ?_
  · dsimp only; rw [hw i]; split_ifs
    · exact .pure _
    · have := (Is.ask (S := S) (g := g) (z := z) (b := b) (.stream (K i x.party) (sidOf g M) i x.party)).map
        fun v : Rows p Fq => trim (rows x.job M) v + (moved (δ i) (a i)).item
      rwa [show trim (rows x.job M) _ + (moved (δ i) (a i)).item = (fun t => (polys g M i (K i) t).at x.party) + δ i by
        rw [hjob]; funext t; simp [moved, a, stream]; ring] at this
  rw [if_pos fun i hi => ?_]
  · exact (Is.map _ (.ask _)).sure ⟨rfl, rfl, rfl, rfl, by rw [if_pos hg]; exact ⟨rfl, fun i hi => if_neg hi⟩⟩
  · have hi := mem_compl.1 hi
    simp only [hi, if_false, Option.isSome_some, true_and, hh i, Option.mem_def, Option.some.injEq, forall_eq', total_add, hδ, add_zero]
    have : trim p.rows (polys g M i (K i)) = polys g M i (K i) := funext fun t => if_neg (by omega)
    simp only [headOf, header, hr, this]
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
/-- It has all parties start, deal and test, and carries their messages. It reads each challenge `γ` and then moves the item
from `i` to `j` by `δ i j γ`. -/
def courier (δ : Party p → Party p → Ext Fq → Rows p Fq) : Adversary p π := fun _ => do
  let a ← each p.N fun i => order (.start i .keygen)
  let M : Hellos p π := fun i => (a i).hello
  let d ← each p.N fun i => order (.deal i M (fun l => (a l).sigs l) fun _ _ => none)
  let sid : Digest ← query (.hash (.list .keygen M ∅))
  let γ ← each p.N fun i => (d i).head.elim (pure 0) fun h => query (.deal sid i h.1.digests)
  let _ ← each p.N fun j => order (.test j p.Cᶜ (fun i => (d i).head.map (·.1))
    (fun i => ((d i).head.bind (·.2 j)).map (moved (δ i j (γ i)))) (fun i => (d i).sigs i) fun _ => none)
  pure (0, [], ⟨[], 0, fun _ => false⟩)

section Run
variable {S : Prop} {g : (x : In p π) → x.Out} {z : Seeds p.N π} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem order_sure {x : Move p π} {u : State p π × Book p.N π} {P : Sent p π × State p π × Book p.N π → Prop}
    (h : Sure S g z (drive enc Γ H E x u.1) u.2 fun o b => P (o.1, o.2, b)) :
    ∀ r ∈ (lawWith (under (host S g z) (answer enc Γ H E)) (order x) u).support, P r := fun r hr => by
  rw [order, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h y hy
theorem query_is {x : In p π} (u : State p π × Book p.N π) (hx : answer enc Γ H E (.inl x) u.1 = (·, u.1) <$> ask x := by rfl) :
    lawWith (under (host S g z) (answer enc Γ H E)) (query x) u = .pure (g x, u) := by
  refine (lawWith_call _ _ _).trans ?_
  rw [under, hx, (Is.ask x).map]
  exact PMF.pure_map _ _
theorem Sure.map {c : Code p π α} {b P₀} {P : β → Book p.N π → Prop} (h : Sure S g z c b P₀) (f : α → β)
    (k : ∀ a b', P₀ a b' → P (f a) b') : Sure S g z (f <$> c) b P := h.bind fun a b' e => .pure (k a b' e)
theorem courier_runs (hp : Tidy p) (hz : Sound z) {δ : Party p → Party p → Ext Fq → Rows p Fq} (hδ : ∀ i j γ, total γ (δ i j γ) = 0)
    (keys) : Sure S g z (served enc Γ H E (courier δ) keys) .empty fun o _ => o.2.procs.length = #p.Cᶜ ∧
      ∃ M K, (∀ l, (M l).isSome ↔ l ∉ p.C) ∧ ∀ j ∉ p.C, ∃ x, o.2.procs[j.val]? = some x ∧ Tested S g z M K δ x j := by
  intro r₀ hr₀
  rw [served, lawWith_serve] at hr₀
  obtain ⟨r, hr, e₀⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₀
  subst e₀
  clear hr₀
  change r ∈ (lawWith (under (host S g z) (answer enc Γ H E)) _ _).support at hr
  have lt {i : Party p} (hi : i ∉ p.C) : i.val < #p.Cᶜ := not_le.1 (mt (hp.first i).2 hi)
  obtain ⟨⟨a, u₁⟩, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨n₁, e₁⟩, p₁, -⟩ := each_support (I := fun k u => u.1.procs.length = min k #p.Cᶜ ∧ u.2.enrolled = fun _ => none)
    (P := fun j (a : Sent p π) u => ∀ i : Party p, i.val = j → (i ∈ p.C → a.hello = none) ∧ (i ∉ p.C → ∃ x, u.1.procs[j]? = some x ∧
      Ready x i ∧ x.batch = none ∧ a.hello = some (x.nonce, x.spare.1) ∧ Valid enc z u.2 i (.hello .keygen x.nonce x.spare.1) (a.sigs i)))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      refine order_sure ?_
      dsimp only
      by_cases hi : i ∈ p.C
      · have := (hp.first i).1 hi
        simp only [drive]
        rw [if_neg fun k => k.1 hi]
        exact .pure ⟨⟨by rw [hu.1]; omega, hu.2⟩, fun i' e => by cases Fin.ext e; exact ⟨fun _ => rfl, fun k => absurd hi k⟩,
          fun _ _ _ k => k⟩
      · have := lt hi
        have hl : u.1.procs.length = i := by rw [hu.1]; omega
        intro r hr
        obtain ⟨x, e, a₁, a₂, a₃, a₄, y, a₅⟩ := sure_start hz hi (by have := hp.procs; omega) r hr
        refine ⟨⟨by rw [e, List.length_append, hl, List.length_singleton]; omega, a₅ ▸ hu.2⟩, fun i' e' => ?_, fun j hj a k i' e' =>
          ⟨(k i' e').1, fun hi' => ?_⟩⟩
        · cases Fin.ext e'
          exact ⟨fun k => absurd k hi, fun _ => ⟨x, by rw [e, ← hl]; exact List.getElem?_concat_length, a₁, a₂, a₃, a₄⟩⟩
        · obtain ⟨x', b₁, b₂, b₃, b₄, b₅⟩ := (k i' e').2 hi'
          exact ⟨x', by rw [e, List.getElem?_append_left (by omega), b₁], b₂, b₃, b₄, a₅ ▸ b₅.cons y⟩)
    _ ⟨by simp, rfl⟩ _ h₁
  simp only [zero_add] at n₁ e₁ p₁ hr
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
  obtain ⟨⟨n₂, -⟩, p₂, -⟩ := each_support (I := fun k u => u.1.procs.length = #p.Cᶜ ∧ u.2.enrolled = (fun _ => none) ∧
      (∀ l, ∀ m ∈ M l, Valid enc z u.2 l (.hello .keygen m.1 m.2) ((a l).sigs l)) ∧
      ∀ i ∉ p.C, k ≤ i.val → ∃ x, u.1.procs[i.val]? = some x ∧ Ready x i ∧ x.batch = none ∧ M i = some (x.nonce, x.spare.1))
    (P := fun j (o : Sent p π) u => ∀ i : Party p, i.val = j → (i ∈ p.C → o.head = none) ∧ (i ∉ p.C → ∃ x k, u.1.procs[j]? = some x ∧
      Ready x i ∧ x.batch = some (sidOf g M, M) ∧ x.own = some (headOf S g z M i k, parcels S g z M i k) ∧ o.head = x.own ∧
      Valid enc z u.2 i (.head (sidOf g M) (headOf S g z M i k)) (o.sigs i)))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨i₁, i₂, i₃, i₄⟩ := hu
      refine order_sure ?_
      dsimp only
      by_cases hi : i ∈ p.C
      · have := (hp.first i).1 hi
        simp only [drive, Move.proc, List.getElem?_eq_none (i₁.trans_le this)]
        exact .pure ⟨⟨i₁, i₂, i₃, fun l hl k => i₄ l hl (by omega)⟩,
          fun i' e => by cases Fin.ext e; exact ⟨fun _ => rfl, fun k => absurd hi k⟩, fun _ _ _ k => k⟩
      · obtain ⟨x, hx, a₁, a₂, a₃⟩ := i₄ i hi le_rfl
        simp only [drive, Move.proc, hx]
        refine (sure_deal hz hi i₂ a₁ a₂ a₃ hC hp.size i₃).map _ fun o b' ⟨k, b₁, b₂, b₃, b₄, b₅, y, b₆⟩ => ?_
        refine ⟨⟨by simpa using i₁, b₆ ▸ i₂, fun l m hm => b₆ ▸ (i₃ l m hm).cons y, fun l hl k => ?_⟩, fun i' e' => ?_,
          fun j hj a k i' e' => ⟨(k i' e').1, fun hi' => ?_⟩⟩
        · rw [List.getElem?_set_ne (by omega)]; exact i₄ l hl (by omega)
        · cases Fin.ext e'
          exact ⟨fun k => absurd k hi, fun _ => ⟨_, k, List.getElem?_set_self (i₁ ▸ lt hi), b₁, b₂, b₃, b₄, b₅⟩⟩
        · obtain ⟨x', k', c₁, c₂, c₃, c₄, c₅, c₆⟩ := (k i' e').2 hi'
          exact ⟨x', k', by rw [List.getElem?_set_ne (by omega), c₁], c₂, c₃, c₄, c₅, b₆ ▸ c₆.cons y⟩)
    _ ⟨by rw [n₁]; omega, e₁, fun l m hm => by
      obtain ⟨x, -, -, -, e, v⟩ := (p₁ l l rfl).2 ((hC l).1 (by rw [Option.mem_def.1 hm]; rfl))
      rw [hM, e] at hm; cases hm; exact v, fun l hl _ => by
      obtain ⟨x, a₁, a₂, a₃, e, -⟩ := (p₁ l l rfl).2 hl
      exact ⟨x, a₁, a₂, a₃, (hM l).trans e⟩⟩ _ h₂
  simp only [zero_add] at n₂ p₂ hr
  have hK (i : Party p) : ∃ k, i ∉ p.C → ∃ x, u₂.1.procs[i.val]? = some x ∧ Ready x i ∧
      x.batch = some (sidOf g M, M) ∧ x.own = some (headOf S g z M i k, parcels S g z M i k) ∧ (d i).head = x.own ∧
      Valid enc z u₂.2 i (.head (sidOf g M) (headOf S g z M i k)) ((d i).sigs i) := by
    by_cases hi : i ∈ p.C
    · exact ⟨0, fun k => absurd hi k⟩
    · obtain ⟨x, k, e⟩ := (p₂ i i rfl).2 hi
      exact ⟨k, fun _ => ⟨x, e⟩⟩
  obtain ⟨K, hK⟩ := axiomOfChoice hK
  have hd (i) : (d i).head = if i ∈ p.C then none else some (headOf S g z M i (K i), parcels S g z M i (K i)) := by
    split_ifs with hi
    · exact (p₂ i i rfl).1 hi
    · obtain ⟨x, -, -, -, e, e', -⟩ := hK i hi
      exact e'.trans e
  rw [lawWith_seq, query_is, PMF.pure_bind, lawWith_seq,
    lawWith_each _ _ (fun i => if i ∈ p.C then 0 else gamma S g z M i (K i)) _ fun i => by
      rw [hd i]; split_ifs; exacts [rfl, query_is _], PMF.pure_bind] at hr
  obtain ⟨⟨o, u₃⟩, h₃, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  obtain ⟨⟨n₃, -⟩, p₃, -⟩ := each_support (I := fun k u => u.1.procs.length = #p.Cᶜ ∧ u.2 = u₂.2 ∧
      ∀ i ∉ p.C, k ≤ i.val → u.1.procs[i.val]? = u₂.1.procs[i.val]?)
    (P := fun n (_ : Sent p π) u => ∀ j : Party p, j.val = n → j ∉ p.C → ∃ x, u.1.procs[n]? = some x ∧ Tested S g z M K δ x j)
    _ 0 (fun j u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨i₁, i₂, i₃⟩ := hu
      refine order_sure ?_
      dsimp only
      by_cases hj : j ∈ p.C
      · have := (hp.first j).1 hj
        simp only [drive, Move.proc, List.getElem?_eq_none (i₁.trans_le this)]
        exact .pure ⟨⟨i₁, i₂, fun l hl k => i₃ l hl (by omega)⟩, fun i' e k => by cases Fin.ext e; exact absurd hj k, fun _ _ _ k => k⟩
      · obtain ⟨x, hx, a₁, a₂, a₃, -⟩ := hK j hj
        simp only [drive, Move.proc, (i₃ j hj le_rfl).trans hx, a₂, Option.elim_some, step, a₁.halted, a₁.seen, Option.isSome_none,
          Bool.false_eq_true, or_self, if_false]
        refine (sure_test (K := K) (δ := fun i => δ i j (gamma S g z M i (K i))) hz hj a₁ hC hp.size.1 ?_ (by rw [a₃]; rfl)
          (fun i => by rw [hd i]; split_ifs <;> rfl) (fun i => by rw [hd i]; split_ifs <;> rfl)
          (fun i hi => by obtain ⟨_, -, -, -, -, -, v⟩ := hK i hi; exact i₂ ▸ v) fun _ => hδ ..).map _
          fun o b' ⟨b₁, b₂, b₃, b₄, b₅⟩ => ⟨⟨by simpa using i₁, b₁.trans i₂, fun l hl k => ?_⟩, fun i' e' _ => ?_, fun n hn a k i' e' hi' => ?_⟩
        · refine min_eq_left (hp.rows.trans_eq (congrArg _ (congrArg card ?_)))
          ext l; simp [listed, hC]
        · rw [List.getElem?_set_ne (by omega)]; exact i₃ l hl (by omega)
        · cases Fin.ext e'
          exact ⟨_, List.getElem?_set_self (i₁ ▸ lt hj), b₂, b₃.trans a₂, b₄.trans a₃, b₅⟩
        · rw [List.getElem?_set_ne (by omega)]; exact k i' e' hi')
    _ ⟨n₂, rfl, fun _ _ _ => rfl⟩ _ h₃
  simp only [zero_add] at p₃
  exact ⟨n₃, M, K, hC, fun j hj => p₃ j j rfl hj⟩
end Run
end Gyre.Links.Hashed.Witness
