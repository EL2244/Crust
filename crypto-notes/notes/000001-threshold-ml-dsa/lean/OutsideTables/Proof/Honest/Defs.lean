import OutsideTables.Statement.Honest
import Common.Tools.Law
import Common.Tools.Prog

/-! # What the five actions must meet, and what a served list tells -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal signature Valid)
open MoulinTables (Name Item Position Plus Fp Result firstRank chalAt hashAt statistic offset committed)
open Moulin (Digits)
variable {p : Profile}

/-! ## Ends of a run -/
section Ends
variable {Q σ α β : Type} {A : Q → Type} (h : (x : Q) → σ → PMF (A x × σ))
/-- Each end of the program from the state `s` meets `P`. -/
def All (c : Prog Q A α) (s : σ) (P : α → σ → Prop) : Prop := ∀ r ∈ (lawWith h c s).support, P r.1 r.2
/-- The host that takes a possible answer which meets `want`, where there is one. -/
def prefer (want : (x : Q) → σ → A x × σ → Prop) (x : Q) (s : σ) : PMF (A x × σ) :=
  if e : ∃ r ∈ (h x s).support, want x s r then pure e.choose else h x s
variable {h} {c : Prog Q A α} {s : σ} {P P' : α → σ → Prop}
theorem All.pure {a : α} (e : P a s) : All h (pure a) s P := fun r hr => by rw [mem_lawWith_pure.1 hr]; exact e
theorem All.bind {f : α → Prog Q A β} {M : α → σ → Prop} {P : β → σ → Prop} (a : All h c s M) (b : ∀ x t, M x t → All h (f x) t P) :
    All h (c >>= f) s P := fun r hr => by obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr; exact b _ _ (a y hy) r hr
theorem All.map {f : α → β} {P : β → σ → Prop} (a : All h c s fun x t => P (f x) t) : All h (f <$> c) s P := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact a y hy
theorem All.mono (a : All h c s P) (m : ∀ x t, P x t → P' x t) : All h c s P' := fun r hr => m _ _ (a r hr)
theorem All.and (a : All h c s P) (b : All h c s P') : All h c s fun x t => P x t ∧ P' x t := fun r hr => ⟨a r hr, b r hr⟩
theorem All.call {x : Q} {P : A x → σ → Prop} (a : ∀ r ∈ (h x s).support, P r.1 r.2) : All h (call x) s P := fun r hr => a r (by rwa [lawWith_call] at hr)
theorem All.mapM {ι : Type} {f : ι → Prog Q A α} {Inv : List ι → List α → σ → Prop} (l done : List ι) (out : List α) {s : σ}
    (step : ∀ d j rest o t, done ++ l = d ++ j :: rest → Inv d o t → All h (f j) t fun x u => Inv (d ++ [j]) (o ++ [x]) u)
    (i : Inv done out s) : All h (l.mapM f) s fun o t => Inv (done ++ l) (out ++ o) t := by
  induction l generalizing done out s with
  | nil => rw [List.mapM_nil]; exact .pure (by simpa using i)
  | cons j l ih =>
    rw [List.mapM_cons]
    refine (step done j l out s rfl i).bind fun x t k => (ih (done ++ [j]) (out ++ [x]) (fun d j' rest o t e => step d j' rest o t (by simpa using e)) k).bind
      fun o u m => .pure (by simpa using m)
theorem All.forM {ι : Type} {f : ι → Prog Q A Unit} {Inv : List ι → σ → Prop} (l done : List ι) {s : σ}
    (step : ∀ d j rest t, done ++ l = d ++ j :: rest → Inv d t → All h (f j) t fun _ u => Inv (d ++ [j]) u)
    (i : Inv done s) : All h (l.forM f) s fun _ t => Inv (done ++ l) t := by
  induction l generalizing done s with
  | nil => exact .pure (by simpa using i)
  | cons j l ih =>
    exact (step done j l s rfl i).bind fun x t k => (ih (done ++ [j]) (fun d j' rest t e => step d j' rest t (by simpa using e)) k).mono fun _ _ m => by simpa using m
/-- Calls that keep an invariant, each with its own result. -/
theorem All.each {n : ℕ} {f : Fin n → Prog Q A α} {Inv : σ → Prop} {out : Fin n → α → Prop}
    (step : ∀ i t, Inv t → All h (f i) t fun x u => Inv u ∧ out i x) (i : Inv s) : All h (each n f) s fun o t => Inv t ∧ ∀ i, out i (o i) := by
  induction n generalizing s with
  | zero => exact .pure ⟨i, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ]
    exact (step 0 s i).bind fun x t k => (ih (fun i => step i.succ) k.1).bind fun o u m => .pure ⟨m.1, Fin.cases k.2 m.2⟩
theorem mem_prefer {want} {x : Q} {r} (hr : r ∈ (prefer h want x s).support) : r ∈ (h x s).support ∧ ((∃ r ∈ (h x s).support, want x s r) → want x s r) := by
  unfold prefer at hr
  split_ifs at hr with e
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨e.choose_spec.1, fun _ => e.choose_spec.2⟩
  · exact ⟨hr, fun x => absurd x e⟩
/-- The ends beside a host with fewer answers are ends. -/
theorem mem_of_sub {h' : (x : Q) → σ → PMF (A x × σ)} (sub : ∀ x s, (h' x s).support ⊆ (h x s).support) {r} (hr : r ∈ (lawWith h' c s).support) :
    r ∈ (lawWith h c s).support := by
  induction c generalizing s with
  | ret a => exact hr
  | draw l k ih => obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b hr⟩
  | ask x k ih => obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨z, sub _ _ hz, ih _ hr⟩
/-- An invariant of the host holds at each end. -/
theorem All.inv {Inv : σ → Prop} (step : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (c : Prog Q A α) (i : Inv s) : All h c s fun _ t => Inv t := by
  induction c generalizing s with
  | ret a => exact .pure i
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b i r hr
  | ask x k ih => intro r hr; obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih _ (step _ _ i z hz) r hr
end Ends

/-! ## The memory of the signers along a list -/
/-- The table of `H₊`. -/
abbrev Shifts (p : Profile) := Seeds p × Listing p × ℕ → Option Plus
section Memory
variable (H : Bytes → Out) (key : Key) (I : MoulinTables.Vault p.helpers) (Cs : Finset p.Holder) (l : Listing p) (e : Seeds p)
/-- Pick on the shift `y`. -/
def pickAt (i : ℕ) (y : Plus) : Option Pick := let x := l.at i; let L : MoulinTables.Listing p.helpers := ⟨∅, l.msg, 0, []⟩
  (firstRank (chalAt H key L x y)).map fun j => ⟨hashAt H key L x y j, p.helpers.chosen key.1.2 x.commit y j, chalAt H key L x y j⟩
/-- The true number. -/
def number (i : ℕ) (π : Pick) : Fp := statistic key.2 (I.nonces (l.at i).attempt) π.chal + (I.kits (l.at i).kit).mask
/-- The marks of a signer that has answered `i` positions and masked `done`. -/
def marksAt (i done : ℕ) (m : Item → Mark) (y : Item) : Mark :=
  if y = .coin l.coin ∨ ∃ x ∈ l.positions.take i, y = .attempt x.attempt ∨ y = .kit x.kit then .spent else
    if ∃ x ∈ l.positions.take done, y = .kit x.kit then .masked l.coin else if y ∈ l.items then .listed l.coin else m y
/-- Its record, with `opened` true numbers told, `a` positions answered and `r` refused. -/
def openAt (picks : List Pick) (opened a r : ℕ) : Open p :=
  { list := l, seeds := some e, picks, told k := if k < opened then picks[k]?.map (number key I l k) else none, answered := {k | k < a}, refused := {k | k < r} }
/-- What serving a list leaves alone. -/
structure Frame (B₀ B : Book p) : Prop where
  (key : B.key = B₀.key) (orders : B.orders = B₀.orders) (took : B.took = B₀.took) (kept : B.kept = B₀.kept) (signed : B₀.signed ⊆ B.signed)
/-- The book before a list. -/
structure Ready (B : Book p) : Prop where
  key : B.key = some key.pub
  form : l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup
  some : (l.signers \ Cs).Nonempty
  sets : ∀ y ∈ l.items, B.setOf y = B.setOf (.coin l.coin)
  free : ∀ j ∈ l.signers \ Cs, B.mark j (.coin l.coin) = .free ∧ (∀ y ∈ l.items, B.mark j y = .free) ∧
    B.listing j l.coin l.msg (l.positions.map fun x => (x.attempt, x.kit)) = l
/-- All positions with a pick are masked and opened, and the first `i` are answered and refused. -/
def Phase (picks : List Pick) (i : ℕ) (B₀ B : Book p) : Prop := Frame B₀ B ∧ ∀ j ∈ l.signers \ Cs,
  B.lists j l.coin = some (openAt key I l e picks picks.length i i) ∧ B.mark j = marksAt l i picks.length (B₀.mark j)
/-- After a showing of 1 at position `i`. -/
def Ended (i done : ℕ) (B₀ B : Book p) : Prop := Frame B₀ B ∧ ∀ j ∈ l.signers \ Cs,
  (∀ y, y ∉ l.items → y ≠ .coin l.coin → B₀.mark j y = .free → B.mark j y = .free) ∧
  ∀ n x, l.positions[n]? = some x → i < n → B.mark j (.attempt x.attempt) = .free ∧ (done ≤ n → B.mark j (.kit x.kit) = .free)
end Memory
/-- The list names items of the batch. -/
def OfBatch (v : Choices p) (s : Sealed p) (l : Listing p) : Prop := l.signers = v.signers ∧ (∃ c < 2, l.coin = nameOf 0 c ∧ l.sealed = s.2 c) ∧
  ∀ x ∈ l.positions, ∃ i < v.stock, ∃ i' < 2 * v.stock, x.attempt = nameOf 0 i ∧ x.kit = nameOf 0 i'
/-- The book after Take. -/
structure Stocked (key : Key) (Cs : Finset p.Holder) (v : Choices p) (w : ℕ → Digits) (s : Sealed p) (B : Book p) : Prop where
  (key : B.key = some key.pub) (order : B.orders 0 = some v.order)
  held : ∀ j ∈ v.signers \ Cs, (∀ y, v.order.Has 0 y → B.mark j y = .free) ∧ (∀ i, B.took j (nameOf 0 i) = w i) ∧ B.kept j 0 = s

/-! ## The five actions -/
/-- A host with the parts of its state that the claims read, an invariant, and what else holds along a list. -/
structure World (p : Profile) (Q : Type) (A : Q → Type) (σ τ : Type) where
  host : (x : Q) → σ → PMF (A x × σ)
  (book : σ → Book p) (shifts : σ → Shifts p) (Inv : σ → Prop)
  Along : Listing p → Seeds p → List (Pick × τ) → ℕ → σ → Prop
/-- The actions meet their claims, for nonces and kits `I` and the sums `Y` of the honest noises. -/
structure Meets {Q σ τ : Type} {A : Q → Type} (w : World p Q A σ τ) (hs : Hands p Q A τ) (H : Bytes → Out) (key : Key) (I : MoulinTables.Vault p.helpers)
    (Y : Name → Vec 5 Fq) (Cs : Finset p.Holder) (v : Choices p) (s₀ : Sealed p) : Prop where
  hash : ∀ x s, All w.host (hs.hash x) s fun o t => o = H x ∧ t = s
  plus : ∀ e l i s, w.Inv s → (w.book s).key = some key.pub → All w.host (hs.plus e l i) s fun y t => w.Inv t ∧ w.book t = w.book s ∧
    w.shifts t = update (w.shifts s) (e, l, i) (some y) ∧ (∀ y', w.shifts s (e, l, i) = some y' → y = y') ∧
    ∀ l' e' held i', w.Along l' e' held i' s → w.Along l' e' held i' t
  list : ∀ l s, OfBatch v s₀ l → w.Inv s → Ready key Cs l (w.book s) → All w.host (hs.list l) s fun e t => w.Inv t ∧ w.shifts t = w.shifts s ∧
    l.msg ∈ (w.book t).signed ∧ Phase key I Cs l e [] 0 (w.book s) (w.book t) ∧ w.Along l e [] 0 t
  ahead : ∀ l e held i B₀ s y π, OfBatch v s₀ l → w.Inv s → Ready key Cs l B₀ → Phase key I Cs l e (held.map (·.1)) i B₀ (w.book s) → w.Along l e held i s →
    i ≤ held.length → held.length < l.positions.length → w.shifts s (e, l, held.length) = some y → pickAt H key l held.length y = some π →
    All w.host (hs.ahead l held.length π) s fun x t => w.Inv t ∧ w.shifts t = w.shifts s ∧
      Phase key I Cs l e (held.map (·.1) ++ [π]) i B₀ (w.book t) ∧ w.Along l e (held ++ [(π, x)]) i t
  test : ∀ l e held i B₀ s π x, OfBatch v s₀ l → w.Inv s → Ready key Cs l B₀ → Phase key I Cs l e (held.map (·.1)) i B₀ (w.book s) → w.Along l e held i s →
    held.length ≤ l.positions.length → held[i]? = some (π, x) → All w.host (hs.test l i π x) s fun z t => w.Inv t ∧ w.shifts t = w.shifts s ∧
      if I.Passes key (l.at i) π.chal then z = some (Y (l.at i).attempt + modq (scale π.chal key.2.1)) ∧ Ended Cs l i held.length B₀ (w.book t)
      else z = none ∧ Phase key I Cs l e (held.map (·.1)) (i + 1) B₀ (w.book t) ∧ w.Along l e held (i + 1) t

/-! ## What the lists give -/
/-- Shifts are drawn at positions only. -/
def Tidy (T : Shifts p) : Prop := ∀ e l i, T (e, l, i) ≠ none → i < l.positions.length
/-- The terms of each attempt have the right number and sum, and the noise joins the honest sums and those of corrupt makers. -/
def Sums (key : Key) (C : Finset p.Helper) (v : Choices p) (terms : ℕ → List (Vec 6 Fq)) (Y : Name → Vec 5 Fq) (noise : Name → Vec 5 Fq × Vec 6 Fq) : Prop :=
  ∀ i < v.stock, let n := nameOf 0 i
    (terms i).length = p.T₂ ∧ (terms i).sum = key.1.2.app (noise n).1 + (noise n).2 ∧ (noise n).1 = Y n + modq (v.helped C n).1
/-- The point at which all tests pass: zero shifts and nonces, the noise `(-o₀, 0)`, and kits that refuse below `i` and pass from `i` on. -/
structure Quiet (H : Bytes → Out) (key : Key) (v : Choices p) (msg msg' : Bytes) (i : ℕ) (V : Vault p) (noise : Name → Vec 5 Fq × Vec 6 Fq) : Prop where
  still : ∀ z y, V.shifts z = some y → y = fun _ => 4
  noise : ∀ n < v.stock, noise (nameOf 0 n) = (-offset 0, 0)
  kits : ∀ n < 2 * v.stock, let a := if n ≤ i then n else i + 1
    let c := sampleInBall (H (MoulinCores.commitment H key.pub.pk (if n ≤ i then msg else msg') 0))
    ((V.items.kits (nameOf 0 n)).Passes .three (MoulinTables.index p.seeds (statistic key.2 (V.items.nonces (nameOf 0 a)) c + (V.items.kits (nameOf 0 n)).mask)) ↔ i ≤ n)
/-- **Both lists,** from the book after Take. The vault `V` is any one with the nonces and kits `I` and the last table of shifts. -/
def ListsRun : Prop := ∀ (p : Profile) (Q σ τ : Type) (A : Q → Type) (w : World p Q A σ τ) (hs : Hands p Q A τ) H key I Y C Cs Q₀ (v : Choices p) s₀ terms noise
  (msg msg' : Bytes) (s : σ), Meets w hs H key I Y Cs v s₀ → Stands C Cs Q₀ v key → Sums key C v terms Y noise → w.Inv s → w.shifts s = (fun _ => none) →
  Stocked key Cs v (fun i => committed v.digits key.1.2 0 (terms i)) s₀ (w.book s) →
  All w.host (hs.lists key.pub v C terms s₀ msg msg') s fun o t => w.Inv t ∧ o.terms = terms ∧ ∀ V : Vault p, V.items = I → V.shifts = w.shifts t →
    BothServed H key V noise (w.book t) v msg msg' o ∧ ∀ i, Tame v H key msg msg' → i + 1 < v.stock → Quiet H key v msg msg' i V noise → BothMet H key V noise v i o

end OutsideTables.Honest
