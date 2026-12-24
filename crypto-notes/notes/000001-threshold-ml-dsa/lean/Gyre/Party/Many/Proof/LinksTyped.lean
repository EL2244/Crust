import Gyre.Party.Many.Proof.LinksGood
import Gyre.Keyed.Proof.Walk
/-! # The links that a move of the parties with typed inputs asks for, and what it keeps -/
noncomputable section
namespace Gyre.Records.Typed.Linking
open Common Classical
open Gyre.Engine (Setup Party Suite)
open Gyre.Keyed (Key Digest Path)
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite}
  {H : Bytes → Out} {E : Rho → Mat}

/-- The link of the service that carries an encapsulation from the seat `i`, for the purpose `u`, to the key `ek`, if there is one. -/
def aim (σ : Typed.Drawn p π) (i : Option (Fin π.seats)) (u : Digest) (ek : π.kem.EK) : Option (Tag π.seats × Slot π) :=
  match σ.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u, σ.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u with
  | some b, _ => i.map fun i => (tag i false, b)
  | none, some b => i.map fun i => (tag i true, b)
  | none, none => none
/-- Each call for an encapsulation is that of a process in `L` for a key that it names. -/
def Fair (σ : Typed.Drawn p π) (L : List (Proc p π)) : Service p.N π ⊕ In p π → Prop
  | .inl (.link t b) => ∃ x ∈ L, ∃ ek, Names x ek ∧ aim σ (seatOf π x.duty.who.com x.party) x.duty.purpose ek = some (t, b)
  | .inl (.wrap a ek) => ∃ x ∈ L, x.slot = a ∧ Names x ek ∧ aim σ (seatOf π x.duty.who.com x.party) x.duty.purpose ek = none
  | _ => True
variable {σ : Typed.Drawn p π} {L : List (Proc p π)}
variable (σ L) in
structure Fr (c : Code p π α) : Prop where out : Path (Fair σ L) (fun _ _ => True) (fun _ => True) c
namespace Fr
theorem pure (a : α) : Fr σ L (Pure.pure a : Code p π α) := ⟨trivial⟩
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Fr σ L c) (hf : ∀ a, Fr σ L (f a)) : Fr σ L (c >>= f) :=
  ⟨h.out.bind fun a _ => (hf a).out⟩
theorem map {c : Code p π α} {f : α → β} (h : Fr σ L c) : Fr σ L (f <$> c) := ⟨h.out.map fun _ _ => trivial⟩
theorem each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Fr σ L (f i)) : Fr σ L (Common.each n f) := ⟨Path.each' fun i => (h i).out⟩
theorem mapM {f : β → Code p π α} {l : List β} (h : ∀ i, Fr σ L (f i)) : Fr σ L (l.mapM f) := ⟨Path.mapM _ fun i _ => (h i).out⟩
theorem foldlM {f : α → β → Code p π α} {l : List β} {a} (h : ∀ a i, Fr σ L (f a i)) : Fr σ L (l.foldlM f a) :=
  ⟨Path.foldlM _ (fun a i _ => (h a i).out) _⟩
theorem elim {c : Code p π β} {f : α → Code p π β} (x : Option α) (h : Fr σ L c) (hf : ∀ a, Fr σ L (f a)) : Fr σ L (x.elim c f) := by
  cases x; exact h; exact hf _
theorem ask (x : In p π) : Fr σ L (ask x) := ⟨trivial, fun _ _ => trivial⟩
theorem sign (i m) : Fr σ L (use (.sign i m)) := ⟨trivial, fun _ _ => trivial⟩
theorem verify (i m s) : Fr σ L (use (.verify i m s)) := ⟨trivial, fun _ _ => trivial⟩
theorem decaps (a c) : Fr σ L (use (.decaps a c)) := ⟨trivial, fun _ _ => trivial⟩
theorem key (a) : Fr σ L (use (.key a)) := ⟨trivial, fun _ _ => trivial⟩
theorem hash (x : Node p π) : Fr σ L (hash x) := ask _
theorem signOn (i u) (x : Node p π) : Fr σ L (signOn enc i u x) := (hash _).bind fun _ => sign ..
theorem checked (c : Record p π) (i u d s) : Fr σ L (checked enc c i u d s) := elim _ (pure _) fun _ => by
  split; exacts [pure _, verify ..]
theorem signedBy (c i u) (x : Node p π) (s) : Fr σ L (signedBy enc c i u x s) := (hash _).bind fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Fr σ L (tagsOn x sid y) :=
  each fun _ => elim _ (pure _) fun _ => bind (ask _) fun _ => map (ask _)
theorem valid (x : Proc p π) (b y τ) : Fr σ L (valid enc x b y τ) := map (each fun _ => by
  split; exact pure _
  split; exacts [bind (ask _) fun _ => map (ask _), checked .., pure _])
theorem part (x : Proc p π) (sid g G b a) : Fr σ L (part x sid g G b a) :=
  foldlM fun _ _ => bind (ask _) fun _ => bind (ask _) fun _ => bind (ask _) fun _ => pure _
theorem masked (s c sid i l κ k) : Fr σ L (masked (π := π) s c sid i l κ k) := map (ask _)
theorem gamma (sid i d) : Fr σ L (gamma (π := π) sid i d) := (hash _).bind fun _ => ask _
theorem vetted (c : Record p π) (t M a b) : Fr σ L (vetted enc c t M a b) :=
  bind (each fun _ => elim _ (pure _) fun _ => signedBy ..) fun _ =>
    bind (each fun _ => each fun _ => elim _ (pure _) fun _ => map (signedBy ..)) fun _ => pure _
theorem unmask (x : Proc p π) (b i w a) : Fr σ L (unmask x b i w a) := by
  unfold Typed.unmask
  repeat' first | with_reducible first | exact pure _ | exact decaps .. | exact ask _ | apply bind | intro _
                | split | dsimp only
theorem signed (c sid h) (s : Sigs p π) : Fr σ L (signed enc c sid h s) := map (each fun _ => elim _ (pure _) fun _ => signedBy ..)
theorem opened (c j r) (b : Batch p π) (D h w) : Fr σ L (opened c j r b D h w) :=
  bind (each fun _ => hash _) fun _ => bind (each fun _ => by
    split; exacts [elim _ (pure _) fun _ => gamma .., pure _]) fun _ => pure _
theorem vouching (l sid V) : Fr σ L (vouching l sid V : Code p π _) := hash _
theorem sharing (l n sid V v) : Fr σ L (sharing l n sid V v : Code p π _) := (hash _).bind fun _ => hash _
theorem allowed (c a k m) (s : Option (Sigs p π)) : Fr σ L (allowed enc c a k m s) := by
  cases s; exacts [map (hash _), (hash _).bind fun _ => map (each fun _ => checked ..)]
theorem named (c : Record p π) : Fr σ L (named c) := (hash _).bind fun _ => map (hash _)
theorem sound (u) (c : Record p π) (links) : Fr σ L (sound enc u c links) := map (each fun _ => by split; exacts [signedBy .., pure _])
theorem purposeOf (label origin) (old : Option (Digest × List π.kem.EK)) (f T ids) : Fr σ L (purposeOf (p := p) label origin old f T ids) :=
  bind (elim _ (pure _) fun _ => hash _) fun _ => hash _
theorem signGifts (i) (d : Duty p π) (sid V w) : Fr σ L (signGifts enc i d sid V w) :=
  bind (mapM fun _ => elim _ (pure _) fun _ => hash _) fun _ => (signOn ..).bind fun _ => pure _
theorem receipt (k : Held p π) : Fr σ L (receipt enc k) := map (signOn ..)
theorem enlist (σ' : Typed.Drawn p π) (disk i job c links) : Fr σ L (enlist enc σ' disk i job c links) := by
  unfold Typed.enlist
  repeat' first | with_reducible first | exact pure _ | exact hash _ | exact named _ | exact sound .. | apply bind | apply map | apply elim | intro _
                | split | dsimp only
theorem welcome (σ' : Typed.Drawn p π) (disk j who key c links sid V gifts n) : Fr σ L (welcome enc σ' disk j who key c links sid V gifts n) := by
  unfold Typed.welcome
  repeat' first
    | with_reducible first | exact pure _ | exact hash _ | exact named _ | exact sound .. | exact signedBy .. | apply bind | apply each | apply elim | intro _
    | split | dsimp only
theorem linkTo {x} (hx : x ∈ L) {ek} (h : Names x ek) : Fr σ L (linkTo σ x.slot x.party x.duty.purpose x.duty.who.com ek) := by
  have link (g b) (e : aim σ (seatOf π x.duty.who.com x.party) x.duty.purpose ek = (seatOf π x.duty.who.com x.party).map fun i => (tag i g, b)) :
      Fr σ L (linkAt x.duty.who.com x.party g b) := by
    unfold linkAt
    rcases q : seatOf π x.duty.who.com x.party with _ | k
    exacts [pure _, ⟨⟨x, hx, ek, h, by rw [e, q]; rfl⟩, fun _ _ => trivial⟩]
  unfold Typed.linkTo
  split
  · next e => exact link _ _ (by simp only [aim, e])
  · next e e' => exact link _ _ (by simp only [aim, e, e'])
  · next e e' => exact ⟨⟨x, hx, rfl, h, by simp only [aim, e, e']⟩, fun _ _ => trivial⟩
theorem reach {x} (hx : x ∈ L) {a n} (h : x.duty.job = .reshare a n) : Fr σ L (reach σ x) := map (each fun j => by
  split
  · next m => exact linkTo hx (.inr ⟨⟨a, n, h⟩, j, m, rfl⟩)
  · exact pure _)
theorem seq {c : Code p π α} {f : α → Code p π β} {post} (h : Fr σ L c) (hf : ∀ a, Path (Fair σ L) (fun _ _ => True) post (f a)) :
    Path (Fair σ L) (fun _ _ => True) post (c >>= f) := h.out.bind fun a _ => hf a
theorem onto {c : Code p π α} {f : α → β} {post : β → Prop} (h : Fr σ L c) (hf : ∀ a, post (f a)) :
    Path (Fair σ L) (fun _ _ => True) post (f <$> c) := h.out.map fun a _ => hf a
end Fr
/-- A process keeps its party, its task and its slot, and its batch once it has one. -/
def Firm (x y : Proc p π) : Prop := y.party = x.party ∧ y.duty = x.duty ∧ y.slot = x.slot ∧ ∀ b ∈ x.batch, y.batch = some b
theorem Firm.refl (x : Proc p π) : Firm x x := ⟨rfl, rfl, rfl, fun _ e => e⟩
theorem fair_deal {x} (hx : x ∈ L) (M a o) : Path (Fair σ L) (fun _ _ => True) (fun r => Firm x r.2) (deal enc σ x M a o) := by
  unfold deal
  refine (Fr.vetted ..).seq fun v => ?_
  dsimp only; split
  · exact .refl x
  rename_i h1
  obtain ⟨nb, -, mem, -⟩ := not_not.1 h1
  refine (Fr.hash _).seq fun sid => Fr.seq (c := sample _) ⟨fun _ => trivial⟩ fun ⟨k, coins⟩ => ?_
  refine Fr.seq (.each fun l => ?_) fun _ => ?_
  · split
    · exact .pure _
    · next e _ => exact .linkTo hx (.inl ⟨l, mem l (by rw [e]; rfl), rfl⟩)
    · exact .pure _
  dsimp only; split
  · exact .refl x
  refine Fr.seq (.each fun _ => by split; exacts [.ask _, .pure _]) fun _ => Fr.seq (.each fun _ => by split; exacts [.map (.ask _), .pure _]) fun _ =>
    Fr.seq (.each fun _ => .elim _ (.pure _) fun _ => .map (.masked ..)) fun _ => Fr.seq (.mapM fun _ => .hash _) fun _ =>
    (Fr.gamma ..).seq fun _ => (Fr.signOn ..).seq fun _ => ⟨rfl, rfl, rfl, fun _ e => by rw [nb] at e; cases e⟩
theorem fair_test (x b D h w s a) : Path (Fair σ L) (fun _ _ => True) (fun r => Firm x r.2) (test enc mat x b D h w s a) := by
  unfold test
  repeat' first
    | exact ⟨rfl, rfl, rfl, fun _ e => e⟩
    | with_reducible first
      | exact .pure _ | exact .signed .. | exact .opened .. | exact .unmask .. | exact .signOn .. | exact .hash _ | exact .ask _ | apply Fr.seq
      | apply Fr.onto | apply Fr.each | apply Fr.elim | apply Fr.map | intro _
    | split
    | dsimp only
/-- The link keys stay, and at most one process moves. -/
def Still (s t : State p π) : Prop :=
  t.seeds = s.seeds ∧ (t.procs = s.procs ∨ ∃ n x y, s.procs[n]? = some x ∧ t.procs = s.procs.set n y ∧ Firm x y)
theorem fair_step {n : ℕ} {x} (b mv) {s : State p π} (hx : s.procs[n]? = some x) :
    Path (Fair s.seeds s.procs) (fun _ _ => True) (fun r => Still s r.2) (step enc mat Γ H E n x b mv s) := by
  have mem := List.mem_of_getElem? hx
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨pl, locked⟩ := pl
  simp only [bind_map_left, Functor.map_map]
  repeat' first
    | exact ⟨rfl, .inl rfl⟩
    | exact ⟨rfl, .inr ⟨n, x, _, hx, rfl, rfl, rfl, rfl, fun _ e => e⟩⟩
    | exact (fair_test ..).map fun _ h => ⟨rfl, .inr ⟨n, x, _, hx, rfl, h⟩⟩
    | exact .reach mem ‹_›
    | with_reducible first
      | exact .pure _ | exact .signedBy .. | exact .masked .. | exact .sign .. | exact .hash _ | exact .tagsOn .. | exact .valid ..
      | exact .part .. | exact .vouching .. | exact .sharing .. | exact .allowed .. | exact .signGifts .. | exact .ask _ | apply Fr.seq | apply Fr.onto
      | apply Fr.each | apply Fr.mapM | apply Fr.elim | apply Fr.map | intro _
    | split
    | rw [Path.pure_iff]
    | dsimp only
variable [Inhabited π.kem.EK]
/-- The moves that add a link key or a process. -/
def Adds : Typed.Move p π → Prop | .draw .. | .start .. => True | _ => False
theorem fair_answer (keys x) (s : State p π) (hx : ∀ mv, x = .inr mv → ¬ Adds mv) :
    Path (Fair s.seeds s.procs) (fun _ _ => True) (fun r => Still s r.2) (Typed.answer enc mat Γ H E keys x s) := by
  have same : Still s s := ⟨rfl, .inl rfl⟩
  rcases x with x | mv
  · cases x <;> first | exact same | exact (Fr.ask _).onto fun _ => same
  replace hx := hx mv rfl
  show Path _ _ _ (drive enc mat Γ H E keys mv s)
  unfold drive
  split
  · exact (hx trivial).elim
  · exact (Fr.sign ..).onto fun _ => same
  · split; exacts [same, (Fr.hash _).seq fun _ => (Fr.signOn ..).seq fun _ => same]
  · exact (hx trivial).elim
  · refine (Fr.welcome ..).seq fun _ => ?_
    split
    swap; · exact same
    refine Fr.seq (.each fun _ => .elim _ (.pure _) fun _ => (Fr.decaps ..).bind fun _ => (Fr.ask _).bind fun _ => .pure _) fun _ => ?_
    split; exacts [(Fr.receipt _).onto fun _ => same, same]
  · exact same
  · next hx => split; exacts [(Fr.hash _).onto fun _ => ⟨rfl, .inr ⟨_, _, _, hx, rfl, rfl, rfl, rfl, fun _ e => e⟩⟩, same]
  · next hx => exact (fair_deal (List.mem_of_getElem? hx) ..).map fun _ h => ⟨rfl, .inr ⟨_, _, _, hx, rfl, h⟩⟩
  · next hx => cases Proc.batch _; exacts [same, fair_step _ _ hx]
  · exact same
theorem fair_opens (keys x) (s : State p π) (hx : ∀ mv, x = .inr mv → Adds mv) :
    Path (Fair σ []) (fun _ _ => True) (fun r => s.seeds <+: r.2.seeds ∧ s.procs <+: r.2.procs) (Typed.answer enc mat Γ H E keys x s) := by
  have same : s.seeds <+: s.seeds ∧ s.procs <+: s.procs := ⟨List.prefix_rfl, List.prefix_rfl⟩
  rcases x with x | mv
  · cases x <;> first | exact same | exact (Fr.ask _).onto fun _ => same
  replace hx := hx mv rfl
  cases mv <;> first | exact hx.elim | skip
  · simp only [Typed.answer, drive]
    refine (Fr.purposeOf ..).seq fun _ => ?_
    split
    · exact (Fr.key _).seq fun _ => (Fr.signOn ..).seq fun _ => ⟨List.prefix_append .., List.prefix_rfl⟩
    · exact same
  · simp only [Typed.answer, drive]
    refine (Fr.enlist ..).seq fun _ => ?_
    split
    swap; · exact same
    split; · exact same
    exact Fr.seq ⟨Path.closed _⟩ fun _ => (Fr.ask _).seq fun _ => (Fr.signOn ..).seq fun _ => ⟨List.prefix_rfl, List.prefix_append ..⟩
end Gyre.Records.Typed.Linking
