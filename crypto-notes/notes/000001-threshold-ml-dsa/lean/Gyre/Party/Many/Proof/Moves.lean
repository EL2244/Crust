import Gyre.Party.Many.Proof.Defs
import Gyre.Records.Proof.Walk
/-! # What a move of the party with typed inputs reads and changes -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite)
open Gyre.Keyed (Key Digest)
variable {p : Setup} {π : Primitives} {α β : Type} {ans : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

def NoNonce : Service p.N π ⊕ In p π → Prop | .inr (.nonce ..) => False | _ => True
variable (ans) in
structure Nn (c : Code p π α) : Prop where out : Path NoNonce ans (fun _ => True) c
namespace Nn
theorem pure (a : α) : Nn ans (Pure.pure a : Code p π α) := ⟨trivial⟩
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Nn ans c) (hf : ∀ a, Nn ans (f a)) : Nn ans (c >>= f) :=
  ⟨h.out.bind fun a _ => (hf a).out⟩
theorem map {c : Code p π α} {f : α → β} (h : Nn ans c) : Nn ans (f <$> c) := ⟨h.out.map fun _ _ => trivial⟩
theorem each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Nn ans (f i)) : Nn ans (Common.each n f) := ⟨Path.each' fun i => (h i).out⟩
theorem mapM {f : β → Code p π α} {l : List β} (h : ∀ i, Nn ans (f i)) : Nn ans (l.mapM f) := ⟨Path.mapM _ fun i _ => (h i).out⟩
theorem foldlM {f : α → β → Code p π α} {l : List β} {a} (h : ∀ a i, Nn ans (f a i)) : Nn ans (l.foldlM f a) :=
  ⟨Path.foldlM _ (fun a i _ => (h a i).out) _⟩
theorem elim {c : Code p π β} {f : α → Code p π β} (x : Option α) (h : Nn ans c) (hf : ∀ a, Nn ans (f a)) : Nn ans (x.elim c f) := by
  cases x; exact h; exact hf _
theorem ask {x : In p π} (h : NoNonce (.inr x : Service p.N π ⊕ In p π)) : Nn ans (ask x) := ⟨h, fun _ _ => trivial⟩
theorem use (x : Service p.N π) : Nn ans (use x) := ⟨trivial, fun _ _ => trivial⟩
theorem hash (x : Node p π) : Nn ans (hash x) := ask trivial
theorem signOn (i u) (x : Node p π) : Nn ans (signOn enc i u x) := (hash _).bind fun _ => use _
theorem checked (c : Record p π) (i u d s) : Nn ans (checked enc c i u d s) := elim _ (pure _) fun _ => by split; exacts [pure _, use _]
theorem signedBy (c : Record p π) (i u) (x : Node p π) (s) : Nn ans (signedBy enc c i u x s) := (hash _).bind fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Nn ans (tagsOn x sid y) :=
  each fun _ => elim _ (pure _) fun _ => bind (ask trivial) fun _ => map (ask trivial)
theorem valid (x : Proc p π) (b y τ) : Nn ans (valid enc x b y τ) := map (each fun _ => by
  split; exact pure _
  split; exacts [bind (ask trivial) fun _ => map (ask trivial), checked .., pure _])
theorem part (x : Proc p π) (sid g G b a) : Nn ans (part x sid g G b a) :=
  foldlM fun _ _ => bind (ask trivial) fun _ => bind (ask trivial) fun _ => bind (ask trivial) fun _ => pure _
theorem masked (s c sid i l κ k) : Nn ans (masked (p := p) (π := π) s c sid i l κ k) := map (ask trivial)
theorem gamma (sid i d) : Nn ans (gamma (p := p) (π := π) sid i d) := (hash _).bind fun _ => ask trivial
theorem linkTo (σ : Drawn p π) (a i u c ek) : Nn ans (linkTo σ a i u c ek) := by
  unfold Typed.linkTo Typed.linkAt; cases seatOf π c i <;> split <;> first | exact use _ | exact pure _
theorem named (c : Record p π) : Nn ans (named c) := (hash _).bind fun _ => map (hash _)
theorem sound (u) (c : Record p π) (l) : Nn ans (sound enc u c l) := map (each fun _ => by split; exacts [signedBy .., pure _])
theorem vetted (c : Record p π) (t M a b) : Nn ans (vetted enc c t M a b) :=
  bind (each fun _ => elim _ (pure _) fun _ => signedBy ..) fun _ =>
    bind (each fun _ => each fun _ => elim _ (pure _) fun _ => map (signedBy ..)) fun _ => pure _
theorem unmask (x : Proc p π) (b i w a) : Nn ans (unmask x b i w a) := by
  unfold Typed.unmask
  repeat' first | with_reducible first | exact pure _ | exact use _ | apply bind | intro _
                | exact ask trivial | split | dsimp only
theorem signed (c : Record p π) (sid h s) : Nn ans (signed enc c sid h s) := map (each fun _ => elim _ (pure _) fun _ => signedBy ..)
theorem opened (c j r) (b : Batch p π) (D h w) : Nn ans (opened c j r b D h w) :=
  bind (each fun _ => hash _) fun _ => bind (each fun _ => by split; exacts [elim _ (pure _) fun _ => gamma .., pure _]) fun _ => pure _
theorem vouching (l sid V) : Nn ans (vouching l sid V : Code p π _) := hash _
theorem sharing (l n sid V v) : Nn ans (sharing l n sid V v : Code p π _) := (hash _).bind fun _ => hash _
theorem allowed (c : Record p π) (a k m σ) : Nn ans (allowed enc c a k m σ) := by
  cases σ; exacts [map (hash _), (hash _).bind fun _ => map (each fun _ => checked ..)]
theorem reach (σ) (x : Proc p π) : Nn ans (reach σ x) := map (each fun _ => by split; exacts [linkTo .., pure _])
theorem signGifts (i) (d : Duty p π) (sid V w) : Nn ans (signGifts enc i d sid V w) :=
  bind (mapM fun _ => elim _ (pure _) fun _ => hash _) fun _ => (signOn ..).bind fun _ => pure _
theorem purposeOf (a o old f T) (ids : List π.sig.PK) : Nn ans (purposeOf (p := p) a o old f T ids) :=
  bind (elim _ (pure _) fun _ => hash _) fun _ => hash _
theorem welcome (σ disk j) (who : Record p π) (key c links sid V gifts n) : Nn ans (welcome enc σ disk j who key c links sid V gifts n) := by
  unfold Typed.welcome
  repeat' first
    | with_reducible first | exact pure _ | exact named _ | exact sound .. | exact hash _ | exact signedBy .. | apply bind | apply each | apply elim | intro _
    | split | dsimp only
theorem receipt (k : Held p π) : Nn ans (receipt enc k) := map (signOn ..)
theorem seq {c : Code p π α} {f : α → Code p π β} {post} (h : Nn ans c) (hf : ∀ a, Path NoNonce ans post (f a)) :
    Path NoNonce ans post (c >>= f) := h.out.bind fun a _ => hf a
theorem onto {c : Code p π α} {f : α → β} {post : β → Prop} (h : Nn ans c) (hf : ∀ a, post (f a)) : Path NoNonce ans post (f <$> c) :=
  h.out.map fun a _ => hf a
end Nn
theorem path_enlist (σ disk i job) (c : Record p π) (links) :
    Path NoNonce ans (fun r => ∀ y ∈ r, y.1.who.com.Ok ∧ i ∈ y.1.who.com.members) (enlist enc σ disk i job c links) := by
  have last (d : Option (Duty p π)) : Path NoNonce ans (fun r => ∀ y ∈ r, y.1.who.com.Ok ∧ i ∈ y.1.who.com.members)
      (pure (d.bind fun d => if d.who.com.Ok ∧ i ∈ d.who.com.members then
        (σ.slot fun x => x.1 = i ∧ x.2.1 = d.purpose ∧ x.2.2.2 = d.who.keys i).map (d, ·) else none) : Code p π _) := fun y hy => by
    obtain ⟨e, -, hy⟩ := Option.bind_eq_some_iff.1 hy
    split at hy
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy; assumption
    · cases hy
  unfold enlist
  repeat' first
    | with_reducible first
      | exact last _ | exact .pure _ | exact .named _ | exact .sound .. | exact .hash _ | apply Nn.seq | apply Nn.bind | apply Nn.map
      | apply Nn.elim | intro _
    | split | dsimp only
variable (ans) in
/-- The process keeps its party, task, nonce and spare key, and its batch is old or named by the hash of a list with its hello. -/
def Steady (x y : Proc p π) : Prop := y.party = x.party ∧ y.duty = x.duty ∧ y.nonce = x.nonce ∧ y.spare = x.spare ∧ (y.batch = x.batch ∨
  ∃ b, y.batch = some b ∧ ans (.inr (.hash (.list x.duty.task (hellos x.duty.who.com b.M) (pairs x.duty.who.com b.objections)))) b.sid ∧
    b.M x.party = some (x.nonce, x.spare.1) ∧ ∀ i, (b.M i).isSome → i ∈ x.duty.who.com.members)
theorem path_deal (σ) (x : Proc p π) (M a o) : Path NoNonce ans (fun r => Steady ans x r.2) (deal enc σ x M a o) := by
  have same : Steady ans x x := ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  unfold deal
  refine (Nn.vetted ..).seq fun v => ?_
  dsimp only; split
  · exact same
  rename_i h1
  refine ⟨trivial, fun sid hs => Nn.seq (c := sample _) ⟨fun _ => trivial⟩ fun ⟨k, coins⟩ => ?_⟩
  refine Nn.seq (.each fun _ => by split; exacts [.pure _, .linkTo .., .pure _]) fun _ => ?_
  dsimp only; split
  · exact same
  refine Nn.seq (.each fun _ => by split; exacts [.ask trivial, .pure _]) fun _ =>
    Nn.seq (.each fun _ => by split; exacts [.map (.ask trivial), .pure _]) fun _ =>
    Nn.seq (.each fun _ => .elim _ (.pure _) fun _ => .map (.masked ..)) fun _ => Nn.seq (.mapM fun _ => .hash _) fun _ =>
    (Nn.gamma ..).seq fun _ => (Nn.signOn ..).seq fun _ => ⟨rfl, rfl, rfl, rfl, .inr ⟨_, rfl, hs, (not_not.1 h1).2.1, (not_not.1 h1).2.2.1⟩⟩
theorem path_test (x : Proc p π) (b D h w s a) : Path NoNonce ans (fun r => Steady ans x r.2) (test enc mat x b D h w s a) := by
  unfold test
  repeat' first
    | exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    | with_reducible first
      | exact .pure _ | exact .signed .. | exact .opened .. | exact .unmask .. | exact .signOn .. | exact .hash _ | apply Nn.seq | apply Nn.onto
      | apply Nn.each | apply Nn.elim | apply Nn.map | intro _
    | exact .ask trivial
    | split
    | dsimp only
variable (ans) in
def Unmoved (s t : State p π) : Prop := t.procs = s.procs ∨ ∃ n x y, s.procs[n]? = some x ∧ t.procs = s.procs.set n y ∧ Steady ans x y
theorem path_step {n : ℕ} {x} (b mv) {s : State p π} (hx : s.procs[n]? = some x) :
    Path NoNonce ans (fun r => Unmoved ans s r.2) (step enc mat Γ H E n x b mv s) := by
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨pl, locked⟩ := pl
  simp only [bind_map_left, Functor.map_map]
  repeat' first
    | exact .inl rfl
    | exact .inr ⟨n, x, _, hx, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
    | exact (path_test ..).map fun _ h => .inr ⟨n, x, _, hx, rfl, h⟩
    | with_reducible first
      | exact .pure _ | exact .signedBy .. | exact .masked .. | exact .use _ | exact .hash _ | exact .tagsOn .. | exact .valid ..
      | exact .part .. | exact .reach .. | exact .signGifts .. | exact .vouching .. | exact .sharing .. | exact .allowed .. | apply Nn.seq | apply Nn.onto
      | apply Nn.each | apply Nn.mapM | apply Nn.elim | apply Nn.map | intro _
    | exact .ask trivial
    | split
    | rw [Path.pure_iff]
    | dsimp only
variable [Inhabited π.kem.EK]
theorem path_drive (pub) (mv : Move p π) (s : State p π) (hm : ∀ i job c l, mv ≠ .start i job c l) :
    Path NoNonce ans (fun r => Unmoved ans s r.2) (drive enc mat Γ H E pub mv s) := by
  unfold drive
  split
  · refine (Nn.purposeOf ..).seq fun _ => ?_
    split; exacts [(Nn.use _).seq fun _ => (Nn.signOn ..).seq fun _ => .inl rfl, .inl rfl]
  · exact (Nn.use _).onto fun _ => .inl rfl
  · split; exacts [.inl rfl, (Nn.hash _).seq fun _ => (Nn.signOn ..).seq fun _ => .inl rfl]
  · exact (hm _ _ _ _ rfl).elim
  · refine (Nn.welcome ..).seq fun _ => ?_
    split
    · refine Nn.seq (.each fun _ => .elim _ (.pure _) fun _ => .bind (.use _) fun _ => .bind (.ask trivial) fun _ => .pure _) fun _ => ?_
      split; exacts [(Nn.receipt _).onto fun _ => .inl rfl, .inl rfl]
    · exact .inl rfl
  · exact .inl rfl
  · next hx => split; exacts [(Nn.hash _).onto fun _ => .inr ⟨_, _, _, hx, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, .inl rfl]
  · next hx => exact (path_deal ..).map fun _ h => .inr ⟨_, _, _, hx, rfl, h⟩
  · next hx => cases Proc.batch _; exacts [.inl rfl, path_step _ _ hx]
  · exact .inl rfl
omit [Inhabited π.kem.EK] in
/-- The code reads the nonce of number `n` once and then ends in `P₁`, or reads no nonce and ends in `P₀`. -/
def Once (ans : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop) (n : ℕ) (P₀ : α → Prop)
    (P₁ : Party p → Digest → π.kem.EK → Digest → α → Prop) : Code p π α → Prop
  | .ret a => P₀ a
  | .draw _ k => ∀ b, Once ans n P₀ P₁ (k b)
  | .ask (.inr (.nonce m i t e)) k => m = n ∧ ∀ r, Path NoNonce ans (P₁ i t e r) (k r)
  | .ask _ k => ∀ r, Once ans n P₀ P₁ (k r)
omit [Inhabited π.kem.EK] in
theorem Once.seq {n P₀ P₁ mid} {c : Code p π β} {f : β → Code p π α} (h : Path NoNonce (fun _ _ => True) mid c)
    (hf : ∀ a, mid a → Once ans n P₀ P₁ (f a)) : Once ans n P₀ P₁ (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; swap; cases x; all_goals first | exact h.1.elim | exact fun r => ih r (h.2 r trivial)
theorem once_start (pub i job c links) (s : State p π) : Once ans s.procs.length (fun r => r.2.procs = s.procs)
    (fun i t e v r => ∃ y : Proc p π, r.2.procs = s.procs ++ [y] ∧ y.party = i ∧ y.duty.task = t ∧ y.spare.1 = e ∧ y.nonce = v ∧ y.batch = none ∧
      y.duty.who.com.Ok ∧ y.party ∈ y.duty.who.com.members)
    (drive enc mat Γ H E pub (.start i job c links) s) := by
  simp only [drive]
  refine .seq (path_enlist ..) fun d hd => ?_
  split
  swap; · rfl
  split
  · rfl
  exact .seq (Path.closed _) fun _ _ => ⟨rfl, fun _ => (Nn.signOn ..).seq fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hd _ rfl⟩⟩
end Gyre.Records.Typed
