import SeedEngine.Setup.Proof.Goals
/-! Counts of the calls of the solvers. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting
open Common.Prog (Calls)
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener spared)
open SeedEngine.Keyed (fetch)
variable {G : Setting} {L O Q Z α ι : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool}

theorem calls_eachOf [Fintype ι] {f : ι → Prog Q R α} {a : ℕ} (h : ∀ i, (f i).Calls o a) :
    (eachOf f).Calls o (Fintype.card ι * a) := (Calls.each fun _ => h _).map
theorem calls_fetch (ν : (z : Z) → PMF (V z)) (z : Z) (T) (m : ℕ) : (fetch ν z T : Prog Q R _).Calls o m := by
  unfold fetch; split
  · trivial
  · exact (Calls.sample _ m).map
theorem calls_ask (x : Q) {k : R x → α} {m : ℕ} (h : (o x).toNat ≤ m) : (Prog.ask x fun r => .ret (k r) : Prog Q R α).Calls o m :=
  ⟨h, fun _ => trivial⟩
/-- A private random function adds no call. -/
theorem calls_aside {ν : (z : Z) → PMF (V z)} {p : Prog (Q ⊕ Z) (Two R V) α} {m : ℕ}
    (h : p.Calls (Sum.elim o fun _ => false) m) : (aside ν p).Calls o m := by
  refine (Nat.one_mul m ▸ Calls.serve (k := 1) (fun x T => ?_) h _).map
  rcases x with x | z
  · exact (Nat.one_mul _).symm ▸ (Calls.call x).map
  · exact calls_fetch ν z T _

theorem one_le {b : Bool} : b.toNat ≤ 1 := Bool.toNat_le b

theorem calls_each_sum {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (h : ∀ i, (f i).Calls o (a i)) :
    (each n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => Calls.bind (b := 0) (ih fun i => h i.succ) fun _ => trivial
/-- A loop that calls only at members of a set. -/
theorem calls_where [Fintype ι] {P P' : ι → Prop} [DecidablePred P] [DecidablePred P'] {f : ι → Prog Q R α} {v : ι → α} {σ : ℕ}
    (h : ∀ i, (f i).Calls o 1) (i : ∀ x, P x → P' x) (hσ : #{x | P' x} ≤ σ) :
    (eachOf fun x => if P x then f x else pure (v x)).Calls o σ := by
  refine (Calls.mono (calls_each_sum (a := fun k => if P ((Fintype.equivFin ι).symm k) then 1 else 0) fun k => ?_) ?_).map
  · dsimp only; split_ifs; exacts [h _, trivial]
  · rw [Equiv.sum_comp (Fintype.equivFin ι).symm fun x => if P x then 1 else 0, ← card_filter]
    exact (card_le_card fun x hx => by simpa using i x (by simpa using hx)).trans hσ

theorem calls_steps (o) {σ : ℕ} (hσ : ∀ τ j, #{U | j ∈ G.members τ U} ≤ σ) (c : G.Step L) (s : G.State L) :
    (steps c s).Calls o (σ + Fintype.card G.H * σ + Fintype.card G.H) := by
  have ask (r : G.Live L) (l w) : (r.ask l w).Calls o 1 := calls_ask (k := id) _ one_le
  cases c <;> simp only [steps] <;> split <;> try trivial
  · exact .ite (Calls.sample _ _).map trivial
  · exact Calls.bind_le (calls_where (fun _ => ask ..) (fun _ d => d.1) (hσ _ _)) (fun _ => Calls.bind (b := 0)
      (calls_eachOf fun v => calls_where (fun _ => (ask ..).map) (fun _ d => d.2.1) (hσ _ v)) fun _ => trivial) (by simp)
  · refine Calls.bind_le (calls_where (fun _ => (ask ..).map) (fun _ d => d.1) (hσ _ _)) (fun _ => Calls.bind (b := 0)
      (calls_eachOf (a := 1) fun l => ?_) fun _ => trivial) (by omega)
    exact .ite (ask ..) trivial
  · refine Calls.bind_le (b := 0) (calls_eachOf (a := 1) fun l => ?_) (fun _ => trivial) (by omega)
    exact .ite (ask ..) trivial

theorem calls_looks (o) (c : G.Look) (s : G.State L) : (looks c s).Calls o (Call.isRead (L := L) (.inr c)).toNat := by
  rcases c with m | ⟨m, l, y⟩
  · trivial
  · simp only [looks]
    split
    · exact .ite (calls_ask (k := id) _ one_le).map trivial
    · trivial

theorem calls_play {A : Prog (G.Call L) Call.Ans α} {t q σ : ℕ} (hσ : ∀ τ j, #{U | j ∈ G.members τ U} ≤ σ)
    (ht : A.Calls Call.isStep t) (hq : A.Calls Call.isRead q) (o) :
    (play A).Calls o (t * (σ + Fintype.card G.H * σ + Fintype.card G.H) + q) := by
  have := Calls.serve_sum (o' := o) (univ : Finset Bool) (fun b => if b then Call.isStep else Call.isRead)
    (fun b => if b then σ + Fintype.card G.H * σ + Fintype.card G.H else 1)
    (h := honest) (fun c s => ?_) (p := A) (m := fun b => if b then t else q) (fun b _ => by cases b <;> assumption) fun _ => .unused
  · exact this.mono (by simp [mul_comm])
  · rcases c with c | c
    · exact (calls_steps o hσ c s).mono (by simp [Call.isStep, Call.isRead])
    · exact ((calls_looks o c s).mono (by simp [Call.isStep])).map

theorem solverCalls : SolverCalls := fun G O α F n t q σ out A hσ ht hq => by
  have a := Calls.via (o' := fun _ => true) (g := hashed (G := G) (O := O)) (k := 1)
    (fun y => .ite (Calls.call _) trivial) (calls_play hσ ht hq fun _ => true)
  have b := Calls.serve (o' := Sum.isRight) (h := around F n) (k := 1) (fun y s => ?_) (a.map (f := out))
    ([], fun _ => none, fun _ => none)
  · simpa [solver, game] using b.map (f := Prod.fst)
  · exact .ite (calls_fetch ..).map (.ite (calls_ask _ le_rfl) (calls_fetch ..).map)

/-! ## The layer -/
section Layer
variable {W : G.Wiring} {E : Type} [Nonempty L] (b : Box W Q R E L)

/-- The messages to runs among the calls of a network. -/
def isMessage : Wire W ⊕ G.Look → Bool
  | .inl .keys | .inl (.hash _) | .inr _ => false
  | _ => true
/-- The reads among them. -/
def isLook : Wire W ⊕ G.Look → Bool
  | .inr (.read ..) => true
  | _ => false

/-- The layer costs `d` for each decapsulation and, for the call below, `u` on a message or `v c` on a look `c`. -/
theorem calls_layer {d u : ℕ} {v : G.Look → ℕ} (he : ∀ x, (b.enc x).Calls o 0) (hd : ∀ j c, (b.dec j c).Calls o d)
    (hh : ∀ z, (b.hash z).Calls o 0) (hl : ∀ z, (b.link z).Calls o 0) (hs : ∀ c, (b.below (.inl c)).Calls o u)
    (hv : ∀ c, (b.below (.inr c)).Calls o (v c)) (c) (t) :
    (layer b c t).Calls o (match c with
      | .inl .keys | .inl (.hash _) => 0
      | .inr c => v c
      | _ => Fintype.card G.H * d + u) := by
  rcases c with (_ | z | ⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, cts⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c <;> simp only [layer]
  · trivial
  · exact (hh _).map
  · exact ((hs _).mono (by omega)).map
  · refine Calls.bind_le (b := 0) (hs _) (fun a => ?_) (by omega)
    split
    · refine Calls.bind_le (b := 0) (calls_eachOf (a := 0) fun l => .ite (Calls.map ?_) trivial) (fun _ => trivial) (by omega)
      split_ifs
      exacts [(Calls.sample _ _).map, he _]
    · trivial
  · split
    · trivial
    · refine Calls.bind (calls_eachOf fun l => ?_) fun _ => (hs _).map
      split
      · trivial
      · exact (hd ..).bind (b := 0) fun _ => hl _
  · exact ((hs _).mono (by omega)).map
  · exact ((hs _).mono (by omega)).map
  · exact (hv c).map
end Layer

/-- The call asks for a decapsulation. -/
def isOpen {W : G.Wiring} : Ask W.κ G.H G.Slot → Bool
  | .open .. => true
  | _ => false

theorem calls_client {W : G.Wiring} {A : Network W Prop} {t : ℕ} (ht : A.Calls isMessage t) (ek) :
    (client A ek).Calls isOpen (t * Fintype.card G.H) := by
  refine calls_aside (Calls.map ?_)
  have a := Calls.serve (o' := Sum.elim (fun _ => false) (Sum.elim isOpen fun _ => false)) (h := layer (onBytes ek))
    (k := Fintype.card G.H) (fun c s => (calls_layer (onBytes ek) (d := 1) (u := 0) (v := fun _ => 0)
      (fun _ => calls_ask (k := id) _ le_rfl) (fun _ _ => calls_ask (k := id) _ le_rfl) (fun _ => calls_ask (k := id) _ le_rfl)
      (fun _ => calls_ask (k := id) _ le_rfl) (fun _ => calls_ask (k := id) _ le_rfl) (fun _ => calls_ask (k := id) _ le_rfl)
      c s).mono (by rcases c with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [isMessage])) ht fun _ => none
  have b := Calls.serve (o' := Sum.elim isOpen fun _ => false) (h := underBytes) (k := 1) (fun c s => ?_) a fun _ => .unused
  · simpa [mul_comm] using b
  · rcases c with c | c
    · simpa [underBytes] using Calls.via (o' := Sum.elim isOpen fun _ => false) (k := 0)
        (g := fun y : G.K × G.Plain => (pure (W.F y.1 y.2.label) : Prog (Outer W) Outer.Ans _)) (fun _ => trivial)
        (Calls.none (honest c s) 0)
    · exact calls_ask _ (by simp)

theorem calls_inner {W : G.Wiring} {A : Network W α} {o : G.Call (G.Link G.Origin) → Bool} {o' : Wire W ⊕ G.Look → Bool} {n u : ℕ}
    {v : G.Look → ℕ} (h : A.Calls o' n) (hs : ∀ c, (o (.inl c)).toNat ≤ u) (hv : ∀ c, (o (.inr c)).toNat ≤ v c)
    (k : ∀ c : Wire W ⊕ G.Look, (match c with
      | .inl .keys | .inl (.hash _) => 0
      | .inr c => v c
      | _ => u) ≤ (o' c).toNat) : (inner A).Calls o n := by
  refine Calls.sample_bind fun z => calls_aside (Calls.map ?_)
  have a := Calls.serve (o' := Sum.elim o fun _ => false) (h := layer (onMarks z)) (k := 1)
    (fun c s => (calls_layer (onMarks z) (d := 0) (u := u) (v := v) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ => calls_ask (k := id) _ le_rfl) (fun _ => .ite trivial (calls_ask _ le_rfl))
      (fun c => calls_ask (k := id) _ (hs c)) (fun c => calls_ask (k := id) _ (hv c)) c s).mono
      (by have := k c; rcases c with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp at this ⊢ <;> exact this)) h fun _ => none
  simpa using a

theorem wiredCalls : WiredCalls := fun G W A t q ht hq => by
  refine ⟨fun x w => ?_, calls_inner (u := 1) (v := fun _ => 0) ht (fun _ => one_le) (fun _ => le_rfl) ?_,
    calls_inner (u := 0) (v := fun c => (Call.isRead (L := G.Link G.Origin) (.inr c)).toNat) hq (fun _ => le_rfl)
      (fun _ => le_rfl) ?_⟩
  · refine Calls.sample_bind fun keys => Calls.sample_bind fun links => Calls.sample_bind fun u => ?_
    refine Nat.one_mul (t * _) ▸ Calls.via (k := 1) (fun c => ?_) (calls_client ht _)
    cases c with
    | link y => trivial
    | «open» j c =>
      simp only [spared]
      generalize owner Slot.host _ j c = a
      cases a with
      | some y => trivial
      | none =>
        simp only [Option.elim]
        split_ifs
        exacts [(Calls.call_one _).map, trivial]
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) <;> simp
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _ | _) <;> simp [Call.isRead]

end SeedEngine.Setup.Proof
