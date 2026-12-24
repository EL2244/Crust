import Gyre.Records.Statement.Requests
import Common.Tools.Calls
/-! # The calls of the signer and of decapsulation that the parties with typed inputs make -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Suite)
open Gyre.Keyed (Digest Nil closed)
variable {p : Setup} {π : Primitives} {α β γ : Type}

section Tools
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem idle_closed (c : Prog Empty Nil α) (m : ℕ) : (closed c : Prog Q R α).Calls o m := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem idle_elim {a : Option γ} {v : α} {f : γ → Prog Q R α} {m} (h : ∀ x, (f x).Calls o m) : (a.elim (pure v) f).Calls o m := by
  cases a; exacts [trivial, h _]
theorem idle_mapM {f : γ → Prog Q R α} (h : ∀ x, (f x).Calls o 0) (l : List γ) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h _).bind (b := 0) fun _ => ih.bind (b := 0) fun _ => trivial
theorem idle_foldlM {f : α → γ → Prog Q R α} (h : ∀ a x, (f a x).Calls o 0) (l : List γ) (a) : (l.foldlM f a).Calls o 0 := by
  induction l generalizing a with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (h ..).bind (b := 0) ih
end Tools
/-- Calls of the signer if `s`, and of decapsulation if `d`. -/
def secret (s d : Bool) : Service p.N π ⊕ In p π → Bool | .inl (.sign ..) => s | .inl (.decaps ..) => d | _ => false
abbrev Keys (s d : Bool) (c : Code p π α) (n : ℕ) : Prop := c.Calls (secret s d) n
namespace Keys
variable {kS kD : Bool}
theorem ask (x : In p π) : Keys kS kD (ask x) 0 := .call_zero rfl _
theorem hash (x : Node p π) : Keys kS kD (hash x) 0 := .call_zero rfl _
theorem sign (i m) : Keys kS kD (use (p := p) (π := π) (.sign i m)) kS.toNat := .call _
theorem decaps (l c) : Keys kS kD (use (p := p) (π := π) (.decaps l c)) kD.toNat := .call _
theorem free (x : Service p.N π) (h : ∀ a b, secret a b (.inl x) = false := by intro a b; rfl) : Keys kS kD (Typed.use x) 0 := .call_zero (h kS kD) _
theorem each {n} {f : Fin n → Code p π α} (h : ∀ i, Keys kS kD (f i) 0) : Keys kS kD (each n f) 0 := Calls.each (a := 0) h
theorem next {c : Code p π α} {f : α → Code p π β} {n} (h : Keys kS kD c 0) (hf : ∀ a, Keys kS kD (f a) n) : Keys kS kD (c >>= f) n :=
  h.bind_le hf (by omega)
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Keys kS kD (signOn enc i u x) kS.toNat := (hash x).next fun _ => by exact sign _ _
theorem checked (c : Record p π) (i u d s) : Keys kS kD (checked enc c i u d s) 0 := idle_elim fun _ => .ite trivial (free _)
theorem signedBy (c i u s) (x : Node p π) : Keys kS kD (signedBy enc c i u x s) 0 := (hash x).next fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Keys kS kD (tagsOn x sid y) 0 := each fun _ => idle_elim fun _ => (ask _).next fun _ => (ask _).map
theorem valid (x : Proc p π) (b y τ) : Keys kS kD (valid enc x b y τ) 0 := Calls.map <| each fun i => .ite trivial <| by
  split; exacts [(ask _).next fun _ => (ask _).map, checked .., trivial]
theorem part (x : Proc p π) (sid d G b a) : Keys kS kD (part x sid d G b a) 0 :=
  idle_foldlM (fun _ _ => (ask _).next fun _ => (ask _).next fun _ => (ask _).next fun _ => .pure _ 0) _ _
theorem gamma (sid i d) : Keys kS kD (gamma (p := p) (π := π) sid i d) 0 := (hash _).next fun _ => by exact ask _
theorem linkTo (σ : Drawn p π) (a i u c ek) : Keys kS kD (linkTo σ a i u c ek) 0 := by
  have h (g b) : Keys kS kD (linkAt (π := π) c i g b) 0 := idle_elim fun _ => free _
  unfold Typed.linkTo; split; exacts [h .., h .., free _]
theorem named (c : Record p π) : Keys kS kD (named c) 0 := (hash _).next fun _ => (hash _).map
theorem sound (u) (c : Record p π) (s) : Keys kS kD (sound enc u c s) 0 := Calls.map (each fun _ => .ite (signedBy ..) trivial)
theorem deal (σ) (x : Proc p π) (M a o) : Keys kS kD (deal enc σ x M a o) kS.toNat := by
  refine next ((each fun _ => idle_elim fun _ => signedBy ..).next fun _ =>
    (each fun _ => each fun _ => idle_elim fun _ => (signedBy ..).map).next fun _ => .pure _ 0) fun _ => .ite trivial ((hash _).next fun _ _ => ?_)
  refine (Calls.each (a := 0) fun l => ?_).bind_le (b := kS.toNat) (fun _ => .ite (.pure _ _) ?_) (by omega)
  · split; exacts [trivial, linkTo .., trivial]
  refine next (each fun _ => .ite (ask _) (.pure _ _)) fun _ => next (each fun _ => .ite (ask _).map (.pure _ _)) fun _ =>
    next (each fun _ => idle_elim fun _ => Calls.map ?_) fun _ => ?_
  · exact (ask _).map
  exact next (idle_mapM (fun _ => hash _) _) fun _ => (gamma ..).next fun _ => (signOn ..).bind fun _ => .pure _ 0
theorem unmask (x : Proc p π) (b i w a) : Keys kS kD (unmask x b i w a) kD.toNat := by
  unfold Typed.unmask; dsimp only
  split <;> first
    | exact (ask _).next fun _ => (ask _).next fun _ => .pure _ _
    | exact (decaps _ _).bind_le (fun _ => (ask _).next fun _ => (ask _).next fun _ => .pure _ 0) (by omega)
theorem test (x : Proc p π) (b D h w s a) : Keys kS kD (test enc mat x b D h w s a) (p.N * (kS.toNat + kD.toNat)) := by
  refine next (Calls.map (each fun _ => idle_elim fun _ => signedBy ..)) fun _ => .ite trivial
    (next ((each fun _ => hash _).next fun _ => (each fun _ => .ite (idle_elim fun _ => gamma ..) (.pure _ _)).next fun _ => .pure _ 0) fun _ => .ite trivial
      ((Calls.each (a := kD.toNat) fun _ => idle_elim fun _ => unmask ..).bind_le (b := p.N * kS.toNat) (fun _ => .ite ?_ ?_) (by rw [Nat.mul_add]; omega)))
  · exact (Calls.each (a := kS.toNat) fun _ => .ite (signOn ..) (.pure _ _)).bind_le (fun _ => .pure _ 0) (by omega)
  · refine next (each fun _ => by split; exacts [(ask _).map, trivial]) fun _ => .ite ?_ trivial
    split; exacts [(hash _).map.mono (by omega), next (hash _).map fun _ => (hash _).map.mono (by omega)]
theorem step (n x) (b : Batch p π) (mv s) : Keys kS kD (step enc mat Γ H E n x b mv s) (p.N * (kS.toNat + kD.toNat) + kS.toNat) := by
  have sh (l k sid V v) : Keys kS kD (sharing (p := p) (π := π) l k sid V v) 0 := (hash _).next fun _ => hash _
  unfold Typed.step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · split; exacts [(signedBy ..).next fun _ => .ite trivial (next (ask _).map fun _ => .pure _ _), trivial]
  · exact .ite ((sign _ _).map.mono (by omega)) trivial
  · exact (hash _).next fun _ => .ite trivial ((tagsOn ..).map.mono (by omega))
  · exact (hash _).next fun _ => (valid ..).next fun _ => .pure _ _
  · exact .ite trivial ((test ..).map.mono (by omega))
  refine Calls.mono (a := kS.toNat) ?_ (by omega)
  have zero {δ : Type} {c : Code p π δ} (h : Keys kS kD c 0) : Keys kS kD c kS.toNat := h.mono (Nat.zero_le _)
  split
  swap; · trivial
  split
  · refine next (idle_mapM (fun _ => idle_elim fun _ => hash _) _) fun _ => ?_
    split
    swap; · trivial
    refine .ite trivial (next (idle_mapM (fun _ => ?_) _) fun _ => .pure _ _)
    split; exacts [.ite (part ..) trivial, trivial]
  · split; exacts [.ite (zero (hash _).map.map) trivial, trivial]
  · split; exacts [(ask _).next fun _ => zero (hash _).map.map, trivial]
  · refine (hash _).next fun _ => ?_
    split; exacts [zero (tagsOn ..).map, trivial]
  · refine (hash _).next fun _ => ?_
    split; exacts [(valid ..).next fun _ => .ite (zero (hash _).map.map) trivial, trivial]
  · refine next (show Keys kS kD (allowed enc _ _ _ _ _) 0 by
      unfold allowed; split; exacts [(hash _).map, (hash _).next fun _ => (each fun _ => checked ..).map]) fun _ => ?_
    split; exacts [.ite (zero (hash _).map.map) trivial, trivial]
  · refine (sh ..).next fun _ => ?_
    split
    · exact (tagsOn ..).next fun _ => .pure _ _
    · refine next (Calls.map (each fun _ => .ite (linkTo ..) (.pure _ _))) fun _ => ?_
      split
      swap; · trivial
      refine next (each fun _ => idle_elim fun _ => (ask _).map) fun _ => next (hash _).map fun _ => Calls.bind_le (a := kS.toNat) (b := 0) ?_
        (fun _ => trivial) le_rfl
      exact next (idle_mapM (fun _ => idle_elim fun _ => hash _) _) fun _ => (signOn ..).bind fun _ => .pure _ 0
    · exact next (hash _).map fun _ => .pure _ _
    · trivial
  · refine (each fun _ => sh ..).next fun _ => ?_
    split
    swap; · trivial
    refine (valid ..).next fun _ => .ite trivial (next (hash _).map fun _ => ?_)
    split; exacts [(hash _).next fun _ => (hash _).next fun _ => .pure _ _, trivial]
  · trivial
theorem enlist (σ : Drawn p π) (disk i job c s) : Keys kS kD (enlist enc σ disk i job c s) 0 := by
  have held (o : Option (Held p π)) (f : Held p π → Node p π) (g : Held p π → Digest → Node p π) (k : Held p π → Digest → Digest → Option (Duty p π)) :
      Keys kS kD (o.elim (pure none) fun a => Typed.hash (f a) >>= fun d => Typed.hash (g a d) >>= fun t => pure (k a d t)) 0 :=
    idle_elim fun _ => (hash _).next fun _ => (hash _).next fun _ => trivial
  unfold Typed.enlist
  dsimp only
  split
  · exact (held ..).next fun _ => trivial
  · exact (named _).next fun _ => (sound ..).next fun _ => .ite (next (hash _).map fun _ => trivial) trivial
  · exact (named _).next fun _ => (sound ..).next fun _ => .ite ((held ..).next fun _ => trivial) trivial
theorem welcome (σ : Drawn p π) (disk j who key c s sid V g n) : Keys kS kD (welcome enc σ disk j who key c s sid V g n) 0 := by
  refine (named _).next fun _ => (named _).next fun _ => ?_
  dsimp only
  split
  swap; · trivial
  exact (sound ..).next fun _ => .ite trivial <| (hash _).next fun _ => (hash _).next fun _ =>
    (each fun _ => idle_elim fun _ => (hash _).next fun _ => (signedBy ..).next fun _ => .pure _ _).next fun _ => (hash _).next fun _ => .pure _ _
variable [Inhabited π.kem.EK]
theorem drive (pub) (mv : Move p π) (s) : Keys kS kD (drive enc mat Γ H E pub mv s) (p.N * (kS.toNat + kD.toNat) + kS.toNat) := by
  unfold Typed.drive
  split
  · refine next (next (idle_elim fun _ => hash _) fun _ => hash _) fun _ => ?_
    split
    swap; · trivial
    exact next (free _) fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega)
  · exact (sign _ _).map.mono (by omega)
  · exact .ite trivial ((hash _).next fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega))
  · refine (enlist ..).next fun _ => ?_
    split
    swap; · trivial
    exact .ite trivial (next (idle_closed _ 0) fun _ => (ask _).next fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega))
  · refine (welcome ..).next fun _ => ?_
    split
    swap; · trivial
    refine (Calls.each (a := kD.toNat) fun _ => idle_elim fun _ => (decaps _ _).bind_le (b := 0) (fun _ => ?_) le_rfl).bind_le
      (b := kS.toNat) (fun _ => ?_) (by rw [Nat.mul_add]; omega)
    · exact (ask _).next fun _ => trivial
    split
    exacts [(signOn ..).map.map, trivial]
  · trivial
  · split; exacts [(hash _).map.mono (by omega), trivial]
  · exact (deal ..).map.mono (by omega)
  · exact idle_elim fun _ => step ..
  · trivial
end Keys
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem client_keys [Inhabited π.kem.EK] (kS kD : Bool) (NG N) (𝒜 : Adversary p π) {a} (ha : ∀ k, (𝒜 k).Calls Sum.isRight a) (k) :
    (client enc mat Γ H E NG N 𝒜 k).Calls (fun x => secret (p := p) kS kD (.inl x)) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := by
  have h₁ : Keys kS kD (served enc mat Γ H E 𝒜 k) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := Calls.serve (by
    rintro (x | mv) s
    · cases x <;> first | trivial | exact .map (.call_zero rfl _)
    · exact (Keys.drive ..).mono (by simp)) (ha k) _
  have h₂ : (aside In.law (served enc mat Γ H E 𝒜 k)).Calls (fun x => secret (p := p) kS kD (.inl x))
      ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := Calls.map (by
    simpa using Calls.serve (o' := fun x => secret (p := p) kS kD (.inl x)) (k := 1) (h := keeps In.law) (by
      rintro (x | x) T
      · exact ((Calls.call (o := fun x => secret (p := p) kS kD (.inl x)) x).mono (by simp)).map
      · simp only [keeps]; split; exacts [.pure .., .map (.sample _ _)]) h₁ fun _ => none)
  refine h₂.bind_le (b := 0) (fun ⟨⟨_, _, _⟩, s⟩ => ?_) le_rfl
  dsimp only
  split; exacts [(idle_closed _ 0).bind_le (fun _ => .pure _ 0) le_rfl, trivial]
theorem calls_serveWith {Q : Type} {R : Q → Type} {o : Q → Bool} (kS kD : Bool) (a b : Prop) (z : Seeds p.N π) {sg op}
    (h₁ : ∀ j m, (sg j m).Calls o kS.toNat) (h₂ : ∀ j c, (op j c).Calls o kD.toNat) (x bk) :
    (serveWith (Q := Q) (R := R) p.C a b z sg op x bk).Calls o (1 * (secret (p := p) kS kD (.inl x)).toNat) := by
  cases x <;> simp only [serveWith]
  case sign => exact .ite trivial ((h₁ _ _).map.mono (by simp [secret]))
  case decaps => exact .map (by cases uniformKey ..; exacts [(h₂ _ _).mono (by simp [secret]), trivial])
  all_goals repeat' first | exact trivial | exact .map (idle_closed ..) | split
theorem requests_holds (Γ : Suite) : Requests Γ := by
  intro p π _ _ enc mat H E 𝒜 NG N a ha B
  refine ⟨fun i vk => (idle_closed _ 0).bind_le (fun z => ?_) (zero_add _).le,
    fun t l x => (idle_closed _ 0).bind_le (fun z => (idle_closed _ 0).bind_le (fun y => ?_) (zero_add _).le) (zero_add _).le⟩
  · refine Calls.bind_le (b := 0) (Calls.serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (client_keys enc mat Γ H E true false NG N 𝒜 ha _) _) (fun _ => trivial) (by simp)
    exact .ite (idle_closed _ _) (.ite (.pure _ _) (.call_one _))
  · exact Calls.map ((Calls.serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => idle_closed _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (client_keys enc mat Γ H E false true NG N 𝒜 ha _) _).mono (by simp))
end Gyre.Records.Typed
