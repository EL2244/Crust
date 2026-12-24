import RangeKeys.Proof.QuantumInward
import RangeKeys.Proof.GuardsCount
/-! # The reductions in one frame, and their calls for each move -/
noncomputable section
namespace RangeKeys.Solver
open Common Common.Hop ShortLived Classical Finset Function Guard
variable {G : Setting} {Q' Z σ C I' α' α β : Type} {R' : Q' → Type} {V : Z → Type}

/-! ## The cost of a step -/
/-- What each need costs, if a call of `H` costs `h`, a message to the signer `m` and a private cell `o`. -/
def price (h m o : ℕ) : Need G → ℕ
  | .hash _ => h | .commit .. | .test .. => 2 * o | .sealed _ | .points _ => o | .spare .. => 3 * o
  | .openings .. => (3 * G.D + 2) * o + m | .response .. => (2 * G.D + 2) * o + m
theorem act_price (hN : 1 ≤ G.N) (h m o : ℕ) (s : State G) (κ l a) (x : Ask G) :
    (act s κ l a x).Spent (price h m o) ((4 * G.N * G.Λ + 2) * o + 2 * h + m) := by
  have hD : G.D ≤ G.N := by unfold Setting.D Setting.f; omega
  have wide (π : Plan G) : G.D * o ≤ G.N * G.Λ * o := by have := (π.deal.key l).pos; gcongr; nlinarith
  have one : G.Λ * o ≤ G.N * G.Λ * o := by gcongr; nlinarith
  have two {α : Type} (x : Bytes) (y : Out → Bytes) (z : Out → Out → α) :
      (needHash x >>= fun o => needHash (y o) >>= fun o' => pure (z o o') : Step G α).Spent (price h m o) (h + h) :=
    ⟨Nat.le_add_right .., fun _ => ⟨by simp [price], fun _ => trivial⟩⟩
  have pd (π : Plan G) (w ops) : (pads κ π w ops).Spent (price h m o) (G.D * (2 * o)) :=
    spent_bind (b := 0) (spent_each fun _ => spent_call _ le_rfl) (fun _ => trivial) le_rfl
  have rs (s : State G) (π v c) : (respond s κ l π v c).Spent (price h m o) ((2 * G.D + 2) * o + m) := by
    unfold respond; split
    · exact spent_map (spent_call _ le_rfl)
    · trivial
  cases x with
  | deal =>
    simp only [act]; split
    · trivial
    · exact spent_bind (spent_each (a := o) fun _ => spent_call _ le_rfl) (fun _ =>
        spent_bind (b := 0) (spent_each (a := o) fun _ => spent_call _ le_rfl) (fun _ => trivial) le_rfl) (by nlinarith)
  | take i =>
    simp only [act]; split
    · exact spent_bind (b := 0) (spent_each (a := o) fun _ => spent_call _ le_rfl) (fun _ => trivial) (by nlinarith)
    · trivial
  | give i cm => trivial
  | echoDeal d => trivial
  | spares =>
    simp only [act]; split
    · split
      · refine spent_bind (b := 0) (spent_each fun _ => spent_each (a := 3 * o) fun _ => ?_) (fun _ => trivial) (by nlinarith)
        split
        · exact spent_call _ le_rfl
        · trivial
      · trivial
    · trivial
  | echoPlan π => trivial
  | openKey =>
    simp only [act]; split
    · rename_i π _; split
      · exact spent_map (spent_call _ (by have := wide π; simp only [price]; nlinarith))
      · trivial
    · trivial
  | vouch ops terms =>
    simp only [act]; split
    · rename_i π _; split
      · exact spent_bind (b := 0) (pd ..) (fun _ => trivial) (by have := wide π; nlinarith)
      · trivial
    · trivial
  | request v msg sum =>
    simp only [act]; split
    · split
      · exact spent_bind (b := 0) (two ..) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | «open» v =>
    simp only [act]; split
    · rename_i π _ _ _; split
      · exact spent_map (spent_call _ (by have := wide π; simp only [price]; nlinarith))
      · trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · rename_i π _ _ _; split
      · cases (s.proc κ l).known v with
        | some c => exact spent_mono (rs ..) (by have := wide π; nlinarith)
        | none =>
          refine spent_bind (b := h + h + ((2 * G.D + 2) * o + m)) (pd ..) (fun x => ?_) (by have := wide π; nlinarith)
          cases x with
          | none => trivial
          | some pad =>
            refine spent_bind (two ..) (fun _ => ?_) le_rfl
            split
            · exact rs ..
            · trivial
      · trivial
    · trivial
theorem host_price (hN : 1 ≤ G.N) (h m o w : ℕ) (a) {x : Move G} (hx : ¬ x.isHash) (s : State G) :
    (host a x s).Spent (Sum.elim (price h m o) fun _ => w) ((4 * G.N * G.Λ + 2) * o + 2 * h + m + w) := by
  cases x with
  | hash y => exact (hx rfl).elim
  | commit e op => exact (hx rfl).elim
  | ask κ l x =>
    simp only [host]; split
    · trivial
    · exact spent_inl (spent_mono (act_price hN h m o s κ l a x) (by omega))
  | sign i m =>
    simp only [host]; split
    · exact spent_map (spent_call _ (by simp only [Sum.elim_inr]; omega))
    · trivial

/-! ## The frame -/
section Frame
variable (ν : (z : Z) → PMF (V z)) (first : I' → Under R' V (((Rho × Mat) × Keys G) × C × σ)) (mat : C → Rho × Mat)
  (low : C → (x : Need G ⊕ Party G × Bytes) → σ → Under R' V (Below G x × σ)) (last : C → Forgery G → Under R' V α')
def framed : Layer ((Rho × Mat) × Keys G) (Move.Reply (G := G)) (Forgery G) I' R' α' where
  σ := C × State G × σ
  Z := Z
  V := V
  ν := ν
  first i := (fun y => (y.1, y.2.1, .empty, y.2.2)) <$> first i
  host x u := (fun r => (r.1, u.1, r.2)) <$> Law.nest (host (mat u.1)) (low u.1) x u.2
  last f u := last u.1 f
theorem framed_run (𝒜 : Adversary G) (i : I') : (framed ν first mat low last).run 𝒜 i = aside ν (first i >>= fun y =>
    ((𝒜 y.1).serve (host (mat y.2.1)) .empty).serve (low y.2.1) y.2.2 >>= fun r => last y.2.1 r.1.1) := by
  refine congrArg (aside ν) ((Law.map_bind ..).trans (congrArg (Prog.bind _) (funext fun y => ?_)))
  refine (congrArg (Prog.bind · _) (Layers.serve_const (fun c => Law.nest (host (mat c)) (low c)) y.2.1 (𝒜 y.1)
    (.empty, y.2.2))).trans ((Law.map_bind ..).trans ?_)
  rw [serve_serve_pair]
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rfl
theorem framed_calls {h : σ → Bytes → Under R' V Out} {g : σ → Label G → Op → Under R' V (Dig × Cover G)}
    (hh : ∀ c x u, low c (.inl (.hash x)) u = (·, u) <$> h u x) (hg : ∀ c e op u, low c (.inl (.commit e op)) u = (·, u) <$> g u e op)
    (s) (x : Move G) (hx : x.isHash) :
    (framed ν first mat low last).host x s = (·, s) <$> onCalls (h s.2.2) (g s.2.2) x := by
  cases x with
  | hash y => simp only [framed, Law.nest, host, serve_map, serve_call, hh, Functor.map_map]; rfl
  | commit e op => simp only [framed, Law.nest, host, serve_map, serve_call, hg, Functor.map_map]; rfl
  | _ => cases hx
theorem framed_costs (hN : 1 ≤ G.N) {c : Q' ⊕ Z → Bool} {h m o w n : ℕ} (h1 : ∀ i, (first i).Calls c n)
    (h2 : ∀ k y u, (low k (.inl y) u).Calls c (price h m o y)) (h3 : ∀ k y u, (low k (.inr y) u).Calls c w)
    (h4 : ∀ k f, (last k f).Calls c n) (l : (4 * G.N * G.Λ + 2) * o + 2 * h + m + w ≤ n) :
    Costs (framed ν first mat low last) Move.isHash c n :=
  ⟨fun i => (h1 i).map, fun _ s hx => .map (.map ((Clash.calls_of_spent (fun | .inl y => h2 _ y | .inr y => h3 _ y)
    (host_price hN h m o w _ hx s.2.1) _).mono l)), fun f s => h4 s.1 f⟩
end Frame
theorem via_onCalls {Q Q₂ : Type} {R : Q → Type} {R₂ : Q₂ → Type} (h : Bytes → Prog Q R Out)
    (g : Label G → Op → Prog Q R (Dig × Cover G)) (r : (y : Q) → Prog Q₂ R₂ (R y)) (x : Move G) :
    (onCalls h g x).via r = onCalls (fun x => (h x).via r) (fun e op => (g e op).via r) x := by cases x <;> rfl
theorem via_readG {Q Q₂ : Type} {R : Q → Type} {R₂ : Q₂ → Type} (cell : (z : Own G) → IsFlat z → Prog Q R z.Ans)
    (r : (y : Q) → Prog Q₂ R₂ (R y)) (u e op) : (readG cell u e op).via r = readG (fun z h => (cell z h).via r) u e op := by
  unfold readG; split <;> simp only [Common.via_map, Common.via_bind, Common.via_pure]

/-! ## Code of the reduction to one signer -/
section Sim
variable {c : ToSigner G ⊕ Own G → Bool} {h m o : ℕ} (E : Fin G.f ↪ Party G)
/-- The marks on calls below the reduction. Short vectors are not marked. -/
structure Marks (c : ToSigner G ⊕ Own G → Bool) (h m o : ℕ) : Prop where
  hash : ∀ x, (c (.inl (.hash x))).toNat ≤ h
  msg : ∀ x : ToSigner G, x.isHash = false → (c (.inl x)).toNat ≤ m
  own : ∀ z, (c (.inr z)).toNat ≤ o
  vec : ∀ e, c (.inr (.vec e)) = false
def Within (c : ToSigner G ⊕ Own G → Bool) (p : Sim G α) (n : ℕ) : Prop := ∀ u, Prog.Calls c (p u) n
namespace Within
theorem bind {p : Sim G α} {f : α → Sim G β} {a b n : ℕ} (hp : Within c p a) (hf : ∀ x, Within c (f x) b) (l : a + b ≤ n) :
    Within c (p >>= f) n := fun u => Prog.Calls.bind_le (hp u) (fun r => hf r.1 r.2) l
theorem pure (x : α) (n) : Within c (pure x : Sim G α) n := fun _ => trivial
theorem map {p : Sim G α} {f : α → β} {a : ℕ} (hp : Within c p a) : Within c (f <$> p) a :=
  fun u => Prog.Calls.bind_le (b := 0) (hp u) (fun _ => trivial) le_rfl
theorem mono {p : Sim G α} {a b : ℕ} (hp : Within c p a) (l : a ≤ b) : Within c p b := fun u => (hp u).mono l
theorem get : Within c (get : Sim G (Shown G)) 0 := fun _ => trivial
theorem ite {b : Prop} [Decidable b] {p p' : Sim G α} {n} (h : Within c p n) (h' : Within c p' n) :
    Within c (if b then p else p') n := by split <;> assumption
theorem each {n a : ℕ} {f : Fin n → Sim G α} (hf : ∀ i, Within c (f i) a) : Within c (each n f) (n * a) := by
  induction n with
  | zero => exact pure _ _
  | succ n ih => exact bind (hf 0) (fun _ => bind (ih fun i => hf i.succ) (fun _ => pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
variable (M : Marks c h m o)
include M
theorem own (z : Own G) : Within c (own z) o := fun _ => ⟨M.own z, fun _ => trivial⟩
theorem vec (e : Label G) : Within c (RangeKeys.own (.vec e)) 0 := fun _ => ⟨by simp [M.vec], fun _ => trivial⟩
theorem signer {x : ToSigner G} (hx : x.isHash = false) : Within c (signer x) m := fun _ => ⟨M.msg x hx, fun _ => trivial⟩
theorem display (e : Label G) {p : Sim G (Cover G)} {n} (hp : Within c p n) : Within c (display e p) (n + o) :=
  bind get (fun _ => ite (bind hp (fun _ => bind (b := 0) (own M _) (fun _ _ _ => trivial) le_rfl) le_rfl) (pure _ _)) (by omega)
theorem reveal (A) (e : Label G) : Within c (reveal A e) o := (display M e (map (vec M e))).mono (by omega)
theorem opShare (e : Label G) (l) : Within c (opShare E e l) o :=
  bind (own M _) (fun _ => bind get (fun _ => pure _ 0) le_rfl) le_rfl
theorem vecShare (e : Label G) (l) : Within c (vecShare E e l) o :=
  bind (own M _) (fun _ => bind (vec M _) (fun _ => pure _ 0) le_rfl) le_rfl
theorem side (κ) (π : Plan G) (w l) : Within c (side E κ π w l) (G.D * o) :=
  bind (each fun _ => ite (pure _ _) (vecShare E M _ _)) (fun _ => pure _ 0) le_rfl
theorem rest (κ) (π : Plan G) (w) : Within c (rest κ π w) (G.D * o) :=
  bind (each fun _ => ite (pure _ _) (ite (own M _) (bind get (fun _ => pure _ 0) (Nat.zero_le _)))) (fun _ => pure _ 0) le_rfl
theorem planted (A κ) (π : Plan G) (w) : Within c (planted A κ π w) (o + (G.D * o + m)) :=
  bind (own M _) (fun _ => bind (rest M _ _ _) (fun _ => by
    rcases w with _ | ⟨v, r⟩ <;> exact bind (signer M rfl) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl
theorem answerG (e : Label G) (op) : Within c (answerG e op) (2 * o) := by
  refine bind (b := 2 * o) get (fun u => ?_) (by omega)
  split
  · exact (map (own M _)).mono (by omega)
  · exact bind (own M _) (fun _ => bind (own M _) (fun _ => pure _ 0) le_rfl) (by omega)
theorem simulated (A τ) (x : Need G) : Within c (simulated E A τ x) (price h m o x) := by
  cases x with
  | hash y => exact fun _ => ⟨M.hash y, fun _ => trivial⟩
  | commit e op => exact answerG M e op
  | test e op => exact bind get (fun _ => ite (map (answerG M e op)) (pure _ _)) (by simp [price])
  | sealed e => exact own M _
  | points e => exact map (own M _)
  | spare e l =>
    exact bind (reveal M A e) (fun _ => bind (opShare E M e l) (fun _ => bind (vecShare E M e l) (fun _ =>
      bind (b := 0) (vec M _) (fun _ => bind get (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) (by simp only [price]; omega)
  | openings κ π w l =>
    have tail : Within c (Common.each G.D fun i => if (π.place (w.map (·.1)) i).1 ∈ G.C then Pure.pure 0
        else RangeKeys.opShare E (κ, π.place (w.map (·.1)) i) l) (G.D * o) := each fun _ => ite (pure _ _) (opShare E M _ _)
    refine bind (b := o + (G.D * o + m) + o + G.D * o) (map (each fun _ => ite (pure _ _) (reveal M A _))) (fun _ => ?_)
      (by simp only [price]; nlinarith)
    exact ite (bind (display M _ (planted M _ _ _ _)) (fun _ => tail) le_rfl) (bind (reveal M _ _) (fun _ => tail) (by omega))
  | response κ π v l x =>
    have tail (top : Vec 5 Fq) : Within c (do Pure.pure (top + (← RangeKeys.side E κ π (some v) l) +
        scale x (← RangeKeys.side E κ π none l)) : Sim G _) (G.D * o + G.D * o) :=
      bind (side E M _ _ _ _) (fun _ => bind (side E M _ _ _ _) (fun _ => pure _ 0) le_rfl) le_rfl
    exact ite (bind (signer M rfl) (fun _ => bind (own M _) (fun _ => bind (own M _) (fun _ => bind (pure _ 0) tail le_rfl) le_rfl) le_rfl)
        (by simp only [price]; nlinarith))
      (bind (vecShare E M _ _) (fun _ => bind (vecShare E M _ _) (fun _ => bind (pure _ 0) tail le_rfl) le_rfl)
        (by simp only [price]; nlinarith))
end Within
end Sim
end RangeKeys.Solver
