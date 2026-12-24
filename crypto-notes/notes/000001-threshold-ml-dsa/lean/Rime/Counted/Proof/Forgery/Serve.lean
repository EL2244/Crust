import Rime.Counted.Proof.Forgery.Bring
import Rime.Counted.Proof.Forgery.Main
import Rime.Counted.Proof.Outer.No
import Rime.Counted.Proof.Outer.RelabelCert
import Rime.Counted.Proof.Outer.SendCert
open Cost Rime.Counted.Protocol Rime.Model
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ ψ : Fees} {δ : ℝ≥0∞} {θ : Ghost x} {v w : Val} {c c' : Code} {a b j m n m' : ℕ}

def plus (p q : Price) : Price := ⟨p.a + q.a, p.β + q.β, p.ψ + q.ψ, p.μ + q.μ, p.γ + q.γ, p.call + q.call, p.big + q.big, p.cell + q.cell,
  p.bit + q.bit, p.long + q.long, p.op + q.op, p.req + q.req⟩
def times (k : ℕ) (p : Price) : Price := ⟨k * p.a, k * p.β, k * p.ψ, k * p.μ, k * p.γ, k * p.call, k * p.big, k * p.cell, k * p.bit, k * p.long,
  k * p.op, k * p.req⟩
def upper (p q : Price) : Price := ⟨max p.a q.a, max p.β q.β, max p.ψ q.ψ, max p.μ q.μ, max p.γ q.γ, max p.call q.call, max p.big q.big,
  max p.cell q.cell, max p.bit q.bit, max p.long q.long, max p.op q.op, max p.req q.req⟩
theorem plus_at (p q : Price) (φ : Fees) : (plus p q).at φ = p.at φ + q.at φ := by simp only [plus, Price.at]; ring
theorem times_at (k : ℕ) (p : Price) (φ : Fees) : (times k p).at φ = k * p.at φ := by simp only [times, Price.at]; ring
theorem upper_at (p q : Price) (φ : Fees) : p.at φ ≤ (upper p q).at φ ∧ q.at φ ≤ (upper p q).at φ := by
  constructor <;> simp only [upper, Price.at] <;> gcongr <;> simp
def thru (p call big cell bit long op req : Price) : Price := plus { a := p.a, β := p.β, ψ := p.ψ, μ := p.μ, γ := p.γ } (plus (times p.call call)
  (plus (times p.big big) (plus (times p.cell cell) (plus (times p.bit bit) (plus (times p.long long) (plus (times p.op op) (times p.req req)))))))
theorem thru_at (p call big cell bit long op req : Price) (φ : Fees) : (thru p call big cell bit long op req).at φ = p.at { φ with
    call := call.at φ, big := big.at φ, cell := cell.at φ, bit := bit.at φ, long := long.at φ, op := op.at φ, req := req.at φ } := by
  simp only [thru, plus_at, times_at]; simp only [Price.at]; ring
def under (p : Price) (r : Rates) : Price :=
  thru p r.call r.big { cell := 1 } { a := r.bit₀, bit := r.bit₁ } { β := r.bit₀, long := r.bit₁ } r.op r.req
theorem under_at (p : Price) (r : Rates) (φ : Fees) : (under p r).at φ = p.at (r.at φ) := by
  rw [under, thru_at]; congr 1; simp [Rates.at, Price.at]
def dearest (x : Caps) : Price := upper (upper (plus (startPrice x) { a := 4000 }) (plus (under (stepPrice x.ρ) answering) { a := 30000, β := 8 }))
  (upper (plus roundPrice (plus (Protocol.stepPrice x) (plus (spillPrice x) { a := 5000, β := 9 })))
    (plus certPrice (plus (recoverPrice x) (plus unboxedPrice { a := 66000, β := 22 }))))

abbrev noCode : Code := atTag 4 (.pair (.num 0) (.num 1))
theorem stop_made : Made 150 fun c => ∀ (x : Caps) E (θ : Ghost x) φ j (s : Kept x) f u t v w, st θ φ j s t → forged φ.β f w →
    Ev E (pair (pair (pair u t) v) w) (s.1, s.2.1, { s.2.2 with forged := some f }) (st θ φ (j + 1)) c 200 := by
  apply Exists.intro; refine ⟨fun x E θ φ j s f u t v w h g => ?_, ?_⟩
  · have : Has _ (parts s) t := ⟨h.2⟩
    have : Has _ f w := ⟨g⟩
    have k : Ev E (pair (pair (pair u t) v) w) ((parts s).1, (parts s).2.1, (parts s).2.2.1, (parts s).2.2.2.1, (parts s).2.2.2.2.1,
      (parts s).2.2.2.2.2.1, (parts s).2.2.2.2.2.2.1, some f) (partsAt θ φ j j j (2 * j)) _ _ := Ev.want
    exact (k.as fun _ b => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, parts_le b⟩).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def Serves (s : ℕ) (f : Code → Code → Code) : Prop := (∀ cb cw, (f cb cw).size ≤ cb.size + cw.size + s) ∧ ∀ (x : Caps) E δ (θ : Ghost x) ψ
  (z : Rime.Call x.T) cb cw nb nw, Plainly θ → ¬ z.isOra → Does E δ θ ψ z (working z) cw nw → (∀ j s u t, (callPort θ (textFees ψ)).call z (.inl u) →
    st θ (textFees ψ) j s t → _root_.Cost.Ex E δ (widePort θ ψ) (pair u t) ((brought s.2.1 z).run.via base) (found' (textFees ψ).β) cb nb) →
  Does E δ θ ψ z (serving z) (f cb cw) (nb + nw + 5 * ψ.β + 2 ^ 21 + 12000)
theorem serves : ∃ f, Serves 600 f := by
  refine ⟨fun cb cw => .ite (.ite (.ite (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))))) (.num 0) (.num 1))
    (.num 0) (.num 1)) (.pair (.comp noCode .fst) .snd) (.comp (orElse spot_made.code (.pair (.comp noCode (.comp .fst (.comp .fst .fst))) stop_made.code)
    (.comp cw .fst)) (.pair .id cb)), fun cb cw => ?_, fun x E δ θ ψ z cb cw nb nw P h hw hb j s u t hj hc hs => ?_⟩
  · have : spot_made.code.size ≤ _ := Sized.out; have : stop_made.code.size ≤ _ := Sized.out
    simp only [Code.size, size_small]; omega
  have no := no_call (E := E) z u h hc
  rw [serving_eq h]
  have k : Ev E (pair u t) s.2.2.forged (maybe (forged (textFees ψ).β))
    (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))))) 15 := Ev.by rfl hs.2.2.2.2.2.2.2.2
  have k' : Ev E (pair u t) (¬ s.2.2.forged = none) _ _ _ := inferInstance
  refine (ex_if (k'.test (p' := s.2.2.forged.isSome = true) (by simp [Option.isSome_iff_ne_none])) (n' := nb + nw + 5 * ψ.β + 2 ^ 21 + 11900)
    (fun _ => Ex.pure (h := (((evAfter (c' := .fst) no rfl).two (ev_snd (hs.mono (Nat.le_succ j)))).as fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨a, b⟩).le (by omega)))
    fun _ => (Outer.ex_bind (hb j s u t hc hs) fun l w hl => ex_elim (spot_made.spec x E θ _ j _ s l u t w P hs hl)
      ((hw j s u t hj hc hs).after (c' := .fst) rfl) fun f fw hf _ => Ex.pure (h := ((evAfter (c' := .comp .fst (.comp .fst .fst)) no rfl).two
        (stop_made.spec x E θ _ j s f u t w fw hs hf)).as fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨a, b⟩)).mono (fun _ _ => id) ?_).mono (fun _ _ => id) (by omega)
  change _ + (5 * ψ.β + _ + _ + _) + _ ≤ _; omega
abbrev tagC : Code := .comp .fst .fst
abbrev emptyC : Code := .pair (.num 1) (.num 0)
def bringCode (x : Caps) : Code := pick tagC [emptyC, emptyC, emptyC, (rounds_made x).code,
  .comp (certs_made x).code (.pair (.comp .fst (.comp .snd .snd)) rest₂), emptyC, emptyC] 0
abbrev requestCode (x : Caps) : Code := .ite (.comp .fst rest₃) (request_plays x).code (offer_plays x).code
def workCode (x : Caps) : Code := pick tagC [.id, (name_plays x).code, (start_plays x).code, (step_plays x).code, (recover_plays x).code,
  requestCode x, (ack_plays x).code] 0
def servingCode (x : Caps) : Code := serves.choose (bringCode x) (workCode x)
instance : Sized (servingCode x) 830000 := ⟨by
  have a := Sized.out (c := bringCode x) (self := by unfold bringCode; infer_instance)
  have b := Sized.out (c := workCode x) (self := by unfold workCode; infer_instance)
  exact (serves.choose_spec.1 _ _).trans ((Nat.add_le_add_right (Nat.add_le_add a b) _).trans (by decide +kernel))⟩
theorem does_tag {z : Rime.Call x.T} {cb cw nb nw N} (k : ℕ) (P : Plainly θ) (h : ¬ z.isOra) (tag : ∀ u, (callPort θ (textFees ψ)).call z (.inl u) → u.fst = num k)
    (e : [emptyC, emptyC, emptyC, (rounds_made x).code, .comp (certs_made x).code (.pair (.comp .fst (.comp .snd .snd)) rest₂), emptyC, emptyC][k]? = some cb)
    (e' : [.id, (name_plays x).code, (start_plays x).code, (step_plays x).code, (recover_plays x).code, requestCode x, (ack_plays x).code][k]? = some cw)
    (hw : Does E δ θ ψ z (working z) cw nw) (hb : ∀ j s u t, (callPort θ (textFees ψ)).call z (.inl u) → st θ (textFees ψ) j s t →
      _root_.Cost.Ex E δ (widePort θ ψ) (pair u t) ((brought s.2.1 z).run.via base) (found' (textFees ψ).β) cb nb) (hN : nb + nw ≤ N + 20) (hk : k ≤ 6 := by decide) :
    Does E δ θ ψ z (serving z) (servingCode x) (N + 5 * ψ.β + 2 ^ 21 + 12300) := fun j s u t hj hc hs => by
  have := (Nat.size_le_size hk).trans (show Nat.size 6 ≤ 3 by decide)
  have : (k + 1) * (3 + 3 * k.size + 6) ≤ 7 * 18 := Nat.mul_le_mul (by omega) (by omega)
  have r : ∀ u t, (callPort θ (textFees ψ)).call z (.inl u) → run E tagC (pair u t) = pure (num k, 3) := fun u t g => by rw [← tag u g]; rfl
  exact (serves.choose_spec.2 x E δ θ ψ z _ _ _ _ P h (fun j s u t hj hc hs => Ex.pick (r u t hc) e' (hw j s u t hj hc hs))
    (fun j s u t hc hs => Ex.pick (r u t hc) e (hb j s u t hc hs)) j s u t hj hc hs).mono (fun _ _ => id) (by omega)
def weight (φ : Fees) : Rime.Call x.T → ℕ | .request _ _ .offer => φ.call + 395 * φ.bit + 8 * φ.β + 34000 | _ => (dearest x).at φ
theorem serving_does [L : Lends E x (textFees ψ)] (P : Plainly θ) (z : Rime.Call x.T) :
    Does E δ θ ψ z (serving z) (servingCode x) (weight (textFees ψ) z + 5 * ψ.β + 2 ^ 21 + 12300) := by
  have none : ∀ {v}, _root_.Cost.Ex E δ (widePort θ ψ) v (pure (some [])) (found' (x := x) (textFees ψ).β) emptyC 4 := Ex.pure (h := Ev.by rfl ⟨rfl, many_nil.2 rfl⟩)
  obtain ⟨a, b⟩ := upper_at (upper (plus (startPrice x) { a := 4000 }) (plus (under (stepPrice x.ρ) answering) { a := 30000, β := 8 }))
    (upper (plus roundPrice (plus (Protocol.stepPrice x) (plus (spillPrice x) { a := 5000, β := 9 })))
    (plus certPrice (plus (recoverPrice x) (plus unboxedPrice { a := 66000, β := 22 })))) (textFees ψ)
  have a₁ := (upper_at _ _ _).1.trans a; have a₂ := (upper_at _ _ _).2.trans a
  have b₁ := (upper_at _ _ _).1.trans b; have b₂ := (upper_at _ _ _).2.trans b
  simp only [plus_at, under_at, show ∀ a β φ, Price.at { a := a, β := β } φ = a + β * φ.β by simp [Price.at]] at a₁ a₂ b₁ b₂
  rw [← dearest] at a₁ a₂ b₁ b₂
  cases z with
  | ora => exact fun _ _ _ _ _ ⟨_, _, g, _⟩ => g.elim
  | name p =>
    exact does_tag 1 P nofun (fun _ ⟨_, e, ⟨_, g, _⟩, _⟩ => by cases e; rw [g]; rfl) rfl rfl
      ((name_plays x).spec E _ ψ δ θ p rfl P) (fun _ _ _ _ _ _ => none) (by dsimp only [weight]; omega)
  | start i =>
    exact does_tag 2 P nofun (fun _ ⟨_, e, g, _⟩ => by cases e; rw [show _ = _root_.Cost.Data.code (2, i) from g]; rfl) rfl rfl
      ((start_plays x).spec E _ ψ δ θ i rfl P) (fun _ _ _ _ _ _ => none) (by dsimp only [weight]; omega)
  | step m r =>
    exact does_tag 3 P nofun (fun _ ⟨_, e, g, _⟩ => by cases e; rw [g.1]; rfl) rfl rfl ((step_plays x).spec E _ ψ δ θ (m, r) rfl P)
      (fun j s _ t ⟨_, e, ⟨g, g'⟩, _⟩ h => by cases e; subst g; exact (rounds_made x).spec E _ ψ δ θ j s m r t rfl h g') (by dsimp only [weight]; omega)
  | recover i r =>
    exact does_tag 4 P nofun (fun _ ⟨_, e, g, _⟩ => by cases e; rw [g.1]; rfl) rfl rfl ((recover_plays x).spec E _ ψ δ θ (i, r) rfl P)
      (fun j s _ t ⟨_, e, ⟨g, g'⟩, _⟩ h => by
        cases e; subst g
        simp only [size_pair, size_nat, size_small] at g'
        exact ((certs_made x).spec E _ ψ δ θ s.2.1.description r _ _ rfl h.2.2.1 ⟨rfl, by omega⟩).after (k := 11) rfl) (by dsimp only [weight]; omega)
  | request n l y =>
    have other : ∀ k, (_root_.Cost.Data.code y).fst = num (k + 1) → weight (textFees ψ) (.request n l y) = (dearest x).at (textFees ψ) → Does E δ θ ψ (.request n l y)
        (serving (.request n l y)) (servingCode x) (weight (textFees ψ) (.request n l y) + 5 * ψ.β + 2 ^ 21 + 12300) := fun k e e' =>
      does_tag 5 P nofun (fun _ ⟨_, e, g, _⟩ => by cases e; rw [g.1.1]; rfl) rfl rfl (fun j s u t hj hc hs => ex_then (m := 9) (by
        obtain ⟨_, a, ⟨⟨b, -⟩, -⟩, -⟩ := hc; cases a; subst b; rw [← e]; rfl) ((request_plays x).spec E _ ψ δ θ (n, l, y) rfl P j s u t hj hc hs))
        (fun _ _ _ _ _ _ => none) (by dsimp only; omega)
    cases y
    · exact does_tag 5 P nofun (fun _ ⟨_, e, g, _⟩ => by cases e; rw [g.1.1]; rfl) rfl rfl (fun j s u t hj hc hs => ex_else (m := 9) (by
        obtain ⟨_, a, ⟨⟨b, -⟩, -⟩, -⟩ := hc; cases a; subst b; rfl) ((offer_plays x).spec E _ ψ δ θ (n, l) rfl P j s u t hj hc hs))
        (fun _ _ _ _ _ _ => none) (by dsimp only [weight]; omega)
    all_goals exact other _ rfl rfl
  | away i y =>
    cases y <;> first | exact fun _ _ _ _ _ ⟨_, _, g, _⟩ => g.elim | skip
    rename_i d rnd
    exact does_tag 6 P nofun (fun _ ⟨_, e, g, _⟩ => by cases e; rw [show _ = _root_.Cost.Data.code (6, i, d, rnd) from g]; rfl) rfl rfl
      ((ack_plays x).spec E _ ψ δ θ (i, d, rnd) rfl P) (fun _ _ _ _ _ _ => none) (by dsimp only [weight]; omega)
theorem send_weighs (φ : Fees) (y : Move x.ρ x.W) (l : Links) : Weighs (Sum.elim (weight φ) fun _ => 0) ((send x).host (.inr y) l) 2
    ((dearest x).at φ + (φ.call + 395 * φ.bit + 8 * φ.β + 34000)) := by
  have one {β : Type} {z : Rime.Call x.T} {f : _ → β} : Weighs (Sum.elim (weight φ) fun _ => 0) (Prog.ask (R := Two Rime.Call.Reply Nothing) (.inl z)
      fun r => .ret (f r)) 2 ((dearest x).at φ + (φ.call + 395 * φ.bit + 8 * φ.β + 34000)) :=
    ⟨Nat.le_succ 1, by change weight φ z ≤ _; unfold weight; split <;> omega, fun _ => trivial⟩
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd⟩⟩ <;> simp only [send, relay]
  · split_ifs; exacts [one, trivial]
  · exact one
  · exact one
  · exact one
  · exact fun _ => one
  · exact one
  · split
    · exact ⟨Nat.le_succ 1, Nat.le_add_right _ _, fun r => by
        cases r; exacts [trivial, ⟨le_rfl, (Nat.add_sub_cancel_left ..).ge, fun _ => trivial⟩]⟩
    · trivial
  · split; exacts [one, trivial]
  · split; exacts [one, trivial]
def moveSteps (x : Caps) (ψ : Fees) : ℕ := (dearest x).at (textFees ψ) + (textFees ψ).call + 395 * (textFees ψ).bit + 28 * ψ.β + 2 ^ 22 + 65000
theorem move_mid [L : Lends E x (textFees ψ)] (P : Plainly θ) (hj : j < 2 ^ 290) {y l s v lw t} (hy : moveCall θ ψ y v) (hl : links j l lw)
    (hs : st θ (textFees ψ) (2 * j) s.2.2 t) : _root_.Cost.Ex E δ (widePort θ ψ) (pair (pair (pair (num 1) v) lw) t) (((send x).host (.inr y) l).serve innerMid s)
      (fun a w => _root_.Cost.both (moveReply y) (links (j + 1)) a.1 w.fst ∧ st θ (textFees ψ) (2 * (j + 1)) a.2.2.2 w.snd)
      (.serve sendReduction.host (servingCode x)) (moveSteps x ψ) := by
  let φ : Fees := { textFees ψ with req := 5 * ψ.β + 2 ^ 21 + 12300 }
  have G : Grows E δ (atop E (callPort θ φ)) (widePort θ ψ) (Sum.elim (weight (textFees ψ)) fun _ => 0) (2 ^ 292)
      (fun j s => st θ (textFees ψ) j s.2.2) innerMid (servingCode x) := by
    refine ⟨fun | .inl _, _, ⟨_, e, _⟩ => nomatch e | .inr e, _, _ => e.elim, fun j hj z v s t hc hs => ?_⟩
    obtain z | e := z
    swap; exact e.elim
    exact (serving_does (ψ := ψ) (δ := δ) P z j s.2.2 v t hj hc hs).out.left _ fun a y g ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, by change _ ≤ φ.req + 64 + 6 + weight _ z; simp only [φ]; omega⟩
  refine ⟨?_⟩
  rw [run_serve]
  refine (serve_grows G (relays (θ := θ) (φ := φ) y j v l lw hj L.long.2 hy hl).out 2 _ (2 * j) s t 0 (send_weighs _ y l) (by omega) hs).right _ ?_
  rintro a z g ⟨g', j', e, ⟨h1, h2⟩, h3, h4⟩
  refine ⟨⟨h1, h3.mono (by omega)⟩, ?_⟩
  change _ ≤ 10 * ψ.β + 2 * (_ + _ + _) + _ at h2
  change _ ≤ _ + (_ + (_ + 8 * ψ.β + _)) at h4
  simp only [moveSteps]; omega
end Rime.Counted.Forgery
