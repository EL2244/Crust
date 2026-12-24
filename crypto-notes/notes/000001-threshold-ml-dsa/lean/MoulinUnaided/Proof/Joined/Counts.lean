import MoulinUnaided.Proof.Joined.Drawn
import Common.Hops.Proof.Basic
import Common.OracleGames.Proof.CountLaw
/-! # The calls of the reduction -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open Moulin.Engine (Rules Crs Face Mid Top Mode World advance inTop family below trapdoor crs hybrid)
section
variable {Q Q' σ β γ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}
theorem serve_calls {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls c' (h x s) (c x).toNat)
    {p : Prog Q R β} (hp : Law.Calls c p n) (s : σ) : Law.Calls c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact Hop.calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via_calls {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Law.Calls c' (h x) (c x).toNat)
    {p : Prog Q R β} (hp : Law.Calls c p n) : Law.Calls c' (p.via h) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb)
  | ask x f ih => exact Hop.calls_le (hh x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
theorem ofCoins_bind' (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) : ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
def Cnt (c : Q → Bool) (p : Coin.Prog Q R β) (n : ℕ) : Prop := Law.Calls c (ofCoins p) n
theorem Cnt.pure (b : β) : Cnt c (pure b : Coin.Prog Q R β) n := trivial
theorem Cnt.bind {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (h : Cnt c p n) (h' : ∀ b, Cnt c (f b) m) :
    Cnt c (p >>= f) (n + m) := by
  unfold Cnt; erw [ofCoins_bind']; exact Hop.calls_add h h'
theorem Cnt.map {p : Coin.Prog Q R β} (f : β → γ) (h : Cnt c p n) : Cnt c (f <$> p) n := h.bind (m := 0) fun _ => trivial
theorem Cnt.ite {p p' : Coin.Prog Q R β} {b : Prop} {i : Decidable b} (h : Cnt c p n) (h' : Cnt c p' n) :
    Cnt c (@ite _ b i p p') n := by cases i <;> assumption
theorem Cnt.call {x : Q} (h : (c x).toNat ≤ n) : Cnt c (Coin.call x : Coin.Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem Cnt.each {j : ℕ} {p : Fin j → Coin.Prog Q R β} (h : ∀ i, Cnt c (p i) 0) : Cnt c (each j p) 0 := by
  induction j with
  | zero => trivial
  | succ j ih => exact (h 0).bind (m := 0) fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ => trivial
theorem Cnt.family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R β} (h : ∀ i, Cnt c (p i) 0) : Cnt c (family p) 0 :=
  .map _ (.each fun _ => h _)
theorem Cnt.elt {d : ℕ} {p : Coin.Prog Q R ℤ} (h : Cnt c p 0) : Cnt c (Engine.elt d p) 0 := .map _ (.each fun _ => h)
theorem Cnt.below (N : ℕ) : Cnt c (below N : Coin.Prog Q R ℤ) 0 := fun _ _ => trivial
attribute [local irreducible] family Engine.elt below
variable {E : Engine.Setup} {F : Face E} {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false)
theorem cnt_crs : Cnt c (crs : Coin.Prog Q R (Crs E)) 0 := by
  unfold crs
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_ | exact .elt (.below _)
include hd
theorem cnt_trapdoor : Cnt e (trapdoor : Mid F _) 0 := by
  unfold trapdoor
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
theorem cnt_advance (x : Bool) (p : Engine.PartyProg E β) : Cnt e (advance (F := F) x p) 0 := by
  induction p with
  | ret b => trivial
  | coin j f ih => exact fun i _ => ih i
  | ask y f ih =>
    cases y with
    | draw l => exact ⟨by rw [hd]; rfl, fun r => by rw [hd]; exact ih r⟩
    | send _ => trivial
theorem cnt_settle (μ : Mode F) (w : World E) (i a p) : Cnt e (w.settle μ i a p) 0 :=
  (cnt_advance hd _ _).bind (m := 0) fun | .inl none | .inl (some _) | .inr _ => trivial
omit hd in
theorem cnt_four (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) n) (μ : Mode F) (w : World E) (d) : Cnt e (w.four μ d) n := by
  unfold World.four
  cases w.fours.lookup d.near
  exacts [.map _ (hb _ _), trivial]
theorem cnt_mode (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) n) (ρ : Rules E) (s : Crs E) {μ : Mode F}
    (hg : ∀ w i a v, Cnt e (μ.pass w i a v) n) (x : Engine.Move F) (hx : ∀ y, x = .base y → (e (.base y)).toNat ≤ n) (w : World E) :
    Cnt e (Engine.answer ρ s μ x w) n := by
  cases x <;> simp only [Engine.answer]
  · exact .ite (.map _ (.call (hx _ rfl))) trivial
  · refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) (Nat.zero_le _)) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  · trivial
  · exact .ite (.ite (.map _ (cnt_four hb _ _ _)) trivial) trivial
  · split
    exacts [.ite (.map _ (hg _ _ _ _)) trivial, trivial]
  · split
    · split
      · exact .ite (.ite ((cnt_four hb _ _ _).bind (m := 0) fun _ => cnt_settle hd _ _ _ _ _)
          (Law.calls_mono (cnt_settle hd _ _ _ _ _) (Nat.zero_le _))) trivial
      · trivial
    · trivial
  · trivial
omit hd in
theorem cnt_real (he : ∀ v x, e (.enter v x) = false) (ρ : Rules E) (s : Crs E) (w i a v) : Cnt e ((Engine.real ρ s : Mode F).pass w i a v) n := by
  simp only [Engine.real]
  cases w.entry ρ s a
  exacts [trivial, .call (by rw [he]; exact Nat.zero_le _)]
theorem cnt_answer (hb : ∀ v x, Cnt e (inTop F (F.box v x)) n) (he : ∀ v x, e (.enter v x) = false) (ρ : Rules E) (s : Crs E) (π j own back)
    (x : Engine.Move F) (hx : ∀ y, x = .base y → (e (.base y)).toNat ≤ n) (w : World E) :
    Cnt e (Engine.answer ρ s (hybrid ρ s π j own back) x w) n := by
  refine cnt_mode hd (fun _ _ => hb _ _) ρ s (fun w i a v => ?_) x hx w
  show Cnt e ((if _ then _ else _ : F.W → _) v) n
  split
  · unfold World.finalCall
    split
    · split
      exacts [hb _ _, trivial]
    · trivial
  · exact cnt_real he ρ s w i a v
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] crs trapdoor Engine.answer layout names
/-- One mark, read on the scheme's moves, on the calls of the ideal game and on the engine's moves. -/
theorem reduce_calls {c : Move (scheme Q) → Bool} {d : (rest Q Z C R).Call → Bool} {o : Engine.Move (rest Q Z C R).face → Bool}
    (h1 : ∀ x, d (.inl x) = c x) (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls o (A i) k) (n i) : Law.Calls c (reduce Q n A i) k := by
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · rw [h1]
      have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨h2 .., fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x t => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    by_cases hx : ∃ z, x = .base (.inl z)
    · obtain ⟨z, rfl⟩ := hx
      simp only [Engine.answer]
      exact .ite (.map _ (.call (h3 z ▸ le_rfl))) trivial
    · have := fun y => h4 x y fun z e => hx ⟨z, e⟩
      refine cnt_answer (F := (rest Q Z C R).face) (e := e) (fun _ _ => rfl) (fun v y => ?_) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
      · exact ⟨this (v, y), fun _ => trivial⟩
      rcases y with z | y
      exacts [absurd ⟨z, e⟩ hx, this y]
attribute [local irreducible] reduce Law.Calls
theorem counted : Counted := fun Q Z C R n A k M h1 h2 =>
  ⟨fun i => reduce_calls (d := Sum.elim Move.isOracle fun _ => false) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h1 n i,
    fun i => reduce_calls (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun x => by cases x <;> rfl) (fun x _ h => by
        rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) h2 n i⟩
theorem secure (hS : ToScheme) (hC : MoulinUnaided.Secure) : Secure := fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 => by
  have c := counted Q Z C R n A k M h3 h4
  have s := hC Q C (reduce Q n A) α k M ⟨h1, h2, c.1, c.2, h5⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_mono s.1), (hS Q Z C R n A ok).trans (total_mono s.2)⟩
end MoulinUnaided.Joined
