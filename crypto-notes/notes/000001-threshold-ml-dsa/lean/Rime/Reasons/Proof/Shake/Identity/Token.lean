import Rime.Proof.Identity.Game.ShakeToken
import Rime.Reasons.Proof.Shake.Identity.TokenMove
open Common.Hop Rime.Model Rime.Reasons Rime.Shake.Identity.Token
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
namespace Token
open Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge Rime.Shake.Swing
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ)
namespace Shown
def hb (new : Bool) : (c : ((Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) ⊕ _root_.Empty) → St W₀ lab σ →
    Prog Ground (GroundAns C) (Two (Shown.Mid ρ (marked W₀ lab σ) σ C.L) Nothing c × St W₀ lab σ)
  | .inl c, t => pHost C S new c t | .inr e, _ => e.elim
theorem serve_hashed (new) (p : Code C.L α) (f : α → Shown.Under ρ (marked W₀ lab σ) σ C.L β) (t) :
    (Shown.hashed p >>= f).serve (hb C S new) t = hashes C p >>= fun a => (f a).serve (hb C S new) t := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem settle_bare (j r) {y : Option (Message (Gm W₀ lab σ))} (h : ∀ z ∈ y, carried z = none) :
    ∃ a st, (∀ e x z, st ≠ .wait e x z) ∧ Shown.settle C j r (y.bind seen) = pure (a, st) := by
  rcases y with _ | y
  · exact ⟨_, .off, nofun, rfl⟩
  · cases y <;> first | exact ⟨_, .live, nofun, rfl⟩ | exact ⟨_, .off, nofun, rfl⟩ | cases h _ rfl
def settled (new : Bool) (n : Notes ρ (marked W₀ lab σ) σ) (m : ℕ) (j : Fin ρ.n) (r : Reply ρ (marked W₀ lab σ) σ)
    (o : Option (Message (Gm W₀ lab σ))) (t : St W₀ lab σ) :=
  (Shown.settle C j r (o.bind seen) >>= fun y => pure ((y.1, Shown.passing r (shownBy o)), { n with runs := n.runs.set m (j, y.2) })).serve (hb C S new) t
end Shown
variable {C S} {g : (z : Ground) → GroundAns C z}
namespace Shown
theorem cp_wanted {R : α × St W₀ lab σ → α × St W₀ lab σ → Prop} {t t' : St W₀ lab σ} (u : t.1 = t'.1) (j) {c b : Bytes} (l : c.length < 256)
    (a a' : Key → Now (Tm W₀ lab σ)) (f f' : Key → Option σ → α)
    (h : ∀ x x' w, R (f x w, t.put (a x)) (f' x' w, t'.put (a' x'))) :
    Cp g R (.draw (unif Key) fun x => (f x <$> Shown.wanted j (mk (c, b) x)).serve (hb C S false) (t.put (a x)))
      (.draw (unif Key) fun x => (f' x <$> Shown.wanted j (mk (c, b) x)).serve (hb C S true) (t'.put (a' x))) := by
  have e (new x) (f : Option σ → α) (t : St W₀ lab σ) : (f <$> Shown.wanted j (mk (c, b) x)).serve (hb C S new) t =
      want C S new t.1 (j, (c, b), x) >>= fun w => pure (f w, t) :=
    bind_map_left (fun w => (w, t)) (want C S new t.1 (j, (c, b), x)) fun r => pure (f r.1, r.2)
  simp only [e, ← u]
  exact cp_want t.1 j (y := (c, b)) l fun x x' w => cp_pure (h x x' w)
theorem cp_relay (y) {n n'} {t t' : St W₀ lab σ} (h : Rel n t n' t') :
    Cp g Out ((Shown.relay C S y n).serve (hb C S false) t) ((Shown.relay C S y n').serve (hb C S true) t') := by
  obtain ⟨vk, params, l⟩ := n; obtain ⟨vk', params', l'⟩ := n'
  obtain rfl : vk = vk' := h.vk
  obtain rfl : params = params' := h.params
  cases y with
  | name p =>
    refine (cp_still (S := S) (y := .name p) trivial h.up h.low).bind fun r r' e => cp_pure ⟨rfl, ?_⟩
    have := h.keeps e.2.1 e.2.2
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl, this.runs, this.up, this.low, this.left, this.right⟩
    · exact this
  | start j =>
    refine (cp_still (S := S) (y := .start j) trivial h.up h.low).bind fun r r' e => cp_pure ⟨congrArg (fun o : _ × ShownValues => (Option.bind o.1 bare, ShownValues.none)) e.1, ?_⟩
    have := h.keeps e.2.1 e.2.2
    dsimp only
    rw [← e.1]
    split_ifs
    · exact ⟨rfl, rfl, by simpa only [eg, List.map_append] using congrArg (· ++ _) this.runs, this.up, this.low,
        this.left.more j, this.right.more j⟩
    · exact this
  | request m y => exact (cp_still (S := S) (y := .request m y) trivial h.up h.low).bind fun r r' e => cp_pure ⟨congrArg (fun o : _ × ShownValues => (o.1, ShownValues.none)) e.1, h.keeps e.2.1 e.2.2⟩
  | recover j r =>
    cases params with
    | none => exact cp_pure ⟨rfl, h⟩
    | some p =>
      refine (congrArg₂ _ (serve_hashed ..) (serve_hashed ..)).mpr (cp_both _ fun a => ?_)
      exact (cp_still (S := S) (y := .recover j a) trivial h.up h.low).bind fun r r' e => cp_pure ⟨e.1, h.keeps e.2.1 e.2.2⟩
  | ack j gid =>
    obtain ⟨o, u, u', k, e⟩ := ack_form (stamps C 0) j gid h.low
    have v : Rel ⟨vk, params, l⟩ (t.put u) ⟨vk, params, l'⟩ (t'.put u') := h.keeps h.up k
    show Cp g Out (pHost C S false (.inl (.inr (.ack j gid))) t >>= _) (pHost C S true (.inl (.inr (.ack j gid))) t' >>= _)
    rw [host_ack, host_ack, funext fun x => congrArg _ (e x).1, funext fun x => congrArg _ (e x).2]
    cases o
    · exact cp_draw fun _ => cp_pure ⟨rfl, v⟩
    · exact cp_wanted (S := S) (g := g) (R := Out) (t := t) (t' := t') h.up.1 j Identity.short_ack (fun _ => u) (fun _ => u') (fun _ w => ((w, ShownValues.none), ⟨vk, params, l⟩))
        (fun _ w => ((w, ShownValues.none), ⟨vk, params, l'⟩)) fun _ _ _ => ⟨rfl, v⟩
  | deliver m r =>
    have idle : Cp g Out (pure (((none, ShownValues.none), ⟨vk, params, l⟩), t) : Prog _ _ (((Option (Sent ρ (marked W₀ lab σ) σ) × ShownValues) × _) × _))
      (pure (((none, ShownValues.none), ⟨vk, params, l'⟩), t')) := cp_pure ⟨rfl, h⟩
    cases params with
    | none => exact idle
    | some p =>
    have c₀ := congrArg (·[m]?) h.runs
    simp only [eg, List.getElem?_map] at c₀
    rcases a : l[m]? with _ | ⟨j, st⟩ <;> rcases a' : l'[m]? with _ | ⟨j', st'⟩ <;> rw [a, a'] at c₀ <;> try (cases c₀; done)
    · simp only [Shown.relay, a, a']; exact idle
    obtain ⟨rfl, c⟩ : j = j' ∧ es st = es st' := by simpa using c₀
    have off : st' = .off ↔ st = .off := by
      rcases es_cases c with ⟨rfl, -⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ <;> simp
    simp only [Shown.relay, a, a', off]
    split_ifs
    · exact idle
    refine (congrArg₂ _ (serve_hashed ..) (serve_hashed ..)).mpr (Cp.bind ((cp_reply C S (fun z => g (.inl z)) p j c r
      (o := markAt t.now m) (o' := markAt t'.now m) (fun z b => ⟨(h.left m z b).1, fun e x y d => (h.left m z b).2 j e x y (d ▸ a)⟩)
      fun z b => ⟨(h.right m z b).1, fun e x y d => (h.right m z b).2 j e x y (d ▸ a')⟩).of_eq
      (Sim.fixed_via (fun _ => rfl) _) (Sim.fixed_via (fun _ => rfl) _)) fun q q' v => ?_)
    show Cp g Out (pHost C S false (.inl (.inr (.deliver m q))) t >>= _) (pHost C S true (.inl (.inr (.deliver m q'))) t' >>= _)
    rw [host_deliver, host_deliver, bind_map_left, bind_map_left]
    refine (cq_step (stamps C m) m h.low v).bind (fun x x' e => ?_) fun u u' ⟨y, msg, sh, ne, car, e⟩ => ?_
    · obtain ⟨b, s, w, f⟩ := settle_bare C j r e.2.1
      have k : Rel _ (t.put x.2) _ (t'.put x'.2) := h.keeps h.up e.2.2
      show Cp g Out (settled C S false ⟨vk, some p, l⟩ m j r x.1 (t.put x.2)) (settled C S true ⟨vk, some p, l'⟩ m j r x'.1 (t'.put x'.2))
      rw [← e.1, settled, settled, f]
      exact cp_pure ⟨rfl, rfl, rfl, eg_set k.runs _ _ rfl, k.up, k.low, k.left.bare m j w, k.right.bare m j w⟩
    · have rel (x x' : Key) (s s' : Stage ρ.n σ) (b : es s = es s') (d : ∀ e r z, s = .wait e r z → z = mk y x)
          (d' : ∀ e r z, s' = .wait e r z → z = mk y x') :
          Rel ⟨vk, some p, l.set m (j, s)⟩ (t.put (u x).2) ⟨vk, some p, l'.set m (j, s')⟩ (t'.put (u' x').2) :=
        ⟨rfl, rfl, eg_set h.runs _ _ b, h.up, (e x x').2.2.1, h.left.set (e x x').2.2.2.1 ne j d, h.right.set (e x x').2.2.2.2 ne j d'⟩
      show Cp g Out (.draw _ fun x => settled C S false ⟨vk, some p, l⟩ m j r (u x).1 (t.put (u x).2))
        (.draw _ fun x => settled C S true ⟨vk, some p, l'⟩ m j r (u' x).1 (t'.put (u' x).2))
      simp only [fun x => (e x x).1, fun x => (e x x).2.1]
      rcases car with ⟨b, rfl⟩ | ⟨U, P, b, rfl⟩
      · let stage (x : Key) (w : Option σ) : Stage ρ.n σ := match r, w with | .one e, some s => .wait e s (mk y x) | _, _ => .off
        have d (x w e s z) (a : stage x w = .wait e s z) : z = mk y x := by
          unfold stage at a; split at a <;> cases a; rfl
        exact cp_wanted (S := S) (g := g) (R := Out) (t := t) (t' := t') h.up.1 j sh (fun x => (u x).2) (fun x => (u' x).2)
          (fun x w => ((w.map fun s => Sent.two (b, s), Shown.passing r .none), ⟨vk, some p, l.set m (j, stage x w)⟩))
          (fun x w => ((w.map fun s => Sent.two (b, s), Shown.passing r .none), ⟨vk, some p, l'.set m (j, stage x w)⟩))
          fun x x' w => ⟨rfl, rel x x' _ _ (by unfold stage; split <;> rfl) (d x w) (d x' w)⟩
      · exact cp_wanted (S := S) (g := g) (R := Out) (t := t) (t' := t') h.up.1 j sh (fun x => (u x).2) (fun x => (u' x).2)
          (fun x w => ((w.map fun s => Sent.sealed U P (b, s), Shown.passing r .none), ⟨vk, some p, l.set m (j, .off)⟩))
          (fun x w => ((w.map fun s => Sent.sealed U P (b, s), Shown.passing r .none), ⟨vk, some p, l'.set m (j, .off)⟩))
          fun x x' w => ⟨rfl, rel x x' _ _ rfl nofun nofun⟩
theorem serve_under (new) (p : Shown.Under ρ (marked W₀ lab σ) σ C.L α) (t) :
    p.serve (Hop.under Nothing (pHost C S new)) t = second (p.serve (hb C S new) t) :=
  (congrArg (p.serve · t) (funext₂ fun c _ => by rcases c with c | e; exacts [rfl, e.elim])).trans (Hop.via_serve ..).symm
end Shown
end Token
namespace Shown
open Rime.Shake.Identity.Token in
theorem tokens : Plan.Shown.Tokens := fun ρ _ W₀ VK σ lab w S _ _ _ use i A => by
  have : ∀ z, Countable (Two Nothing (GroundAns (code w)) z) := fun | .inl e => e.elim | .inr z => Forge.ground_countable _ z
  rw [Identity.Token.Shown.probe_eq, Identity.Token.Shown.probe_eq, comp_on, comp_on]
  refine on_le (V := Two Nothing (GroundAns (code w))) (σ := Notes ρ (marked W₀ lab σ) σ × St W₀ lab σ)
    (τ := Notes ρ (marked W₀ lab σ) σ × St W₀ lab σ) _ (fun _ a b => Identity.Token.Rel a.1 a.2 b.1 b.2) (fun G F F' e => ?_)
    (fun G x s t F F' r e => ?_) (fun G a s t r => ?_) A
  · refine (cp_same (P := fun y : Model.Keys ρ (marked W₀ lab σ) × St W₀ lab σ => y.2.now.1.runs = []) (p := second (pFirst _ S))
      (Keygen.leaves_via _ fun xi => leaves_bind (p := hashes _ _) (leaves_true _) fun _ _ => rfl)).bind
      (S := fun a b : _ × Notes ρ (marked W₀ lab σ) σ × St W₀ lab σ => a.1 = b.1 ∧ Identity.Token.Rel a.2.1 a.2.2 b.2.1 b.2.2) ?_ F F'
      fun a b u => (show a = (b.1, a.2) from Prod.ext u.1 rfl) ▸ e _ _ _ u.2
    rintro y _ ⟨rfl, n⟩
    have : Identity.Token.Side ([] : Stages ρ.n σ) y.2.now := fun m z a => by simp [markAt, n] at a
    exact cp_pure ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, this, this⟩
  · have one : Cp (fun z => G (.inr z)) Identity.Token.Out (((Shown.marker (code w) S).host x s.1).serve (Identity.Token.Shown.hb _ S false) s.2)
        (((Shown.marker (code w) S).host x t.1).serve (Identity.Token.Shown.hb _ S true) t.2) := by
      rcases x with z | y
      · exact cp_both (call (Sum.inl z)) fun _ => cp_pure ⟨rfl, r⟩
      · exact Identity.Token.Shown.cp_relay y r
    refine ((one.of_eq ((congrArg _ (Identity.Token.Shown.serve_under ..)).trans (fixed_second ..)) ((congrArg _ (Identity.Token.Shown.serve_under ..)).trans (fixed_second ..))).map
      (S := fun a b => a.1 = b.1 ∧ Identity.Token.Rel a.2.1 a.2.2 b.2.1 b.2.2) fun _ _ u => u) F F'
      fun a b u => (show a = (b.1, a.2) from Prod.ext u.1 rfl) ▸ e _ _ _ u.2
  · have one : Cp (fun z => G (.inr z)) (fun a b => a.1 = b.1 ∧ a.2 = s.2 ∧ b.2 = t.2)
        (((Shown.marker (code w) S).last a s.1).serve (Identity.Token.Shown.hb _ S false) s.2) (((Shown.marker (code w) S).last a t.1).serve (Identity.Token.Shown.hb _ S true) t.2) := by
      obtain ⟨⟨vk, p, l⟩, u⟩ := s; obtain ⟨⟨vk', p', l'⟩, u'⟩ := t
      obtain rfl : p = p' := r.params
      cases p with
      | none => exact cp_pure ⟨rfl, rfl, rfl⟩
      | some p => exact (congrArg₂ _ (Identity.Token.Shown.serve_hashed ..) (Identity.Token.Shown.serve_hashed ..)).mpr (cp_both _ fun _ => cp_pure ⟨rfl, rfl, rfl⟩)
    refine ((one.of_eq ((congrArg _ (Identity.Token.Shown.serve_under ..)).trans (fixed_second ..))
      ((congrArg _ (Identity.Token.Shown.serve_under ..)).trans (fixed_second ..))).bind fun y y' u => ?_).le
    rw [u.1, u.2.1, u.2.2]
    exact (cp_found i y'.1 r.up r.low).of_eq (fixed_second ..) (fixed_second ..)
end Shown
end Rime.Shake.Identity
