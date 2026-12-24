import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPath
open _root_.Common Common.Coin Moulin Moulin.Engine MoulinUnaided.Engine.Witness
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
open Classical
open _root_.Common (ofCoins)
variable {Z Z' Q β γ σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {O : (z : Z) → V z} {O' : (z : Z') → V' z}
theorem walk_pure {a b : β} : Walk O (pure a) b ↔ b = a := ⟨fun h => by cases h; rfl, fun h => h ▸ .ret _⟩
theorem walk_bind {p : Common.Prog Z V β} {f : β → Common.Prog Z V γ} {b} : Walk O (p >>= f) b ↔ ∃ a, Walk O p a ∧ Walk O (f a) b :=
  ⟨Walk.split, fun ⟨_, h, h'⟩ => h.bind h'⟩
theorem walk_map {p : Common.Prog Z V β} {f : β → γ} {b} : Walk O (f <$> p) b ↔ ∃ a, Walk O p a ∧ b = f a :=
  walk_bind.trans (exists_congr fun _ => and_congr_right fun _ => walk_pure)
theorem walk_call {z : Z} {v} : Walk O (Common.call z) v ↔ v = O z :=
  ⟨fun h => by cases h with | ask h => cases h; rfl, fun h => h ▸ .call z⟩
theorem walk_sample {p : PMF β} {b} : Walk O (Common.sample p) b ↔ b ∈ p.support :=
  ⟨fun h => by cases h with | draw x hx h => cases h; exact hx, .sample⟩
theorem Walk.of_via {p : Common.Prog Z V β} {a} {e : (z : Z) → Common.Prog Z' V' (V z)} (he : ∀ z v, Walk O' (e z) v → v = O z)
    (h : Walk O' (p.via e) a) : Walk O p a := by
  induction p with
  | ret b => cases h; exact .ret _
  | draw q g ih => cases h with | draw x hx h => exact .draw x hx (ih x h)
  | ask z g ih =>
    obtain ⟨v, h1, h2⟩ := Walk.split (p := e z) h
    obtain rfl := he z v h1
    exact .ask (ih _ h2)
theorem Walk.of_keep {p : Common.Prog Z V β} {a} {h : (z : Z) → σ → Common.Prog Z' V' (V z × σ)} {s s' : σ}
    (he : ∀ z r, Walk O' (h z s) r → r = (O z, s)) (w : Walk O' (p.serve h s) (a, s')) : Walk O p a := by
  induction p with
  | ret b => cases w; exact .ret _
  | draw q g ih => cases w with | draw x hx w => exact .draw x hx (ih x w)
  | ask z g ih =>
    obtain ⟨v, h1, h2⟩ := Walk.split (p := h z s) w
    obtain rfl := he z v h1
    exact .ask (ih _ h2)
variable {h : (x : Q) → σ → Common.Prog Z V (R x × σ)} {s s' : σ}
theorem under_pure {a b : β} : Under O h (pure a) s b s' ↔ b = a ∧ s' = s := walk_pure.trans Prod.ext_iff
theorem under_bind {p : Common.Prog Q R β} {f : β → Common.Prog Q R γ} {b} :
    Under O h (p >>= f) s b s' ↔ ∃ a t, Under O h p s a t ∧ Under O h (f a) t b s' := by
  refine ⟨fun w => ?_, fun ⟨_, _, a, b⟩ => a.bind b⟩
  unfold Under at w
  rw [Bridge.fserve_bind] at w
  obtain ⟨r, a, b⟩ := Walk.split w
  exact ⟨r.1, r.2, a, b⟩
theorem under_map {p : Common.Prog Q R β} {f : β → γ} {b} : Under O h (f <$> p) s b s' ↔ ∃ a, Under O h p s a s' ∧ b = f a :=
  under_bind.trans ⟨fun ⟨a, _, w, e⟩ => let ⟨e, e'⟩ := under_pure.1 e; ⟨a, e' ▸ w, e⟩,
    fun ⟨a, w, e⟩ => ⟨a, _, w, under_pure.2 ⟨e, rfl⟩⟩⟩
theorem under_call {x : Q} {r} : Under O h (Common.call x) s r s' ↔ Walk O (h x s) (r, s') :=
  ⟨fun w => by obtain ⟨a, v, e⟩ := Walk.split (p := h x s) w; cases e; exact v, .call⟩
theorem under_sample {p : PMF β} {b} : Under O h (Common.sample p) s b s' ↔ b ∈ p.support ∧ s' = s :=
  ⟨fun w => by cases w with | draw x hx w => cases w; exact ⟨hx, rfl⟩, fun ⟨w, e⟩ => e ▸ .sample w⟩
theorem under_cpure {a b : β} : Under O h (ofCoins (pure a : Coin.Prog Q R β)) s b s' ↔ b = a ∧ s' = s := under_pure
theorem under_cbind {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} {b} :
    Under O h (ofCoins (p >>= f)) s b s' ↔ ∃ a t, Under O h (ofCoins p) s a t ∧ Under O h (ofCoins (f a)) t b s' :=
  ofCoins_bind p f ▸ under_bind
theorem under_cmap {p : Coin.Prog Q R β} {f : β → γ} {b} :
    Under O h (ofCoins (f <$> p)) s b s' ↔ ∃ a, Under O h (ofCoins p) s a s' ∧ b = f a :=
  under_cbind.trans ⟨fun ⟨a, _, w, e⟩ => let ⟨e, e'⟩ := under_pure.1 e; ⟨a, e' ▸ w, e⟩,
    fun ⟨a, w, e⟩ => ⟨a, _, w, under_pure.2 ⟨e, rfl⟩⟩⟩
theorem under_ccall {x : Q} {r} : Under O h (ofCoins (Coin.call x : Coin.Prog Q R _)) s r s' ↔ Walk O (h x s) (r, s') := under_call
end MoulinUnaided.Engine.Witness.Walk

namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open _root_.Common (ofCoins)
variable {G : Setup} {F : Face G} {α β : Type} {K : After F α} {O : (z : K.Z) → K.V z} {ρ : Rules G} {s s₀ : Crs G}
  {w w' : World G} {z z' : K.σ}
theorem under_advance {p : PartyProg G β} {r} : Under O K.around (ofCoins (advance (F := F) false p)) z r z' ↔ Enter.Hops p r ∧ z' = z := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ hops h⟩
  induction p with
  | ret a => obtain ⟨rfl, e⟩ := under_cpure.1 h; exact ⟨.ret a, e⟩
  | coin n k ih => cases h with | draw i _ h => exact (ih i h).imp_left (.coin i)
  | ask x k ih =>
    cases x with
    | draw l =>
      obtain ⟨x, t, h1, h2⟩ := under_cbind.1 h
      obtain ⟨y, h3, e⟩ := walk_map.1 (under_ccall.1 h1)
      cases e
      exact (ih _ h2).imp_left (.draw _ (walk_sample.1 h3))
    | send m => obtain ⟨rfl, e⟩ := under_cpure.1 h; exact ⟨.fly m k, e⟩
abbrev Halt (G : Setup) := Stop G (Option (Kept G))
def put (w : World G) (c : ℕ) (a : Run G) : Halt G → World G
  | .inl none => { w with runs := w.runs.set c { a with wait := none } }
  | r => { w with runs := w.runs.set c (landed a r), tags := tagged a r ++ w.tags }
def shown (a : Run G) : Halt G → Seen G | .inl none => none | r => sight a r
theorem under_settle {c a y} {p : Steps G (Kept G)} : Under O K.around (ofCoins (w.settle (real (F := F) ρ s₀) c a p)) z (y, w') z' ↔
    z' = z ∧ ∃ r, Enter.Hops p.run r ∧ y = shown a r ∧ w' = put w c a r := by
  have e : (decide a.Leads && (real (F := F) ρ s₀).exact c) = false := Bool.and_false _
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨r, t, h0, h2⟩ := under_cbind.1 h
    rw [e] at h0
    obtain ⟨h1, rfl⟩ := under_advance.1 h0
    rcases r with (_ | kept) | ⟨m, k⟩
    · obtain ⟨e, rfl⟩ := under_cpure.1 h2; cases e; exact ⟨rfl, _, h1, rfl, rfl⟩
    · dsimp only at h2
      rw [if_neg (show ¬ (real (F := F) ρ s₀).stops a kept from id)] at h2
      obtain ⟨e, rfl⟩ := under_cpure.1 h2; cases e
      exact ⟨rfl, _, h1, by simp [shown, sight, sentOf, Pi.zero_def], rfl⟩
    · obtain ⟨e, rfl⟩ := under_cpure.1 h2; cases e; exact ⟨rfl, _, h1, rfl, rfl⟩
  · rintro ⟨rfl, r, h, rfl, rfl⟩
    rcases r with (_ | kept) | ⟨m, k⟩
    · exact Under.cbind (a := .inl none) (e ▸ hops h) (.pure _)
    · exact settles h nofun
    · exact settles h nofun
variable (K O ρ s s₀) in
def Goes (x : Move F) (w : World G) (z : K.σ) (y : x.Reply) (w' : World G) (z' : K.σ) : Prop :=
  Under O K.around (ofCoins (answer ρ s (real ρ s₀) x w)) z (y, w') z'
variable (ρ) in
def Opens (w : World G) (j : Party G) (t : Engine.Task G) : Prop := t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ w.runs.length < ρ.nb ∧
  ((honest t.old).head? = some j ∧ t.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R)
def steps (D : Scene G) (j : Party G) (x : FirstDraws G) : Steps G (Kept G) :=
  if j ∈ D.t.old then D.party j x else newcomer j (D.t.to.getD 0)
def fresh (j : Party G) (t : Engine.Task G) (x : FirstDraws G) : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
variable (ρ s) in
def Starts (j : Party G) (t : Engine.Task G) (w : World G) (y : Seen G) (w' : World G) : Prop :=
  (¬ Opens ρ w j t ∧ y = none ∧ w' = w) ∨ Opens ρ w j t ∧ ∃ x r, Enter.Hops (drawn j) (.inl x) ∧ Enter.Hops (steps (scene ρ s t) j x).run r ∧
    y = shown (fresh j t x) r ∧ w' = put { w with runs := w.runs ++ [fresh j t x] } w.runs.length (fresh j t x) r
theorem hops_quiet {q : PartyProg G β} (hq : Quiet q) {r} (h : Enter.Hops q r) : ∃ x, r = .inl x := by
  induction h with
  | ret a => exact ⟨a, rfl⟩
  | coin i _ ih => exact ih (hq i)
  | draw z _ _ ih => exact ih (hq.2 z)
  | fly m k => exact absurd hq.1 (by simp)
theorem goes_start {j t y} : Goes K O ρ s s₀ (.start j t) w z y w' z' ↔ z' = z ∧ Starts ρ s j t w y w' := by
  unfold Goes Starts
  rw [answer]
  by_cases h : Opens ρ w j t
  · have e (x) : (if (honest t.old).head? = some j then (real (F := F) ρ s₀).code w.runs.length (scene ρ s t) j x
        else if j ∈ t.old then (scene ρ s t).party j x else newcomer j (t.to.getD 0)) = steps (scene ρ s t) j x := by
      unfold steps
      split
      · rename_i hh
        rw [if_pos (show j ∈ (scene ρ s t).t.old from (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hh))).1)]; rfl
      · rfl
    rw [if_pos (by exact h), under_cbind, show (real (F := F) ρ s₀).exact w.runs.length = false from rfl, Bool.and_false]
    simp only [under_advance, h, not_true, false_and, false_or, true_and]
    constructor
    · rintro ⟨r, _, ⟨h1, rfl⟩, h2⟩
      obtain ⟨x, rfl⟩ := hops_quiet (Quiet.drawn j) h1
      dsimp only at h2
      rw [e] at h2
      obtain ⟨a, r, b⟩ := under_settle.1 h2
      exact ⟨a, x, r, h1, b⟩
    · rintro ⟨a, x, r, h1, b⟩
      refine ⟨.inl x, z, ⟨h1, rfl⟩, ?_⟩
      dsimp only
      rw [e]
      exact under_settle.2 ⟨a, r, b⟩
  · rw [if_neg (by exact h), under_cpure]
    simp only [h, Prod.mk.injEq, not_false_iff, true_and, false_and, or_false]
    exact and_comm
def Tests (w : World G) (c : ℕ) (a : Run G) (e : Option Echo) (r : Common G) : Prop :=
  (a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧ ∀ n ∈ e, w.Tests a.party n a.dg
def sums (w : World G) (a : Run G) (e : Option Echo) (off : Dealt) : Dealt :=
  if e = some .one then off + ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given
def next (w : World G) (a : Run G) (e : Option Echo) (r : Common G) (off : Dealt) : Run G :=
  { a with dg := (a.dg.1, r :: a.dg.2), rest := if a.dg.2 = [] then none else a.rest, given := sums w a e off }
def got (w : World G) (a : Run G) (e : Option Echo) (r : Common G) (held : Fin 192 → Cell → Fp) (off : Dealt) : Got G :=
  ⟨r.body, held, sums w a e off, w.coin (e.getD .final) a.dg, if e = some .four then (w.fours.lookup a.dg.near).getD 0 else 0,
    if a.dg.2 = [] then none else a.rest⟩
def Replies (c : ℕ) (r : Common G) (held : Fin 192 → Cell → Fp) (off : Dealt) (w : World G) (y : Seen G) (w' : World G) : Prop :=
  ((∀ a ∈ w.runs[c]?, a.wait = none) ∧ y = none ∧ w' = w) ∨ ∃ a ∈ w.runs[c]?, ∃ e k, a.wait = some (e, k) ∧
    ((¬ Tests w c a e r ∧ y = none ∧ w' = put w c a (.inl none)) ∨ Tests w c a e r ∧ ∃ q,
      Enter.Hops (k (got w a e r held off)).run q ∧ y = shown (next w a e r off) q ∧ w' = put w c (next w a e r off) q)
theorem goes_reply {c r held off y}
    (h4 : ∀ a ∈ w.runs[c]?, a.wait.bind (·.1) = some .four → (w.fours.lookup a.dg.near).isSome) :
    Goes K O ρ s s₀ (.reply c r held off) w z y w' z' ↔ z' = z ∧ Replies c r held off w y w' := by
  unfold Goes Replies
  rcases ha : w.runs[c]? with _ | a
  · simp only [answer, ha]
    exact under_cpure.trans ⟨fun ⟨e, e'⟩ => ⟨e', .inl ⟨nofun, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩⟩,
      fun ⟨e, h⟩ => h.elim (fun h => ⟨Prod.ext h.2.1 h.2.2, e⟩) fun ⟨_, h, _⟩ => nomatch h⟩
  rcases hw : a.wait with _ | ⟨e, k⟩
  · simp only [answer, ha, hw]
    exact under_cpure.trans ⟨fun ⟨e, e'⟩ => ⟨e', .inl ⟨fun _ h => Option.some.inj h ▸ hw, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩⟩,
      fun ⟨e, h⟩ => h.elim (fun h => ⟨Prod.ext h.2.1 h.2.2, e⟩) fun ⟨_, h, _, _, h', _⟩ => by
        cases h; exact nomatch hw.symm.trans h'⟩
  have one {P : Run G → Option Echo → (Got G → Steps G (Kept G)) → Prop} {A : Prop} :
      ((∀ b ∈ some a, b.wait = none) ∧ A ∨ ∃ b ∈ some a, ∃ e k, b.wait = some (e, k) ∧ P b e k) ↔ P a e k :=
    ⟨fun h => h.elim (fun h => nomatch hw.symm.trans (h.1 a rfl)) fun ⟨_, h, _, _, h', p⟩ => by
      cases h; cases hw.symm.trans h'; exact p, fun p => .inr ⟨a, rfl, e, k, hw, p⟩⟩
  rw [one]
  simp only [answer, ha, hw]
  by_cases ht : Tests w c a e r
  · rw [if_pos (by exact ht), or_iff_right fun h => h.1 ht, and_iff_right ht]
    by_cases h : e = some .four
    · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h4 a ha (by rw [hw, ← h]; rfl))
      rw [if_pos h, World.four, hg, got, if_pos h, hg]
      exact hw ▸ under_settle
    · rw [if_neg h, got, if_neg h]
      exact hw ▸ under_settle
  · rw [if_neg (by exact ht), under_cpure, or_iff_left fun h => ht h.1, and_iff_right ht]
    exact ⟨fun ⟨e, e'⟩ => ⟨e', (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩, fun ⟨e, h⟩ => ⟨Prod.ext h.1 h.2, e⟩⟩
end MoulinUnaided.Engine.Shared.Carry
