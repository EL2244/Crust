import IncrementalProofs.PublicCoinFragments
/-! Classical query algorithms against a uniform oracle; Fiat-Shamir of a tight protocol. -/
open Classical
set_option linter.deprecated false
namespace IncrementalProofs

/-- deterministic query algorithm of any running time (coins and advice independent of O are fixed) -/
inductive Alg (D : Type) (Ω : D → Type) (α : Type) : Type
  | ret : α → Alg D Ω α
  | ask : (y : D) → (Ω y → Alg D Ω α) → Alg D Ω α

namespace Alg
variable {D α β : Type} {Ω : D → Type}
def run (O : ∀ y, Ω y) : Alg D Ω α → α
  | ret a => a
  | ask y k => run O (k (O y))
def trace (O : ∀ y, Ω y) : Alg D Ω α → List D
  | ret _ => []
  | ask y k => y :: trace O (k (O y))
/-- at most q queries on every oracle -/
def Depth : Alg D Ω α → ℕ → Prop
  | ret _, _ => True
  | ask _ _, 0 => False
  | ask _ k, q+1 => ∀ w, Depth (k w) q
def bind : Alg D Ω α → (α → Alg D Ω β) → Alg D Ω β
  | ret a, g => g a
  | ask y k, g => ask y (fun w => bind (k w) g)
def askAll : List D → Alg D Ω Unit
  | [] => ret ()
  | y :: l => ask y (fun _ => askAll l)

theorem Depth.mono : ∀ {A : Alg D Ω α} {q q' : ℕ}, Depth A q → q ≤ q' → Depth A q'
  | ret _, _, _, _, _ => trivial
  | ask _ _, 0, _, h, _ => h.elim
  | ask _ _, _+1, 0, _, h => by omega
  | ask _ _, _+1, _+1, h, h' => fun w => Depth.mono (h w) (by omega)
theorem Depth.bind {g : α → Alg D Ω β} {v : ℕ} (hg : ∀ a, Depth (g a) v) :
    ∀ {A : Alg D Ω α} {q : ℕ}, Depth A q → Depth (A.bind g) (q+v)
  | ret a, _, _ => (hg a).mono (by omega)
  | ask _ _, 0, h => h.elim
  | ask _ _, q+1, h => by
      rw [show q+1+v = (q+v)+1 by omega]; exact fun w => Depth.bind hg (h w)
theorem trace_bind (O : ∀ y, Ω y) (g : α → Alg D Ω β) :
    ∀ A : Alg D Ω α, (A.bind g).trace O = A.trace O ++ (g (A.run O)).trace O
  | ret _ => rfl
  | ask y k => by simp [bind, trace, run, trace_bind O g (k (O y))]
theorem depth_askAll : ∀ l : List D, Depth (askAll l : Alg D Ω Unit) l.length
  | [] => trivial
  | _ :: l => fun _ => depth_askAll l
theorem trace_askAll (O : ∀ y, Ω y) : ∀ l : List D, (askAll l : Alg D Ω Unit).trace O = l
  | [] => rfl
  | y :: l => by simp [askAll, trace, trace_askAll O l]
end Alg

section
variable {D α : Type} {Ω : D → Type} [Fintype D] [∀ y, Fintype (Ω y)] [∀ y, Nonempty (Ω y)]

theorem dens_le_uno {C : Type} [Fintype C] (p : C → Prop) : dens p ≤ 1 := by
  unfold dens
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

theorem dens_eq_sum {C : Type} [Fintype C] (p : C → Prop) :
    dens p = (∑ c, if p c then (1:ℝ) else 0) / Fintype.card C := by
  unfold dens; simp

/-- resampling one point: the lazy-sampling step -/
theorem dens_update (p : (∀ y, Ω y) → Prop) (y : D) :
    dens p = (∑ a : Ω y, dens (fun O => p (Function.update O y a))) / Fintype.card (Ω y) := by
  have hΩ : (Fintype.card (Ω y) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let e : Ω y × (∀ y, Ω y) ≃ Ω y × (∀ y, Ω y) :=
    Function.Involutive.toPerm (fun x => (x.2 y, Function.update x.2 y x.1)) (by
      intro x; simp)
  have h := Equiv.sum_comp e (fun x => if p x.2 then (1:ℝ) else 0)
  simp only [dens_eq_sum]
  rw [← Finset.sum_div, div_right_comm]
  congr 1
  rw [eq_div_iff hΩ]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have h2 : ∑ x : Ω y, ∑ O : (∀ y, Ω y), (if p O then (1:ℝ) else 0)
      = (∑ O : (∀ y, Ω y), (if p O then (1:ℝ) else 0)) * Fintype.card (Ω y) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← h2, ← h]
  rfl

def ov (t : ∀ y, Option (Ω y)) (O : ∀ y, Ω y) : ∀ y, Ω y := fun y => (t y).getD (O y)

theorem hit_aux {ε : ℝ} (hε : 0 ≤ ε) (Bad : ∀ y, Ω y → Prop) (hb : ∀ y, dens (Bad y) ≤ ε) :
    ∀ (A : Alg D Ω α) (q : ℕ) (t : ∀ y, Option (Ω y)), A.Depth q → (∀ y a, t y = some a → ¬ Bad y a) →
      dens (fun O => ∃ y ∈ A.trace (ov t O), Bad y (ov t O y)) ≤ q * ε
  | .ret _, q, t, _, _ => by
      rw [dens_false (by simp [Alg.trace])]; positivity
  | .ask _ _, 0, _, h, _ => h.elim
  | .ask y k, q+1, t, h, ht => by
      have key : ∀ (t : ∀ y, Option (Ω y)) a, t y = some a → (∀ y a, t y = some a → ¬ Bad y a) →
          dens (fun O => ∃ y' ∈ (Alg.ask y k).trace (ov t O), Bad y' (ov t O y')) ≤ q * ε := by
        intro t a hy ht
        refine (dens_mono ?_).trans (hit_aux hε Bad hb (k a) q t (h a) ht)
        rintro O ⟨y', h1, h2⟩
        have e : ov t O y = a := by simp [ov, hy]
        simp only [Alg.trace, e, List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact absurd (e ▸ h2) (ht _ _ hy)
        · exact ⟨y', h1, h2⟩
      cases hy : t y with
      | some a => refine (key t a hy ht).trans ?_; push_cast; nlinarith
      | none =>
        have hΩ : (0:ℝ) < Fintype.card (Ω y) := by exact_mod_cast Fintype.card_pos
        rw [dens_update _ y]
        have e : ∀ O a, ov t (Function.update O y a) = ov (Function.update t y (some a)) O := by
          intro O a; funext z
          by_cases hz : z = y
          · subst hz; simp [ov, hy]
          · simp [ov, hz]
        simp only [e]
        have hs : ∀ a, dens (fun O => ∃ y' ∈ (Alg.ask y k).trace (ov (Function.update t y (some a)) O),
            Bad y' (ov (Function.update t y (some a)) O y')) ≤ (if Bad y a then 1 else 0) + q * ε := by
          intro a
          by_cases ha : Bad y a
          · simp only [ha, if_true]
            exact (dens_le_uno _).trans (by have : 0 ≤ (q:ℝ) * ε := by positivity
                                            linarith)
          · simp only [ha, if_false, zero_add]
            refine key _ a (by simp) ?_
            intro z b hz
            by_cases hzy : z = y
            · subst hzy; simp at hz; subst hz; exact ha
            · simp [hzy] at hz; exact ht _ _ hz
        have := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hs a)
        rw [div_le_iff₀ hΩ]
        refine this.trans ?_
        have hb' := hb y
        rw [dens_eq_sum, div_le_iff₀ hΩ] at hb'
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast; nlinarith

/-- q queries to a uniform oracle hit a Bad answer with probability ≤ q ε (Bad independent of O) -/
theorem hit_bound {ε : ℝ} (hε : 0 ≤ ε) (Bad : ∀ y, Ω y → Prop) (hb : ∀ y, dens (Bad y) ≤ ε)
    (A : Alg D Ω α) (q : ℕ) (h : A.Depth q) :
    dens (fun O : ∀ y, Ω y => ∃ y ∈ A.trace O, Bad y (O y)) ≤ q * ε :=
  hit_aux hε Bad hb A q (fun _ => none) h (by simp)
end

namespace Frag
variable {α : Type}
/-- prefixes (all earlier messages and coins) after which a coin is due -/
def Node : Frag α → Type
  | ret _ => Empty
  | rej => Empty
  | msg M k => Σ m : M, Node (k m)
  | @coin _ C _ _ k => Option (Σ c : C, Node (k c))
def Coin : (f : Frag α) → Node f → Type
  | msg _ k, ⟨m, n⟩ => Coin (k m) n
  | @coin _ C _ _ _, none => C
  | @coin _ _ _ _ k, some ⟨c, n⟩ => Coin (k c) n
@[reducible] def coinFin : (f : Frag α) → (n : Node f) → Fintype (Coin f n)
  | msg _ k, ⟨m, n⟩ => coinFin (k m) n
  | @coin _ _ i _ _, none => i
  | @coin _ _ _ _ k, some ⟨c, n⟩ => coinFin (k c) n
/-- Bad(prefix): empty unless the state is doomed (so empty when ok and when 'lost');
a function of the protocol tree and the prefix only -/
def Bad (ε : ℝ) (Q : α → Prop) : (f : Frag α) → (n : Node f) → Coin f n → Prop
  | msg _ k, ⟨m, n⟩ => Bad ε Q (k m) n
  | @coin _ C i j k, none => fun c => Dm ε Q (@coin _ C i j k) ∧ ¬ Dm ε Q (k c)
  | @coin _ _ _ _ k, some ⟨c, n⟩ => Bad ε Q (k c) n
theorem bad_le {ε : ℝ} (hε : 0 ≤ ε) (Q : α → Prop) :
    ∀ (f : Frag α) (n : Node f), @dens _ (coinFin f n) (Bad ε Q f n) ≤ ε
  | msg _ k, ⟨m, n⟩ => bad_le hε Q (k m) n
  | @coin _ C i j k, none => by
      by_cases h : Dm ε Q (@coin _ C i j k)
      · exact (@dens_mono C i _ _ (fun c hc => hc.2)).trans h
      · exact (@dens_false C i _ (fun c hc => h hc.1)).trans_le hε
  | @coin _ _ _ _ k, some ⟨c, n⟩ => bad_le hε Q (k c) n

/-- full transcripts -/
def Tr : Frag α → Type
  | ret _ => Unit
  | rej => Unit
  | msg M k => Σ m : M, Tr (k m)
  | @coin _ C _ _ k => Σ c : C, Tr (k c)
def res : (f : Frag α) → Tr f → Option α
  | ret a, _ => some a
  | rej, _ => none
  | msg _ k, ⟨m, τ⟩ => res (k m) τ
  | @coin _ _ _ _ k, ⟨c, τ⟩ => res (k c) τ
/-- the prefixes at which the verifier recomputes a coin -/
def pts : (f : Frag α) → Tr f → List (Node f)
  | ret _, _ => []
  | rej, _ => []
  | msg _ k, ⟨m, τ⟩ => (pts (k m) τ).map (fun n => ⟨m, n⟩)
  | @coin _ _ _ _ k, ⟨c, τ⟩ => none :: (pts (k c) τ).map (fun n => some ⟨c, n⟩)
/-- the coins of the transcript are those given by cs -/
def Cons : (f : Frag α) → ((n : Node f) → Coin f n) → Tr f → Prop
  | ret _, _, _ => True
  | rej, _, _ => True
  | msg _ k, cs, ⟨m, τ⟩ => Cons (k m) (fun n => cs ⟨m, n⟩) τ
  | @coin _ _ _ _ k, cs, ⟨c, τ⟩ => c = cs none ∧ Cons (k c) (fun n => cs (some ⟨c, n⟩)) τ
/-- every message is the prescribed one (keeps the state ok) -/
def Pres (ε : ℝ) (P Q : α → Prop) : (f : Frag α) → Tr f → Prop
  | ret _, _ => True
  | rej, _ => True
  | msg _ k, ⟨m, τ⟩ => Ok ε P Q (k m) ∧ Pres ε P Q (k m) τ
  | @coin _ _ _ _ k, ⟨c, τ⟩ => Pres ε P Q (k c) τ

variable {ε : ℝ} {P Q : α → Prop}
theorem dm_hit {a : α} (ha : ¬ Q a) : ∀ (f : Frag α) cs (τ : Tr f), Dm ε Q f → Cons f cs τ →
    res f τ = some a → ∃ n ∈ pts f τ, Bad ε Q f n (cs n)
  | ret _, _, _, h, _, hr => by cases hr; exact absurd h ha
  | rej, _, _, _, _, hr => by cases hr
  | msg _ k, cs, ⟨m, τ⟩, h, hc, hr => by
      obtain ⟨n, h1, h2⟩ := dm_hit ha (k m) _ τ (h m) hc hr
      exact ⟨⟨m, n⟩, List.mem_map.2 ⟨n, h1, rfl⟩, h2⟩
  | @coin _ _ _ _ k, cs, ⟨c, τ⟩, h, hc, hr => by
      by_cases hd : Dm ε Q (k c)
      · obtain ⟨n, h1, h2⟩ := dm_hit ha (k c) _ τ hd hc.2 hr
        exact ⟨some ⟨c, n⟩, List.mem_cons_of_mem _ (List.mem_map.2 ⟨n, h1, rfl⟩), h2⟩
      · exact ⟨none, List.mem_cons_self, h, hc.1 ▸ hd⟩
theorem ok_hit {a : α} (ha : ¬ Q a) : ∀ (f : Frag α) cs (τ : Tr f), Ok ε P Q f → Cons f cs τ →
    res f τ = some a → ¬ Pres ε P Q f τ → ∃ n ∈ pts f τ, Bad ε Q f n (cs n)
  | ret _, _, _, _, _, _, hp => absurd trivial hp
  | rej, _, _, h, _, _, _ => h.elim
  | msg _ k, cs, ⟨m, τ⟩, ⟨m0, h, h'⟩, hc, hr, hp => by
      by_cases e : m = m0
      · subst e
        obtain ⟨n, h1, h2⟩ := ok_hit ha (k m) _ τ h hc hr (fun x => hp ⟨h, x⟩)
        exact ⟨⟨m, n⟩, List.mem_map.2 ⟨n, h1, rfl⟩, h2⟩
      · obtain ⟨n, h1, h2⟩ := dm_hit ha (k m) _ τ (h' m e) hc hr
        exact ⟨⟨m, n⟩, List.mem_map.2 ⟨n, h1, rfl⟩, h2⟩
  | @coin _ _ _ _ k, cs, ⟨c, τ⟩, h, hc, hr, hp => by
      obtain ⟨n, h1, h2⟩ := ok_hit ha (k c) _ τ (h c) hc.2 hr hp
      exact ⟨some ⟨c, n⟩, List.mem_cons_of_mem _ (List.mem_map.2 ⟨n, h1, rfl⟩), h2⟩
/-- perfect completeness for every coin assignment -/
theorem pres_res : ∀ (f : Frag α) (τ : Tr f), Ok ε P Q f → Pres ε P Q f τ →
    ∃ a, res f τ = some a ∧ P a
  | ret a, _, h, _ => ⟨a, rfl, h⟩
  | rej, _, h, _ => h.elim
  | msg _ k, ⟨m, τ⟩, _, hp => pres_res (k m) τ hp.1 hp.2
  | @coin _ _ _ _ k, ⟨c, τ⟩, h, hp => pres_res (k c) τ (h c) hp
theorem pres_exists : ∀ (f : Frag α) cs, Ok ε P Q f → ∃ τ, Cons f cs τ ∧ Pres ε P Q f τ
  | ret _, _, _ => ⟨(), trivial, trivial⟩
  | rej, _, h => h.elim
  | msg _ k, cs, ⟨m, h, _⟩ => by
      obtain ⟨τ, h1, h2⟩ := pres_exists (k m) (fun n => cs ⟨m, n⟩) h
      exact ⟨⟨m, τ⟩, h1, h, h2⟩
  | @coin _ _ _ _ k, cs, h => by
      obtain ⟨τ, h1, h2⟩ := pres_exists (k (cs none)) (fun n => cs (some ⟨cs none, n⟩)) (h _)
      exact ⟨⟨cs none, τ⟩, ⟨rfl, h1⟩, h2⟩
theorem pres_unique (hε : ε < 1) (hpq : ∀ a, P a → ¬ Q a) : ∀ (f : Frag α) cs (τ τ' : Tr f),
    Ok ε P Q f → Cons f cs τ → Pres ε P Q f τ → Cons f cs τ' → Pres ε P Q f τ' → τ = τ'
  | ret _, _, _, _, _, _, _, _, _ => rfl
  | rej, _, _, _, _, _, _, _, _ => rfl
  | msg _ k, cs, ⟨m, τ⟩, ⟨m', τ'⟩, ⟨m0, _, h'⟩, c1, p1, c2, p2 => by
      have e1 : m = m0 := by_contra fun e => ok_dm_false hε hpq p1.1 (h' m e)
      have e2 : m' = m0 := by_contra fun e => ok_dm_false hε hpq p2.1 (h' m' e)
      subst e1; subst e2
      rw [pres_unique hε hpq (k m') _ τ τ' p1.1 c1 p1.2 c2 p2.2]
  | @coin _ _ _ _ k, cs, ⟨c, τ⟩, ⟨c', τ'⟩, h, c1, p1, c2, p2 => by
      have e : c = c' := c1.1.trans c2.1.symm
      subst e
      rw [pres_unique hε hpq (k c) _ τ τ' (h c) c1.2 p1 c2.2 p2]
end Frag

/-- Fiat-Shamir data: a protocol for each statement, V deciding alone (ret () = accept);
coin at a prefix := dec (O (enc (X, prefix))), enc injective, dec uniform -/
structure FS (St D : Type) (Ω : D → Type) [∀ y, Fintype (Ω y)] (ε : ℝ) where
  pf : St → Frag Unit
  True_ : St → Prop
  tight : ∀ X, (pf X).TightAt ε (True_ X) (fun _ => True)
  enc : (Σ X, (pf X).Node) → D
  inj : Function.Injective enc
  dec : ∀ X n, Ω (enc ⟨X, n⟩) → (pf X).Coin n
  unif : ∀ X n (p : (pf X).Coin n → Prop),
    dens (fun w => p (dec X n w)) = @dens _ ((pf X).coinFin n) p

namespace FS
variable {St D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ} (S : FS St D Ω ε)
def coins (O : ∀ y, Ω y) (X : St) : (n : (S.pf X).Node) → (S.pf X).Coin n :=
  fun n => S.dec X n (O (S.enc ⟨X, n⟩))
def Acc (O : ∀ y, Ω y) (X : St) (τ : (S.pf X).Tr) : Prop :=
  (S.pf X).Cons (S.coins O X) τ ∧ (S.pf X).res τ = some ()
def Presc (X : St) (τ : (S.pf X).Tr) : Prop :=
  (S.pf X).Pres ε (fun _ => True) (fun _ => ¬ True) τ
/-- accepted, with X false or the proof not prescribed -/
def Break (O : ∀ y, Ω y) (X : St) (τ : (S.pf X).Tr) : Prop :=
  S.Acc O X τ ∧ (¬ S.True_ X ∨ ¬ S.Presc X τ)
def points (X : St) (τ : (S.pf X).Tr) : List D := ((S.pf X).pts τ).map (fun n => S.enc ⟨X, n⟩)
def BadPt (y : D) (w : Ω y) : Prop :=
  ∃ X n, ∃ e : S.enc ⟨X, n⟩ = y, (S.pf X).Bad ε (fun _ => ¬ True) n (S.dec X n (e ▸ w))

theorem badPt_le (hε : 0 ≤ ε) (y : D) : dens (S.BadPt y) ≤ ε := by
  by_cases h : ∃ X n, S.enc ⟨X, n⟩ = y
  · obtain ⟨X, n, rfl⟩ := h
    refine (dens_mono (q := fun w => (S.pf X).Bad ε (fun _ => ¬ True) n (S.dec X n w)) ?_).trans ?_
    · rintro w ⟨X', n', e, hb⟩
      cases S.inj e
      exact hb
    · rw [S.unif]; exact Frag.bad_le hε _ _ _
  · rw [dens_false]; exact hε
    rintro w ⟨X, n, e, _⟩; exact h ⟨X, n, e⟩

/-- verifying a break queries a point y with O(y) in Bad(y) -/
theorem break_hit {O X τ} (h : S.Break O X τ) : ∃ y ∈ S.points X τ, S.BadPt y (O y) := by
  have : ∃ n ∈ (S.pf X).pts τ, (S.pf X).Bad ε (fun _ => ¬ True) n (S.coins O X n) := by
    by_cases hX : S.True_ X
    · exact Frag.ok_hit (by simp) _ _ _ ((S.tight X).1 hX) h.1.1 h.1.2 (h.2.resolve_left (· hX))
    · exact Frag.dm_hit (by simp) _ _ _ ((S.tight X).2 hX) h.1.1 h.1.2
  obtain ⟨n, h1, h2⟩ := this
  exact ⟨_, List.mem_map.2 ⟨n, h1, rfl⟩, X, n, rfl, h2⟩

/-- for every O a true X has an accepted prescribed proof, unique if ε < 1 -/
theorem honest_exists (O : ∀ y, Ω y) {X} (hX : S.True_ X) : ∃ τ, S.Acc O X τ ∧ S.Presc X τ := by
  obtain ⟨τ, h1, h2⟩ := Frag.pres_exists _ (S.coins O X) ((S.tight X).1 hX)
  obtain ⟨a, h3, _⟩ := Frag.pres_res _ τ ((S.tight X).1 hX) h2
  exact ⟨τ, ⟨h1, h3⟩, h2⟩
theorem honest_unique (hε : ε < 1) (O : ∀ y, Ω y) {X} (hX : S.True_ X) {τ τ'}
    (h : S.Acc O X τ) (p : S.Presc X τ) (h' : S.Acc O X τ') (p' : S.Presc X τ') : τ = τ' :=
  Frag.pres_unique hε (by simp) _ _ _ _ ((S.tight X).1 hX) h.1 p h'.1 p'

/-- classical Fiat-Shamir bound: q queries of A, at most v coins in a transcript -/
theorem fsBound [Fintype D] [∀ y, Nonempty (Ω y)] (hε : 0 ≤ ε) (q v : ℕ)
    (hv : ∀ X τ, ((S.pf X).pts τ).length ≤ v)
    (A : Alg D Ω (Σ X, (S.pf X).Tr)) (hA : A.Depth q) :
    dens (fun O : ∀ y, Ω y => S.Break O (A.run O).1 (A.run O).2) ≤ (q + v : ℕ) * ε := by
  refine (dens_mono ?_).trans (hit_bound hε S.BadPt (S.badPt_le hε)
    (A.bind (fun x => Alg.askAll (S.points x.1 x.2))) (q+v) (Alg.Depth.bind ?_ hA))
  · intro O h
    obtain ⟨y, h1, h2⟩ := S.break_hit h
    exact ⟨y, by rw [Alg.trace_bind, Alg.trace_askAll]; exact List.mem_append_right _ h1, h2⟩
  · intro x; exact (Alg.depth_askAll _).mono (by simpa [points] using hv x.1 x.2)
end FS

/-- non-vacuity: 'X = true' by one coin; a false X passes on one coin value of two -/
noncomputable example : FS Bool (Bool × Option (Σ _ : Bool, Empty)) (fun _ => Bool) (1/2) where
  pf X := .coin Bool (fun c => if X || c then .ret () else .rej)
  True_ X := X = true
  tight X := by
    cases X
    · refine ⟨by simp, fun _ => Frag.dm_coin_of_bad (· = true) ?_ (by simp)⟩
      simpa using dens_le_card (p := fun c : Bool => c = true) {true} (by simp)
    · exact ⟨fun _ => by simp [Frag.ok_coin], by simp⟩
  enc x := (x.1, none)
  inj := by
    rintro ⟨X, _ | ⟨c, n⟩⟩ ⟨X', _ | ⟨c', n'⟩⟩ h
    · cases h; rfl
    · exfalso; revert n'; cases X' <;> cases c' <;> exact fun n' _ => Empty.elim n'
    · exfalso; revert n; cases X <;> cases c <;> exact fun n' _ => Empty.elim n'
    · exfalso; revert n; cases X <;> cases c <;> exact fun n' _ => Empty.elim n'
  dec X n := match n with
    | none => id
    | some ⟨c, n⟩ => by exfalso; revert n; cases X <;> cases c <;> exact fun n' => Empty.elim n'
  unif X n p := match n with
    | none => rfl
    | some ⟨c, n⟩ => by exfalso; revert n; cases X <;> cases c <;> exact fun n' _ => Empty.elim n'

#print axioms Frag.TightAt.bind
#print axioms hit_bound
#print axioms FS.fsBound
#print axioms FS.honest_exists
#print axioms FS.honest_unique
end IncrementalProofs
