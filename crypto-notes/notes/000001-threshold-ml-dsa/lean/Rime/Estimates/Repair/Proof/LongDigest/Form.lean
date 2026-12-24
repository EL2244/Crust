import Rime.Estimates.Repair.Proof.LongDigest.Frame
open Common.Hop Common.SmallRange
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Win) (B : Caller T)
theorem unif_map {A A' : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A'] {e : A → A'} (h : Bijective e) :
    (unif A).map e = unif A' :=
  (Reprogram.unif_equiv (Equiv.ofBijective e h) PMF.pure).trans (PMF.bind_pure _)
theorem glue_bijective (k : Key) : Bijective fun r : Dig × Key => glue r.1 (xor k r.2) :=
  bijective_iff_has_inverse.2 ⟨fun d => (B.take 64 d, xor k (B.drop 64 32 d)),
    fun r => by simp only [take_glue, drop_glue, xor_cancel_left], fun d => by simp only [xor_cancel_left, glue_parts]⟩
theorem cases_coin (z : Low₀ T) : (∃ p j k, z = .inl (.h (.coin p j k))) ∨ ∀ p j k, z ≠ .inl (.h (.coin p j k)) := by
  by_cases h : ∃ p j k, z = .inl (.h (.coin p j k))
  exacts [.inl h, .inr fun a b c e => h ⟨a, b, c, e⟩]
def into : (z : Low₀ T) → Prog (Point G ⊕ Low₀ T) (Two (fun _ => Dig × Key) (Below T)) (Below T z)
  | .inl (.h (.coin p j k)) => if Honest j then call (Sum.inr (Sum.inl (Ora.h (.coin p j k)))) else
      (fun r : Dig × Key => glue r.1 (xor k r.2)) <$> call (Sum.inl (p, j, k))
  | z => call (Sum.inr z)
theorem into_other {z : Low₀ T} (h : ∀ p j k, z ≠ .inl (.h (.coin p j k))) : into z = call (Sum.inr z) := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
theorem formed_other {z : Low₀ T} (h : ∀ p j k, z ≠ .inl (.h (.coin p j k))) : formed z = call (Sum.inr z) := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
def toFactor (s : Box' T) : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (fun _ : Point G => Dig × Key) Bool where
  σ := Box' T
  Z := Low₀ T
  V := Below T
  ν := low T
  first _ := pure ((), s)
  host x s := (answer C' ld 10 x s).via into
  last o s := (ending c o s).via into
theorem run_into (s s' : Box' T) : ((B ()).serve (toFactor C' ld c s').host s >>= fun y => (toFactor C' ld c s').last y.1 y.2) =
    (run C' ld c B 10 s).via into := by rw [run, Common.via_bind, Hop.via_serve]; rfl

def apart : (z : Low₀ T) → (z' : Low₀ T ⊕ Point G) × (Two (Below T) (fun _ => Dig × Key) z' → Below T z)
  | .inl (.h (.coin p j k)) => if Honest j then ⟨.inl (.inl (.h (.coin p j k))), id⟩ else ⟨.inr (p, j, k), fun r => glue r.1 (xor k r.2)⟩
  | z => ⟨.inl z, id⟩
theorem apart_other {z : Low₀ T} (h : ∀ p j k, z ≠ .inl (.h (.coin p j k))) : apart z = ⟨.inl z, id⟩ := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
theorem world_false (tl : Tools) (P : Low T Bool) :
    pr (laws (low T) fun _ => unif (Dig × Key)) ((P.via into).via (join (Vb := fun _ : Point G => Dig × Key) call)) = pr (low T) P := by
  let back : Low₀ T ⊕ Point G → Low₀ T := fun | .inl z => z | .inr x => .inl (.h (.coin x.1 x.2.1 x.2.2))
  have inv (z : Low₀ T) : back (apart z).1 = z := by
    rcases cases_coin z with ⟨p, j, k, rfl⟩ | h
    · simp only [apart]; split <;> rfl
    · rw [apart_other h]
  rw [← keeps_of tl (ν := low T) (ν' := laws (low T) fun _ => unif (Dig × Key)) apart (LeftInverse.injective inv) (fun z => ?_) P,
    via_via]
  · congr 2; funext z
    rcases cases_coin z with ⟨p, j, k, rfl⟩ | h
    · by_cases e : Honest j
      · rw [show apart (T := T) (.inl (.h (.coin p j k))) = _ from if_pos e, show into (T := T) (.inl (.h (.coin p j k))) = _ from if_pos e]; rfl
      · rw [show apart (T := T) (.inl (.h (.coin p j k))) = _ from if_neg e, show into (T := T) (.inl (.h (.coin p j k))) = _ from if_neg e]; rfl
    · rw [apart_other h, into_other h]; rfl
  · rcases cases_coin z with ⟨p, j, k, rfl⟩ | h
    · by_cases e : Honest j
      · rw [show apart (T := T) (.inl (.h (.coin p j k))) = _ from if_pos e]; exact PMF.map_id _
      · rw [show apart (T := T) (.inl (.h (.coin p j k))) = _ from if_neg e]; exact unif_map (glue_bijective k)
    · rw [apart_other h]; exact PMF.map_id _
theorem world_true (tl : Tools) (P : Low T Bool) :
    pr (laws (low T) Masks.law) ((P.via into).via (join (Vb := Masks.Ans) (factored fun _ => ()))) =
      pr (laws Masks.law (low T)) (P.via formed) := by
  let swap : (z : Masks G ⊕ Low₀ T) → (z' : Low₀ T ⊕ Masks G) × (Two (Below T) Masks.Ans z' → Two Masks.Ans (Below T) z) :=
    fun | .inl m => ⟨.inr m, id⟩ | .inr z => ⟨.inl z, id⟩
  rw [← keeps_of tl (ν := laws Masks.law (low T)) (ν' := laws (low T) Masks.law) swap
    (by rintro (a | a) (b | b) e <;> simp_all [swap]) (by rintro (a | a) <;> exact PMF.map_id _), via_via, via_via]
  congr 2; funext z
  rcases cases_coin z with ⟨p, j, k, rfl⟩ | h
  · simp only [into, formed]; split <;> rfl
  · rw [into_other h, formed_other h]; rfl

def isCoin : Low₀ T → Bool | .inl (.h (.coin ..)) => true | _ => false
theorem calls_of_uses {Z α : Type} {V : Z → Type} {u : Z → Prop} {m : Z → Bool} {p : Prog Z V α} (h : Uses u p)
    (e : ∀ z, u z → m z = false) : Law.Calls m p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨by simp [e z h.1], fun v => by simpa [e z h.1] using ih v (h.2 v)⟩
theorem quiet_coin (z : Low₀ T) (h : quiet z) : isCoin z = false := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact h.elim
theorem calls_into (z : Low₀ T) : Law.Calls (onBelow fun _ => true) (into z) (1 * (isCoin z).toNat) := by
  rcases cases_coin z with ⟨p, j, k, rfl⟩ | h
  · simp only [into]; split
    exacts [calls_one _, Law.calls_map.2 (calls_one _)]
  · rw [into_other h]; exact calls_call _ (Nat.zero_le _)
theorem weigh_into (k : ℕ) (z : Low₀ T) : Weigh (fun _ => true) k (into z) (max k 1) := by
  rcases cases_coin z with ⟨p, j, x, rfl⟩ | h
  · simp only [into]; split
    exacts [weigh_side _ (le_max_right ..), weigh_map _ (weigh_below rfl (le_max_left ..))]
  · rw [into_other h]; exact weigh_side _ (le_max_right ..)
theorem act_coins (s : Box' T) (x : Op T) (hx : ¬ x.isOra) : Law.Calls isCoin (act C' ld 10 s x).run G.n := by
  by_cases f : framed x
  · exact Law.calls_mono (calls_of_uses (act_lock C' ld 0 none s x f).uses quiet_coin) (Nat.zero_le _)
  have z {α β : Type} {n : ℕ} {p : Act T α} {g : α → Act T β} (h : Law.Calls isCoin p.run 0) (h' : ∀ a, Law.Calls isCoin (g a).run n) :
      Law.Calls isCoin (p >>= g).run n := by simpa using calls_optionBind h h'
  have m (b : Prop) : Law.Calls (isCoin (T := T)) (must b).run 0 := by unfold must; split <;> trivial
  have u {α : Type} {n : ℕ} {p : Low T α} (h : Law.Calls isCoin p n) : Law.Calls isCoin (up p).run n := calls_add (m := 0) h fun _ => trivial
  cases x <;> first | exact (f trivial).elim | exact (hx rfl).elim | skip
  · simp only [act, Nat.reduceLeDiff, if_true]
    exact z (m _) fun _ => z (z (z trivial fun _ => trivial) fun _ => u (calls_sample _)) fun _ => trivial
  · simp only [act]
    refine z trivial fun _ => z trivial fun _ => z (z trivial fun _ => trivial) fun _ => ?_
    refine Law.calls_mono (calls_optionBind (n := G.n * 1) (m := 0) (u (calls_each fun j => ?_)) fun _ => z (m _) fun _ => z (u ?_) fun _ =>
      z (u ?_) fun _ => trivial) (by omega)
    · split
      exacts [trivial, calls_one _]
    · simp only [read, Nat.reduceLeDiff, false_and, if_false]; (repeat' split) <;> exact calls_call _ le_rfl
    · simp only [ask, Nat.reduceLeDiff, false_and, if_false]; exact calls_call _ le_rfl
theorem answer_coins (s : Box' T) (x : Op T) (hx : ¬ x.isOra) : Law.Calls isCoin (answer C' ld 10 x s) G.n := by
  have r : Law.Calls isCoin (refuse C' ld 10 s x) G.n := by
    unfold refuse; split
    exacts [trivial, Law.calls_map.2 (act_coins C' ld s x hx)]
  cases x <;> first | exact r | exact (hx rfl).elim
theorem profile_factor (s₀ : Box' T) : (toFactor C' ld c s₀).Profile Op.isOra (fun _ => true) (max · 1) := by
  intro x s hx
  cases x <;> first | exact (Bool.false_ne_true hx).elim | skip
  rename_i z
  refine ⟨(ask ld 10 s z).via into, Hop.via_map .., fun k => ?_⟩
  have p := ask_once ld s z
  generalize ask ld 10 s z = q at p
  rcases q with a | _ | ⟨y, f⟩
  · trivial
  · exact p.elim
  refine weigh_bind (m := 0) (weigh_into k y) fun v => ?_
  have := p.2.2 v
  rcases hf : f v with a | _ | _ <;> rw [hf] at this
  exacts [trivial, this.elim, absurd this.2.1 (by simp)]
set_option exponentiation.threshold 600 in
theorem form_hop (tl : Tools) {w M : ℕ} {v : Gains} (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M) (s : Box' T) :
    (pr (low T) (run C' ld c B 10 s)).toReal ≤
      (pr (laws Masks.law (low T)) ((run C' ld c B 10 s).via formed)).toReal + v.factor 1 (calls G w M) (2 ^ 512) := by
  have st : (toFactor C' ld c s).Steps Op.isOra (onBelow fun _ => true) (fun _ => True) G.n :=
    ⟨fun _ => trivial, fun x t hx _ => spends_of (Law.calls_mono (calls_via (answer_coins C' ld t x hx) calls_into) (one_mul _).le) (leaves_true _),
      fun o t _ => Law.calls_mono (calls_via (calls_of_uses (ending_quiet c t o) quiet_coin) calls_into) (by simp)⟩
  have le : G.n * (M + 2) ≤ calls G w M := Nat.mul_le_mul_right _ (by unfold work Setting.width; nlinarith [Nat.zero_le (pieceSets G).length, Nat.zero_le ((2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1) + w))])
  have ow := tl.owns _ _ _ _ _ _ _ _ (toFactor C' ld c s) _ (onBelow fun _ => true) B M hM
  have f := tl.factors (Point G) Unit Dig (fun _ => Key) (fun _ => ()) _ _ (2 ^ 512) false (by positivity) (by simp)
    ((tl.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_factor C' ld c s)).1 ⟨s⟩ B v _ (ow.2.2 _ _ le (ow.1 _ _ st)) hv)
  have a := chance_join (toFactor C' ld c s) (Vb := fun _ : Point G => Dig × Key) (fun _ => unif _) call s rfl B
  have b := chance_join (toFactor C' ld c s) (Vb := Masks.Ans) Masks.law (factored fun _ => ()) s rfl B
  rw [run_into] at a b
  rw [← world_false tl, ← world_true tl]
  refine a.symm.trans_le (f.trans_eq (congrArg₂ _ (Eq.trans ?_ b) ?_))
  · refine congrArg (fun ν => (Hop.box (V := Masks.Ans) ν () _ _).chance _) (funext fun z => ?_); cases z <;> rfl
  · simp only [Gains.under, zero_add, one_mul, max_self]
end Rime.Estimates.Repair.Still.Keygen.Cd
