import Fips204.Statement.Beside
import Fips204.Proof.FromKeyOnly
import Common.Ladder.Pruned
import Common.Ladder.Proof.Embed
import Common.Hops.Proof.Basic
/-! # Private tables around a forger, and the two bridges with counts on the support -/
noncomputable section
namespace Fips204
open Common Common.Ladder Classical Function

section Counts
variable {Q Q' Z α : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool} {P : α → Prop} {n : ℕ}
theorem spends_through {p : Prog Q A α} {g : (x : Q) → Prog Q' A' (A x)} (h : Law.Spends o p n fun a _ => P a)
    (hg : ∀ x, Law.Calls o' (g x) (o x).toNat) : Law.Spends o' (p.via g) n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    refine Law.spends_bind.2 (Law.spends_of_calls (hg x) h.1 fun r m l => ?_)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
    exact ((ih r (h.2 r)).add c).imp fun _ _ ⟨_, u, _⟩ => u
theorem spends_keeps (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two A V) α}
    (h : Law.Spends (Sum.elim o fun _ => false) p n fun a _ => P a) (T) :
    Law.Spends o (Prod.fst <$> p.serve (keeps ν) T) n fun a _ => P a := by
  induction p generalizing n T with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb) T
  | ask c k ih =>
    rcases c with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · rw [Prog.serve, keeps]
      cases T z with
      | some v => exact ih v (h.2 v) T
      | none => exact fun v _ => ih v (h.2 v) _
end Counts

section Tables
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem keeps_hash (p : P α) (T) : (p.via (World.romWith ν).hash).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem keeps_accepts (ω k m s T) :
    Prod.fst <$> (Common.accepts (World.romWith ν).hash ω k m s).serve (keeps ν) T = Common.accepts call ω k m s := by
  have e := via_accepts' (hash := (call : Bytes → P Out)) (g := (World.romWith ν).hash) ω k m s
  simp only [via_call] at e
  rw [← e, keeps_hash, Functor.map_map]; exact id_map _
theorem keeps_then {β γ : Type} (p : P α) (f : α → β) (g : β → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) γ) (T) :
    Prog.serve (keeps ν) (Prog.bind (f <$> p.via (World.romWith ν).hash) g) T = p.bind fun a => (g (f a)).serve (keeps ν) T := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem keeps_last {β : Type} (p : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) α) (j : α → β) (T) :
    Prod.fst <$> (p >>= fun v => pure (j v)).serve (keeps ν) T = (Prod.fst <$> p.serve (keeps ν) T).bind fun v => pure (j v) := by
  simp only [serve_seq, _root_.map_bind, ← Common.Prog.bind_eq, bind_map_left, serve_pure, map_pure]
theorem map_then {β γ δ : Type} (p : P α) (f : α → β) (g : β → P γ) (j : γ → δ) :
    j <$> (f <$> p).bind g = p.bind fun a => j <$> g (f a) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- The map that moves the further oracles to the outside. -/
def sorted : (c : (Bytes ⊕ Z) ⊕ Bytes) → Prog ((Bytes ⊕ Bytes) ⊕ Z) (Two (Two (fun _ => Out) fun _ => Option Sig) V)
    (Two (Two (fun _ => Out) V) (fun _ => Option Sig) c)
  | .inl (.inl y) => call (R := Two (Two (fun _ => Out) fun _ => Option Sig) V) (.inl (.inl y))
  | .inl (.inr z) => call (R := Two (Two (fun _ => Out) fun _ => Option Sig) V) (.inr z)
  | .inr m => call (R := Two (Two (fun _ => Out) fun _ => Option Sig) V) (.inl (.inr m))
theorem alone_eq (B : Chosen (V := V)) (k) : alone ν B k = aside ν ((B k).via sorted) :=
  congrArg (fun g => aside ν ((B k).via g)) (funext fun c => by rcases c with (y | z) | m <;> rfl)
theorem serve_swap (L a s) (p : Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) α) (full χ ω log T) :
    (p.serve (((World.romWith ν).mldsa full χ L ω).oracle (a, s)) log).serve (keeps ν) T = (fun r => ((r.1.1, r.2), r.1.2)) <$>
      ((p.via sorted).serve (keeps ν) T).serve ((World.rom.mldsa full χ L ω).oracle (a, s)) log := by
  induction p generalizing log T with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b log T)
  | ask c k ih =>
    rcases c with (y | z) | m
    · exact congrArg (Prog.ask y) (funext fun r => ih r log T)
    · show (keeps ν (.inr z) T).bind (fun r => ((k r.1).serve _ log).serve (keeps ν) r.2) =
        _ <$> ((keeps ν (.inr z) T).bind fun r => ((k r.1).via sorted).serve (keeps ν) r.2).serve _ log
      rw [keeps, keeps]
      cases T z with
      | some v => exact ih v log T
      | none => exact congrArg (Prog.draw _) (funext fun v => ih v log _)
    · have e := via_sign' (hash := (call : Bytes → P Out)) (g := (World.romWith ν).hash) ω L a s m
      simp only [via_call] at e
      show (((fun σ => (σ, (m, σ) :: log)) <$> Stock.sign (World.romWith ν).hash ω L a s m) >>= fun r => (k r.1).serve _ r.2).serve (keeps ν) T =
        _ <$> (((fun σ => (σ, (m, σ) :: log)) <$> Stock.sign call ω L a s m) >>= fun r => (((k r.1).via sorted).serve (keeps ν) T).serve _ r.2)
      rw [← e]
      refine (keeps_then ν ..).trans (Eq.trans ?_ (map_then (Stock.sign call ω L a s m) (fun σ => (σ, (m, σ) :: log)) _ _).symm)
      exact congrArg (Prog.bind _) (funext fun σ => ih σ _ T)
theorem nma_beside (full χ ω) (B : KeyOnly (.romWith ν)) :
    (World.romWith ν).nma full χ ω B = World.rom.nma full χ ω (aloneKey ν B) :=
  (pr_aside ν _).trans (congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.draw _) (funext fun _ =>
    aside_seq ν (B _) fun _ T => keeps_accepts ν _ _ _ _ T))))
theorem aside_serve (full χ L ω a s k) (B : Chosen (V := V)) :
    aside ν ((B k).serve (((World.romWith ν).mldsa full χ L ω).oracle (a, s)) []) =
      (alone ν B k).serve ((World.rom.mldsa full χ L ω).oracle (a, s)) [] := by
  refine (congrArg (Prod.fst <$> ·) (serve_swap ν L a s (B k) full χ ω [] fun _ => none)).trans ((Functor.map_map ..).trans ?_)
  rw [alone_eq]; exact (serve_map _ (((B k).via sorted).serve (keeps ν) fun _ => none) Prod.fst []).symm
theorem forges_beside (strong full χ L ω) (B : Chosen (V := V)) :
    forges (.romWith ν) strong full χ L ω B = forges .rom strong full χ L ω (alone ν B) := by
  have last (pk) (p) (F : (Bytes × Sig) × List (Bytes × Option Sig) → Prop) :
      aside ν (p >>= fun r => Common.accepts (World.romWith ν).hash ω pk r.1.1 r.1.2 >>= fun v => pure (v ∧ F r)) =
      aside ν p >>= fun r => Common.accepts call ω pk r.1.1 r.1.2 >>= fun v => pure (v ∧ F r) :=
    aside_seq ν p fun r T => (keeps_last ν _ (fun v => v ∧ F r) T).trans
      (congrArg (fun u : P Prop => u.bind fun v => pure (v ∧ F r)) (keeps_accepts ν ω pk r.1.1 r.1.2 T))
  cases strong
  · refine (pr_aside ν _).trans (congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun s =>
      (last _ _ fun r => r.1.1 ∉ r.2.map Prod.fst).trans ?_))))
    exact congrArg (fun p => Prog.bind p _) (aside_serve ν full χ L ω a s _ B)
  · refine (pr_aside ν _).trans (congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun s =>
      (last _ _ fun r => (r.1.1, some r.1.2) ∉ r.2).trans ?_))))
    exact congrArg (fun p => Prog.bind p _) (aside_serve ν full χ L ω a s _ B)
theorem spends_alone {o : (Bytes ⊕ Z) ⊕ Bytes → Bool} {o' : Bytes ⊕ Bytes → Bool} {B : Chosen (V := V)} {k n} {P : Bytes × Sig → Prop}
    (h : Law.Spends o (B k) n fun a _ => P a) (e : ∀ y, o' (.inl y) = o (.inl (.inl y))) (e' : ∀ m, o' (.inr m) = o (.inr m)) :
    Law.Spends o' (alone ν B k) n fun a _ => P a := by
  rw [alone_eq]
  refine spends_keeps ν (spends_through h ?_) _
  rintro ((y | z) | m)
  exacts [⟨(congrArg Bool.toNat (e y)).le, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩,
    ⟨(congrArg Bool.toNat (e' m)).le, fun _ => trivial⟩]
theorem counts_alone {B : Chosen (V := V)} {qH qS} (h : CountsBeside B qH qS) : (alone ν B).Counts qH qS := fun k =>
  ⟨Law.calls_iff.2 (spends_alone ν (Law.calls_iff.1 (h k).1) (fun _ => rfl) fun _ => rfl),
    Law.calls_iff.2 (spends_alone ν (Law.calls_iff.1 (h k).2) (fun _ => rfl) fun _ => rfl)⟩
theorem keeps_alone {B : Chosen (V := V)} (k) (h : KeepsForm (B k)) : KeepsForm (alone ν B k) :=
  spends_alone ν (P := fun r => Formed r.1) h (fun _ => rfl) fun _ => rfl
theorem calls_aloneKey {B : KeyOnly (.romWith ν)} {q k} (h : Law.Calls Sum.isLeft (B k) q) :
    Law.Calls (fun _ => true) (aloneKey ν B k) q := by
  have e : (Sum.isLeft : Bytes ⊕ Z → Bool) = Sum.elim (fun _ => true) fun _ => false := funext fun c => by cases c <;> rfl
  exact Law.calls_iff.2 (spends_keeps ν (P := fun _ => True) (Law.calls_iff.1 (e ▸ h)) _)
end Tables

section Games
variable {Q α : Type} {A : Q → Type} (hash : Bytes → Prog Q A Out)
/-- The oracles and the signer, with the log. -/
def hostAt (ω L : ℕ) (a : Rho × Mat) (s : Common.Pair) : (c : Q ⊕ Bytes) → List (Bytes × Option Sig) →
    Prog Q A (Two A (fun _ => Option Sig) c × List (Bytes × Option Sig))
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun σ => (σ, (m, σ) :: log)) <$> Stock.sign hash ω L a s m
/-- The games after the draw of the seed and the matrix. -/
def keyGame (full : Bool) (χ : PMF Common.Pair) (ω : ℕ) (B : (Rho × Mat) × Vec 6 Fq → Prog Q A (Bytes × Sig)) (a : Rho × Mat) :
    Prog Q A Prop := sample χ >>= fun s => B (a, shown full (image a.2 s)) >>= fun r =>
  Common.accepts hash ω (.of a (shown full (image a.2 s))) r.1 r.2
def signGame (strong full : Bool) (χ : PMF Common.Pair) (L ω : ℕ)
    (B : (Rho × Mat) × Vec 6 Fq → Prog (Q ⊕ Bytes) (Two A fun _ => Option Sig) (Bytes × Sig)) (a : Rho × Mat) : Prog Q A Prop :=
  sample χ >>= fun s => (B (a, shown full (image a.2 s))).serve (hostAt hash ω L a s) [] >>= fun r =>
    Common.accepts hash ω (.of a (shown full (image a.2 s))) r.1.1 r.1.2 >>= fun v =>
      pure (v ∧ if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)
theorem nma_eq (W : World) (full χ ω B) : W.nma full χ ω B = W.Pr (W.matrix >>= keyGame W.hash full χ ω B) :=
  congrArg W.Pr ((Common.Prog.bind_assoc ..).trans rfl)
theorem forges_eq (W : World) (strong full χ L ω B) :
    forges W strong full χ L ω B = W.Pr (W.matrix >>= signGame W.hash strong full χ L ω B) := by
  have e (a s) : (W.mldsa full χ L ω).oracle (a, s) = hostAt W.hash ω L a s := by funext x log; cases x <;> rfl
  cases strong <;> exact congrArg W.Pr ((Common.Prog.bind_assoc ..).trans (congrArg (Prog.bind _) (funext fun a =>
    congrArg (Prog.draw _) (funext fun s => congrArg (fun h => Prog.bind (Prog.serve h _ []) _) (e a s)))))
variable (g : (x : Q) → Prog Q A (A x)) (hg : ∀ x, (hash x).via g = hash x)
/-- A change of the oracles' answers, seen by a forger with requests. -/
def lifted : (c : Q ⊕ Bytes) → Prog (Q ⊕ Bytes) (Two A fun _ => Option Sig) (Two A (fun _ => Option Sig) c)
  | .inl y => (g y).via fun x => call (R := Two A fun _ => Option Sig) (.inl x)
  | .inr m => call (R := Two A fun _ => Option Sig) (.inr m)
theorem serve_up (ω L a s log) (p : Prog Q A α) :
    (p.via fun x => call (R := Two A fun _ => Option Sig) (.inl x)).serve (hostAt hash ω L a s) log = (·, log) <$> p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
include hg
theorem via_keyGame (full χ ω B a) : (keyGame hash full χ ω B a).via g = keyGame hash full χ ω (fun k => (B k).via g) a := by
  simp only [keyGame, via_bind, via_sample, via_accepts', hg]
theorem via_signGame (strong full χ L ω B a) :
    (signGame hash strong full χ L ω B a).via g = signGame hash strong full χ L ω (fun k => (B k).via (lifted g)) a := by
  have e (s) : (fun x log => (hostAt hash ω L a s x log).via g) = fun x log => (lifted g x).serve (hostAt hash ω L a s) log := by
    funext x log
    rcases x with y | m
    · exact ((via_map ..).trans (congrArg _ (via_call ..))).trans (serve_up hash ω L a s log (g y)).symm
    · refine Eq.trans ?_ (serve_call ..).symm
      simp only [hostAt, via_map, via_sign', hg]
  simp only [signGame, via_bind, via_sample, via_accepts', hg, via_pure, via_serve, serve_via, e]
end Games

section Seeds
open Seeded
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The answers of `embed`. -/
def writes (a : Rho × Mat) : (x : Bytes ⊕ Rho ⊕ Z) → Prog (Bytes ⊕ Rho ⊕ Z) (Two (fun _ => Out) (Two (fun _ => Mat) V))
    (Two (fun _ => Out) (Two (fun _ => Mat) V) x)
  | .inr (.inl rho) => if rho = a.1 then pure a.2 else call (R := Two (fun _ => Out) (Two (fun _ => Mat) V)) (.inr (.inl rho))
  | x => call x
theorem embed_eq (a) (p : (World.romWith (withExpand ν)).Prog α) : embed ν a p = Prog.via (writes a) p :=
  congrArg (Prog.via · p) (funext fun c => by rcases c with y | rho | z <;> rfl)
theorem pr_seeded (f : Rho × Mat → (World.romWith (withExpand ν)).Prog Prop) :
    (oracles ν).world.Pr ((oracles ν).world.matrix >>= f) = (World.romWith (withExpand ν)).Pr
      ((World.romWith (withExpand ν)).matrix >>= fun a => Prog.via (writes a) (f a)) := by
  refine (congrArg (fun l : PMF Prop => (l True).toReal) (embedMatrix Z Prop V ν f)).trans ?_
  exact congrArg (World.romWith (withExpand ν)).Pr (congrArg (Prog.bind _) (funext fun a => embed_eq ν a _))
theorem nma_seeded (full χ ω) (B : KeyOnly (.romWith (withExpand ν))) :
    (oracles ν).world.nma full χ ω B = (World.romWith (withExpand ν)).nma full χ ω (plantedKey ν B) := by
  refine (nma_eq _ full χ ω _).trans (Eq.trans ?_ (nma_eq _ full χ ω _).symm)
  refine (pr_seeded ν _).trans (congrArg (World.romWith (withExpand ν)).Pr (congrArg (Prog.bind _) (funext fun a => ?_)))
  refine (via_keyGame (World.romWith (withExpand ν)).hash (writes a) (fun _ => rfl) full χ ω B a).trans ?_
  exact congrArg (Prog.draw _) (funext fun s => congrArg (Prog.bind · _) (embed_eq ν a _).symm)
theorem forges_seeded (strong full χ L ω) (B : Expanding V) :
    forges (oracles ν).world strong full χ L ω B = forges (.romWith (withExpand ν)) strong full χ L ω (planted B) := by
  refine (forges_eq _ strong full χ L ω _).trans (Eq.trans ?_ (forges_eq _ strong full χ L ω _).symm)
  refine (pr_seeded ν _).trans (congrArg (World.romWith (withExpand ν)).Pr (congrArg (Prog.bind _) (funext fun a => ?_)))
  refine (via_signGame (World.romWith (withExpand ν)).hash (writes a) (fun _ => rfl) strong full χ L ω B a).trans ?_
  have e (t) : (B (a, t)).via (lifted (writes a)) = planted B (a, t) := by
    refine congrArg (Prog.via · _) (funext fun c => ?_)
    rcases c with (y | rho | z) | m
    · rfl
    · by_cases e : rho = a.1
      · simp only [lifted, writes, if_pos e]; rfl
      · simp only [lifted, writes, if_neg e]; rfl
    · rfl
    · rfl
  exact congrArg (Prog.draw _) (funext fun s => congrArg (fun p => Prog.bind (Prog.serve _ p []) _) (e _))
theorem spends_planted {o : (Bytes ⊕ Rho ⊕ Z) ⊕ Bytes → Bool} {B : Expanding V} {k n} {P : Bytes × Sig → Prop}
    (h : Law.Spends o (B k) n fun a _ => P a) : Law.Spends o (planted B k) n fun a _ => P a := by
  refine spends_through h ?_
  rintro ((y | rho | z) | m)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · dsimp only; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem counts_planted {B : Expanding V} {qH qS} (h : CountsBeside B qH qS) : CountsBeside (planted B) qH qS := fun k =>
  ⟨Law.calls_iff.2 (spends_planted (P := fun _ => True) (Law.calls_iff.1 (h k).1)),
    Law.calls_iff.2 (spends_planted (P := fun _ => True) (Law.calls_iff.1 (h k).2))⟩
theorem calls_plantedKey {B : KeyOnly (.romWith (withExpand ν))} {q k} (h : Law.Calls Sum.isLeft (B k) q) :
    Law.Calls Sum.isLeft (plantedKey ν B k) q := by
  rw [plantedKey, embed_eq]
  refine Law.calls_iff.2 (spends_through (P := fun _ => True) (Law.calls_iff.1 h) ?_)
  rintro (y | rho | z)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [writes]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · exact ⟨le_rfl, fun _ => trivial⟩
end Seeds

theorem besides : Beside := fun _ _ ν full χ ω =>
  ⟨fun B => ⟨nma_beside ν full χ ω B, fun _ _ => calls_aloneKey ν⟩,
    fun B => ⟨(nma_seeded ν full χ ω B).trans (nma_beside ..), fun _ _ h => calls_aloneKey _ (calls_plantedKey ν h)⟩,
    fun B => ⟨fun strong L => forges_beside ν strong full χ L ω B, fun _ _ => counts_alone ν, keeps_alone ν⟩,
    fun B => ⟨fun strong L => (forges_seeded ν strong full χ L ω B).trans (forges_beside ..),
      fun _ _ h => counts_alone _ (counts_planted h), fun k h => keeps_alone _ k (spends_planted (P := fun r => Formed r.1) h)⟩⟩

theorem real_alike (strong full G b) {F F' : RealForger} (h : ∀ k, Alike (F k) (F' k)) :
    realChance strong full G b F = realChance strong full G b F' := by
  refine congrArg ENNReal.toReal (MeasureTheory.lintegral_congr fun T => congrArg _ ?_)
  have a := games_alike (standard full G b T) (Env.fixed T) h
  cases strong; exacts [a.1, a.2]
theorem calls_outward {F : RealForger} {k} (o : Bool) {n} (h : Law.Calls (·.isLeft = o) (F k) n) :
    Law.Calls (·.isLeft = o) (outward F k) n := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_through (P := fun _ => True) (Law.calls_iff.1 h) ?_))
  rintro (y | m) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem bridged (τ : Target) (strong : Bool) {qH qS : ℕ} {B : RomForger} (h : B.Counts qH qS) :
    τ.Bridged strong (forges .rom strong true Stock.key τ.b.tries 55 B) B qH qS (∀ k, KeepsForm (B k)) := by
  have al (k) : Alike (prune (B k)) (B k) := prune_alike _
  have two := (bothBridges τ.b qH qS strong τ.D τ.n τ.S (fun k => prune (B k)) τ.admitted τ.long τ.covers
    fun k => ⟨prune_calls (h k).1, prune_calls (h k).2⟩).1
  have e : forges .rom strong true Stock.key τ.b.tries 55 B = forges .rom strong true Stock.key τ.b.tries 55 fun k => prune (B k) := by
    have a := games_alike (World.rom.mldsa true Stock.key τ.b.tries 55) World.rom.env al
    cases strong; exacts [a.1.symm, a.2.symm]
  let loss := lossOnH τ.b (qH + 2 ^ 38) (qS + 2 ^ 38) + 1 / 2 ^ 249 + 1 / 2 ^ 199
  have one (pre) : let F := fun G => probing pre τ.S G τ.b B
      forges .rom strong true Stock.key τ.b.tries 55 B ≤
        (mean (onTable τ.D τ.n (·.G)) fun G => .ofReal (realChance strong false G τ.b (F G))).toReal + loss ∧
      ∀ G k, Law.Calls (·.isLeft) (F G k) (qH + 2 ^ 38) ∧ Law.Calls (·.isRight) (F G k) (qS + 2 ^ 38) := by
    refine ⟨?_, fun G k => ⟨((probing_alike pre τ.S G τ.b al k).calls_iff _).1 ((two pre).2 G k).1.law,
      ((probing_alike pre τ.S G τ.b al k).calls_iff _).1 ((two pre).2 G k).2.law⟩⟩
    simp only [← fun G => real_alike strong false G τ.b (probing_alike pre τ.S G τ.b al)]
    exact e.trans_le (two pre).1
  refine ⟨one, fun f => ⟨?_, fun G k => ?_⟩⟩
  · simp only [← fun G => external.2.2.2.1 strong false G τ.b _ (probing_keeps τ.S G τ.b f)]
    exact (one [0, 0]).1
  · have l {X : Type} : (fun c : Bytes ⊕ X => decide (c.isLeft = true)) = (·.isLeft) := funext fun c => by cases c <;> rfl
    have r {X : Type} : (fun c : Bytes ⊕ X => decide (c.isLeft = false)) = (·.isRight) := funext fun c => by cases c <;> rfl
    exact ⟨l ▸ calls_outward true (l ▸ ((one [0, 0]).2 G k).1), r ▸ calls_outward false (r ▸ ((one [0, 0]).2 G k).2)⟩
theorem Target.Bridged.weaken {τ : Target} {strong x B qH qS} {p p' : Prop} (h : τ.Bridged strong x B qH qS p) (i : p' → p) :
    τ.Bridged strong x B qH qS p' := ⟨h.1, fun f => h.2 (i f)⟩
theorem bridgesBeside : BridgesBeside := fun τ strong qH qS => by
  refine ⟨fun _ => bridged τ strong, fun Z V ν => ?_⟩
  obtain ⟨-, -, x, y⟩ := besides Z V ν true Stock.key 55
  refine ⟨fun B h => ?_, fun B h => ?_⟩
  · rw [(x B).1]; exact (bridged τ strong ((x B).2.1 _ _ h)).weaken fun f k => (x B).2.2 k (f k)
  · rw [(y B).1]; exact (bridged τ strong ((y B).2.1 _ _ h)).weaken fun f k => (y B).2.2 k (f k)
theorem keyOnlyBeside : KeyOnlyBeside := fun τ Z V ν q =>
  have ⟨x, y, _⟩ := besides Z V ν true Stock.key 55
  ⟨fun B h => have u := fromKeyOnly τ _ q fun k => (x B).2 q k (h k); ⟨(x B).1.trans_le u.1, u.2⟩,
    fun B h => have u := fromKeyOnly τ _ q fun k => (y B).2 q k (h k); ⟨(y B).1.trans_le u.1, u.2⟩⟩
theorem besideIsMet : BesideIsMet := fun _ _ _ => by
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => ⟨by simpa using formed_empty [], fun _ => formed_empty [1]⟩⟩, fun k => ?_⟩
  exact congrArg (Prog.bind · _) (if_pos rfl)
end Fips204
