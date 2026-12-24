import Graupel.Proof.OneMore.LowSift
open Common Common.Hop Graupel.Proof.Hops Graupel.Reductions
/-! # Graupel: the layer drop makes the notes that sift made, so it lets the chosen signature through -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage
open Graupel.Proof.Games
open Graupel.OneMore (Tally tallying sift drop Over unpack High)
open Common (Layer Nothing)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Z Z' γ γ' ρ ρ' σ δ Y : Type} {V : Z → Type} {V' : Z' → Type} {W : Y → Type} (C : Caps) {v : Bytes → Out} {pk : PK}

variable (v pk) in
/-- No locked attempt picked the point of the output, which holds at most 55 hints. -/
def Free (o : Output) (t : Tally) : Prop :=
  ∀ f ∈ o, ¬ t.Spent (muOf v pk f.1 ++ w1Encode (highOf v pk f.2)) ∧ Common.weight f.2.h ≤ 55
theorem next_use (u : Use) (r : Option u.Value) (t) :
    next (V := V) (γ := γ) (ρ := ρ) C v pk (.use u) r t = next (V := V') (γ := γ') (ρ := ρ') C v pk (.use u) r t := by
  cases u <;> cases r <;> rfl
theorem stays_ora {ok : (x : Call Z γ) → x.Reply V ρ → Prop} {z : Z} {a : V z} (e : ∀ r, ok (.ora z) r ↔ r = a) (P : δ → Tally → Prop) (t) :
    Yields (Stays (sideOk ok) (sideNote (next C v pk)) P · t) (call (Sum.inl (Call.ora z)) : Over V γ ρ _) a := fun k =>
  propext ⟨fun h => h a ((e a).2 rfl), fun h r u => (e r).1 u ▸ h⟩
/-- Side calls and draws leave the notes as they are. -/
theorem stays_side {ok : (x : Call Z γ) → x.Reply V ρ → Prop} {p : Prog (Call Z γ ⊕ Y) (Two (Call.Reply V ρ) W) δ} {P : δ → Prop}
    (h : Does (sideOk ok) (onLeft fun _ => False) P p) (t) : Stays (sideOk ok) (sideNote (next C v pk)) (fun a s => P a ∧ s = t) p t :=
  h.still t (by rintro (_ | _) _ c; exacts [c.elim, rfl])
theorem free_sift {E : Engine} {A} {i : Public E} (key : pk = ⟨i.rho, A, high i.T⟩) {B : Caller E}
    (sound : Gives (trueSign v i.rho A) (Sound v pk) (B i)) :
    Stays (trueSign v i.rho A) (next C v pk) (Free v pk) ((sift C E).run B i) .start := by
  let H (y : Bytes) : Over (Top.Ans E) Batch Common.Dig Out := call (Sum.inl (Call.ora (Sum.inl (Sum.inl (Sum.inl (Base.h y))))))
  have hash (δ : Type) (P : δ → Tally → Prop) (t y) :
      Yields (Stays (sideOk (trueSign v i.rho A)) (sideNote (next C v pk)) P · t) (H y) (v y) := stays_ora C (fun _ => Iff.rfl) P t
  refine Stays.run (ok := trueSign v i.rho A) (note := fun _ _ (u : Unit) => u) (P := fun o _ => Sound v pk o) (m₀ := ()) (sift C E)
    (fun _ s n => s = (pk, n)) (fun M e => ?_) ?_ ?_
  · obtain rfl : M = A := e rfl
    exact ⟨sound.stays (), by rw [key]; rfl⟩
  · rintro x _ _ n rfl
    exact stays_tallying C pk hash x n
  · rintro (_ | y) _ _ n b rfl
    · exact nofun
    refine (yields_digest (hash _ _ n) pk y.1 _).mpr fun f hf => ?_
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hf
    have found := of_decide_eq_true (List.find?_some (p := fun e : High × Sig =>
      decide (¬ n.Spent (muOf v pk y.1 ++ w1Encode e.1) ∧ Common.weight e.2.h ≤ 55)) hd)
    exact ((b y rfl).1 d (List.mem_of_find?_eq_some hd)).2.2 ▸ found
variable (v) in
def trueMid : (x : Call Mid Batch) → MidReply x → Prop | .ora (.inl (.inl (.h y))), o => o = v y | _, _ => True
variable (v) in
def trueInner : (x : Call Inner (Fin 8)) → InReply x → Prop | .ora (.inl (.h y)), o => o = v y | _, _ => True
theorem free_core {E : Engine} {B : Caller E} {P} (i : Given)
    (h : ∀ a b c, Stays (trueSign v i.1 i.2.1) (next C v pk) P (B ⟨i.1, i.2.2, a, b, c⟩) .start) :
    Stays (trueMid v) (next C v pk) P ((toCore E).run B i) .start := by
  refine Stays.run (ok := trueSign v i.1 i.2.1) (note := next C v pk) (m₀ := .start) (toCore E)
    (fun m s n => m = n ∧ s.rho = i.1 ∧ s.A = i.2.1) (fun _ => ⟨h .., rfl, rfl, rfl⟩) ?_ fun a m s n u j => j.1 ▸ u
  rintro ((z | z) | x | u) m s _ ⟨rfl, j⟩
  · exact fun r w => ⟨by rcases z with ((_ | _) | _) | _ <;> exact w, rfl, j⟩
  · refine .bind ((stays_side C (P := trueTop v i.1 i.2.1 (E := E) (.inr z)) ?_ m).mono fun r n w => ⟨w.1, w.2.symm, j⟩)
    cases z <;> simp only [Plant.read] <;> split_ifs with e
    exacts [fun _ => j.2, ⟨trivial, fun _ _ u => (e (u.trans j.1.symm)).elim⟩, trivial, .ask trivial, trivial, .ask trivial]
  · exact fun r _ => ⟨trivial, rfl, j⟩
  · exact fun r _ => ⟨trivial, next_use C u r m, j⟩
theorem free_inner {B : Given → Prog (Call Mid Batch) MidReply Output} {P} (i : Given) (h : Stays (trueMid v) (next C v pk) P (B i) .start) :
    Stays (trueInner v) (next C v pk) P (toInner.run B i) .start := by
  refine Stays.run (ok := trueMid v) (note := next C v pk) (m₀ := .start) toInner (fun m _ n => m = n) ⟨h, rfl⟩ ?_
    fun a m s n u j => j ▸ u
  rintro ((z | z) | x | u) m s _ rfl
  · exact fun r w => ⟨by rcases z with (_ | _) | _ <;> exact w, rfl⟩
  · refine .bind ((stays_side C (P := fun _ => True) ?_ m).mono fun r n w => ⟨trivial, w.2.symm⟩)
    unfold Marks.read; cases s z; exacts [.ask trivial, trivial]
  · rintro (_ | r) _
    · exact ⟨trivial, rfl⟩
    · refine .bind ((stays_side C (P := fun _ => True) ?_ m).mono fun r n w => ⟨trivial, w.2.symm⟩)
      exact (Does.sample _).then fun _ => Does.then (.each fun _ => (Does.sample _).then fun _ =>
        .over (.over (.sample _) fun _ => trivial) fun _ => trivial) fun _ => trivial
  · exact fun r _ => ⟨trivial, next_use C u r m⟩
theorem drop_val {h : (x : Call Inner (Fin 8)) → σ → PMF (InReply x × σ)} (ora : ∀ y s, h (.ora (.inl (.h y))) s = .pure (v y, s))
    {i : Given} (key : pk = ⟨i.1, i.2.1, high i.2.2⟩) {B : Given → Prog (Call Inner (Fin 8)) InReply Output}
    (free : Stays (trueInner v) (next C v pk) (Free v pk) (B i) .start) (f : Output → σ → ℝ≥0∞) (s) :
    val h f (B i) s ≤ val h f ((drop C).run B i) s := by
  let H (y : Bytes) : Over Inner.Ans (Fin 8) Unit Out := call (Sum.inl (Call.ora (Sum.inl (Base.h y))))
  have hash (δ : Type) (F : δ → σ → ℝ≥0∞) (s y) : Yields (val (bare h) F · s) (H y) (v y) := yields_ora (ora y s) F
  have e : val h f ((drop C).run B i) s = val (bare h) (fun r s => val (bare h) f ((drop C).last r.1 r.2) s)
      ((B i).serve (tallying C H) (pk, .start)) s := by
    rw [key]
    exact (val_aside ..).trans (val_bind (bare h) f ((B i).serve (tallying C H) (⟨i.1, i.2.1, high i.2.2⟩, .start)) _ s)
  rw [e]
  refine val_ghost (ok := trueInner v) (next := next C v pk) (emb := fun t => (pk, t)) (val_tallying C pk hash)
    (fun x s y m => ?_) (fun o t s u => ?_) _ _ _ free
  · rcases x with ((z | _) | _) | _ | _ <;> try trivial
    rw [ora] at m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    rfl
  · rcases o with _ | y
    · exact (Eq.ge (val_ret ..))
    exact Eq.ge ((yields_recompute (hash _ f s) pk y.1 y.2 _).trans ((val_ret ..).trans (congrArg (f · s) (if_pos (u y rfl)))))
theorem drop_le (E : Two.Sign.Engine) (B : Caller E.toEngine)
    (sound : ∀ v A i, Gives (trueSign v i.rho A) (Sound v ⟨i.rho, A, high i.T⟩) (B i)) :
    let B' := toInner.run ((toCore E.toEngine).run ((sift C E.toEngine).run B))
    (Two.Sign.Blind.tried C E .real).chance B' ≤ (Two.Sign.Blind.tried C E .real).chance ((drop C).run B') := by
  intro B'
  have free (v) (i : Given) : Stays (trueInner v) (next C v ⟨i.1, i.2.1, high i.2.2⟩) (Free v ⟨i.1, i.2.1, high i.2.2⟩) (B' i) .start :=
    free_inner C i (free_core C i fun a b c => free_sift C (i := ⟨i.1, i.2.2, a, b, c⟩) rfl (sound ..))
  clear_value B'
  rw [Two.Sign.Blind.tried, chance_on, chance_on]
  generalize hB : (drop C).run B' = B''
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, Core.avg_map, Core.avg_map]
  refine avg_le_avg fun k _ => ?_
  let last (o : Output) (s : Holder × Tries E.Block × Cover) : Prog Inner Inner.Ans Bool :=
    (· && @decide True (propDecidable _)) <$> (code C E.toEngine .real s.1).forges s.1.pk o (blank s.2)
  refine (fixed_hosting g C (code C E.toEngine .real) (·.pk) last k _ (B' k.given)).trans_le
    (le_of_le_of_eq ?_ (fixed_hosting g C (code C E.toEngine .real) (·.pk) last k _ (B'' k.given)).symm)
  subst hB
  exact drop_val C (v := fun y => g (.inl (.h y))) (fun y s => ((Yields.call g (.inl (.h y))).map _).fixed) rfl (free _ _) _ _
end Graupel.Proof.Sign.Low
namespace Graupel.OneMore
open Graupel.Proof.Sign.Low
attribute [local irreducible] LastMessage.Does Layer.run in
theorem dropped : Dropped := fun un _ F T N C n A => drop_le caps engine _ fun v M i => sound_handed v M F T N C n un A i
end Graupel.OneMore
