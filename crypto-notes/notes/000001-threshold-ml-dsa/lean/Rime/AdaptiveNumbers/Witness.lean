import Rime.AdaptiveNumbers.Proof.Top
import Rime.Witness.Idle
/-! # The right side of the adaptive bound with numbers can be small

An adversary that makes no call and no move still makes hash calls under a guess, since the reduction derives the identity keys of the guessed
parties. So this module reads the terms at programs that call the oracles and send no message. Each solver then returns a losing or a constant answer, for any
primitives, and the multiples of ε remain. The witness shows nothing on the advantages of an adversary that plays. -/
noncomputable section
namespace Rime.AdaptiveNumbers.Witness
open Classical Finset Function Common Shared.Games Rime.Bound.Idle Rime.Keygen Rime.Witness.Idle
open Model (setting signer recast)
open Model.Adaptive (Guess pairs)

/-- At each row with stock pieces or T < N, a world with toy primitives meets the caps, δ = 0 and the premises of each guess, at g runs of one party and r
in all. Some adversary makes no call and no move. Under each guess all its advantages are 0, and at Q_h = 2^128 and Q_m = 2^93 the sum over the guesses
is at most 2^-b, for both wins and both readings. -/
def IdleAt (g r b : ℕ) : Prop := ∀ ρ ∈ allowed, ρ.dist = .uniform ∨ ρ.t < ρ.n → ∀ fewest weak,
  ∃ (W : World ρ.n) (w : _) (k : Model.Counts) (U : ∀ cs : Guess ρ, PieceSet (setting ρ (recast W cs))) (i : Guess ρ → Fin ρ.n),
    (W.qG = g ∧ k.qG = g ∧ W.qRun = r ∧ k.qRun = r) ∧ Capped W ∧ GivesUp W 0 ∧ (pairs W ρ.t fewest weak).Nonempty ∧
    (∀ cs ∈ pairs W ρ.t fewest weak, Premises (W := recast W cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs w) k) ∧
    ∃ A : Adversary w, (∀ q, (∀ keys, Law.Calls Sum.isLeft (A keys) q) ∧ Sends Sum.isLeft A q) ∧ ∀ d : W.identity.Sig,
      (∀ cs, Hard (W := recast W cs) weak (U cs) (i cs) d (guessed cs A) 0 0 0) ∧
      ∑ cs ∈ pairs W ρ.t fewest weak, guessTerms (W := recast W cs) weak (U cs) (i cs) 0 d (guessed cs A) (unit ρ (2 ^ 128) (2 ^ 93)) (2 ^ 93) ≤ 1 / 2 ^ b
/-- The sum is at most 2^-111 at one counted run and five in all, and 2^-70 at 2^24 runs on both counts. -/
def IdleBound : Prop := IdleAt 1 5 111 ∧ IdleAt (2 ^ 24) (2 ^ 24) 70

section
variable {I Q Q' I' α α' : Type} {R : Q → Type} {R' : Q' → Type}
/-- The program makes only calls that o marks. -/
structure Mute (o : Q → Bool) (A : I → Prog Q R α) : Prop where
  out : ∀ i, Only (o · = true) Any (A i)
theorem Mute.run {o} {A : I → Prog Q R α} (q : Mute o A) (L : Layer I R α I' R' α') {o' : Q' → Bool}
    (first : ∀ i, Only (Below (o' · = true)) Any (L.first i)) (host : ∀ x s, o x = true → Only (Below (o' · = true)) Any (L.host x s))
    (last : ∀ a s, Only (Below (o' · = true)) Any (L.last a s)) : Mute o' (L.run A) :=
  ⟨fun i => run_only L Any i (first i) q.out (fun x s h _ => host x s h) fun a s _ _ => last a s⟩
theorem weighed {Z : Type} {V : Z → Type} {o : Q → Bool} {k} {p : Prog (Q ⊕ Z) (Two R V) α} {m} (h : Hop.Weigh o k p m) :
    Only (Below (o · = true)) Any p := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask x f ih => rcases x with x | z; exacts [⟨h.1, fun r => ih r (h.2.2 r)⟩, ⟨trivial, fun r => ih r (h.2 r)⟩]
end

section Layers
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ) {A : Attacker T} (q : Mute Call.isOra A)
def Opens (x : Op T) : Prop := Hosts x ∨ ∃ z, x = .pub z
include q
theorem upper_mute (i) : Only Opens (· = none) ((upper C' ld T r).run A i) := by
  refine run_only (upper C' ld T r) (fun s : Up T => s.params = none) i
    ((upper_first C' ld r i).mono (by rintro (_ | _) h; exacts [.inl h, trivial]) fun _ e => e) q.out ?_ fun a _ _ k => upper_last C' ld r a k
  rintro x s h k
  cases x <;> first | exact ⟨.inr ⟨_, rfl⟩, fun _ => k⟩ | cases h
theorem dealt_mute : Mute Dealt.Call.isOra ((toDealt T C' ld r).run A) := by
  refine ⟨fun i => ?_⟩
  rw [toDealt, Hop.composes]
  refine run_only _ Any i ((only_sample _).map fun _ _ => trivial) (upper_mute C' ld r q) ?_ fun _ _ _ _ => trivial
  rintro _ s (⟨j, rfl⟩ | ⟨z, rfl⟩) -
  · exact (only_side _).map fun _ _ => trivial
  · cases z <;> first | exact ⟨rfl, fun _ => trivial⟩ | exact (only_side _).map fun _ _ => trivial
theorem forger_zero (i d) : identityAdv G.W.identity (Identity.forger T i d A) = 0 := by
  refine identityAdv_zero d fun vk => run_quiet (P := (· = none)) _ Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_only (Identity.toRedraw T) (fun s : Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ q.out ?_
    fun a s _ k => ?_
  · rintro x s h k
    show Only _ _ ((Shell.serve x s).via _)
    unfold Shell.serve
    rw [if_pos (Or.inl h)]
    cases x <;> cases h
    exact Only.via (S := Below None) ((only_side _).map fun _ _ => k) fun
      | .inl _, h => h.elim
      | .inr _, _ => only_side _
  · show Only _ _ (Shell.low (Shell.found a s))
    unfold Shell.found; rw [k.1, k.2]; exact rfl
theorem rec_mute : Mute Call.isOra ((Whole.toRec T).run A) :=
  q.run _ (fun _ => trivial) (fun x _ h => by cases x <;> first | exact ⟨rfl, fun _ => trivial⟩ | cases h) fun _ _ => trivial
theorem kem_zero (c j i) : ccaAdv G.W.kem ((Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j (i : Fin G.W.qRun)).run
    ((toKem T c C' ld).run ((upper C' ld T r).run A))) = 0 := by
  refine ccaAdv_zero fun y => run_quiet (P := Any) (Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j i) (·.2.2.2 = false) y rfl (fun u => ?_)
    fun a s _ k => by show (a && s.2.2.2) = false; rw [k, Bool.and_false]
  refine run_only _ Any u (only_side _) (upper_mute C' ld r q) ?_ fun _ _ _ _ => only_side _
  rintro _ s (⟨j, rfl⟩ | ⟨z, rfl⟩) - <;> exact Only.via (S := Below None) (only_side _) fun
    | .inl _, h => h.elim
    | .inr _, _ => only_call trivial
theorem prf_zero (c i) : prfAdv G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) = 0 := by
  refine prfAdv_zero (run_only (S := Any) (P := (· = false)) _ Any () ((only_sample _).map fun _ _ => trivial) (fun u => ?_)
    (fun _ _ _ _ => (only_all _).mono (by rintro (_ | _) - <;> trivial) fun _ _ => trivial) fun a s e _ => e)
  have wide {β : Type} {P : β → Prop} {p : Low T β} (h : Only Any P p) : Only (Below Any) P (p.via toRandom) :=
    h.via fun _ _ => (only_all _).mono (by rintro (_ | _) - <;> trivial) fun _ _ => trivial
  refine run_only (toPrf T c C' ld) (fun s : Box' T => s.won = false) u (Only.side (S₀ := Any) ((only_sample _).bind fun _ _ => rfl))
    (upper_mute C' ld r q) ?_ fun a s e k => ?_
  · rintro _ s (⟨j, rfl⟩ | ⟨z, rfl⟩) k
    · show Only _ _ ((refuse C' ld 10 s (.own j .host)).via toRandom)
      unfold refuse
      split_ifs
      · exact k
      · exact ⟨trivial, fun _ => k⟩
    · exact wide ((only_all _).map fun _ _ => k)
  · subst e
    refine Only.side (S₀ := Any) ?_
    unfold boxLast
    rw [if_neg (by simp [k])]
    split_ifs <;> exact rfl
end Layers

section Box
variable (F : Core.Frame) {E : Core.Caller F.t} (q : Mute Core.Call.isOra E)
theorem kept (m) (x : Core.Call F.t) (s : Core.State) (h : x.isOra = true) (k : s.dealt = none) :
    Only Any (·.2.dealt = none) (Core.answer F m x s) := by
  cases x <;> first | exact (only_all _).map fun _ _ => k | cases h
include q
theorem key_zero (χ w) : mlweAdv χ ((Core.toKey F w).run E) = 0 := by
  refine mlweAdv_zero fun x => run_only (Core.toKey F w) (fun s : Core.State => s.dealt = none) x
    ((only_sample _).bind fun _ _ => rfl) q.out (fun y s h k => (kept F _ y s h k).side) fun a s _ k => ?_
  show Only _ _ (Hop.lower (Core.ending _ a s))
  unfold Core.ending; rw [k]; exact rfl
theorem target_zero : stmsisAdv ((Core.toSis F).run E) = 0 :=
  stmsisAdv_zero fun x => run_only (Core.toSis F) (fun s : Core.State => s.dealt = none) x ((only_sample _).bind fun _ _ => rfl) q.out
    (fun y s h k => (kept F _ y s h k).via fun _ _ => only_call trivial) fun a s _ k => by simp only [Core.toSis, k]; exact rfl
end Box

variable {ρ : Row} {W : World ρ.n}
theorem box_mute (U : PieceSet (setting ρ W)) (i r) {B : Typed ρ W} (q : Mute Call.isOra B) : Mute Core.Call.isOra (boxStage U i r B) := by
  have a : Mute Sums.Call.isOra ((Share.toSums U).run ((toDealt (signer ρ W) U i r).run B)) := by
    refine (dealt_mute U i r q).run _ (fun _ => (only_sample _).map fun _ _ => trivial) (fun x s h => ?_) fun _ _ => trivial
    cases x <;> cases h
    · rename_i x
      refine Only.map (P := Any) ?_ fun _ _ => trivial
      cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | skip
      simp only [Share.reads]
      cases s.cells _
      exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial]
    · exact ⟨rfl, fun _ => trivial⟩
  exact a.run _ (fun _ => (only_sample _).bind fun _ _ => trivial)
    (fun x _ h => by cases x <;> first | exact ⟨rfl, fun _ => trivial⟩ | cases h) fun _ _ => trivial
theorem hard (weak) (U : PieceSet (setting ρ W)) (i d) {B : Typed ρ W} (q : Mute Call.isOra B) : Hard weak U i d B 0 0 0 :=
  ⟨fun r => (key_zero (frame ρ W 480) (box_mute U i r q) _ _).le, fun r => (target_zero (frame ρ W 480) (box_mute U i r q)).le,
    fun r j l => (kem_zero U i r q _ j l).le, fun r κ => (prf_zero U i r q _ κ).le,
    fun b l => by cases b; exacts [(forger_zero q l d).le, (forger_zero (rec_mute q) l d).le]⟩
theorem typed_mute {w : Encoding.Wire (setting ρ W)} {A : Model.Player (Shake.full (Model.code w)) (Model.Output ρ W)} (q : Mute Sum.isLeft A) :
    Mute Call.isOra (Shake.typedOf A) := by
  have a : Mute (Wide.Ask.isOra Sum.isLeft) ((Shake.toSpots (Model.code w)).run A) :=
    q.run _ (fun _ => trivial) (fun x s h => have r := Shake.Fully.spots_reads (Model.code w)
      r.host s x h ▸ (weighed (r.weigh () x 1 h)).map fun _ _ => trivial) fun _ _ => trivial
  have b : Mute Sum.isLeft (Shake.narrowed (Model.code w) A) := by
    unfold Shake.narrowed
    refine a.run _ (fun _ => trivial) (fun x s h => ?_) fun _ _ => trivial
    cases x
    exacts [⟨rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨h, fun _ => trivial⟩]
  have c : Mute Sum.isLeft ((Model.down ρ W _).run (Shake.narrowed (Model.code w) A)) :=
    b.run _ (fun _ => trivial) (fun x _ h => by rcases x with _ | _; exacts [⟨rfl, fun _ => trivial⟩, by cases h]) fun _ _ => trivial
  have e : Mute Whole.Ask.isOra ((Model.toBytes (Model.code w) true).run ((Model.down ρ W _).run (Shake.narrowed (Model.code w) A))) :=
    c.run _ (fun _ => trivial) (fun x _ h => by rcases x with _ | _; exacts [⟨rfl, fun _ => trivial⟩, by cases h]) fun _ _ => trivial
  unfold Shake.typedOf
  refine e.run _ (fun _ => trivial) (fun x _ h => ?_) fun _ _ => trivial
  rcases x with (_ | _) | _
  exacts [⟨rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨rfl, fun _ => trivial⟩, by cases h]
theorem guessed_mute {w : Encoding.Wire (setting ρ W)} (cs : Guess ρ) (f : Model.Output ρ W) :
    Mute Call.isOra (guessed (w := w) cs fun _ => pure f) := by
  refine typed_mute ⟨fun vk => Only.bind (P := Any) ((only_sample _).bind fun _ _ => (only_each fun j => ?_).bind fun _ _ => trivial) fun _ _ => trivial⟩
  split_ifs
  · exact (only_all _).via fun _ _ => (only_all _).via fun _ _ => only_call rfl
  · trivial
theorem idleAt {g r b : ℕ} (cap : r ≤ 2 ^ 64)
    (hb : (80 : ℝ) * ((85 + r / 2 ^ 15) * (80001 / 10000 / 2 ^ 128) + 2 * 5 * (0 + (2 * (2 ^ 93 : ℕ) + 4) * 0 + (1 + r / 2 ^ 22) * (80001 / 10000 / 2 ^ 128)) +
      g * ((1001 / 1000 * r + 11) * (80001 / 10000 / 2 ^ 128) + (5 ^ 2 * (r + 1) + 5 + 1) * 0 + 151 / 100 * 0 + 53 / 10 * 0)) ≤ 1 / 2 ^ b) : IdleAt g r b := by
  intro ρ hρ pass fewest weak
  obtain ⟨t1, tn, n5⟩ := sizes ρ hρ
  let h : Fin ρ.n := ⟨0, by omega⟩
  let W := world (ρ := ρ) ∅ h g r
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  let w : Encoding.Wire (setting ρ W) :=
    ⟨1, "rime/masked-65/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
  have sound : Model.Sound W := fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl
  obtain ⟨U, i, f⟩ := Model.Adaptive.fitting ρ hρ W sound (cap.trans (by norm_num)) fewest weak
  let o : Model.Output ρ W := ⟨⟨0, ⟨0, 0, fun _ => (0, [], none), fun _ => 0⟩, fun _ => (([], 0), 0, [], [])⟩, [], [], []⟩
  have H (d cs) := hard (W := recast W cs) weak (U cs) (i cs) d (guessed_mute (w := w) cs o)
  refine ⟨W, w, ⟨2 ^ 128, r, g, 2 ^ 93 - 1, 2 ^ 68, 2 ^ 64⟩, U, i, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, le_rfl, le_rfl, cap⟩,
    ⟨le_rfl, fun _ _ _ _ => by simp [W, Live.toyScheme]⟩, some_pair hρ fewest weak,
    fun cs m => ⟨(f cs m).honest, (f cs m).sub, (f cs m).lead, sound,
      ⟨⟨inj _, fun _ _ _ => rfl, inj _⟩, len 2560, fun _ => List.length_replicate, len 1536⟩, .inl rfl,
      ⟨le_rfl, le_rfl, by norm_num [W], le_rfl, le_rfl⟩, cap.trans (by norm_num)⟩,
    fun _ => pure o, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun d => ⟨H d, ?_⟩⟩
  obtain ⟨e0, e1⟩ := unit_le (ρ := ρ) (tn.trans n5)
  obtain ⟨a0, a⟩ := written_le (ρ := ρ) n5 weak g r (2 ^ 93) (δ := 0) (a := 0) (x := 0) (x' := 0) (y := 0) (y' := 0) e0 e1 le_rfl le_rfl le_rfl
    (Real.zero_rpow (by unfold power; norm_num)).le le_rfl (Real.zero_rpow (by unfold power; norm_num)).le
  refine (Model.Adaptive.sum_le_card_mul _ _ _ fun cs _ => terms_le (W := recast W cs) pass (H d cs) le_rfl).trans
    ((mul_le_mul ?_ a a0 (by norm_num)).trans hb)
  rw [card_pairs hρ]
  exact_mod_cast (counted ρ.n n5 ρ.t tn t1 h _ weak).2
theorem idleBound : IdleBound := ⟨idleAt (by norm_num) (by norm_num), idleAt (by norm_num) (by norm_num)⟩
end Rime.AdaptiveNumbers.Witness
