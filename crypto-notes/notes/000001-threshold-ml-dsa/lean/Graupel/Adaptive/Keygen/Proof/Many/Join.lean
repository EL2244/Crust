import Graupel.Adaptive.Keygen.Proof.Many.Splits
import Graupel.Adaptive.Keygen.Proof.Net.Join
import Graupel.Adaptive.Whole.Proof.MirrorCount
/-! # Many key generations: the calls of a cell, and the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Names checks price)
open Graupel.Keygen.Whole.Counting (calls_aside)
open Graupel.Keygen.Program (netMark reduce)
open Graupel.Proof.Whole (sided costs_map costs_add costs_ite costs_elim costs_via costs_serve costs_call)
open Net (Seat alone rivals Bound)
open Plays (Real)
open Counting
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}
  {a : Solo.Call T N F → Bool} {b : Bool}

/-! ## Calls in a session that the layer runs itself -/
theorem move_calls (x : Threshold.Move (scheme F T N)) (g) :
    Law.Calls (fun _ => true) ((model F T N).answer x g) (if x.isOracle then 1 else 16384) := by
  refine Proof.Whole.Costs.calls (w := fun _ => 1) ?_ fun _ => le_rfl
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine costs_ite (fun _ => costs_add (n := 0) (m := 16384) (p := sample _) (fun _ _ => trivial) fun _ => costs_add (m := 0) (costs_serve (w := sided (fun _ => 1) 0) ?_
      (costs_via (w := fun _ => 1) (fun _ => costs_call _ le_rfl) ?_) _) fun ⟨⟨_, _⟩, _⟩ => trivial) trivial
    · rintro (z | z) u; exacts [⟨le_rfl, fun _ => trivial⟩, z.elim]
    · refine costs_elim trivial fun y => costs_map (costs_via ?_ (Falls.rated_step' (d := 1) ..))
      rintro (z | x | ⟨j, x⟩); exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  · trivial
  · exact x.elim
theorem real_calls (x) (u : Real T N D F) :
    Law.Calls (fun _ => true) (Plays.real loads c x u) (if Keygen.isOracle T N F (.inl x) then 1 else 16384) := by
  obtain ⟨ω, s, g, l⟩ := u
  rcases x with x | z | ⟨i, r, O, pad⟩ | i
  · exact calls_ite (Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (move_calls x g) fun _ => calls_one _)
      (one_mul _).le))) trivial
  · exact Law.calls_map.2 (calls_one _)
  · exact calls_ite trivial (Law.calls_map.2 (Law.calls_mono (step_calls ..) (by simp [Keygen.isOracle])))
  · rw [real_fall]; trivial
theorem opening_calls (L x) : Law.Calls (fun _ => true) (opening T N loads D F c L x) 0 := fun _ _ _ _ _ _ => by
  have e (a : Real T N D F) : L.foldlM (fun b i => (fun r => (b.1 ++ [r.1], r.2)) <$> Plays.real loads c (.fall i) b.2) ([], a) =
      pure (replay L a) := by simp only [real_fall, map_pure]; exact fold_pure ..
  exact (congrArg (fun p => Law.Calls _ (p >>= fun r : List (Shown D) × Real T N D F => (r.1, ·) <$> pure (entered x r.2)) 0) (e _)).mpr trivial

/-! ## Calls of the layer -/
abbrev mark (c : Count) (h : Seat N) (a : Solo.Call T N F → Bool) (b : Bool) := onBelow (Z := Moulin.Engine.Echo × Net.Digest N)
  (netMark (H := alone T N F c h) (T := N) (N := N) (C := rivals N h) (R := 0) a b)
theorem up_calls {α : Type} {p : Net.Caller T N F c h α} {k} (u : Law.Calls (netMark (H := alone T N F c h) a b) p k) :
    Law.Calls (mark c h a b) (up T N F c h p) k := (one_mul k) ▸ calls_via (k := 1) u fun _ => calls_call _ (one_mul _).ge
theorem solo_calls {α : Type} {p : Solo.Caller T N F α} {k} (u : Law.Calls (Sum.elim a fun _ => b) p k) :
    Law.Calls (mark c h a b) (solo' T N F c h p) k := up_calls ((one_mul k) ▸ calls_via (k := 1) u fun z => by
  rcases z with z | z
  exacts [Law.calls_map.2 ⟨(one_mul _).ge, fun _ => trivial⟩, trivial])
variable {k k' qH M : ℕ} (oracle : ∀ z, (a (.move (.oracle z))).toNat ≤ k) (stream : ∀ z, (a (.stream z)).toNat ≤ k)
  (play : ∀ x s, Law.Calls (Sum.elim a fun _ => b) (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k'))
  (pass : b.toNat ≤ k') (step : k * 16384 ≤ k')
include oracle stream
theorem down_calls {α : Type} {p : Keygen.Code α} {j} (u : Law.Calls (fun _ => true) p j) :
    Law.Calls (mark c h a b) (down T N F c h p) (k * j) := solo_calls (calls_via u fun z => by
  rcases z with z | z
  exacts [calls_call _ ((oracle z).trans (Nat.mul_one k).ge), calls_call _ ((stream z).trans (Nat.mul_one k).ge)])
include play pass step
theorem served_calls (s x) (u : Layer T N D F) : Law.Calls (mark c h a b) (served loads c n m s x u)
    (k * (isOracle T N F x).toNat + k' * (isLate T N F x).toNat) := by
  have toss (e d) : Law.Calls (mark c h a b) (toss T N F c h m e d) 0 := calls_ite (up_calls (Net.toss_calls ..)) ⟨le_rfl, fun _ => trivial⟩
  have watch (d w y) : Law.Calls (netMark (H := alone T N F c h) a b) (watch T N F c h m d w y) 0 :=
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have go (C y w) := Net.engine_calls (n := n) (C := C) toss
    (begin := fun j i w => if j = h ∧ i = m then up T N F c h (Net.static T N F c h (.start h (Net.task _)) >>= Many.watch T N F c h m [] w)
      else sample (Net.begin N s j i w))
    (goes := fun j i r x a w => if j = h ∧ i = m then up T N F c h (Net.static T N F c h (.reply 0 (Net.heard h (renamed N h m r)) x.held 0) >>=
      Many.watch T N F c h m (r :: a.dg) w) else sample (Net.goes N j i r x a w))
    (fun _ _ _ => calls_ite (up_calls ⟨le_rfl, fun _ => watch ..⟩) fun _ _ => trivial)
    (fun _ _ _ _ _ _ => calls_ite (up_calls ⟨le_rfl, fun _ => watch ..⟩) fun _ _ => trivial) y w
  obtain ⟨⟨w, L, S⟩, u, l⟩ := u
  rcases x with z | i | ⟨j, x⟩ | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  · exact Law.calls_map.2 (Law.calls_mono (down_calls oracle stream (calls_one _)) (by simp [isOracle]))
  · rw [served_fall]
    exact calls_ite (Law.calls_map.2 (Law.calls_mono (solo_calls (play ..)) (by simp [isOracle, isLate, Keygen.isOracle]))) trivial
  · rw [served_within]
    rcases S[j]?.filter _ with _ | ⟨d, _ | y⟩
    · trivial
    · refine Law.calls_map.2 (Law.calls_mono (solo_calls (play ..)) ?_)
      simp only [isOracle, isLate]
      cases Keygen.isOracle T N F (.inl x) <;> simp
    · refine Law.calls_map.2 (Law.calls_mono (down_calls oracle stream (real_calls x y)) ?_)
      simp only [isOracle, isLate]
      cases Keygen.isOracle T N F (.inl x) <;> simp [step]
  · exact Law.calls_map.2 (Law.calls_mono (go ..) (Nat.zero_le _))
  · exact Law.calls_map.2 (Law.calls_mono (go ..) (Nat.zero_le _))
  · refine calls_ite (Law.calls_map.2 (Law.calls_mono (n := 0) ?_ (Nat.zero_le _))) trivial
    unfold look
    cases List.find? _ w.tags
    exacts [⟨le_rfl, fun _ => trivial⟩, toss ..]
  · rw [served_pass]
    exact calls_ite (calls_ite (Law.calls_map.2 (up_calls ⟨by simpa [netMark, isOracle, isLate] using pass, fun _ => trivial⟩))
      (Law.calls_map.2 (Law.calls_mono (down_calls oracle stream (opening_calls _ _)) (by simp)))) trivial
  · trivial
theorem cell_calls {A : Adversary T N D F} (u : Counted T N D F A qH M) (y) :
    Law.Calls (netMark (H := alone T N F c h) a b) (cell T N loads D F c n h m A y) (k * qH + k' * M) := fun s _ =>
  calls_add (m := 0) (p := aside _ ((A _).serve (served loads c n m _) (_, s, []))) (calls_aside _ (serve_pair (g := served loads c n m _) (served_calls oracle stream play pass step _) (u _).1 (u _).2 _))
    fun _ => trivial
omit oracle stream play pass step
attribute [local irreducible] Law.Calls reduce cell
variable {A : Adversary T N D F}
theorem soloist_calls {o : Solo.Call T N F ⊕ Names → Bool} (e : ∀ σ, o (.inr σ) = b) (oracle : ∀ z, (o (.inl (.move (.oracle z)))).toNat ≤ k)
    (stream : ∀ z, (o (.inl (.stream z))).toNat ≤ k) (play : ∀ x s, Law.Calls o (playing T N h.party F loads D x s)
      (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k') (step : k * 16384 ≤ k')
    (u : Counted T N D F A qH M) : Law.Calls o (soloist T N loads D F c n h m A ()) (k * qH + k' * M) := by
  obtain ⟨a, rfl⟩ : ∃ a, o = Sum.elim a fun _ => b := ⟨o ∘ .inl, funext fun | .inl _ => rfl | .inr σ => e σ⟩
  exact Keygen.Program.Main.network_counts _ (alone T N F c h) N N _ 0 1 _ a b _ (cell_calls oracle stream play pass step u) ()
theorem first_eq (h : Seat N) (A : Adversary T N D F) : Keygen.Program.everyChance (alone T N F c h) N (rivals N h)
    (reduce (alone T N F c h) N N (rivals N h) 0 1 (cell T N loads D F c n h m A)) =
    (solo T N h.party F c).chance N (others N h.party) (soloist T N loads D F c n h m A) := Keygen.Program.Main.first_session ..
attribute [local irreducible] soloist
theorem wider {o : Solo.Call T N F ⊕ Names → Bool} {j : ℕ} (l : j ≤ 16384) (play : ∀ x s, Law.Calls o (playing T N h.party F loads D x s)
    (if Keygen.isOracle T N F (.inl x) then 1 else j)) (x s) :
    Law.Calls o (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then 1 else 16384) :=
  Law.calls_mono (play x s) (by split_ifs; exacts [le_rfl, l])
theorem costs : Costs := fun T N loads D E F c n A qH M h m u => by
  have := forger_calls (B := soloist T N loads D F c n h m A)
    (soloist_calls (fun _ => rfl) (fun _ => le_rfl) (fun _ => zero_le_one) (wider (by norm_num) playing_asks) (Nat.zero_le _) le_rfl u)
    (soloist_calls (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) playing_steps (Nat.zero_le _) (by norm_num) u)
    (soloist_calls (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) playing_moves (Nat.zero_le _) (by norm_num) u)
  rwa [show 1 * qH + 16384 * M + 3 * (0 * qH + 1 * M) = qH + 16387 * M by ring, show 0 * qH + 1 * M + 1 = M + 1 by ring] at this
theorem within (u : Counted T N D F A qH M) : Law.Calls (fun _ => true) (soloist T N loads D F c n h m A ()) (qH + 16387 * M) :=
  Law.calls_mono (soloist_calls (b := true) (k := 1) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (wider (by norm_num) playing_all)
    (by simp) le_rfl u) (by omega)
/-- Each bound after one party gives a bound for many key generations. -/
theorem onNetwork_of {b : Bound} (one : ∀ T N (h : Party) (E : Evaluator) (F : Primitives E) c B ε n q m, Fit T N h →
    IdealKeygen.Blind E → 0 ≤ ε → IdealKeygen.Correct E ε → Law.Calls (fun _ => true) (B ()) n →
    After.Bounded F T N (Solo.forger T N F c h B) q m → (solo T N h F c).chance N (others N h) B ≤
      checks n + price (b T N F c ε (Solo.forger T N F c h B) q m)) : OnNetwork b :=
  fun T N loads D E F c n A ε qH M h1 h2 h3 ε0 blind right u => by
  refine (splits T N loads D E F c n A (one_le_two.trans h1) h2 h3).trans (sum_le_sum fun h q => sum_le_sum fun m _ => ?_)
  refine (Keygen.Program.Main.on_network _ _ N N _ 0 1 _ (Net.sized (h1.trans h2) h3 h)).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (by unfold Moulin.Engine.factor; positivity)) _)
  have := one T N h.party E F c _ ε _ _ _ ⟨h1, h2, h3, (Net.party_val h3 h).trans_lt (mem_filter.1 q).2⟩ blind ε0 right
    (within (loads := loads) (c := c) (n := n) (m := m) u) (costs T N loads D E F c n A qH M h m u)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  exact (add_le_add_right ((first_eq h A).trans_le this) _).trans_eq (add_assoc ..).symm
theorem plain : OnNetwork Net.plain := onNetwork_of fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
  Join.solo_le All.oneParty fit blind ε0 right u v
theorem fromStandard : FromStandard := fun x q =>
  ⟨fun y l => onNetwork_of fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x q).1 y l),
    fun p pre S a b => onNetwork_of fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x q).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Many
