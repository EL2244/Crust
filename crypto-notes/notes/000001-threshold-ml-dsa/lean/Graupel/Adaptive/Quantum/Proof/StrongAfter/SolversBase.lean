import Graupel.Adaptive.Quantum.Proof.StrongAfter.Count
/-! # The strong form after influenced keys: the weight of the calls of the layers -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof Graupel.Proof.Hops.Tool
open Common (Layer Nothing Sends onBelow)
open Graupel.Adaptive.After.Steady.Count
open Graupel.Adaptive.Strong (planted)
open Graupel.Adaptive.Strong.Count (funded_comp perMove tabling pointed_profile planted_costs)
open Graupel.Proof.Sign (planted_counts marking_use)
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_call costs_map costs_via costs_of_calls costs_ite)
open Graupel.Release.Marks (calls_beaten)
open Graupel.Tamper (profile_late pays_late own_late)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-! ## The layers above the ideal signer -/
theorem funded_front (d g e : ℕ) {w : Wide.Call E → ℕ} {k : ℕ} (l : ∀ x, w x ≤ byMark Wide.Call.isOra d g x) (lk : k ≤ g) :
    ∃ Inv φ, Funded (front S F T N) (calls S F T N d (16384 * d + 967866 * g)) (sided (rate w k) e) Inv φ (3 * d) 0 := by
  have le (y : Wide.Call E ⊕ Empty) : sided w e y ≤ wideRate d g y := by
    rcases y with x | z; exacts [l x, z.elim]
  have one (z : Query) : Whole.Costs (sided w e) (wide (E := E) (.ora z)) d := costs_call _ (l _)
  have old := Adaptive.Strong.Count.funded_front F T N d g e l
  have h : Funded (front S F T N) (rate (byMark Move.isOracle d (16384 * d + 967866 * g)) g) (sided (rate w k) e) _ _ (3 * d) 0 :=
    funded_staged (Inv := (·.Named)) (φ := fun s : Holding F T N => potential d g s.log.Corrupt s.notes 0) (φ₀ := fun _ => 0)
      (fun i j => spent_wider (Spent.map ((old.first i j).mono fun _ _ u => by have := u.2; omega)))
      (fun x s j n v r => spent_wider ?_) (fun x t j n r => spent_wider ?_)
      (fun _ _ j n r => ⟨show k ≤ n by omega, fun _ => show 0 + j ≤ n - k by omega⟩)
      (fun _ t j n r => ⟨show k ≤ n by omega, fun _ => ⟨fun _ => rfl, ?_⟩⟩) fun _ _ _ => trivial
  · refine ⟨_, _, h.first, fun x s j n v r => h.host x s j n v (le_trans (Nat.add_le_add_left ?_ _) r), h.last⟩
    rcases x with (x | _) | _
    exacts [le_rfl, show g ≤ 16384 * d + 967866 * g by omega, show g ≤ 16384 * d + 967866 * g by omega]
  · by_cases hx : x.isOracle
    · rcases x with z | _ | _ | _ <;> try cases hx
      exact old.host (.oracle z) s j n v r
    · obtain ⟨c, a, b, f⟩ := After.priced_fronting (d := d) (g := g) x s 0 hx v
      rw [byMark, if_neg hx] at r
      have up : potential d g s.log.Corrupt s.notes (0 + 1) ≤ potential d g s.log.Corrupt s.notes 0 + (16384 * d + 967866 * g) := by
        have w : spare s.log.Corrupt ≤ 128 := (card_le_univ _).trans (by simp)
        have := Nat.mul_le_mul_right (7505 * g) w
        unfold potential
        nlinarith
      exact spent_of (b.weaken le le_rfl) f (by omega) fun r j u q => ⟨u.1, by have := u.2; omega⟩
  · rcases x with z | _ | i | ⟨_, x⟩
    · exact Spent.map (spent_of (one z) (leaves_true _) (by have : 0 + j + d ≤ n := r; omega) fun _ _ _ _ => by
        have : 0 + j + d ≤ n := r; omega)
    · exact (Nat.le_add_right ..).trans r
    · have : 0 + j + (16384 * d + 967866 * g) ≤ n := r
      exact spent_of (c := g) (costs_ite (fun _ => costs_map (costs_call _ (l _))) trivial) (leaves_true _) (by omega) fun _ _ _ _ => by omega
    · exact x.elim
  · refine (Nat.add_le_add_right (empty_le (E := E) (d := d) (g := g) t.Corrupt 0) j).trans ?_
    show _ ≤ n - k
    unfold most; omega
theorem funded_central (g : ℕ) : ∃ Inv φ, Funded (Steady.Solver.central S F T N) (calls S F T N 2 (perMove g))
    (sided (rate (Signer.Call.rate 1 0 g) g) 1) Inv φ 12 0 :=
  let ⟨_, _, f⟩ := funded_front S F T N 2 (142 + 3 * g + 17665 * 1) 1 (w := Wide.Steady.rate 1 1 (35 * 1 + g + 128 * 0) 1)
    (k := 35 * 1 + g + 128 * 0) (fun x => by unfold Wide.Steady.rate byMark; split_ifs <;> omega) (by omega)
  let ⟨_, _, a⟩ := funded_imitate S F T N 1 1 (35 * 1 + g + 128 * 0) 1
  let ⟨_, _, b⟩ := funded_toSign S E T 1 0 g 1
  ⟨_, _, funded_comp (funded_comp f a (by rintro _ (_ | ⟨_ | _, _⟩) <;> exact ⟨_, rfl⟩)) b (by
    rintro _ ⟨_ | ⟨_ | _, _⟩, _ | ⟨_ | _, _⟩⟩ <;> exact ⟨_, rfl⟩)⟩
variable {S} (D : Drift S)
theorem funded_tableless (g : ℕ) : ∃ Inv φ, Funded (Steady.Solver.tableless D F T N) (calls S F T N 2 (perMove g))
    (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) 1) Inv φ 12 0 :=
  let ⟨_, _, h⟩ := funded_central S F T N g
  ⟨_, _, funded_comp h (pays_toCore D 1 0 g 1 le_rfl).funded (by
    rintro _ ⟨⟨_ | ⟨_ | _, _⟩, _ | ⟨_ | _, _⟩⟩, _ | ⟨_ | _, _⟩⟩ <;> exact ⟨_, rfl⟩)⟩
theorem funded_fresh (g : ℕ) : ∃ Inv φ, Funded (Steady.Solver.freshBlocks D F T N) (calls S F T N 2 (perMove g))
    (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) 1) Inv φ 12 0 :=
  let ⟨_, _, h⟩ := funded_tableless F T N D g
  ⟨_, _, funded_comp h (pays_toInner D 1 0 g 1 le_rfl).funded (by
    rintro _ ⟨⟨⟨_ | ⟨_ | _, _⟩, _ | ⟨_ | _, _⟩⟩, _ | ⟨_ | _, _⟩⟩, _ | ⟨_ | _, _⟩⟩ <;> exact ⟨_, rfl⟩)⟩

/-! ## The layers that play the ideal signer -/
section
variable {Q : Type} {R : Q → Type} (rows : Sign.Holder → Prog Q R (Sign.Rowed engine)) (move : GeneratorSeed × Tamper.Near → (tabling rows).σ → (tabling rows).σ)
theorem profile_later : (later (tabling rows) move).Profile (Steady.lowest dealer) (fun _ => false) fun _ => 1 :=
  have p : (tabling rows).Profile Signer.Call.isOra (fun _ => false) fun _ => 1 := pointed_profile (Signer.tabled_profile caps engine true rows)
  profile_staged p (Keeps.oracles p)
theorem pays_later : Pays (later (tabling rows) move) (fun _ => 0) 1 (rate (Signer.Call.rate 1 0 133) 133) 0 6 :=
  have p := Adaptive.Strong.Count.pays_tabling rows
  pays_staged (fun i => costs_map (p.first i)) p.host (costs_oracles p.host) (fun _ _ => trivial) (fun _ _ => trivial) p.last
theorem sends_later (one : ∀ k, Law.Calls (fun _ => true) (rows k) 1) (B) : Sends (fun _ => false) ((later (tabling rows) move).run B) 1 := by
  have b := planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((Signer.real caps engine (R := Two R (Sign.Top.Ans engine))
      (fun z => call (Sum.inr (Sum.inl (Sum.inl z)))) D).serve stage x s) 0 := by
    refine Signer.calls_real engine (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine Pass.sends_layer (profile_later rows move) (Sign.SetAt.own_of _ _ _ (fun _ => 0) 1
    (fun i => Law.spends_of_calls (n := 1 * 1) (Law.calls_map.2 (Law.calls_map.2 (Law.calls_map.2 ?_))) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (k := 0) ?_ k.zero_le fun _ m _ => m.zero_le) (fun o s => ?_) B)
  · exact Sign.drawn fun _ => Sign.drawn fun k => calls_le (m := 0) (calls_via (k := 1) (one k) fun _ => calls_one _) (fun _ => trivial) le_rfl
  · rcases x with (x | _) | _ <;> rcases s with ⟨_ | _, s⟩ | ⟨_, s, _⟩ <;> try trivial
    · exact Law.calls_map.2 ((congrArg (Law.Calls _ · 0) (if_neg hx)).mpr trivial)
    · exact Law.calls_map.2 ((congrArg (Law.Calls _ · 0) (if_neg hx)).mpr trivial)
    refine Law.calls_map.2 (Law.calls_map.2 ?_)
    rcases x with _ | x | x | x
    · exact (hx rfl).elim
    · exact Law.calls_map.2 (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk (.more x) nofun s.2.1))
    · exact Law.calls_map.2 (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk (.use (.moment x)) nofun s.2.1))
    · exact Law.calls_map.2 (Law.calls_map.2 (round ..))
  · rcases s with _ | ⟨_ | _, s, n⟩
    exacts [trivial, trivial, calls_beaten (d := 0) n _ ((b s.1).hash _) o]
end
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine sends_later _ _ ?_ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine sends_later _ _ ?_ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem profile_toBlocks : (toBlocks D).Profile (onBelow Signer.Call.isOra) (fun _ => false) fun _ => 1 :=
  profile_late (L := Adaptive.Strong.toBlocks) (pointed_profile (Signer.blocks_profile caps engine true))
theorem profile_toLock : (toLock D).Profile (onBelow Signer.Call.isOra) Centre.Call.isOracle id :=
  profile_late Adaptive.Strong.Count.profile_lock
theorem pays_toBlocks : Pays (toBlocks D) (fun _ => 0) 1 (Sum.elim (Signer.Call.rate 1 0 133) fun _ => 133) 0 6 := by
  refine pays_late Adaptive.Strong.Count.pays_blocks fun _ _ => ?_
  exact fun _ _ => trivial
theorem pays_toLock : Pays (toLock D) (byMark Centre.Call.isOracle 1 16) 1 (Sum.elim (Signer.Call.rate 1 0 144) fun _ => 144) 0 6 := by
  refine pays_late Adaptive.Strong.Count.pays_lock fun _ _ => ?_
  exact fun _ _ => trivial
theorem blocks_asks (B) : Asks ((toBlocks D).run B ()) (2 ^ 64) := by
  have old (y : Sign.Call Sign.Mid Sign.Batch) (hy : ¬ y.isOra) (s : Signer.State (Sign.Holder × GeneratorSeed) engine.Block Sign.Marks) (k)
      (l : caps.blocks - s.2.1.1.blocks.length ≤ k) := Law.spends_map.1 (Two.Sign.marking_step caps engine
    (R := fun _ : Unit => Streams × engine.Block) (fun _ => call ()) (onBelow fun _ => !false) 0 (1 * 1) k (fun _ => le_rfl)
    (fun K => calls_via (c := fun _ => true) (k := 1) (calls_one _) fun _ => calls_one _) y hy (s.1, s.2.1)
    (fun s j => caps.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; dsimp only; omega⟩
    fun n room => ⟨by dsimp only at room; omega, fun s' _ a _ i => by rw [a]; dsimp only at room ⊢; omega⟩)
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((Signer.real caps engine
      (R := Two (fun _ : Unit => Streams × engine.Block) Sign.Mid.Ans) (fun z => call (Sum.inr (Sum.inl z))) D).serve stage x s) 0 := by
    refine Signer.calls_real engine (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine Pass.sends_layer (m := caps.blocks) (profile_toBlocks D) (own_late (L := Adaptive.Strong.toBlocks)
    (move := fun (d : D.Δ) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (D.move d s.1.1.1))
    (fun s => caps.blocks - s.1.2.1.1.blocks.length) (fun _ _ _ _ _ => le_rfl) (fun x s k hx l => Law.spends_map.2 ?_) (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_mono (calls_beaten s.2 _ ((marking_use caps engine (fun _ => call ()) _ 0 (fun _ => le_rfl) s.1.1).hash s.1.2.1.2) o)
      (Nat.zero_le _)) B) ()
  rcases x with _ | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.more x) nofun s.1 k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.use (.moment x)) nofun s.1 k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) k.zero_le fun _ _ i => l.trans i))
theorem profile_toForger {Δ : Type} (shift : Δ → Fin 128 → ℝ) :
    (Tamper.Strong.toForger shift).Profile (onBelow Sign.Call.isOra) (fun _ => true) (max · 1) :=
  profile_late Adaptive.Strong.Count.profile_forger
theorem funded_toForger {Δ : Type} (shift : Δ → Fin 128 → ℝ) (g : ℕ) : ∃ Inv φ, Funded (Tamper.Strong.toForger shift)
    (Sum.elim (byMark Sign.Call.isOra 1 66) fun _ => g) (sided (byMark (fun _ => true) 1 0) 1) Inv φ 66 66 :=
  ⟨_, _, funded_late (L := Release.Marks.toForger caps engine) (funded_steps Adaptive.Strong.Count.profile_forger le_rfl le_rfl
    (Release.Marks.forger_shaped caps engine).2) fun _ _ _ v => ⟨v, le_rfl⟩⟩
section
variable {I Q α : Type} {R : Q → Type} {L : Layer I R α Sign.Given (Named (Signer.InReply caps) D.Δ) Sign.Output} {o : Q → Bool}
  {A : I → Prog Q R α} {n : ℕ}
theorem owns_forger (h : Owns L o (sided (Sum.elim (Signer.Call.rate 1 0 67) fun _ => 67) 1) A n) : ((L.comp (toStatic D)).comp
    (Tamper.Strong.toForger D.offset)).Own o (Solver.oracles fun _ => true) A (n + 132) :=
  let ⟨_, _, c⟩ := funded_toForger D.offset 67
  ((h.comp (pays_toStatic D 1 0 66 1 67).funded).comp c).own (by rintro (_ | _) <;> rfl) (by omega)
set_option exponentiation.threshold 600 in
theorem owns_lock (m) (h : Owns L o (sided (Sum.elim (Signer.Call.rate 1 0 144) fun _ => 144) 1) A n) :
    ((L.comp (toLock D)).comp (Centre.reduction (Sign.setup caps engine) m)).Own o (Solver.oracles fun _ => false) A (n + 38) :=
  let ⟨_, c⟩ := Signer.funded_centre caps engine m
  ((h.comp (pays_toLock D).funded).comp c).own (by rintro (_ | _) <;> rfl) (by omega)
end

/-! ## The reductions to the hash and to MSIS -/
variable (S)
theorem pays_collision : Pays (toCollision S F T N) (fun _ => 0) 1 (calls S F T N 1 (2 ^ 14)) 3 0 :=
  have p := Steady.Count.pays_toCollision S F T N
  ⟨p.first, fun x s => by
    unfold calls byMark; split_ifs with hx
    · exact Signer.profile_costs (Steady.Count.profile_toCollision S F T N) hx s
    · exact (p.host x s).mono (by rcases x with (_ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _), p.last⟩
theorem costs_answer {d : ℕ} (test) (x : Call S F T N) (s) : Whole.Costs (fun _ => d) (answer S F T N test x s) (calls S F T N d (16384 * d) x) := by
  rcases x with (x | _) | _
  · refine Whole.costs_ite (fun _ => costs_map (Adaptive.Strong.Count.costs_answer F T N x _)) (costs_map ?_)
    rcases x with z | _ | i | ⟨_, x⟩
    exacts [Adaptive.Strong.Count.costs_answer F T N (.oracle z) _, trivial,
      costs_map (Adaptive.Strong.Count.costs_answer F T N (.corrupt i) _), x.elim]
  · trivial
  · exact Whole.costs_ite (fun _ => trivial) fun _ _ => trivial
theorem pays_toMsis (n) {w : Bytes → ℕ} {e : ℕ} : Pays (toMsis S F T N n) w e (calls S F T N e (16384 * e)) (e * 3) (e * (7 * 1 * n)) :=
  ⟨fun a => costs_add (n := e * 3) (m := 0) (costs_via (w := fun _ => e) (fun _ => planted_costs a _) (costs_of_calls (c := fun _ => true) (n := 3)
    (fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one e).ge)) fun _ _ _ _ _ => trivial, fun x s => costs_map (costs_via (planted_costs s.1) (costs_answer S F T N _ x s.2)),
    fun a s => (Adaptive.Strong.Count.pays_toMsis F T N n).last a _⟩
theorem profile_toMsis (n) : (toMsis S F T N n).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := by
  rintro (((z | _ | _ | _) | _) | _) ⟨a, b, c, κ, g, l⟩ hx <;> try cases hx
  obtain ⟨f, e, w⟩ := Adaptive.Strong.Count.profile_toMsis F T N n (.oracle z) (a, g) rfl
  refine ⟨planted a z, by cases c <;> simp only [toMsis, answer, early, Model.answer, Hop.via_map, Functor.map_map, Sign.Table.via_call,
    if_true, Bool.false_eq_true, if_false] <;> rfl, fun _ => ?_⟩
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
  case inl.expandA => simp only [planted]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Adaptive.After.Strong.Count
