import Refine.MoulinSealedBound.Moves.Filed.Quantum.Statement
import Refine.MoulinSealedBound.Moves.Filed.Proof
import Refine.MoulinSealedBound.Moves.Algorithm.Proof
import MoulinMajority.Sealed.OnBytes.Moves.Vetted.CircuitProof
import MoulinMajority.Sealed.OnBytes.Moves.Algorithm.MoreProof
/-! # The caller keeps the shape of the reduction and of the solvers -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Filed.Quantum
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making MoulinMajority.Sealed.OnBytes.Moves.Making.Shape
open MoulinMajority.Sealed.OnBytes.Shape (nma_tables sign_tables fun_kind)
open MoulinMajority.Sealed.OnBytes.Moves.Making.Filed (Notes Offer opening halting)
open RealKem (reduction solver kit pay_solver solver_first solver_last)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {halts : Bool} {f : α × Notes → β}

theorem front_run (B : Client G α) : (front T K halts f).run B = fun y => opening >>= fun s => f <$> (raised T K B y).serve (Making.Filed.serve halts) s := funext fun i => by
  refine Eq.trans ?_ (show Hop.play ((fun j => (i.2 j).map fun s => (s.1.2.seed, s.1.1.1.2), ·) <$> opening) (fun x s => (offer T K x).serve (Making.Filed.serve halts) s) (fun a s => pure (f (a, s))) B = _ from
    (bind_map_left ..).trans (congrArg _ (funext fun s => by rw [raised, Common.serve_via]; rfl)))
  rw [← MoulinMajority.Sealed.OnBytes.aside_alone (front (G := G) T K halts f).ν (Hop.play ..), MoulinMajority.Sealed.OnBytes.alone, via_play, Hop.via_map]; rfl
theorem front_behind (B : Client G α) : (front T K false Prod.fst).run B = Making.Filed.behind (raised T K B) := front_run B
theorem front_halts (blank : Filing) (B : Client G α) : (front T K true fun y => (y.2.bad.getD blank).claim).run B = claiming (halting blank (raised T K B)) :=
  (front_run B).trans (funext fun y => Eq.symm ((_root_.map_bind ..).trans (congrArg _ (funext fun s => Functor.map_map ..))))
theorem front_reads : (front (G := G) T K halts f).Reads Ask.isOra Threshold.Move.isOracle (fun _ => ()) (fun _ x => Prod.fst <$> (front T K halts f).host x { cx := fun _ => [] }) id := by
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · rcases x with (_ | _ | _ | _) | _ | _ <;> first | rfl | cases u
  · rcases x with (_ | _ | _ | _) | _ | _ <;> first | exact And.intro rfl ⟨le_rfl, fun _ => trivial⟩ | cases u
theorem left_calls {Z : Type} {V : Z → Type} {c : Threshold.Move (onBytes T K G) → Bool} {c' : Z → Bool} {p : Making.Filed.Moving T K G β} :
    ∀ {n}, Law.Calls c p n → Law.Calls (Sum.elim c c') (p.via fun z => (.ask (.inl z) .ret : Prog _ (Two Threshold.Move.Reply V) _)) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun u b m => ih b (u b m)
  | ask x k ih => exact fun u => ⟨u.1, fun r => ih r (u.2 r)⟩
theorem offer_le {c : Threshold.Move (onBytes T K G) → Bool} (x : Ask G) (s : Notes) (w k : ℕ) (u : ¬ x.isOra) (hw : ∀ z, (c (.oracle z)).toNat ≤ w)
    (h₁ : ∀ i run y, 6 * w + (c (.step i run y)).toNat ≤ k) (h₂ : ∀ j, (c (.ideal none j)).toNat ≤ k) : Law.Calls c ((offer T K x).serve (Making.Filed.serve halts) s) k := by
  have tail {x : Offer T K G} {γ} (g : x.Reply → γ) (h : Law.Calls c (Making.Filed.serve halts x s) k) :
      Law.Calls c ((Prog.ask x fun y => .ret (g y) : Prog (Offer T K G) Offer.Reply γ).serve (Making.Filed.serve halts) s) k := Law.calls_map.2 h
  rcases x with (z | f | j | ⟨i, run, x⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
  · exact (u rfl).elim
  · exact (u rfl).elim
  · exact tail _ (Making.Filed.serve_le _ s w k hw (h₂ j))
  · rw [offer]; split
    exacts [tail _ (Making.Filed.serve_le _ s w k hw (le_trans (Nat.le_add_left ..) (h₁ i run x))), trivial]
  · rw [offer]; split
    exacts [tail _ (Making.Filed.serve_le _ s w k hw fun i run b => h₁ i run _), trivial]
  · exact tail _ (Making.Filed.serve_le _ s w k hw fun i run r => le_trans (by omega) (h₁ i run (.inl r)))
theorem front_paced :
    Hop.Paced (front (G := G) T K halts f) Ask.isOra (Sum.elim Threshold.Move.isOracle fun _ => true) (fun _ _ => True) G.n 6 (fun _ => 0) ∧
    Hop.Paced (front (G := G) T K halts f) Ask.isOra (onBelow (!Threshold.Move.isOracle ·)) (fun _ _ => True) G.n 1 fun _ => 0 :=
  ⟨⟨fun _ => Law.spends_of_calls (n := G.n) (Law.calls_map.2 (left_calls (Law.calls_mono (Making.Filed.opening_calls (G := G) (T := T) (K := K) (c := Threshold.Move.isOracle) 0 1 (fun _ => le_rfl) fun _ => le_rfl) (by omega)))) le_rfl fun _ _ _ => trivial,
      fun x (s : Notes) _ u _ => Law.spends_of_calls (n := 6) (left_calls (offer_le x s 1 6 u (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => Nat.zero_le _)) le_rfl fun _ _ _ => trivial,
      fun _ _ _ _ => trivial, fun _ _ v => v⟩,
    ⟨fun _ => Law.spends_of_calls (n := G.n) (Law.calls_map.2 (left_calls (Law.calls_mono (Making.Filed.opening_calls (G := G) (T := T) (K := K) (c := (!Threshold.Move.isOracle ·)) 1 0 (fun _ => le_rfl) fun _ => le_rfl) (by omega)))) le_rfl fun _ _ _ => trivial,
      fun x (s : Notes) _ u _ => Law.spends_of_calls (n := 1) (left_calls (offer_le x s 0 1 u (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl)) le_rfl fun _ _ _ => trivial,
      fun _ _ _ _ => trivial, fun _ _ v => v⟩⟩
theorem small_ask : Small (Ask.isOra (G := G)) Ask.Reply := by
  obtain ⟨b, h⟩ := Moves.Shape.small' (G := G)
  exact ⟨b, fun x u => by rcases x with x | _ | _ <;> first | exact h _ u | cases u⟩
/-- What a layer above needs of the layers below. -/
def Below {I Q γ : Type} {R : Q → Type} (C : Common.Layer (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) β I R γ) (o : Q → Bool) (n : ℕ → ℕ) : Prop :=
  ∃ (D : Type) (data : C.σ → D), ∃ ans c Inv v w g, C.Reads Threshold.Move.isOracle o data ans c ∧ c 1 = 3 ∧
    Hop.Paced C Threshold.Move.isOracle (Sum.elim o fun _ => true) Inv v w g ∧ (∀ N, v + w * N + g N ≤ n N) ∧ Uniform C.ν kinds
section
variable {I Q γ : Type} {R : Q → Type} {C : Common.Layer (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) β I R γ} {o : Q → Bool} {n : ℕ → ℕ}
theorem below_under (tests : Bool) (h : Below C o n) : Below (under T K tests C) o n := by
  cases tests; · exact h
  obtain ⟨D, data, ans, c, Inv, v, w, g, r, e, p, l, u⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, Made.reads_comp Vetted.vet_reads r, e, Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (Vetted.vet_paced (α := β) (T := T) (K := K)).1 Vetted.vet_paced.2 p,
    fun N => by simpa using l N, ⟨fun | .inl z => z.elim | .inr z => u.1 z, fun | .inl z => z.elim | .inr z => u.2 z⟩⟩
theorem under_run (tests : Bool) (A) : (under T K tests C).run A = C.run (tested T K tests A) := by
  cases tests; exacts [rfl, Hop.composes ..]
theorem grows (h : Below C o n) (sm : Small o R) {F} (e : ∀ B, F B = C.run ((front T K halts f).run B)) : ∃ (D : Type) (data : _ → D), ∃ ans,
    Growing ((front T K halts f).comp C) Ask.isOra o F data (fun _ _ => True) ans kinds 3 (fun N => n (N + G.n) + 3 * (6 * N + G.n)) 6 := by
  obtain ⟨D, data, ans, c, Inv, v, w, g, r, e', p, l, u⟩ := h
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (front_paced (T := T) (K := K) (halts := halts) (f := f)).1 front_paced.2 p
  rw [show F = ((front T K halts f).comp C).run from funext fun B => (e B).trans (Hop.composes ..).symm, ← e']
  have rr := Made.reads_comp (front_reads (T := T) (K := K) (halts := halts) (f := f)) r
  refine ⟨_, _, _, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds c _ 6 rr
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun N => ?_).1 _ _ _ top fun _ _ _ => trivial)
    ⟨fun | .inl z => z.elim | .inr z => u.1 z, fun | .inl z => z.elim | .inr z => u.2 z⟩ small_ask sm (.inl (by show 2 * c 1 ≤ 6; omega))⟩
  have := l (N + G.n)
  rw [e', show max 1 3 = 3 from rfl, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.one_mul, Nat.add_comm G.n N]
  rw [Nat.mul_add] at this; rw [Nat.add_mul, Nat.mul_comm G.n w, Nat.add_zero (N + G.n)]; omega
end
theorem chain (pick : Pick G β) (ok : G.Ok) {I' Q' γ S : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' γ} {o' F} {data : L.σ → S} {fits} (h : KeyOnly.Shape L o' F data fits) :
    Below ((relay T K G β).comp ((reduction K (wire G) fun a d => lastBy pick a d).comp L)) o' (Making.calls G) := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, -⟩ := h
  have low : Hop.Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (K := K) (W := (wire G)) pick ok).1 (paced pick ok).2 low
  have rm := Made.reads_comp (RealKem.reads (K := K) (W := (wire G)) fun a d => lastBy pick a d) r
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := β) (T := T) (K := K)).1 relay_paced.2 mid
  refine ⟨_, _, _, _, _, _, _, _, Made.reads_comp (relay_reads (α := β) (T := T) (K := K)) rm, rfl, all, fun N => le_of_eq ?_, fun z => ?_, fun z => ?_⟩
  · simp only [Making.calls, stride, max_self]; ring
  · rcases z with z | (z | z) | z
    exacts [flat_side (α := β) (T := T) (K := K) z, flat_cell z, flat_extra z, u.1 z]
  · rcases z with z | (z | z) | z
    exacts [side_kind (α := β) (T := T) (K := K) z, up (cell_kind z), extra_kind z, up (List.mem_append_left _ (u.2 z))]
theorem solving (ok : G.Ok) (named) (win : Goal (layered (wire G)) β) (m) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    Below (attacking T K named win m) (fun _ => false) (solverCalls G) := by
  have r : (solver K named (wire G) win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (ManyKeys.toMany (kit K G m)).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (ManyKeys.toMany (kit K G m)).host x (0, []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own : Hop.Paced (solver K named (wire G) win) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) (fun _ => RealKem.Fit) 0 (16 * G.n + 4200) fun _ => 5 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price MoulinMajority.Sealed.OnBytes.rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => MoulinMajority.Sealed.OnBytes.Pay.calls (P := fun _ => True) (.map _
        (((MoulinMajority.Sealed.OnBytes.Pay.ofCalls (k := 1) (w := fun _ => 1) (few a _) fun _ => le_rfl).up (Nat.mul_one _).le).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
      fun _ _ v => v⟩
  have sent : Hop.Paced (solver K named (wire G) win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => RealKem.Fit) 0 (16 * G.n + 8192) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price MoulinMajority.Sealed.OnBytes.rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have st := ManyKeys.many_steps (kit K G m)
  have low : Hop.Paced (ManyKeys.toMany (kit K G m)) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (ManyKeys.many_profile _) own sent low
  have rm := Made.reads_comp r r'
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := β) (T := T) (K := K)).1 relay_paced.2 mid
  refine ⟨_, _, _, _, _, _, _, _, Made.reads_comp (relay_reads (α := β) (T := T) (K := K)) rm, rfl, all, fun N => ?_, fun z => ?_, fun z => ?_⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm G.n, Nat.add_mul]; omega
  · rcases z with z | (((z | z) | z) | z) | z
    exacts [flat_side (α := β) (T := T) (K := K) z, KeyOnly.flat_ora.1 z, flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with z | (((z | z) | z) | z) | z
    exacts [side_kind (α := β) (T := T) (K := K) z, up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (point_kind z), more_kind z, own_kind z, z.elim]
variable {B : Quantum.Attacker (Party G → Option (Dig × Dig)) (Ask G) Ask.Reply α} {q d h N : ℕ}
theorem solved (tests) {named} {win : Goal (layered (wire G)) β} {m} (ok : G.Ok) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) (s : Common.Sends Ask.isOra B.shadow N) (c : B.Caps Ask.isOra 1 q d h) :
    Solved T K tests (front T K halts f) named win m B q d (solverCalls G (N + G.n) + 3 * (6 * N + G.n) + 3 * h)
      (RealKem.advantage K (wire G) named win m ((relay T K G β).run (tested T K tests ((front T K halts f).run B.shadow)))) := by
  obtain ⟨D, data, ans, r⟩ := grows (halts := halts) (f := f) (below_under tests (solving (T := T) (K := K) ok named win m few)) ⟨0, fun _ h => nomatch h⟩
    (F := fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire G) win).run ((relay T K G β).run (tested T K tests ((front T K halts f).run A)))))
    fun A => ((Hop.composes ..).symm.trans (Hop.composes ..).symm).trans (under_run tests _).symm
  obtain ⟨V, f', g, code, side, e⟩ := ((r.2.2.2.2.2.2 B q d h N s).1 c).2
  refine ⟨⟨V, f', g, code, side, fun b => ⟨e b, ?_⟩⟩, fun V _ _ code side inj b => ⟨Further.each_code r s c V code side inj b, ?_⟩⟩
  · have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
    unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
    exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
  · have t := fun i σ hh t => (Further.each_code r s c V code side inj b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
    unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
    exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
theorem circuit (tests) (pick : Pick G β) (ok : G.Ok) {I' γ S : Type} {L : Common.Layer Unit (Move.Reply (G := G)) Win I' (fun _ : Bytes => Common.Out) γ} {F} {data : L.σ → S} {fits}
    (sh : KeyOnly.Shape L (fun _ => true) F data fits) (s : Common.Sends Ask.isOra B.shadow N) (c : B.Caps Ask.isOra 1 q d h) {P} :
    let A := F ((reduction K (wire G) fun a d => lastBy pick a d).run ((relay T K G β).run (tested T K tests ((front T K halts f).run B.shadow))))
    (∀ C, (∀ i, Quantum.SameOnTables (fun _ => true) (A i) (C i)) → P C) →
    Circuit ((front T K halts f).comp (under T K tests ((relay T K G β).comp ((reduction K (wire G) fun a d => lastBy pick a d).comp L)))) B q d (Making.calls G (N + G.n) + 3 * (6 * N + G.n) + 3 * h) A P := by
  intro A hP
  obtain ⟨D, data, g⟩ := grows (halts := halts) (f := f) (below_under tests (chain (T := T) (K := K) pick ok sh)) (Hop.small_const _)
    (F := fun A => F ((reduction K (wire G) fun a d => lastBy pick a d).run ((relay T K G β).run (tested T K tests ((front T K halts f).run A)))))
    fun A => (((sh.1 _).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (under_run tests _).symm
  exact circuit_of g s c hP
theorem forges (tests) {f : α × Notes → Claim} {M S x} (ok : G.Ok) (s : Common.Sends Ask.isOra B.shadow M) (c : B.Caps Ask.isOra 1 q d h)
    (u : let h' := h + (6 * M + G.n); let M' := M + G.n; let m := M' + G.n; let N := moves m + 2; let v := (Gains.quantum q d h').under (· + 2) (4 * M' + G.n); let c := own G m
      let A := (relay T K G _).run (tested T K tests ((front T K halts f).run B.shadow))
      Near x (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run A)) + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) +
        (checkError G + G.maxKeys / 2 ^ 146)) (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) forgedHere m S A + byteTerm K G (.quantum q d h') M')) :
    Forges T K tests (front T K halts f) B q d h M S x :=
  ⟨_, fun named => RealKem.advantage K (wire G) named forgedHere (2 ^ 8 * S) ((relay T K G _).run (tested T K tests ((front T K halts f).run B.shadow))), fun κ =>
    ⟨circuit tests (passedOn G) ok (KeyOnly.shapesL G κ false).1 s c fun _ => nma_tables,
      circuit tests (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 s c fun _ e => (LightSimulator.sameAdvantage G κ _ ok).symm.trans (nma_tables e)⟩,
    fun _ => solved tests ok (fun a g => ((Making.Shape.solvers G T K ok).2.1 a g).2) s c, u⟩
theorem finds (tests) {f : α × Notes → Guess G} {M S x pre} (ok : G.Ok) (s : Common.Sends Ask.isOra B.shadow M) (c : B.Caps Ask.isOra 1 q d h)
    (u : let h' := h + (6 * M + G.n); let M' := M + G.n; let m := M' + G.n; let N := moves m + 2; let v := (Gains.quantum q d h').under (· + 2) (4 * M' + G.n); let c := own G m
      let A := (relay T K G _).run (tested T K tests ((front T K halts f).run B.shadow))
      Near x (loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
        (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S A + byteTerm K G (.quantum q d h') M')) :
    Finds T K tests (front T K halts f) pre B q d h M S x := by
  have same (κ B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  exact ⟨_, fun named => RealKem.advantage K (wire G) named (RealKem.exposed (wire G)) (2 ^ 8 * S) ((relay T K G _).run (tested T K tests ((front T K halts f).run B.shadow))), fun κ =>
    ⟨circuit tests (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 s c fun _ e => congrArg (· + _) (sign_tables e),
      circuit tests (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 s c fun _ e => congrArg (· + _) ((sign_tables (same κ _)).symm.trans (sign_tables e))⟩,
    fun _ => solved tests ok (Making.Shape.solvers G T K ok).2.2 s c, u⟩
theorem uniform {I Q γ : Type} {R : Q → Type} {C : Common.Layer (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) β I R γ} {o : Q → Bool} {n : ℕ → ℕ} (tests) (h : Below C o n) :
    Uniform ((front T K halts f).comp (under T K tests C)).ν kinds := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, u⟩ := below_under tests h
  exact ⟨fun | .inl z => z.elim | .inr z => u.1 z, fun | .inl z => z.elim | .inr z => u.2 z⟩
theorem front_sends : Hop.Sending (front (G := G) T K halts f) Ask.isOra Threshold.Move.isOracle fun N => N + G.n :=
  (Hop.paced_counts _ _ _ _ _ _ Unit _ _ _ _ _ _ _ _ _ (fun N => N + G.n) fun N => by simp [Nat.add_comm]).2 id
    (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (front_reads (T := T) (K := K) (halts := halts) (f := f))).1 front_paced.2
theorem shaped : Shaped := fun G T K α halts tests ok => by
  refine ⟨fun β f => ⟨fun _ _ => rfl, fun _ _ => rfl, fun named win m => ⟨fun few => uniform tests (solving ok named win m few), fun B M s => ?_⟩⟩, fun κ =>
    ⟨fun f => ⟨uniform tests (chain (passedOn G) ok (KeyOnly.shapesL G κ false).1), uniform tests (chain (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2)⟩,
      fun f => ⟨uniform tests (chain (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2),
        uniform tests (chain (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2)⟩⟩⟩
  rw [show ((front T K halts f).comp (under T K tests (attacking T K named win m))).run B = (attacking T K named win m).run (tested T K tests ((front T K halts f).run B)) from (Hop.composes ..).trans (under_run tests _)]
  refine Further.sending G T K β named win m ok _ _ ?_
  have u := front_sends (T := T) (K := K) (halts := halts) (f := f) B M s
  cases tests; · exact u
  exact (Hop.paced_counts _ _ _ _ _ _ Unit _ _ _ _ _ _ _ _ _ (fun N => N) fun N => by simp).2 _
    (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Vetted.vet_reads (G := G) (T := T) (K := K) (α := β))).1 Vetted.vet_paced.2 _ _ u
theorem bounded : Bounded := fun G T K r blank n d h M S hT co pos fi => by
  intro fit halts e
  have ok := hT.laid.ok
  have dv := derives G T K r blank (.quantum n d (h + (6 * M + G.n))) (M + G.n) hT pos
  have ap {α} (B) (u : fit (α := α) B) := applies G T K α blank n d h M S B u.1 u.2.1 u.2.2
  have halt {α} (B) (u : fit (α := α) B) : Forges T K true halts B n d h M S (attain T K forgedHereFree (claiming (halting blank (raised T K B.shadow)))) := by
    have k := (Making.Filed.claiming_keeps G T K _ 0 _ _ (.quantum n d (h + (6 * M + G.n)))).2 (ap B u).2.2.2
    exact forges true ok u.2.1 u.1 (by rw [front_halts]; exact Vetted.unforgeable_here_by G T K n d _ _ S _ hT.kem hT.even co fi (k.2.1 (ap B u).2.1) (k.2.2 (ap B u).2.2.1) k.1)
  refine ⟨fun B u => ⟨_, _, _, (dv.1 _ ⟨(ap B u).2.1, (ap B u).2.2.2.1⟩).2, forges true ok u.2.1 u.1 ?_, halt B u, forges false ok u.2.1 u.1 ?_⟩,
    fun B pre u => ⟨_, _, _, dv.2 _ ⟨(ap B u).2.1, (ap B u).2.2.2.1⟩, finds true ok u.2.1 u.1 ?_, halt B u, finds false ok u.2.1 u.1 ?_⟩⟩ <;> rw [front_behind]
  · exact Vetted.unforgeable_here_by G T K n d _ _ S _ hT.kem hT.even co fi (ap B u).1.1 (ap B u).1.2.1 (ap B u).1.2.2
  · exact Making.unforgeable_here_by G T K n d _ _ S _ hT.kem hT.even co fi (ap B u).1.1 (ap B u).1.2.1 (ap B u).1.2.2
  · exact Vetted.secret_by G T K n d _ _ S pre _ hT.kem hT.even co fi (ap B u).1.1 (ap B u).1.2.1 (ap B u).1.2.2
  · exact Making.secret_by G T K n d _ _ S pre _ hT.kem hT.even co fi (ap B u).1.1 (ap B u).1.2.1 (ap B u).1.2.2
end Refine.MoulinSealedBound.Moves.Filed.Quantum
