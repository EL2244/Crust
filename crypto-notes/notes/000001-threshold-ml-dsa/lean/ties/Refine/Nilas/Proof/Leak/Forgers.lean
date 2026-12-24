import Refine.Nilas.Proof.Leak.Top
import Refine.Nilas.Proof.Stock.Outer
import Refine.Nilas.Proof.Stock.Top
import Refine.Nilas.Proof.Game.Ready
/-! # The forgers of identity keys in the game with leaks -/
noncomputable section
namespace Refine.Nilas.Leaky
open Common Common.Hop Fips204 Fips204.Derived Nilas.Layers Nilas.Plan
open _root_.Nilas (Bounded byOracle perMove)
open _root_.Nilas.Leak (refusing eufLayerL eufFirstL toEuf_eqL playingL playing_runL point_playingL point_viaL oracle_point)
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few fewQ forger mainTerms

/-! ## The model's forger -/
section Model
variable {P : Nilas.Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.Sig] {qI : ℕ} (hI : Bounded I qI) (n p : ℕ)
omit [Inhabited I.Sig] in
theorem refusing_inl (a x) (g : Nilas.Leak.Seen P I) :
    refusing P I p a (.inl x) g = (fun r => (r.1, r.2, g.2)) <$> eufHost P I p a x g.1 := by
  cases x with
  | corrupt q => unfold refusing eufHost; dsimp only; split <;> rfl
  | _ => rfl
theorem only_toEufL (B : Nilas.Leak.Adversary P I) (pk) : Only signsPure (PureForm ·.1) (Nilas.Leak.toEuf P I n p B pk) := by
  let ok : (Bytes ⊕ Bytes) ⊕ Nilas.Point I.PK P.b → Prop := Sum.elim signsPure fun _ => True
  have hash {α : Type} (t : Common.P α) : Only ok (fun _ => True) (t.via fun y => call (R := Nilas.Layers.Below P I) (.inl (.inl y))) :=
    (Only.any (ok := fun _ => True) (fun _ => trivial) t).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  have by' (keys x) (h : asksPure x) : Only ok (fun _ => True) (byOracle P I p keys x) := by
    rcases x with x | ⟨q, m⟩
    · cases x <;> exact ⟨trivial, fun _ => trivial⟩
    · unfold byOracle; dsimp only; split
      · exact ⟨h, fun _ => trivial⟩
      · split
        exacts [hash _, trivial]
  rw [toEuf_eqL, eufLayerL, playing_runL]
  refine Only.bind (P := fun r : (Bytes × I.Sig) × _ => PureForm r.1.1)
    (Only.serve (ok := ok) (P := fun r : Bytes × I.Sig => PureForm r.1) ?_ ?_ _) fun _ h => h
  · refine Only.bind (P := fun _ => True) (fun a => (Only.each fun _ => hash _).bind fun _ _ => trivial) fun y _ => ?_
    refine ((Only.any (ok := fun _ => True) (fun _ => trivial) _).serve (fun x g _ => ?_) _).bind fun r _ =>
      ⟨trivial, fun h => ⟨_, _, by decide, rfl⟩⟩
    refine Only.via (ok := asksPure) ?_ (by' _)
    rcases x with x | ℓ
    swap; · trivial
    rw [refusing_inl]
    refine Only.bind (P := fun _ => True) ?_ fun _ _ => trivial
    cases x with
    | corrupt q =>
      unfold eufHost; dsimp only; split
      exacts [trivial, only_host ..]
    | _ => exact only_host y.2.1.2.1 _ g.1
  · rintro (x | z) T h
    · exact ⟨h, fun _ => trivial⟩
    · unfold keeps; dsimp only; split
      exacts [trivial, fun _ => trivial]
theorem euf_pointL (x s) : (eufLayerL P I n p).host (.inl (.point x)) s = (·, s) <$> byOracle P I p [] (.inl x) :=
  point_playingL _ _ _ (f := fun x => byOracle P I p [] (.inl x))
    (fun k x g => by refine (point_viaL _ k.2.1 x g).trans ?_; cases x <;> rfl) x s
theorem profile_eufL : (eufLayerL P I n p).Profile Nilas.Leak.Call.isOracle Sum.isLeft (max · 1) := by
  intro x s hx
  obtain ⟨x, rfl⟩ := oracle_point hx
  refine ⟨_, euf_pointL n p x s, fun k => ?_⟩
  cases x with
  | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
  | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
variable {c : Bytes ⊕ Bytes → Bool} {kH kS : ℕ} (hH : ∀ y, (c (.inl y)).toNat ≤ kH) (hS : ∀ m, (c (.inr m)).toNat ≤ kS)
include hI hH
omit [Inhabited I.Sig] in
theorem calls_startL (pk) : (eufFirstL P I n p pk).Calls (onBelow c) (n * (kH * qI)) :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => calls_hash hH hI.1)
    (fun _ => trivial) le_rfl
include hS
omit [Inhabited I.Sig] in
theorem calls_moveL (a keys) {x : Nilas.Leak.Call P I} (hx : ¬ x.isOracle) (g) :
    ((refusing P I p a x g).via (byOracle P I p keys)).Calls (onBelow c) (kH * (P.T + 5 + qI) + kS) := by
  rcases x with x | ℓ
  · rw [refusing_inl, Common.via_map]; exact (calls_move hI p hH hS a keys hx g.1).map
  · trivial
theorem calls_toEufL {B : Nilas.Leak.Adversary P I} {q qS : ℕ} (h1 : ∀ i, (B i).Calls Nilas.Leak.Call.isOracle q)
    (h2 : ∀ i, (B i).Calls (fun x => !x.isOracle) qS) (pk) :
    (Nilas.Leak.toEuf P I n p B pk).Calls c (n * (kH * qI) + (kH * q + (kH * (P.T + 5 + qI) + kS) * qS)) := by
  rw [toEuf_eqL]
  refine Code.calls_aside _ ((calls_startL hI n p hH pk).bind fun y => Prog.Calls.bind_le (b := 0)
    (Prog.Calls.serve_two (fun x s => ?_) (h1 _) (h2 _) _) (fun r => ⟨le_rfl, fun _ => trivial⟩) le_rfl)
  split
  · next hx =>
    obtain ⟨x, rfl⟩ := oracle_point hx
    rw [euf_pointL]; exact (calls_point p hH _ _).map
  · next hx => exact (calls_moveL hI p hH hS _ _ hx _).map
theorem own_toEufL {B : Nilas.Leak.Adversary P I} {qS : ℕ} (h2 : ∀ i, (B i).Calls (fun x => !x.isOracle) qS) :
    (eufLayerL P I n p).Own Nilas.Leak.Call.isOracle (onBelow c) B (n * (kH * qI) + (kH * (P.T + 5 + qI) + kS) * qS) := by
  refine (Hop.owns _ _ _ _ _ _ _ _ (eufLayerL P I n p) _ _ B qS fun i => (h2 i).law).2.1
    (fun _ m => (kH * (P.T + 5 + qI) + kS) * m) _ ⟨fun pk => ?_, fun x s m hx => ?_, fun a s m => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact Law.spends_of_calls (calls_startL hI n p hH pk).law (by omega) fun _ _ h => by omega
  · exact Law.spends_of_calls (calls_moveL hI p hH hS _ _ hx _).map.law (Nat.le_mul_of_pos_right _ m.succ_pos)
      fun _ _ h => by rw [Nat.mul_succ, Nat.add_sub_cancel] at h; exact h
end Model

variable {Y : Setting} {qI : ℕ} (hI : Bounded Y.I qI) (n p : ℕ) {G : Stream} {Λ : Layout}
include hI
theorem solves_underL {J Q α : Type} {R : Q → Type} [Nonempty α] {o : Q → Bool} (sm : Hop.Small o R)
    (r : (x : Bytes ⊕ Bytes) → Prog Q R (Two (fun _ => Out) (fun _ => Option Bytes) x)) (key : J → Bytes) (out : Bytes × Bytes → α)
    {F : Nilas.Leak.Adversary Y.P Y.I → J → Prog Q R α} (hF : ∀ B i, F B i = out <$> (Nilas.Leak.toEuf Y.P Y.I n p B (key i)).via r)
    (route : (x : Nilas.Point Bytes Y.P.b) → Prog (Q ⊕ Nilas.Point Bytes Y.P.b) (Two R Nilas.Point.Ans) x.Ans)
    (hr : ∀ x, (byOracle Y.P Y.I p [] (.inl x)).via (under r) = route x) {k w : ℕ} (c : ℕ → ℕ) (hc : c 1 = k)
    (hw : ∀ x j, Weigh o j (route x) (c j))
    (calls : ∀ x, (under (V := Nilas.Point.Ans (IK := Bytes) (b := Y.P.b)) r x).Calls (Sum.elim o fun _ => true)
      (k * (Sum.elim Sum.isLeft (fun _ => true) x).toNat)) (le : k * perMove Y.P n qI ≤ w) :
    Nilas.Leak.Solves Y.P Y.I Nilas.Point.law o F (fun _ : Unit => True) (fun _ => route) k w (2 * k) := by
  have one (keys x) : (byOracle Y.P Y.I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle Y.P Y.I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (s : Bytes × (Rho × Mat) × List (Bytes × Kept)) (x) (g : Nilas.Leak.Seen Y.P Y.I) :
      ((refusing Y.P Y.I p s.2.1 (.inl (.point x)) g).via (byOracle Y.P Y.I p s.2.2)).via (under r) = (·, g) <$> route x := by
    rw [← hr, ← Common.via_map]
    refine congrArg _ ((point_viaL _ s.2.1 x g).trans ?_); cases x <;> rfl
  let L := playingL (fun i => (eufFirstL Y.P Y.I n p (key i)).via (under r))
    (fun s x g => ((refusing Y.P Y.I p s.2.1 x g).via (byOracle Y.P Y.I p s.2.2)).via (under r))
    fun s o => out <$> (eufEnd Y.P Y.I s o).via (under r)
  have run (B) : F B = L.run B := funext fun i => by
    rw [hF, toEuf_eqL, eufLayerL, playing_runL, playing_runL, aside_via, aside, aside, Functor.map_map, Common.via_bind]
    simp only [Common.via_bind, Common.via_serve, ← _root_.map_bind, Common.serve_map, Functor.map_map]
  refine Nilas.Leak.pinnedL L (fun _ => ()) (point_playingL _ _ _ hp) (Shaped.reduction (c := c) (adds := False)
    (Nilas.Leak.shaped_playingL _ _ _ (f := route) hp hw (fun a => ?_) (fun s x g hx => ?_) (fun s z => ?_) False.elim) run hc
    ⟨uniform_point, kinds_point⟩ Nilas.Leak.small_movesL sm (.inl le_rfl))
  · refine (Prog.Calls.via calls ?_).mono le
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ =>
      Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1) (fun _ => trivial) (by unfold perMove; nlinarith)
  · refine (Prog.Calls.via calls ?_).mono le
    rcases x with x | ℓ
    · cases x with
      | corrupt q =>
        unfold refusing
        dsimp only
        split
        · trivial
        · exact Nilas.Leak.calls_answeredL (one _) (two _) s.2.1 hx g n
      | _ => exact Nilas.Leak.calls_answeredL (one _) (two _) s.2.1 hx g n
    · trivial
  · refine ((Prog.Calls.via calls (m := perMove Y.P n qI) ?_).mono le).map.law
    exact ⟨by unfold perMove; simp; omega, fun _ => trivial⟩
theorem around_gather {I' Q α' T Z : Type} {R : Q → Type} {V : Z → Type} [Nonempty α'] {ν : (z : Z) → PMF (V z)} {o' : Q → Bool}
    {F : Nilas.Adversary Y.P Y.I → I' → Prog Q R α'} {fits : T → Prop} {route k w} (h : Ready.Prepared ν o' F fits route k w) :
    Nilas.Leak.SolvesAround Y.P Y.I ν o' F fits route qI k w (2 * k) :=
  let ⟨σ, first, host, last, data, _, pin, hk, s, hF, hc, u, sm⟩ := h
  Nilas.Leak.solves_gather hI ⟨σ, Z, V, ν, first, host, last⟩ data pin hk s hF hc u sm (.inl le_rfl)

/-- Each forger is a forger of the model's scheme, read through the layout. -/
def inner (n p : ℕ) : Bool → Nilas.Leak.Adversary Y.P Y.I → Y.I.Forger (Bytes × Bytes)
  | false, B => Nilas.Leak.toEuf Y.P Y.I n p B
  | true, B => Nilas.toEuf Y.P Y.I n p (Nilas.Leak.gather Y.P Y.I B)
omit hI in
theorem forger_eq (whole B) : forger Λ n p whole B = around Λ (inner (Y := Y) n p whole B) := by cases whole <;> rfl
variable {B : Nilas.Leak.Adversary Y.P Y.I} {qS U w : ℕ} (m : Nilas.Leak.Moves Y.P Y.I B qS U w)
include m
theorem calls_inner (whole) {q} (hq : ∀ i, (B i).Calls Nilas.Leak.Call.isOracle q) (pk) :
    (inner n p whole B pk).Calls (·.isLeft) (Nilas.calls Y.P n (q + Nilas.Leak.extra Y.P qS qI) qS w qI) ∧
      (inner n p whole B pk).Calls (·.isRight) qS := by
  have := own_ge (Y := Y) (qI := qI) n qS w
  cases whole
  · exact ⟨(calls_toEufL hI n p (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) hq (fun i => (m i).1) pk).mono (by
        unfold Nilas.calls; unfold Nilas.own at this; omega),
      (calls_toEufL hI n p (kH := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl) hq (fun i => (m i).1) pk).mono (by simp)⟩
  · obtain ⟨m', c, -⟩ := (Nilas.Leak.gathers_all Y.P Y.I n B).2.2.2 qS U w qI hI m
    exact ⟨(calls_toEuf hI n p (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) (c q hq) (fun i => (m' i).1) pk).mono (by
        unfold Nilas.calls; unfold Nilas.own at this; omega),
      (calls_toEuf hI n p (kH := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl) (c q hq) (fun i => (m' i).1) pk).mono (by simp)⟩
theorem root_inner (whole) {q d h} (hv : (Rules.quantum q d h).Bounds Nilas.Leak.Call.isOracle B) :
    √(againstStandard G ml65 (around Λ (inner n p whole B))) ≤ √(againstIdeal G (around Λ (inner n p whole B)) +
      Fips204.inner G Mldsa.used q d (h + (Nilas.Leak.extra Y.P qS qI + Nilas.own Y.P n qS w qI)) qS) + Fips204.outer q d qS := by
  cases whole
  · have own := (Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ qS fun i => (m i).1.law).2.2 _ _
      ((own_ge n qS w qI).trans (Nat.le_add_left _ (Nilas.Leak.extra Y.P qS qI)))
      (own_toEufL hI n p (c := Sum.isLeft) (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) fun i => (m i).1)
    have pass := Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_eufL (P := Y.P) (I := Y.I) n p)
    have g' := pass.1 ⟨(([], (0, 0), []), ⟨[], [], fun _ => none, 0, []⟩, [])⟩ _ _ _ own hv.1
    have s := pass.2.1 B qS (by
      simpa using own_toEufL hI n p (c := fun x => !x.isLeft) (kH := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl) fun i => (m i).1)
    rw [← toEuf_eqL] at g' s
    refine Code.root_le (gains_around g') (sends_around s) ?_ ?_ ?_ <;> funext k μ <;>
      simp only [Gains.under, Rules.quantum, Gains.quantum, id, max_self] <;> push_cast <;> ring_nf
  · obtain ⟨m', -, b⟩ := (Nilas.Leak.gathers_all Y.P Y.I n B).2.2.2 qS U w qI hI m
    have own := (Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ qS fun i => (m' i).1.law).2.2 _ _ (own_ge n qS w qI)
      (own_toEuf hI n p (c := Sum.isLeft) (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) fun i => (m' i).1)
    have g' := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_euf (P := Y.P) (I := Y.I) n p)).1
      ⟨(([], (0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩ _ _ _ own (b _ hv).1
    rw [← Nilas.Layers.toEuf_eq] at g'
    refine Code.root_le (gains_around g') (sends_around (sends hI n p fun i => (m' i).1)) ?_ ?_ ?_ <;> funext k μ <;>
      simp only [Gains.under, Rules.under, Rules.quantum, Gains.quantum, id, max_self] <;> push_cast <;> ring_nf
omit hI m

theorem forgers : Forgers := fun Y G Λ n p qI hI => by
  have : Nonempty Sig := ⟨⟨[], 0, fun _ => false⟩⟩
  refine ⟨fun whole mat qS U w => ⟨fun A s => ?_, fun A q hA hq => ?_, fun A q d h caps hA => ?_⟩, ?_, ?_,
    around_gather hI (Ready.around_forgers hI Λ G p).1, around_gather hI (Ready.around_forgers hI Λ G p).2⟩
  · dsimp only
    rw [forger_eq]
    refine outer_of fun pk => Only.via (ok := signsPure) ?_ (by
      rintro (y | m) h
      exacts [⟨trivial, fun _ => trivial⟩, ⟨h, fun _ => trivial⟩])
    cases whole
    exacts [only_toEufL (P := Y.P) (I := Y.I) n p _ pk, only_toEuf (P := Y.P) (I := Y.I) n p _ pk]
  · simp only [forger_eq]
    have c := calls_inner hI n p (moves_toLeak mat hA) whole fun i => calls_toLeak calls_oracle mat (hq i)
    have calls (pk) := And.intro (calls_around (Λ := Λ) (fun _ _ => rfl) (fun pk => (c pk).1) pk)
      (calls_around (Λ := Λ) (fun _ _ => rfl) (fun pk => (c pk).2) pk)
    refine ⟨calls, fun hN hS => ?_⟩
    rw [standardIsReal]
    have b := (Fips204.derivedBack false false G Mldsa.used _ _ (fun pk => around Λ (inner n p whole (toLeak mat A)) pk.1) (by decide)
      (by decide) (by decide) fun pk => calls pk.1).1
    exact b.trans ((add_le_add_right (loss_le (G := G) hN hS) _).trans_eq (add_assoc ..).symm)
  · simp only [forger_eq]
    exact root_inner hI n p (moves_toLeak mat hA) whole (bounds_toLeak mat _ _ ((Hop.rulesMeet _ _ _ _ _).2 A q d h caps))
  · refine solves_underL hI n p (small_of_kinds [Long] (fun _ h => List.mem_singleton.1 h ▸ inferInstance)
      fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h) _ id id (fun B i => (id_map _).symm) _
      (fun x => by cases x <;> rfl) (max · 1) rfl (fun x j => ?_) ?_ (one_mul _).le
    · cases x with
      | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · rintro ((y | m) | z) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · refine solves_underL hI n p (small_of_kinds [Out, Tail] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, nofun⟩)
      fun | .inl (.inl _), _ => .head _ | .inl (.inr _), _ => .tail _ (.head _) | .inr _, h => nomatch h) _ (fun k => (pkOf false k).1)
      (fun r => (r.1, decodeSig r.2)) (fun B i => (congrFun (toIdeal_eq ..) i).trans (congrArg _ (Common.via_via ..))) _
      (fun x => by cases x <;> rfl) (fun j => max (2 * j) 1) rfl (fun x j => ?_) ?_ le_rfl
    · cases x with
      | h y => exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · rintro ((y | m) | z)
      exacts [⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩]
end Refine.Nilas.Leaky
