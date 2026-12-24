import Graupel.Moves.Quantum.Proof.SolvePlayers
/-! # Across resharing with calls in superposition: the reduction to the hash with looks -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Solve
open Classical Function Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_ite costs_elim costs_via costs_serve)
variable {E : Evaluator} {L : Line} {kem : Kem} {Q α β : Type} {R : Q → Type} (F : Prims E L kem.CT)

/-! ## Real keys read the log for records alone -/
/-- The means on real keys, and the stores with the records alone in the log. -/
abbrev keyed : Means L kem (Two R fun z : Key × PrfIn kem.CT => z.2.Ans) :=
  means (fun k x => call (Sum.inr (k, x))) fun _ _ k x => call (Sum.inr (k, x))
def erased (v : Vault L kem) : Vault L kem := { v with log := v.log.filter fun | .recorded _ => true | _ => false }
abbrev erase (r : α × Vault L kem) : α × Vault L kem := (r.1, erased r.2)
theorem erased_twice (v : Vault L kem) : erased (erased v) = erased v := by simp [erased]
theorem records_erased (v : Vault L kem) : records (E := E) (erased v).log = records v.log := by
  unfold erased records; dsimp only
  induction v.log with
  | nil => rfl
  | cons e l ih => cases e <;> simp [ih]
theorem erase_ask (v : Vault L kem) (k x) : erase <$> v.ask (keyed (R := R)) k x = (·, erased v) <$> call (Sum.inr (k, x)) := by
  unfold Vault.ask; cases v.shown k x <;> rfl
theorem erase_supply (s ek x) (v : Vault L kem) :
    erase <$> supply (keyed (R := R)) s ek x v = erase <$> supply keyed s ek x (erased v) := by
  have read (v : Vault L kem) (u k x) : erase <$> supply (keyed (R := R)) s ek (.prf u k x) v = (·, erased v) <$> call (Sum.inr (k, x)) := by
    simp only [supply, Vault.read, Vault.ask]
    split
    · split_ifs <;> first | rfl | (cases Vault.shown _ k x <;> rfl)
    · cases v.shown k x <;> rfl
  rcases x with ⟨u, k, x⟩ | _ | _
  · rw [read, read, erased_twice]
  all_goals exact congrArg (fun w => Prog.ret (_, w)) (erased_twice v).symm
theorem erased_after (v v' : Vault L kem) (s g x) : erased (v.after v' s g x) = erased ((erased v).after (erased v') s g x) := by
  cases x <;> simp only [Vault.after]
  case link => dsimp only [erased]; split <;> simp
  all_goals simp [erased, Vault.note]
  rfl
theorem erase_stores (x) (v : Vault L kem) : erase <$> stores F (keyed (R := R)) x v = erase <$> stores F keyed x (erased v) := by
  rcases x with ⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _
  · have one (v : Vault L kem) : erase <$> stores F (keyed (R := R)) (.key s ek x) v =
        (fun y => (y.1.1, erased ((erased v).after y.2 s y.1.2 x))) <$>
          (store F s.2 x (v.ring s)).serve (fun y w => erase <$> supply keyed s ek y w) (erased v) := by
      rw [← serve_abs erased (erase_supply s ek)]
      simp only [stores, Functor.map_map, erase, ← erased_after]
    rw [one, one, erased_twice]; rfl
  · exact (erase_ask ..).trans (((erase_ask ..).trans (by rw [erased_twice])).symm)
  · simp only [stores, map_pure, erase]
    cases e : v.origin s <;> simp [erased, Vault.note, e]
  all_goals simp [stores, erase, erased, Vault.join]
/-- A look as a call of the PRF. -/
def down : (x : Hatch L kem) → Prog (Door L kem) Door.Reply x.Reply | .inl x => call x | .inr z => call (Door.ask z.1 z.2)
theorem run_real {fin : α → Vault L kem → β} (h : ∀ a v, fin a (erased v) = fin a v) (B : _ → Prog (Hatch L kem) Hatch.Reply α) :
    (Solver.real (R := R) F fin).run B () = (Moves.real F fin).run (fun i => (B i).via down) () := by
  have close {p : Prog (Q ⊕ Key × PrfIn kem.CT) (Two R fun z => z.2.Ans) (α × Vault L kem)} :
      (p >>= fun r => pure (fin r.1 r.2)) = erase <$> p >>= fun r => pure (fin r.1 r.2) := by simp only [bind_map_left, h]
  let H := fun x v => erase <$> (Solver.real (R := R) F fin).host x v
  have look (z) (v : Vault L kem) : (·, erased v) <$> call (Sum.inr z) = H (.inr z) (erased v) :=
    congrArg (fun w => (·, w) <$> call (Sum.inr z)) (erased_twice v).symm
  refine congrArg (aside _) (congrArg _ (funext fun y => close.trans (Eq.trans ?_ close.symm)))
  rw [serve_via]
  refine congrArg (· >>= _) ((serve_abs erased (h' := H) ?_ ..).trans (serve_abs erased (h' := H) ?_ ..).symm)
  · rintro (x | z) v
    exacts [erase_stores F x v, look z v]
  · rintro (x | z) v
    · exact (congrArg _ (serve_call ..)).trans (erase_stores F x v)
    · exact (congrArg _ (serve_call ..)).trans ((erase_ask ..).trans (look z v))
variable (S : Source)
theorem down_players (test pass fin) (lost : β) (A : Adversary F S) (i) :
    ((players F S test pass fin lost).run A i).via down = (Moves.players F S test pass fin lost).run A i := by
  let P := Moves.players F S test pass fin lost
  let ρ : (y : Hatch L kem ⊕ P.Z) → Prog (Door L kem ⊕ P.Z) (Two Door.Reply P.V) (Two Hatch.Reply P.V y)
    | .inl (.inl x) => call (Sum.inl x) | .inl (.inr z) => call (Sum.inl (Door.ask z.1 z.2)) | .inr z => call (Sum.inr z)
  have out {γ : Type} (p : Prog (Hatch L kem ⊕ P.Z) (Two Hatch.Reply P.V) γ) : (aside P.ν p).via down = aside P.ν (p.via ρ) := by
    rw [aside, aside, Common.via_map, Common.via_serve, serve_via]
    congr 2; funext c T
    rcases c with (x | z) | z
    exacts [rfl, rfl, by simp only [ρ, serve_call, keeps]; split <;> rfl]
  have back {γ : Type} (p : Prog (Door L kem ⊕ P.Z) (Two Door.Reply P.V) γ) {up} (e : ∀ y, (up y).via ρ = call y) : (p.via up).via ρ = p := by
    rw [via_via, funext e, via_self]
  refine (out _).trans (congrArg _ ?_)
  refine (Common.via_bind ..).trans (congrArg₂ _ (back _ (by rintro (_ | _) <;> rfl)) (funext fun y => (Common.via_bind ..).trans
    (congrArg₂ _ ((Common.via_serve ..).trans (congrArg (Prog.serve · _ _) (funext₂ fun x s => ?_)))
      (funext fun r => back _ (by rintro (_ | _) <;> rfl)))))
  rcases x with (((_ | z) | _ | _ | _) | _) | _
  case inl.inl.oracle.inr => rcases s with s | s <;> rfl
  all_goals exact back _ (by rintro (_ | _) <;> rfl)
theorem run_collider (A : Adversary F S) : (Solver.collider S F).run A () = (toCollision F S).run A () := by
  rw [Solver.collider, toCollision, composes, composes, run_real F fun a v => by rw [records_erased]]
  exact congrArg (fun B => (Moves.real F _).run B ()) (funext (down_players F S _ _ _ _ A))

/-! ## The counts -/
attribute [local irreducible] rings in
theorem pays_real (fin : α → Vault L kem → β) :
    Pays (Solver.real (R := R) F fin) (fun _ => 0) 1 (Sum.elim (dues E 1 fun _ => 3 * 1) fun _ => 1) 0 0 := by
  have ask (v : Vault L kem) (k x) : Whole.Costs (sided (fun _ => 0) 1) (v.ask (keyed (R := R)) k x) 1 :=
    costs_map (costs_elim (costs_call _ le_rfl) fun _ => costs_call _ le_rfl)
  have need (s ek x) (v : Vault L kem) : Whole.Costs (sided (fun _ => 0) 1) (supply (keyed (R := R)) s ek x v) (Need.toll (L := L) 1 x) := by
    rcases x with _ | _ | _
    · simp only [supply, Vault.read]; split
      exacts [costs_ite (fun _ => costs_map (costs_call _ le_rfl)) (costs_map (ask ..)), costs_map (ask ..)]
    exacts [trivial, trivial]
  have door (x v) : Whole.Costs (sided (fun _ => 0) 1) (stores F (keyed (R := R)) x v) (dues E 1 (fun _ => 3 * 1) x) := by
    rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
    exacts [costs_map (costs_serve (need s ek) (costs_store F _ x _) _), ask .., trivial, trivial, trivial]
  refine ⟨fun _ => costs_map (costs_via (w := fun _ => 0) (fun e => e.elim) (costs_none _)), ?_, fun _ _ => trivial⟩
  rintro (x | z) v
  exacts [door x v, costs_map (costs_call _ le_rfl)]
theorem profile_real (fin : α → Vault L kem → β) : (Solver.real (R := R) F fin).Profile Sum.isRight (fun _ => false) fun _ => 1 := by
  rintro (_ | z) v hx <;> cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
attribute [local irreducible] players Solver.real in
theorem counted_collider {A : Adversary F S} {M : ℕ} (sends : Sends (isOracle F) A M) :
    Graupel.Solver.Counted (Solver.collider S F) (isOracle F) (fun _ => false) A 1 (54000 * M + 3) := by
  obtain ⟨_, _, a⟩ := funded_players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ g => pure (twins F g.trace.hashed)) none
    (d := 1) (n := fun _ => 27000) (b := 0) le_rfl (fun _ _ _ _ => (tolled_all ..).mono (by norm_num)) (fun _ _ => trivial) 1
  have b := a.owns sends fun x hx => (price_le F S x).trans (if_neg hx).le
  have c := (b.comp (pays_real (R := Nothing) F fun o v => o.or (twins F (records v.log))).funded).own (N := 54000 * M + 3)
    (c := Proof.Solver.oracles fun _ => false) (by rintro (⟨⟨⟩⟩ | _); rfl) (by omega)
  exact ⟨⟨_, Pass.profile_comp (profile_players F S _ _ _ _) (profile_real F _), rfl⟩, c⟩
end Graupel.Reshare.Moves.Steady.Solve
