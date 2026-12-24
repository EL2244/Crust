import ExactSeeds.SlotSpecified.Proof.AroundHost
/-! # The calls of the forger for one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open SeedEngine.Specified (Lots)
open SeedEngine.Setup.Setting (Serves)
open Joined.Proof (few_map few_serve)
open Joined.Proof.KeyCounts (atSeed few_image quiet_via quiet_bench)
open Joined.Proof.WholeCounts (quiet_serve quiet_fetch)
open Round Hand

namespace One
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {T : Serves S.E Z.top.short P} {F : P.Dg → Z.top.short.Fn} {opens : B → Option (P.Id × P.H × P.Terms)} {V : P.Simulator B RB}
  {H : Bytes → Out} {C : Finset G.H} {rho : Rho} {t : Vec 6 Fq} {k : ℕ} {ω₀ : Lots Z.Y₀} {g₀ : Z.top.long.Streams}
  {ω : Lots (Z.Y (S.K.expandA rho))} {g : (Z.low (S.K.expandA rho)).long.Streams}

section Quiet
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {kid : S.Kid}
/-- The parties under a key call only what answers for the hash and for the keyed function. -/
theorem quiet_tenant {hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z)}
    {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)} (hh : ∀ z, (hash z).Calls o 0)
    (hu : ∀ j l, (under j l).Calls o 0) (key x w) : (tenant Z H C kid hash under key x w).Calls o 0 := by
  have read (j l) : (SeedEngine.Specified.stream (Z.low _) hash under j l).Calls o 0 :=
    Prog.Calls.bind_le (hu j l) (fun _ => quiet_via hh _) le_rfl
  have needs (salt c s) : (supplies Z kid hash under salt c s).Calls o 0 := by
    obtain ⟨s, T⟩ := s
    rcases c with (c | z) | ⟨i, u⟩
    · cases c
      case fix => trivial
      case draw =>
        cases salt
        · trivial
        · refine Prog.Calls.map ?_
          unfold SeedEngine.Specified.salted
          exact .ite (Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (hh _) (fun _ => trivial) le_rfl) trivial
      all_goals
        refine Prog.Calls.map (quiet_via ?_ _)
        rintro (z | ⟨j, p, u⟩)
        exacts [quiet_via hh _, (read ..).map]
    · exact (quiet_fetch ..).map
    · exact (read ..).map
  cases x with
  | hash z => exact (hh z).map
  | oracle z => exact (quiet_fetch ..).map
  | draw | ask => exact (quiet_serve (needs _) _ _).map
  | clock i b u =>
    refine Prog.Calls.map ?_
    cases (w.1.party i).books[b]?
    exacts [trivial, SeedEngine.Specified.Proof.clocked_calls (read ..)]
theorem quiet_onStore {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)} (hu : ∀ j l, (under j l).Calls o 0)
    (key x w) : (onStore Z H C kid under key x w).Calls o 0 := by
  have up (c : Q) : (call (R := Two R (Z.Y (mat kid)).Ans) (.inl c)).Calls (Sum.elim o fun _ => false) (1 * (o c).toNat) :=
    (Prog.Calls.call _).mono (Nat.one_mul _).ge
  have inner := quiet_tenant (H := H) (C := C) (o := Sum.elim o fun _ => false)
    (hash := fun z => call (R := Two R (Z.Y (mat kid)).Ans) (.inr z))
    (under := fun j l => (under j l).via fun c => call (R := Two R (Z.Y (mat kid)).Ans) (.inl c))
    (fun _ => Prog.Calls.call_zero rfl _) (fun j l => Prog.Calls.via (k := 1) (m := 0) up (hu j l)) key x w.1
  refine .map ((Prog.Calls.serve (k := 1) (fun c T => ?_) inner _).mono le_rfl)
  rcases c with c | z
  · exact ((Prog.Calls.call c).mono (Nat.one_mul _).ge).map
  · simp only [keeps]
    split
    exacts [trivial, (Prog.Calls.sample _ _).map]
theorem quiet_cell (told key x) (w : Option (Cell Z kid)) {β : Type} (f : _ → β) : ((w.elim (sample (Cell.start Z kid)) pure : Prog Q R _) >>=
    fun v => Cell.answer H C kid told key x v >>= fun r => pure (f r)).Calls o 0 := by
  refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun v => Prog.Calls.bind_le (a := 0) (b := 0)
    (Prog.Calls.map (quiet_onStore (fun _ _ => Prog.Calls.pure _ _) ..)) (fun _ => trivial) le_rfl) le_rfl
  cases w
  exacts [Prog.Calls.sample _ _, trivial]
end Quiet

variable (T F opens V H C t k ω₀ g₀ ω g) in
/-- The forger for one key, from a first state. -/
def oneAt (v : Specified.Ground Z V rho) (A : Attacker Z P RB) : (S.J (S.K.expandA rho)).Caller (Bytes × Sig) :=
  (·.1.1.2) <$> (A.serve (atop RB C) (⟨0, fun _ => [], fun _ _ => none⟩, ())).serve (routes T F opens V H C rho t k ω₀ g₀ ω g) v

theorem routes_planted {rid t' key x} {v : Specified.Ground Z V rho} (e : t' = t ∧ v.bench.state.2.2 = some rid) :
    routes T F opens V H C rho t k ω₀ g₀ ω g (.inr ⟨(rid, rho, t'), key, x⟩) v =
      (fun r => (r.1, { v with seat := r.2 })) <$> handOn ω g (v.front.told (rid, rho, t')) v.bench.named x v.seat := by
  rw [routes, dif_pos (show rho = rho ∧ t' = t ∧ v.bench.state.2.2 = some rid from ⟨rfl, e⟩)]
theorem routes_other {rid rho' t' key x} {v : Specified.Ground Z V rho} (e : ¬ (rho' = rho ∧ t' = t ∧ v.bench.state.2.2 = some rid))
    (o) : (routes T F opens V H C rho t k ω₀ g₀ ω g (.inr ⟨(rid, rho', t'), key, x⟩) v).Calls o 0 := by
  simp only [routes]
  rw [dif_neg e]
  exact quiet_cell ..
theorem calls_routes {o : (S.J (S.K.expandA rho)).Calls → Bool} {h : ℕ} (u : (A : Mat) → Under Z A → Bool)
    (W : Weighs o h fun x => 1 * (u _ x).toNat) (c : Below Z P B) (v) :
    (routes T F opens V H C rho t k ω₀ g₀ ω g c v).Calls o (1 * (onBelow u c).toNat) := by
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact ((quiet_serve (fun c b => quiet_bench o c b) _ _).mono (Nat.zero_le _)).map
  by_cases e : rho' = rho ∧ t' = t ∧ v.bench.state.2.2 = some rid
  · obtain ⟨rfl, e⟩ := e
    rw [routes_planted e]
    exact (calls_handOn W ..).map
  · exact (routes_other e o).mono (Nat.zero_le _)
theorem calls_oneAt {o : (S.J (S.K.expandA rho)).Calls → Bool} {h : ℕ} {u : (A : Mat) → Under Z A → Bool}
    (W : Weighs o h fun x => 1 * (u _ x).toNat) {A : Attacker Z P RB} {n : ℕ} (hA : A.Calls (onAct u) n) (v) :
    (oneAt T F opens V H C t k ω₀ g₀ ω g v A).Calls o n :=
  .map ((((hA.serve (calls_atop u) _).mono (Nat.one_mul n).le).serve (calls_routes u W) _).mono (Nat.one_mul n).le)

/-- Equality of inputs, as the counts decide it. -/
local instance (priority := 2000) sameKey : DecidableEq ((kid : S.Kid) × kid.J.E.Name) := fun a b => propDecidable (a = b)
theorem few_routes {α : Type} {m : ℕ} (c : Below Z P B) (v) (U)
    (l : c.Ans RB × Specified.Ground Z V rho → (S.J (S.K.expandA rho)).Caller α)
    (hl : ∀ r, Few (Setup.taken _) m (l r) (U ∪ ((takenBelow c r.1).bind (atSeed rho)).toFinset)) :
    Few (Setup.taken _) m (routes T F opens V H C rho t k ω₀ g₀ ω g c v >>= l) U := by
  have less (r) : Few (Setup.taken _) m (l r) U := (hl r).mono subset_union_left le_rfl
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · exact Few.bind (o := fun _ => true) (fun _ _ _ => rfl) (quiet_serve (fun c b => quiet_bench _ c b) _ _).map less
  by_cases e : rho' = rho ∧ t' = t ∧ v.bench.state.2.2 = some rid
  · obtain ⟨rfl, e⟩ := e
    have same (a) : (takenBelow (P := P) (RB := RB) (.inr ⟨(rid, rho', t'), key, x⟩) a).bind (atSeed rho') = Hand.taken x a := by
      simp only [takenBelow]
      cases Hand.taken x a <;> simp [atSeed]
    rw [routes_planted e, bind_map_left]
    exact few_handOn _ _ _ _ _ _ _ _ fun r => same r.1 ▸ hl (r.1, _)
  · exact Few.bind (o := fun _ => true) (fun _ _ _ => rfl) (routes_other e _) less
theorem keeps_oneAt {A : Attacker Z P RB} {m n c} (K : Keeps A m n c) (v) :
    Setup.Keeps (oneAt T F opens V H C t k ω₀ g₀ ω g v A) (more n) := by
  have typed : A.Calls (onAct fun _ x => hashes x || asks steps x) (n.batch.hashes + n.batch.steps) :=
    ((keeps_hashes K).or (Round.of_asks K.batchSteps)).of_le fun c e => by
      cases c <;> try cases e
      rename_i x
      cases x
      case ask x => cases x <;> exact e
      all_goals exact e
  refine ⟨(calls_oneAt weighs_typed typed v).of_le ?_, calls_oneAt (weighs_asks ?_ ?_ ?_ ?_ ?_) (Round.of_asks K.batchSteps) v,
    (calls_oneAt weighs_draw (keeps_draws K) v).of_le ?_, calls_oneAt (weighs_asks ?_ ?_ ?_ ?_ ?_) (Round.of_asks K.batchTests) v,
    few_map (few_serve few_routes ((few_image (atSeed rho) (few_serve few_atop K.names _)).mono (empty_subset _) le_rfl) _),
    (calls_oneAt weighs_oracle (keeps_oracles K) v).of_le ?_, calls_oneAt (weighs_asks ?_ ?_ ?_ ?_ ?_) (Round.of_asks K.steps) v,
    calls_oneAt (weighs_asks ?_ ?_ ?_ ?_ ?_) (Round.of_asks K.tests) v,
    calls_oneAt (weighs_asks ?_ ?_ ?_ ?_ ?_) (Round.of_asks K.approvals) v⟩
  all_goals first
    | exact fun _ => rfl
    | exact fun _ _ _ => rfl
    | exact fun _ _ _ _ => rfl
    | (rintro ((_ | _) | x) h; exacts [h, h, by cases x <;> exact h])
    | (intro x; cases x <;> first | rfl | (rename_i y; cases y <;> rfl))
end One

/-- **The forger for one key keeps to the larger counts.** -/
theorem oneKeeps {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
    (H : Bytes → Out) (C : Finset G.H) {A : Attacker Z P RB} {m n c} (K : Keeps A m n c) (T F opens) (V : P.Simulator B RB) (r pk) :
    Setup.Keeps (toOne T F opens V H C r A pk) (more n) := by
  obtain ⟨⟨rho, M⟩, t⟩ := pk
  unfold toOne
  split
  · rename_i e
    obtain rfl : S.K.expandA rho = M := e
    have one (k : Fin (r + 1)) (x y v) := One.keeps_oneAt (T := T) (F := F) (opens := opens) (V := V) (H := H) (C := C) (rho := rho)
      (t := t) (k := k) (ω₀ := Prod.fst x) (g₀ := Prod.snd x) (ω := Prod.fst y) (g := Prod.snd y) K v
    exact ⟨fun k x y _ => (one k x y _).1, fun k x y _ => (one k x y _).2, fun k x y _ => (one k x y _).3,
      fun k x y _ => (one k x y _).4, fun k x y _ => (one k x y _).5, fun k x y _ => (one k x y _).6, fun k x y _ => (one k x y _).7,
      fun k x y _ => (one k x y _).8, fun k x y _ => (one k x y _).9⟩
  · exact ⟨trivial, trivial, trivial, trivial, Nat.zero_le _, trivial, trivial, trivial, trivial⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
