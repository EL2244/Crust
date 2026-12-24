import RangeKeys.Statement.HashedLazy
import RangeKeys.Proof.HashedMore
/-! # The forger that reads the two functions on demand is a quantum program -/
noncomputable section
namespace RangeKeys.Hashed.Lazy
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type} (c : Cut G) (E : Fin G.f ↪ Party G) {w : ℕ}

section
variable {I Q α I' Q' α' I'' Q'' α'' T T' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- A reduction under a layer whose routine weighs `c₀`. -/
theorem ready_under {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''} {data : L.σ → T} {data' : L'.σ → T'}
    {ans ans' fits' kinds kinds' Inv w n k w' m c₀ j} (reads : L.Reads o o' data ans c₀) (hj : c₀ k = j) (one' : 1 ≤ j)
    (calls : L.Steps o (Sum.elim o' fun _ => true) Inv w) (sends : L.Steps o (onBelow (!o' ·)) Inv n) (un : Uniform L.ν kinds)
    (h' : Compose.Ready L' o' o'' data' fits' ans' kinds' k w' m) :
    Compose.Ready (L.comp L') o o'' (fun s => (data s.1, data' s.2)) (fun t => fits' t.2)
      (fun t x => (ans t.1 x).via (readsBoth ans' t.2)) (kinds ++ kinds') j (w * k + (n + 1) * w') (2 * j) := by
  obtain ⟨c, Inv', rfl, one, r, s, f, u, sm, -⟩ := h'
  have st := Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' c Inv Inv' w n w'
    (Made.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c r).1 calls sends s
  rw [max_eq_right one] at st
  refine ⟨fun i => c₀ (c i), _, hj, one',
    (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans _ reads).2.1 _ _ _ _ _ L' o'' data' ans' c r, st, fun x hx => f _ hx.2,
    ⟨?_, ?_⟩, sm, .inl le_rfl⟩
  · rintro (z | z); exacts [un.1 z, u.1 z]
  · rintro (z | z); exacts [List.mem_append_left _ (un.2 z), List.mem_append_right _ (u.2 z)]
end

def Held.empty : Held B X := ⟨⟨fun _ => none, []⟩, fun _ => (.empty, ∅), fun _ _ => none, fun _ => none⟩
def layer (B : Book G) (X : Full.Dealing G) : Layer ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move.Reply (B := B) (X := X)) (Forgery B)
    ((Rho × Mat) × Keys (bare (bare G))) (Full.Move.Reply (G := bare (bare G)) (X := bareDealing (bareDealing X)))
    (RangeKeys.Forgery (bare (bare G))) where
  σ := ((Rho × Mat) × (Fin B.n → G.Γ.SK)) × Held B X
  Z := Spot c B
  V := Spot.Ans c
  ν := Spot.law c
  first i := (fun k => ((i.1, fun j => (k j).1), (i.1, fun j => (k j).2), .empty)) <$> each B.n fun _ => passH c G.Γ.keygen
  host x u := (fun r => (r.1, u.1, r.2)) <$> acts c E u.1.1 u.1.2 x u.2
  last f _ := pure ⟨f.pk, [], f.who, fun _ => (), f.msg, f.sigs⟩
theorem toLate_eq (𝒜 : Adversary B X) : toLate c E 𝒜 = (layer c E B X).run 𝒜 := by
  funext i
  refine congrArg (aside _) (Eq.trans (congrArg (Prog.bind _) (funext fun k => ?_)) (Law.map_bind ..).symm)
  have e := serve_abs (fun u : Held B X => ((i.1, fun j => (k j).2), u)) (h := acts c E i.1 fun j => (k j).2)
    (h' := (layer c E B X).host) (fun _ _ => rfl) (𝒜 (i.1, fun j => (k j).1)) .empty
  refine Eq.trans ?_ (congrArg (Prog.bind · fun r => (layer c E B X).last r.1 r.2) e)
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rfl
theorem layer_reads : (layer c E B X).Reads Move.isHash Full.Move.isHash (fun _ => ()) (reads c) fun k => max 3 (k + 1) := by
  refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩
  · cases x with
    | hash | commit | draw | name => exact Functor.map_map ..
    | _ => cases hx
  · have a : 3 ≤ max 3 (k + 1) := le_max_left ..
    have b : k + 1 ≤ max 3 (k + 1) := le_max_right ..
    cases x with
    | hash y => exact weigh_below rfl (by omega)
    | commit | draw => exact ⟨by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
    | name y =>
      cases y with
      | session y => exact ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩⟩
      | list y => exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | _ => cases hx
theorem layer_uniform : Uniform (layer c E B X).ν [Fin c.M, Bits G] := by
  constructor <;> rintro (z | z)
  exacts [⟨inferInstanceAs (Fintype (Fin c.M)), inferInstanceAs (Nonempty (Fin c.M)), rfl⟩,
    ⟨inferInstanceAs (Fintype (Bits G)), inferInstanceAs (Nonempty (Bits G)), rfl⟩,
    List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
variable {E}
theorem layer_steps (h : B.Fit E w) (b : Bool) : (layer c E B X).Steps Move.isHash
    (Sum.elim (fun y => if b then Full.Move.isHash y else !Full.Move.isHash y) fun _ => b) (fun _ => True)
    (fare (bare G) b + b.toNat * ((B.n + 1) * w + 1)) := by
  let mk : Down X ⊕ Spot c B → Bool := Sum.elim (fun y => if b then Full.Move.isHash y else !Full.Move.isHash y) fun _ => b
  have spend {β : Type} {p : Reader c B X β} {k : ℕ} (hp : p.Calls mk k) : Law.Spends mk p k fun _ _ => True :=
    spends_of hp.law (RangeKeys.leaves_true p)
  have cell (z : Spot c B) : (call (Sum.inr z) : Reader c B X _).Calls mk b.toNat := ⟨le_rfl, fun _ => trivial⟩
  have hid (side x S) : (hides (B := B) (X := X) c side x S).Calls mk (b.toNat + b.toNat) := .bind (cell _) fun _ => .map (cell _)
  have lst (x) : (answers (B := B) (X := X) c (.list x)).Calls mk (b.toNat + b.toNat) := hid ..
  have ses (x) : (answers (B := B) (X := X) c (.session x)).Calls mk (b.toNat + (b.toNat + b.toNat)) :=
    .bind (.map (cell _)) fun _ => hid ..
  have low {β : Type} {p : P β} (u : p.Calls (fun _ => true) w) : (passH (B := B) (X := X) c p).Calls mk (b.toNat * w) :=
    .via (fun _ => by cases b <;> exact ⟨le_rfl, fun _ => trivial⟩) u
  have five : 5 * b.toNat ≤ fare (bare G) b + b.toNat := by cases b <;> simp [fare]
  have le : b.toNat * w + b.toNat ≤ b.toNat * ((B.n + 1) * w + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have sg (sk : Fin B.n → G.Γ.SK) (u j x pk terms o) : (signs (fun y => answers (X := X) c (.list y))
      (fun j m => passH c (G.Γ.sign (sk j) m)) u j x pk terms o).Calls mk (fare (bare G) b + b.toNat * ((B.n + 1) * w + 1)) :=
    .bind_le (lst _) (fun _ => .map (low (h.base.calls.2.1 _ _))) (by omega)
  refine ⟨fun i => spend ?_, fun x u hx _ => spend (.map ?_), fun _ _ _ => trivial⟩
  · exact .map ((Prog.Calls.each fun _ => low h.base.calls.1).mono (by nlinarith [Nat.zero_le (b.toNat * w), Nat.zero_le (fare (bare G) b)]))
  · cases x with
    | hash | commit | draw | name => exact absurd rfl hx
    | «open» x => exact .bind_le (lst _) (fun _ => .bind (ses _) fun _ => .pure _ 0) (by omega)
    | turn κ S t =>
      refine .ite (.map ((Prog.Calls.via (k := 1) (o := fun y => if b then Full.Move.isHash y else !Full.Move.isHash y)
        (fun y => (Prog.Calls.call _).mono (one_mul _).ge) (Prog.Calls.serve (k := 1) (fun y T => ?_)
          (playTurn_calls (G := bare G) _ E _ b h.base.size.1 ..) _)).mono (by simp only [one_mul]; omega))) (.pure _ _)
      rcases y with y | z
      · exact .map ((Prog.Calls.call _).mono (one_mul _).ge)
      · simp only [keeps]
        cases T z
        exacts [fun _ => trivial, trivial]
    | vouch κ i pk =>
      simp only [acts]; split
      · exact .ite (.map (sg ..)) (.pure _ _)
      · exact .pure _ _
    | other j x pk terms => exact .ite (.map (sg ..)) (.pure _ _)
    | sign j m => exact .ite (.map ((low (h.base.calls.2.1 _ _)).mono (by omega))) (.pure _ _)
theorem layer_calls (h : B.Fit E w) :
    (layer c E B X).Steps Move.isHash (Sum.elim Full.Move.isHash fun _ => true) (fun _ => True) (perStep B w) := by
  have s := layer_steps (X := X) c h true
  simp only [fare, if_true, Bool.toNat_true, one_mul] at s
  rwa [show perStep B w = (G.N + 4) * G.Λ + 3 * G.N + 4 + ((B.n + 1) * w + 1) by unfold perStep; omega]
theorem layer_sends (h : B.Fit E w) :
    (layer c E B X).Steps Move.isHash (onBelow (!Full.Move.isHash ·)) (fun _ => True) (G.N + 2) := by
  have s := layer_steps (X := X) c h false
  simp only [fare, Bool.false_eq_true, if_false, Bool.toNat_false, zero_mul, add_zero] at s
  exact s
theorem runs_late (h : B.Fit E w) [Nonempty (RangeKeys.Forgery (bare (bare G)))] :
    Runs Full.Move.isHash (toLate (B := B) (X := X) c E) (fun _ => True) (reads c) [Fin c.M, Bits G] 3 (perStep B w) 6 :=
  have r : Compose.Ready (layer c E B X) Move.isHash Full.Move.isHash (fun _ => ()) (fun _ => True) (reads c) [Fin c.M, Bits G] 3
      (perStep B w) 6 :=
    ⟨_, _, rfl, by decide, layer_reads c E, layer_calls c h, fun _ _ => trivial, layer_uniform c E, Full.small_full, .inl le_rfl⟩
  ⟨_, _, _, _, _, _, Eq.subst (motive := fun S => Hop.Reduction _ _ _ S _ _ _ _ _ _ _) (funext (toLate_eq c E)).symm
    (r.reduction small_hashed)⟩
/-- A reduction of the first game after `start` is the run of one layer. -/
theorem run_after {I' Q α' : Type} {R : Q → Type} (L : Layer _ (RangeKeys.Move.Reply (G := bare (bare G))) _ I' R α') (𝒜 : Adversary B X) :
    L.run (start c E 𝒜) = ((layer c E B X).comp ((Full.relay (G := bare (bare G)) E (bareDealing (bareDealing X))).comp L)).run 𝒜 := by
  refine Eq.symm ((composes ..).trans ((composes ..).trans (congrArg _ ?_)))
  exact ((Full.toBase_relay (G := bare (bare G)) E _).trans (congrArg _ (toLate_eq c E 𝒜))).symm
theorem after_of {Z I' α' T : Type} {V : Z → Type} [Nonempty α'] (h : B.Fit E w)
    {S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) x.Reply} {k n s}
    (p : Solver.Prepared (fun _ => true) S fits ans k n s) (hk : k ≤ 2) : RunsAfter c E B X w S fits ans k n := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r := (Full.relays (G := bare (bare G)) (X := bareDealing (bareDealing X)) E).comp p
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  have u := ready_under (j := 3) (layer_reads (B := B) (X := X) c E) (by omega) (by decide) (layer_calls c h) (layer_sends c h)
    (layer_uniform c E) r
  exact ⟨_, _, _, _, _, _, Eq.subst (motive := fun S => Hop.Reduction _ _ _ S _ _ _ _ _ _ _) (funext (run_after c _)).symm
    (u.reduction small_hashed)⟩
theorem start_short {𝒜 : Adversary B X} {m : ℕ} (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) (i) :
    Leaves (·.sigs.length ≤ m) (start c E 𝒜 i) := by
  have l (i) : Leaves (·.sigs.length ≤ m) (toLate c E 𝒜 i) :=
    RangeKeys.leaves_bind (leaves_serve (P := (·.sigs.length ≤ m)) (leaves_any _ fun _ => RangeKeys.leaves_bind
      (leaves_serve (h _) _ _) fun _ h => by exact h) _ _) fun _ h => by exact h
  exact RangeKeys.leaves_bind (leaves_serve (P := (·.sigs.length ≤ m)) (RangeKeys.leaves_bind (leaves_serve (l i) _ _)
    fun _ h => by exact h) _ _) fun _ h => by exact h
theorem solves : Solves := by
  intro G B X c E w h W σ0 u m G'
  have b := bare_fit (pool_fit h fun _ => ∅).base
  exact ⟨fun 𝒜 n hA => let z := start_short (E := E) c hA.2
      ⟨(Solver.cuts (G := bare (bare G)) (E := E) _ z).1, rank_cut z, Tight.many_cut (G := bare (bare G)) E _ m z⟩,
    fun _ => runs_late c h, after_of c h (Solver.prepared_msis b m) one_le_two,
    fun j => ⟨after_of c h (rank_key b W m j) le_rfl, after_of c h (rank_sis b W m j) le_rfl,
      after_of c h (Tight.many_key b W σ0 u m j) le_rfl⟩,
    after_of c h (Tight.many_sis b W u m) le_rfl⟩
end RangeKeys.Hashed.Lazy
