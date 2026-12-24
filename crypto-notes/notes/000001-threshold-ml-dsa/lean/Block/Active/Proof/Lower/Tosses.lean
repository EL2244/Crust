import Block.Active.Proof.Lower.Opening
import Block.Refused.Joined.Proof
/-! # Toss 1 becomes the trusted coin, for an orderly adversary -/
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Active.Lower
open Common Common.Threshold Common.Hop Moulin Classical Block Block.Joined
open Block.Joined.Toss (Low St prep drop opens_iff bind_left)
open MoulinBlock.Engine (Crs)
open MoulinBlock.Engine.Shared (Naming trapdoors)
open MoulinBlock.Engine.Toss
open scoped ENNReal
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps} {ν : Naming (Z.setup C R)} {n m : ℕ} {D : Set ℕ} {u : Both Q ν}

theorem move_tracks {x : Play Q Z C R} (hu : Good Q n D m u) (h1 : onNet Q x ≠ .bad) (h2 : ∀ c ∈ D, onNet Q x ≠ .join c)
    (h3 : (onNet Q x).isJoin.toNat ≤ m) : Tracks (drop2 Q) (fun _ => Good Q n (D ∪ {c | onNet Q x = .reply c}) (m - (onNet Q x).isJoin.toNat))
      (tossLaw Q n x u) (simLaw Q n (lowL Q) x (drop2 Q u)) := by
  obtain ⟨G, hu⟩ := hu
  by_cases h4 : ∀ c r held off a, x = .reply c r held off → u.1.2.runs[c]? = some a → Block a → a.dg.2 ≠ []
  · rw [tossLaw_eq h4]
    exact (mild_tracks hu h1 h2 h3 h4).mono fun _ _ h => ⟨G, h.wider _⟩
  · push Not at h4
    obtain ⟨c, r, held, off, a, rfl, ha, hB, h0⟩ := h4
    exact opening_tracks (hu.wider _) ha hB h0 (.inr rfl)
theorem orderly_tracks {α : Type} (B : Prog (Play Q Z C R) Engine.Move.Reply α) (hu : Good Q n D m u) (h1 : Orderly (onNet Q) B D)
    (h2 : Law.Calls (fun x => (onNet Q x).isJoin) B m) :
    Tracks (drop2 Q) (fun _ _ => True) (lawWith (tossLaw Q n) B u) (lawWith (simLaw Q n (lowL Q)) B (drop2 Q u)) := by
  induction B generalizing u D m with
  | ret a => exact .pure trivial
  | draw q k ih => exact .draw q fun b hb => ih b hu (h1 b) (h2 b hb)
  | ask x k ih => exact (move_tracks hu h1.1 h1.2.1 h2.1).bind fun r v hv => ih r hv (h1.2.2 r) (h2.2 r)
omit p in
attribute [local irreducible] Engine.family Engine.elt in
theorem asks_trapdoors {G : Engine.Setup} {F : Engine.Face G} {ok : F.Q → Prop} (ν : Naming G) : Asks ok (trapdoors ν : Engine.Mid F _) := by
  have g : Asks ok (Engine.family fun _ : Fin 6 => Engine.elt 16 (Coin.call (Engine.Top.draw true (.around 3.2 0))) : Engine.Mid F _) :=
    asks_family fun _ => asks_elt _ ⟨nofun, fun _ => trivial⟩
  exact asks_family fun _ => asks_family fun _ => g.bind fun _ => g.bind fun _ => trivial
omit p in
attribute [local irreducible] Engine.family Engine.elt in
theorem asks_string {G N : Engine.Setup} {F : Engine.Face G} {ok : F.Q → Prop} : Asks ok (Engine.crs : Engine.Mid F (Crs N)) := by
  have u (d N : ℕ) : Asks ok (Engine.elt d (Engine.below N) : Engine.Mid F Engine.O) := asks_elt d fun _ => trivial
  exact (asks_family fun _ => u _ _).bind fun _ => (asks_family fun _ => u _ _).bind fun _ => (u _ _).bind fun _ =>
    (u _ _).bind fun _ => (u _ _).bind fun _ => (asks_family fun _ => asks_family fun _ => u _ _).bind fun _ =>
    (asks_family fun _ => asks_family fun _ => asks_family fun _ => u _ _).bind fun _ => trivial
attribute [local irreducible] Engine.crs trapdoors lowL lowR Engine.Shared.answer
theorem law_run (h : (x : (face Q Z C R).Q) → Low Q Z C R → PMF ((face Q Z C R).R x × Low Q Z C R)) (host) (B : Net Q ν) (i) (t : Low Q Z C R) :
    lawWith h (Layer.run { Engine.Shared.simulator (α := Forgery τ) ν (rules n) with host := host } B i) t =
      (Engine.Toss.law h Engine.crs t).bind fun s => (Engine.Toss.law h (trapdoors ν) s.2).bind fun π =>
        (lawWith (under (side h) host) (B (i, s.1.withTrapdoor π.1))
          (((s.1.withTrapdoor π.1, π.1), .empty), π.2)).map fun r => (r.1, r.2.2) := by
  refine (lawWith_aside (F := face Q Z C R) _ _ _ _).trans ((lawWith_seq _ _ _ _).trans ?_)
  refine (bind_left ((law_inIdeal (F := face Q Z C R) _ _ _).trans (law_bind _ _ _ _)) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun s => ?_)))
  refine (bind_left (law_bind _ _ _ _) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun π => ?_)))
  refine (PMF.pure_bind ..).trans ((lawWith_seq _ _ _ _).trans ?_)
  refine (bind_left (lawWith_serve _ _ _ _) _).trans ((PMF.bind_map ..).trans ?_)
  rfl
theorem run_tracks (B : Net Q ν) (h1 : ∀ i, Orderly (onNet Q) (B i) ∅) (h2 : ∀ i, Law.Calls (fun x => (onNet Q x).isJoin) (B i) Q.blocks)
    (i) (t : Low Q Z C R) (ht : Holds Q [] ∅ ∅ t) : Tracks (drop Q) (fun _ _ => True)
    (lawWith (lowR Q) ((tossing Q ν n).run B i) t) (lawWith (lowL Q) ((Engine.Shared.simulator ν (rules n)).run B i) (drop Q t)) := by
  have draws {β : Type} {q : Engine.Mid (face Q Z C R) β} (hq : Asks (Fine Q [] ∅ ∅) q) {t} (ht : Holds Q [] ∅ ∅ t) :
      Tracks (drop Q) (fun _ => Holds Q [] ∅ ∅) (Engine.Toss.law (lowR Q) q t) (Engine.Toss.law (lowL Q) q (drop Q t)) :=
    law_abs (drop Q) (lows_track (Q := Q)) hq ht
  rw [show lawWith (lowR Q) ((tossing Q ν n).run B i) t = _ from law_run _ (tossing Q ν n).host B i t,
    show lawWith (lowL Q) ((Engine.Shared.simulator ν (rules n)).run B i) (drop Q t) = _ from
      law_run _ (Engine.Shared.simulator ν (rules n)).host B i (drop Q t)]
  refine (draws asks_string ht).bind fun s t ht => (draws (asks_trapdoors ν) ht).bind fun π t ht => ?_
  have e : (prep t.1).joined = ∅ := Set.subset_empty_iff.1 (by simpa using ht.2.2)
  refine (orderly_tracks (u := (((s.withTrapdoor π, π), .empty), t)) _ ⟨[], Inv.empty, fun c => ?_, nofun, ?_⟩ (h1 _) (h2 _)).map
    fun _ _ _ => ⟨rfl, trivial⟩
  · simp [ht.1]
  · simp [ht.1, e]
theorem tosses (B : Net Q ν) (h1 : ∀ i, Orderly (onNet Q) (B i) ∅) (h2 : ∀ i, Law.Calls (fun x => (onNet Q x).isJoin) (B i) Q.blocks) :
    (drawn Q Z C R).ideal.chance ((Engine.Shared.simulator ν (rules n)).run B) ≤
      (Refused.drawn Q true Z C R).ideal.chance fun i => ((tossing Q ν n).run B i).via (renamed Q) := by
  refine (ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg)).1 (le_of_eq ?_)
  let i₀ : (face Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  let t₀ : Low Q Z C R := (((⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False), []), fun _ => none)
  let f (a : Forgery τ) (t : Low Q Z C R) := lazy IdealSigner.Oracle.law (Refused.last Q Z C R a t.1.1) t.2 true
  have left (A) : ENNReal.ofReal ((drawn Q Z C R).ideal.chance A) = val (lowL Q) f (A i₀) t₀ := by
    rw [valued]
    erw [raise_lower, avg_pure]
    congr 1
    · funext x t; unfold lowL; exact congrArg (fun q => (lazyT _ q t.2).map _) (raise_lower _)
  have right (A) : ENNReal.ofReal ((Refused.drawn Q true Z C R).ideal.chance A) = val (Toss.low Q true) f (A i₀) t₀ := by
    rw [valued]
    erw [raise_lower, avg_pure]
    congr 1
    · funext x t; exact congrArg (fun q => (lazyT _ q t.2).map _) (raise_lower _)
  rw [left, right, val, val, lawWith_via]
  have key := (run_tracks (n := n) B h1 h2 i₀ t₀ ⟨rfl, subset_rfl, Set.empty_subset _⟩).1
  rw [show drop Q t₀ = t₀ from rfl] at key
  rw [← key, avg_map]
  unfold lowR
  rfl
end MoulinBlock.Active.Lower
