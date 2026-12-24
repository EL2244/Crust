import SeedEngine.Specified.Proof.JoinPrice
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Setup.Witness.Gate
import SeedEngine.Witness.ProgramAtSize
/-! # A setting for the controls on set-up and engine

Four holders with `f = 1`, of which holder 0 is corrupt, at the sizes of `AtSize`. The one program has no place and reads its coins from the
stream of an answer. Labels have no pages, and a stream under a label of another step is a string of 32 bytes. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Joining
open Finset Function Classical Common Setting
open SeedEngine.Witness SeedEngine.Witness.Sizes
open GyreHelped.Links (Key)
open Setup.Setting (Serves)
open Setup.Witness.Serving (serves Direct direct next_start next_join kept_store)
open Setup.Proof

/-- The names, with streams of the type `T` in answers of the hash. -/
@[reducible] def names (T : Type) [Fintype T] [Nonempty T] : Names where
  Place := Empty
  Claim := Empty
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort := Empty.elim
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  Stream := Unit
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Name := Fin 4 → Digest
  Tail := T

/-- The holders. -/
@[reducible] def four : SeedEngine.Witness.Sizes := ⟨4, 1, le_rfl, by decide, by decide, {0}, ⟨{0}, rfl⟩, Subset.rfl⟩
/-- A stream holds coins and an expansion. -/
def Both (E : Setting) : Type := E.Coins × E.Expansion
instance (E : Setting) : Fintype (Both E) := inferInstanceAs (Fintype (E.Coins × E.Expansion))
instance (E : Setting) : Nonempty (Both E) := inferInstanceAs (Nonempty (E.Coins × E.Expansion))
@[inherit_doc Both] abbrev Ready := Both (four.setting (names Unit))
/-- The setting. -/
abbrev G : Setting := four.setting (names Ready)
instance : G.Chosen := ⟨four.plus⟩
/-- The coins in a stream are coins of the setting. -/
def recoin : (four.setting (names Unit)).Coins ≃ G.Coins := .piCongrRight fun
  | .two => .refl _
  | .odd _ => .refl _
  | .more _ => .refl _

theorem read_even {A B C : Type} (i : Fintype (A × B)) (i' : Nonempty (A × B)) [Fintype C] [Nonempty C] {D : Type} (e : B ≃ C × D) :
    (@unif _ i i').map (fun x => (e x.2).1) = unif C := by
  have : Finite (A × B) := inferInstance
  have : Nonempty A := i'.map Prod.fst
  have : Nonempty B := i'.map Prod.snd
  have : Nonempty D := i'.map fun x => (e x.2).2
  have := @Fintype.ofFinite A (.prod_left B)
  have := @Fintype.ofFinite B (.prod_right A)
  have := @Fintype.ofFinite D (.of_surjective (fun x : B => (e x).2) fun d => ⟨e.symm (Classical.arbitrary _, d), by simp⟩)
  rw [Feed.unif_any i (instFintypeProd A B) i' inferInstance]
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_unif_prod]
  refine (mean_const _ (mean (unif B) fun b => φ (e b).1)).trans ?_
  rw [← mean_map (f := e) (g := fun x => φ x.1), unif_map_equiv, mean_unif_prod]
  simp only [mean_const]

theorem fair_of {E : Setting} {P : E.Program} {D D' : Type} (e : E.Tail ≃ E.Coins × D) (e' : E.Tail ≃ E.Expansion × D')
    (h : P.coins = fun _ x => (e x.2).1) (h' : P.expand = fun _ x => (e' x.2).1) : P.Fair :=
  ⟨fun _ => h ▸ read_even _ _ e, fun _ => h' ▸ read_even _ _ e'⟩

/-- The program. -/
def program : G.Program := { four.empty (names Ready) with coins := fun _ x => recoin x.2.1, expand := fun _ x => x.2.2 }
/-- A request names the salts. -/
def parse (x : Fin 4 → Digest) : Option G.Request := some ⟨program, x, fun _ c => c.elim⟩
/-- The profile. -/
def X : G.Profile := profile (n := names Ready) parse 4

theorem close : Close X := by
  have framed : Framed program := ⟨rfl, rfl, rfl, fun h => absurd h not_nonempty_empty, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have shape : program.Shape X := framed.shape _ _ (by simp) ⟨fun p => p.elim, fun c => c.elim⟩ (fun _ => .inl rfl) (fun p => p.elim) le_rfl
    (fun c => c.elim) (fun _ o => o.elim) (fun h => absurd h not_nonempty_empty) (fun _ h => absurd h (notMem_empty _)) (fun ι => ι.2.elim)
    (fair := fair_of (E := G) (.prodCongr recoin (.refl _)) (.prodComm _ _) rfl rfl)
  let L : G.Layout := ⟨Unit, id, ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩⟩
  have plain : program.Plain L := ⟨⟨⟨fun _ _ h _ => h, fun a _ => ⟨a, rfl, fun p => p.elim⟩⟩, fun p => p.elim, fun c => c.elim,
    fun _ h => absurd h (notMem_empty _), fun ι => ι.2.elim, fun _ o => o.elim, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p => p.elim⟩
  obtain ⟨a, b, c, d, e⟩ := SeedEngine.Proof.Plain.plainRules _ _ _ _ 0 shape plain
  refine close_of_rings (by decide) ⟨fun _ => program.natural L 0, profile_ok _ _ _ (by decide) fun x y hy => ?_⟩
  cases hy
  exact ⟨⟨shape, framed.separates, fun _ _ _ c => c.elim, a, b, c, d, e, fun h => absurd h not_nonempty_empty⟩,
    (Exact.fields_le (G := G) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩

/-- A matching for the profile. -/
def M : G.Program → G.Matching := close.2.2.2.choose

/-- The first coin has one key and one page, and a salt hashes 64 fresh bytes. -/
@[reducible] def Y : Hashing G where
  Page := G.Tail
  No := Unit
  first := ⟨1, fun _ => 1, fun _ => ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩⟩
  join := (Equiv.piUnique _).trans (Equiv.funUnique _ _)
  Fresh := Digest
  Beside := Unit

/-- The answers under labels of the engine are the values themselves. Keys have the type `K`. -/
@[reducible] def streaming (K : Type) [Fintype K] [Nonempty K] : Streaming Y where
  Key := K
  Other := Unit
  reach _ := ⟨0, Fin.elim0, fun k => k.elim0⟩
  Plain := Two (Use.Ans G) fun _ => Key
  plain | .inl _ => inferInstance | .inr _ => inferInstance
  plain' | .inl _ => inferInstance | .inr _ => inferInstance
  read _ _ := Prod.snd
  seeds _ h := absurd rfl h

/-- Keys of 32 bytes. -/
@[reducible] def S : Streaming Y := streaming Key

/-- The numbers in the bound. -/
def z : Specified.Sizes := ⟨q ^ 11, 1, 1, 0, 0, 0⟩

/-- **The premises can be met,** with no refused string and no stream that runs out. -/
theorem premises {K : Type} [Fintype K] [Nonempty K] {C : Finset G.Sets} (h : G.plus ∈ C) : Premises (streaming K) X M C z := by
  have reads : (streaming K).long.Reads X z.δ z.apart :=
    ⟨le_rfl, fun _ _ _ u => (statDist_eq_zero.2 (read_even _ _ (Equiv.prodPUnit (Use.Ans G u)).symm)).le, .inl rfl⟩
  refine ⟨close.1, close.2.2.2.choose_spec.1, by norm_num [z, q], SeedEngine.Proof.least close.2.1 close.2.2.1, .inl rfl, reads,
    Proof.timed_of_const reads () fun _ _ _ => rfl, ⟨∅, by simp [z], fun x y hy _ _ => ?_⟩, fun _ => le_rfl, h⟩
  cases hy; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem card_key : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The price of a salt, a step and a call that reads. -/
theorem price_lt : price Y X z ⟨0, 1, 1, 0, 1⟩ 0 1 < 1 / 2 ^ 120 + 1 / 2 ^ 128 := by
  refine Proof.priceAtSize G Y X 256 (.inl close.2.1) close.2.2.1 z _ 0 1 rfl le_rfl le_rfl (Nat.zero_le _) (by norm_num [z]) (by norm_num [z])
    ⟨?_, by norm_num, by norm_num, by norm_num, (by norm_num : 4 ≤ 2 ^ 32)⟩ (by norm_num) close.2.1.digest one_le_two ?_
  · show 0 + 0 + 1 + (2 + (Fintype.card (Fin 4) + 1) * parts 10) * 1 ≤ _
    rw [Fintype.card_fin, show parts 10 = 55 from rfl]; norm_num
  · exact (Fintype.card_subtype_le _).trans (by simp)

/-- The set-up, with one run for each holder. -/
@[reducible] def setup (K : Type) [AddCommGroup K] [Fintype K] : Setup.Setting :=
  Setup.Witness.Serving.under G (streaming K).short (0 : Fin 4) K (fun _ => 0) (fun _ => 0) fun _ => 0
/-- It serves the engine. -/
def serving (K : Type) [AddCommGroup K] [Fintype K] : Serves G (streaming K).short (setup K) := serves (.refl _)
@[inherit_doc setup, reducible] def P : Setup.Setting := setup Key
@[inherit_doc serving] def T : Serves G S.short P := serving Key

variable {K : Type} [AddCommGroup K] [Fintype K]

/-- The three honest holders start and join one name, and holder 1 stores, with any named values. -/
def enter (n : (setup K).Dg) (k : (setup K).S → K) (t : (setup K).Streams) : List (Direct (setup K)) :=
  [.inl ((1 : Fin 4), (1 : Fin 4), ()), .inl ((2 : Fin 4), (2 : Fin 4), ()), .inl ((3 : Fin 4), (3 : Fin 4), ()),
    .inr (.join (1 : Fin 4) n), .inr (.join (2 : Fin 4) n), .inr (.join (3 : Fin 4) n), .inr (.store (1 : Fin 4) k t)]

theorem entered (n k t) : ((enter (K := K) n k t).foldl (fun s c => Promise.next (direct c) s) (Promise.first (setup K)).1).kept (1 : Fin 4) =
    some (⟨(1 : Fin 4), (), n⟩, k, t) := by
  have c (j : Fin 4) (h : j ≠ 0) : j ∉ (setup K).corrupt := notMem_singleton.2 h
  simp only [enter, List.foldl]
  rw [next_start rfl (c 1 (by decide)) (mem_univ _), next_start (by simp) (c 2 (by decide)) (mem_univ _),
    next_start (by simp) (c 3 (by decide)) (mem_univ _),
    next_join (P := setup K) (m := (1 : Fin 4)) (i := (1 : Fin 4)) (τ := ()) rfl (by simp),
    next_join (P := setup K) (m := (2 : Fin 4)) (i := (2 : Fin 4)) (τ := ()) (by simp) (by simp),
    next_join (P := setup K) (m := (3 : Fin 4)) (i := (3 : Fin 4)) (τ := ()) (by simp) (by simp)]
  · refine kept_store (by simp) (by simp) rfl fun j _ h => ⟨j, ?_⟩
    have : j ≠ 0 := notMem_singleton.1 h
    fin_cases j <;> simp at this ⊢
  all_goals
    refine fun m i τ h => ⟨rfl, fun e => ?_⟩
    simp only [update_apply] at h
    split_ifs at h <;> simp_all

end SeedEngine.Specified.Witness.Joining
