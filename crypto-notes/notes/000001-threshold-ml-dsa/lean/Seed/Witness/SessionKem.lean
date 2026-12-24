import Seed.Proof.SessionKemPlant
import Seed.Witness.SessionFrame
/-! # The layer with a real KEM: its premises can be met, its terms are small, and the reduction sees a weak KEM -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Real

/-- A KEM whose ciphertext is its key. -/
def plainKem (K : Type) : Kem Unit K Unit Unit K K := ⟨fun _ => ((), ()), fun _ c => (c, c), fun _ c => c⟩
theorem plain_kem (K : Type) [Fintype K] [Nonempty K] :
    Spread (plainKem K) (1 / Fintype.card K) ∧ (plainKem K).fails = 0 :=
  ⟨fun _ κ => le_of_eq (by
    rw [Seed.share]
    congr 1
    exact_mod_cast card_eq_one.2 ⟨κ, by ext; rw [Seed.Uq.mem_filter']; simp [plainKem]⟩), by simp
        [Kem.fails, Seed.share, plainKem]⟩
/-- A frame of 25 parties meets the premises, with a KEM that never fails and whose keys are uniform. -/
theorem kem_fits {U V : Type} [Fintype U] [Fintype V] (c : ℕ) (row : U → V) (keyed : V → Prop) :
    Frame.Ok (A := kinds Unit Unit Key Unit Key) (sizedFrame 25 8 17 c row keyed) 25 3268760 (1 / 3329 ^ 21)
      (1 / 3329 ^ 36) ∧ Spread (plainKem Key) (1 / Fintype.card Key) ∧ (plainKem Key).fails = 0 :=
  ⟨text_frame_ok c row keyed, plain_kem Key⟩
/-- At 128 parties, 2^47 links, 2^40 keys, 2^20 parties, 2^64 calls and 2^43 rounds, with a failure rate of 2^-174,
values of 32 bytes and γ = 2^-249, the added terms but the advantages are below 2^-126. -/
theorem added_small : let t : ℝ := 2 ^ 64 + (128 + 2) ^ 2 * 2 ^ 43
    2 ^ 47 * (1 / 2 ^ 174 + 2 ^ 40 / 2 ^ 512 + 2 * t / 2 ^ 256 + 2 * t / 2 ^ 256) + 2 ^ 20 * (2 * t / 2 ^ 256) +
      2 * 2 ^ 64 * (1 / 2 ^ 249) + 2 * 2 ^ 40 * (1 / 2 ^ 174) ≤ (1 : ℝ) / 2 ^ 126 := by
  rw [show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 from pow_add 2 256 256]
  norm_num

variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Dg Y : Type} {k : ℕ} [Fintype L] [Fintype K]
  [Nonempty K] {w : Frame p Pr (kinds L Unit K Unit K) K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U]
  [Fintype V] [Fintype P] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg]
  (proc : F → Pr) (s : S)
/-- The processes in l join. -/
def joinAll {α : Type} (f : Prog (KCall w Dg) (KCall.Reply Y) α) : List Pr → Prog (KCall w Dg) (KCall.Reply Y) α
  | [] => f
  | π :: l => .ask (.game (.round π fun _ => none)) fun _ => joinAll f l
def joinCalls (l : List Pr) : List (KCall w Dg) := l.map fun π => .game (.round π fun _ => none)
theorem val_joinAll {α : Type} (rep g) (f : Prog (KCall w Dg) (KCall.Reply Y) α) (l : List Pr) (xs) :
    Tree.val rep g (joinAll f l) xs = Tree.val rep g f (joinCalls l.reverse ++ xs) := by
  induction l generalizing xs with
  | nil => rfl
  | cons π l ih => simp [joinAll, Tree.val, ih, joinCalls]
theorem joined (W : World w) (z : Draws w Dg Y) (l : List Pr) (hl : l.Nodup) :
    (kst W z (joinCalls l)).book = {} ∧
      (∀ π, (kst W z (joinCalls l)).mem π = if π ∈ l then { last := some .join } else {}) ∧
      (kst W z (joinCalls l)).log = l.map fun π => (π, .sid (w.attempt π), .join () (.inl π)) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl, rfl⟩
  | cons π l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (List.nodup_cons.1 hl).2
    have e : kout W z (kst W z (joinCalls l)) π (fun _ => none) = some ({ last := some .join },
        .sid (w.attempt π), .join () (.inl π), fun _ => none, fun _ => none) := by
      rw [kout_eq, if_pos ⟨by rw [h1]; exact notMem_empty _, .inl (by rw [h1]; exact notMem_empty _)⟩, h2,
        if_neg (List.nodup_cons.1 hl).1]
      rfl
    rw [show joinCalls (π :: l) = .game (.round π fun _ => none) :: joinCalls l from rfl, kst_cons, kstep_round, e]
    refine ⟨h1, fun ρ => ?_, by simp only [h3]; rfl⟩
    by_cases a : ρ = π
    · simp [a]
    · simp [h2, a]
theorem deal_eq {τ : Types} {q : Plan p τ} {e : Env p τ} {m : Member p τ} {x : Inbox p τ} {J}
    (hJ : listIn e.s x = J) (h1 : p.T e.s ≤ #(dom (p := p) e.s J)) (h2 : J e.me = some ((q.kem.keygen
        e.seed).1, e.vk)) :
    deal q e m x = some ({ m with last := some .deal, joins := J },
      .run (runOf q e { m with last := some .deal, joins := J }),
      .deal (dealing q e { m with last := some .deal, joins := J }),
      parts q e { m with last := some .deal, joins := J }, fun _ => none) := by
  subst hJ
  exact if_pos ⟨h1, h2⟩
/-- The joins of the whole committee. -/
def allJoins : Inbox p (τ w Dg) := fun j =>
  if j ∈ p.committee s then some (.join () (.inl (proc j)), none, none) else none
/-- All join, i deals, and the ciphertext to j goes to H as a key. -/
def reader (i j : F) : Prog (KCall w Dg) (KCall.Reply Y) Unit :=
  joinAll (.ask (.game (.round (proc i) (allJoins proc s))) fun y => .ask (.game (.hashStream (choice ‹_›) i j
    (((y.bind (·.2.2.1 j)).map (·.1)).getD (choice ‹_›)))) fun _ => .ret ()) ((p.committee s).toList.map proc)

/-- If ciphertexts show their keys, the reduction for a link of the dealing says true in the first world of IND-CCA. -/
theorem reduction_sees (hp : ∀ j ∈ p.committee s, w.attempt (proc j) = s ∧ w.point (proc j) = j)
    (hT : p.T s ≤ #(p.committee s)) {i j : F} (hi : i ∈ p.committee s) (hj : j ∈ p.committee s) (hij : j ≠ i)
    (real : Bool) : (plainKem K).cca (toCca real (plainKem K) (proc i, .inl (proc j))
      (reader (w := w) (Dg := Dg) (Y := Y) proc s i j)) true = 1 := by
  rw [cca_eq, Tree.prob_toReal]
  refine (Tree.mean_congr fun ω => ?_).trans (Tree.mean_const 1)
  set W := QW (plainKem K) (proc i, .inl (proc j)) true ω
  set l := ((p.committee s).toList.map proc).reverse
  have nd : l.Nodup := List.nodup_reverse.2 (((p.committee s).nodup_toList).map_on fun a ha b hb e => by
    rw [← (hp a (mem_toList.1 ha)).2, e, (hp b (mem_toList.1 hb)).2])
  have ml : ∀ a ∈ p.committee s, proc a ∈ l := fun a ha => List.mem_reverse.2 (List.mem_map_of_mem (mem_toList.2 ha))
  obtain ⟨h1, h2, h3⟩ := joined W ω.2.1.2 l nd
  set σ := kst W ω.2.1.2 (joinCalls l)
  have hm : σ.mem (proc i) = { last := some .join } := by rw [h2, if_pos (ml i hi)]
  have hx : inbox ω.2.1.2 σ (proc i) (allJoins proc s) = allJoins proc s := by
    funext a
    unfold inbox allJoins
    split_ifs with ha
    · refine Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true ⟨?_, trivial⟩⟩
      rw [Counts, if_pos (by rw [hm]), (hp i hi).1]
      exact ⟨ha, .inr ⟨proc a, (hp a ha).1, (hp a ha).2, by
        rw [h3]; exact List.mem_map.2 ⟨_, ml a ha, by rw [(hp a ha).1]⟩⟩⟩
    · rfl
  let J : Joins (F := F) w.τ := fun a => if a ∈ p.committee s then some ((), .inl (proc a)) else none
  have hJ : listOf ω.2.1.2 σ (proc i) (allJoins proc s) = J := by
    rw [listOf, if_pos (by rw [hm]), hx, (hp i hi).1]
    funext a
    by_cases ha : a ∈ p.committee s <;> simp [listIn, allJoins, J, ha]
  have hd : dom (p := p) (w.attempt (proc i)) J = p.committee s := by
    rw [(hp i hi).1]
    exact filter_true_of_mem fun a ha => by simp [J, ha]
  have hA : Allowed σ (proc i) := ⟨by rw [h1]; exact notMem_empty _, .inl (by rw [h1]; exact notMem_empty _)⟩
  have e : kout W ω.2.1.2 σ (proc i) (allJoins proc s) = some ({ last := some .deal, joins := J },
      .run (runOf (kplan W ω.2.1.2) (kenv W ω.2.1.2 (proc i) J) { last := some .deal, joins := J }),
      .deal (dealing (kplan W ω.2.1.2) (kenv W ω.2.1.2 (proc i) J) { last := some .deal, joins := J }),
      parts (kplan W ω.2.1.2) (kenv W ω.2.1.2 (proc i) J) { last := some .deal, joins := J }, fun _ => none) := by
    have e' := hJ
    rw [listOf, if_pos (by rw [hm])] at e'
    rw [kout_eq, if_pos hA, hJ, hm]
    exact deal_eq e' (by change p.T (w.attempt _) ≤ #(dom (w.attempt _) J); rw [hd, (hp i hi).1]; exact hT)
      (by change J (w.point _) = _; rw [(hp i hi).2]; exact if_pos hi)
  have is : Link.Is W.fr (proc i, .inl (proc j)) (w.attempt (proc i), J) (w.point (proc i)) j false :=
    ⟨rfl, rfl, by change J (w.point _) = _; rw [(hp i hi).2]; exact if_pos hi, (hp j hj).2.symm, rfl,
      by rintro _ ⟨⟩; exact if_pos hj⟩
  have ct : ((parts (kplan W ω.2.1.2) (kenv W ω.2.1.2 (proc i) J) { last := some .deal, joins := J } j).map
      (·.1)) = some (challenge (plainKem K) true ω.1).2 := by
    have hm' : j ∈ (members (kenv W ω.2.1.2 (proc i) J) { last := some .deal, joins := J }).erase
        (kenv W ω.2.1.2 (proc i) J).me := mem_erase.2 ⟨by change j ≠ w.point _; rwa [(hp i hi).2], hd.ge hj⟩
    rw [parts, if_pos hm', capsule, show ({ last := some .deal, joins := J } : Member p (τ w Dg)).joins j =
      some ((), .inl (proc j)) from if_pos hj]
    have c1 : W.1.2.2 (w.attempt (proc i), J) (w.point (proc i)) j false = ω.2.2 := if_pos is
    have c2 : W.2.encaps () ω.2.2 = challenge (plainKem K) true ω.1 := if_pos rfl
    have c3 : (W.2.encaps () ω.2.2).1 = (challenge (plainKem K) true ω.1).2 := by rw [c2]; rfl
    exact congrArg some ((congrArg (fun m => (W.2.encaps () m).1) c1).trans c3)
  rw [reader, val_joinAll, List.append_nil]
  simp only [Tree.val]
  rw [if_pos, ENNReal.toReal_one]
  refine ⟨_, _, List.suffix_rfl, ?_, ?_⟩
  · rw [kst_cons, kstep_round, e]
    rintro (a | a | ⟨-, d, y, a, -⟩)
    · exact notMem_empty _ (h1 ▸ a : proc i ∈ ({} : w.Book).exposed)
    · exact notMem_empty _ (h1 ▸ a : proc j ∈ ({} : w.Book).exposed)
    · rcases List.mem_cons.1 a with a | a
      · cases a
      · rw [h3] at a
        obtain ⟨_, -, a⟩ := List.mem_map.1 a
        cases a
  · have : repOf real (QW (plainKem K) (proc i, .inl (proc j)) true) (·.2.1.2) ω (joinCalls l)
        (.game (.round (proc i) (allJoins proc s))) = (kout W ω.2.1.2 σ (proc i) (allJoins proc s)).map (·.2) := rfl
    rw [this, e]
    exact congrArg (fun o : Option K => some (o.getD _)) ct
end Seed.Witness.Session
