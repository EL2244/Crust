import Cost.Proof.ShapeDep
import Rime.Counted.Proof.Protocol.Msg
import Rime.Counted.Proof.Protocol.Piece
open Common Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

section
variable {Q : Type} {R : Q → Type} {J : Port Q R} {f : α → OptionT (Prog Q R) β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β}
theorem bindI {p : OptionT (Prog Q R) α} {T} [h : _root_.Cost.Ex E δ J v p.run T c m] [AsMaybe T r]
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (p >>= f).run (maybe r') (orFail c c') (m + m' + 11) := bindO h h'
theorem holdI (r : _root_.Cost.Rep α) {y : α} [h : Want E v y r c m] (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (pure y >>= f).run (maybe r') (.comp c' (.pair .id c)) (m + m' + 3) := Ex.once (fun y => (f y).run) h.out h'
theorem endI {y : β} [h : Want E v y r' c m] : _root_.Cost.Ex E δ J v (pure y : OptionT (Prog Q R) β).run (maybe r') (.pair (.num 1) c) (m + 3) :=
  have := h.out; Ex.optPure
theorem testI {G : Setting} {T : Signer G} {J : Port (Ora T) Ora.Ans} {P : Prop} {p : Y T β} [h : WantCode E v P b c m]
    (h' : P → _root_.Cost.Ex E δ J v p.run (maybe r') c' m') : _root_.Cost.Ex E δ J v (test P >>= fun _ => p).run (maybe r') (.ite c c' (.num 0)) (m + m' + 2) :=
  exThen h.out h'
end

instance exPiece' [Lends E x φ] {K : Key} {d : Dig} {C : PieceSet x.G} [h : Field E v (K, d, C) s c m] : _root_.Cost.Ex E δ (textPort θ φ) v (piece K d C).run
    (maybe (both (sized 7) (pairs 9))) (.comp (piece_made' x).code c) (m + (piecePrice x).at φ + 1) :=
  Ex.from h.out fun _ u => u.1 ▸ (piece_made' x).spec E φ θ δ K d C
instance evPartyCount [L : Lends E x φ] : Ev E v x.ρ.n (upto 5) (cst 3 x.ρ.n) 4 := ev_cst (rows_of L.row).2.2.1 (by decide)
instance (priority := 700) leAddHold [h : Le (a + 6) b] : Le (a + hold x) b := ⟨by have := h.out; have := hold_le (x := x); omega⟩
def quorums (i : Party x.G) : List (SignerSet x.G) := (sets x.ρ.n x.ρ.t).filter (i ∈ ·.1)
theorem quorums_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (quorums i).length ≤ hold x := by
  have m {S} (g : S ∈ quorums i) : i ∈ S.1 := by simpa using (List.mem_filter.1 g).2
  have u : ((quorums i).map (·.1.erase i)).toFinset ⊆ powersetCard (x.ρ.t - 1) (univ.erase i) := fun S hS => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS)
    exact mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem (m hC), C.2]⟩
  have := card_le_card u
  have d : (quorums i).Nodup := nodup_sets.filter _
  rw [List.toFinset_card_of_nodup (d.map_on fun S g S' g' e => Subtype.ext (by rw [← insert_erase (m g), e, insert_erase (m g')])),
    List.length_map, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  refine this.trans ?_
  unfold hold
  exact (by decide : ∀ ρ ∈ Rime.rows, (ρ.n - 1).choose (ρ.t - 1) ≤ if ρ.t < ρ.n then 6 else 1) _ h
instance evQuorums [L : Lends E x φ] {i : Party x.G} [h : Ev E v i (sized a) c m] :
    Ev E v (quorums i) (many (sized 6) (hold x)) (atParty (fixed (quorums (x := x)) 221) c) (m + 221 + 45) := ev_lists (quorums_le L.row) hold_le h
theorem all_quorums (i : Party x.G) (p : SignerSet x.G → Prop) : (∀ S : SignerSet x.G, i ∈ S.1 → p S) ↔ ∀ S ∈ quorums i, p S := by
  simp [quorums, mem_sets]
instance mkHeld [Lends E x φ] {i : Party x.G} {ks K : Key} {f : PieceSet x.G → Pair} {g : Party x.G → Key} {r c₁ m₁} [h : Field E v (i, ks) s c m]
    [h' : Ev E v f r c' m'] [t : _root_.Cost.Sub r pieces] [h₁ : Field E v (K, g) b c₁ m₁] : Ev E v (⟨⟨i, ks, f⟩, K, g⟩ : Rime.Held x.G) holder
      (.pair (.comp regroup (.pair c c')) c₁) (m + m' + 12 + m₁ + 1) :=
  ((((h.out.two h').comp (m' := 9) (e' := ()) (r' := fun _ w => w = code (i, ks, f) ∧ ∀ C, Slim 9 (f C)) fun _ ⟨_, _, e, u, u'⟩ =>
    ⟨_, 9, by rw [e, u.1, (t.out _ _ u').1]; rfl, ⟨rfl, (t.out _ _ u').2⟩, le_rfl⟩).two h₁.out).as
    fun _ ⟨_, _, e, u, u'⟩ => ⟨by rw [e, u.1, u'.1]; rfl, u.2⟩).le (by omega)

def loadTwin (P : Public x.G) (i : Party x.G) (l : List Key) : Y x.T (Rime.Held x.G) := do
  let z : Key × Key ← H (.rootKey (l.getD 0 0)); let A ← expandA P.rho
  let f : Party x.G → Key ← pure fun j => if j = i then 0 else l.getD (1 + (others i).idxOf j) 0
  let y ← keyId z.1 P.sid i i; test (y = (P.ids i).1)
  all (others i) fun j => do
    let y ← keyId (f j) P.sid i j; test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some y)
  let t ← (held i).mapM fun C => piece (l.getD (1 + (x.ρ.n - 1) + (held i).idxOf C) 0) P.sid C
  let g : PieceSet x.G → Pair ← pure fun C => (t[(held i).idxOf C]?.map (·.2)).getD 0
  test (∀ C ∈ held i, Common.image A (g C) = P.img C)
  test (∀ S ∈ quorums i, keyCheck x.ρ.nb x.ρ.nom x.ρ.tilt x.ρ.off (shareOf g i S))
  pure ⟨⟨i, z.2, g⟩, z.1, f⟩
theorem load_twin (P : Public x.G) (i : Party x.G) (l : List Key) : load P i l = loadTwin P i l := by
  simp only [load, loadTwin, pure_bind, ← all_quorums, true_and, ne_eq, ite_not, if_true, not_true, false_implies, and_true]
instance evMinParty {i j : Fin n} [h : Ev E v (if i ≤ j then i else j) (sized a) c m] : Ev E v (min i j) (sized a) c m := min_def i j ▸ h
instance evMaxParty {i j : Fin n} [h : Ev E v (if i ≤ j then j else i) (sized a) c m] : Ev E v (max i j) (sized a) c m := max_def i j ▸ h
theorem load_made' (x : Caps) : Made 140000 fun c => ∀ E φ [Lends E x φ] θ δ (P : Public x.G) (i : Party x.G) (l : List Key) w, PubOk P →
    many (sized 258) 15 l w → _root_.Cost.Ex E δ (textPort θ φ) (pair (code (P, i)) w) (load P i l).run (maybe holder) c ((loadPrice x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ P i l w g₀ g => ?_, ?_⟩
  · have : Has public' P (code P) := ⟨rfl, g₀⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (many (sized 258) 15) l w := ⟨g⟩
    rw [load_twin, loadTwin]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply Ex.after (c' := regroup) (k := 9) (u := pair (code P) (pair (code i) w)) (e := rfl)
      apply bindI; intro z; apply bindI; intro A; apply holdI (listed (sized 258)); intro f
      apply bindI; intro y; apply testI; intro _
      apply bindI; intro _; apply bindI; intro t; apply holdI (bySets (pairs 9)); intro g
      apply testI; intro _; apply testI; intro _; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [piecePrice, loadPrice, draws, redraw, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol
