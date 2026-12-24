import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Calls
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Deals
/-! # Part (b) on real messages, the points and the commitment of h: the points that are gathered -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Graupel.Keygen.Whole.Order (Takes)
open Wire.Guard (leaves_keep inside_stream turned_snd after_vows)
open Wire.Guard.Deal (among_count turned_off peer_of_follows said_back dealing speak_deal cellAt valueAt dealing_cell dealing_one)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {i j : Party} {C : Finset Party}
namespace Dealer

/-- A cell on which the tables agree and that holds no tag. -/
def Free (h : Party) (k : Wire.Desk Λ) (c : Secret Λ) : Prop := ¬ Apart h k c ∧ ∀ n i j u s, c ≠ .inl (n, j, i, .tag u s)
/-- The cell of a point from i to j is free, unless h deals it to a party that has not fallen. -/
theorem free_flow (O n) {u} (c : (∃ s d, u = .point s d) ∨ ∃ s d, u = .encrypt s d) (l : i ≠ h ∨ j ∈ k.fallen) :
    Free h k (.inl (turned O (n, i, j, u))) := by
  have inp := turned_snd O (n, i, j, u)
  generalize turned O (n, i, j, u) = z at inp
  obtain ⟨n', z⟩ := z
  obtain rfl : z = _ := inp
  refine ⟨?_, ?_⟩
  · rintro ⟨j', m, d⟩
    rcases c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact l.elim (· d.1) fun l => m (d.2.1 ▸ l)
  · rintro _ _ _ _ _ ⟨⟩; rcases c with ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
theorem midway_free {X n} {x x' : Ground Λ U} {z z' V} (c : Midway h P e k B i X n x V z) (q : Quiet P (Free h k) x x' z z') :
    Midway h P e k B i X n x' V z' := c.quiet q (fun _ m => m.1) fun _ _ _ _ _ m => (m.2 _ _ _ _ _ rfl).elim
/-- A read of a cell that is set leaves the tables alone. -/
theorem read_set {x : Ground Λ U} {c : Secret Λ} {u} (m : x.2.2.1 c = some u) (a) :
    pieces h U e S (.inr (.inr (.read ⟨c, a⟩))) x = .pure (u, x) := by
  rw [pieces_read]
  unfold Keygen.Links.Plant.planted
  simp only [m, PMF.pure_map]
/-- A real call that reads one stream. -/
theorem real_read {c : Keygen.Links.Prim Λ} {w : Store Λ} {inp} {f : Lines → c.Ans}
    (m : Ring.answer N ∅ c w.1 = (fun u => (f u, w.1)) <$> w.1.stream ∅ i j inp) (who : caller c = i) (out : outs C w.2 c = w.2) :
    (real P C c w : Pieces Λ T N F _) =
      (fun u : Lines => (f u, w)) <$> readAt ⟨.inl (turned (w.2 i) ((w.1.names i j, min i j, max i j), inp)), none⟩ := by
  rw [real_eq, m, who, out, Ring.stream, if_neg (notMem_empty _)]
  rfl
theorem real_set {c : Keygen.Links.Prim Λ} {w : Store Λ} {x : Ground Λ U} {u inp} {f : Lines → c.Ans}
    (m : Ring.answer N ∅ c w.1 = (fun u => (f u, w.1)) <$> w.1.stream ∅ i j inp) (who : caller c = i) (out : outs C w.2 c = w.2)
    (set : x.2.2.1 (.inl (turned (w.2 i) ((w.1.names i j, min i j, max i j), inp))) = some u) :
    lawWith (pieces h U e S) (real P C c w) x = .pure ((f u, w), x) := by
  rw [real_read m who out, lawWith_map, law_readAt, read_set set, PMF.pure_map]
end Dealer
open Dealer
theorem gathering : Gathering := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i B n x V z p c heard r
  have me := c.order.me i
  have hi := mem_honest.1 c.mem
  let Inv (_ : ℕ) (s : Store Λ × Ground Λ U) (t : Vault Λ × Tables Λ U) : Prop := s.1 = k.vault.store ∧ t.1 = V ∧
    Midway h P e k B i (Wire.Guard.Tested k i) n s.2 V t.2 ∧ s.2.2.1.1 = x.2.1.1
  refine map_on ((among_count (Inv := Inv) (fun _ _ _ _ => id) ?_ ⟨rfl, rfl, c, rfl⟩).imp fun _ _ _ _ m => ⟨by rw [m.1], m.2⟩)
  rintro j ⟨w, x'⟩ ⟨V', z'⟩ ⟨lt, ne⟩ ⟨l₁, l₂, c', G⟩
  dsimp only at l₁ l₂ c' G
  subst w V'
  rw [me] at ne ⊢
  by_cases q : j = h
  · subst q
    have echo := heard.echo (.inl r) j (Plays.lead_honest fit c.order.safe) ne
    have now := c.order.now i (by omega)
    rw [r] at echo now
    have dealt : (k.seats i).dealt = (k.seats j).dealt :=
      ((c.order.sent _ _ _ _ now).dealt (by omega)).trans ((c.order.sent _ _ _ _ echo.1).dealt (by omega)).symm
    have did : k.dealt := c.order.dealt.2 (said_back c.order (ι := 28) (by omega) (by rw [echo.1]; rfl))
    have cell : x'.2.2.1 (.inl (dealCell T N j k i)) = some (dealValue T N j e k i) := by
      refine ((c'.cells.deals i hi.2).2 _ ?_).trans (if_pos ⟨did, ⟨hi.1, ne.symm⟩, rfl⟩)
      unfold dealCell; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    have off {u} : turned (k.vault.store.2 i) ((k.vault.store.1.names i j, min i j, max i j), u) =
        ((Wire.Guard.names k j i, min j i, max j i), u) := by
      rw [turned_off (fun m => hi.2 (c.order.out i m)) fun m => c.order.safe (c.order.out i m), echo.2.1, min_comm, max_comm]; rfl
    have given : V.given = k.vault.given := by rw [c.vault]
    rw [dealCell, ← dealt, dealValue] at cell
    by_cases m : i ∈ follows T N j
    · rw [if_pos m, if_pos m, ← off] at cell
      rw [if_pos m]
      refine call_on (c := .inr (.point i j false _)) ?_
      rw [show laying j P o e k.fallen (.inr (.point i j false _)) _ = real P k.fallen (.point i j false _) _ from if_neg (by simp),
        real_set (f := (·.2.1)) rfl rfl rfl cell, guarded, if_pos ⟨rfl, by simp⟩]
      exact Coupled.pure ⟨by rw [given]; rfl, rfl, rfl, c', G⟩
    · rw [if_neg m, if_neg m, ← off] at cell
      rw [if_neg m]
      refine call_on (c := .inr (.decrypt i j _ _)) ?_
      rw [show laying j P o e k.fallen (.inr (.decrypt i j _ _)) _ = real P k.fallen (.decrypt i j _ _) _ from rfl,
        real_set (f := (_ - ·.2.1)) rfl rfl rfl cell, guarded, if_pos rfl]
      exact Coupled.pure ⟨by rw [given]; dsimp only [standing, Option.getD]; abel, rfl, rfl, c', G⟩
  rw [← c'.store]
  have fin {α : Type} {r : α × _} {r'} (m : Still P (Free h k) V x' z' r r') : r.1 = r'.1 ∧ Inv (j + 1) r.2 r'.2 :=
    ⟨m.1, m.2.1.trans c'.store, m.2.2.1, midway_free c' m.2.2.2, m.2.2.2.left.trans G⟩
  split_ifs
  · refine (plain_on keep (c := .point i j false _) (if_neg (by simp)) ?_ (Wire.Guard.Inside.map (inside_stream _ _ _ _
      (free_flow _ _ (.inl ⟨_, _, rfl⟩) (.inl q)))) (leaves_keep _) rfl c'.below fun z m => c'.cells.same z m.1).imp fun _ _ _ _ => fin
    rw [guarded, if_neg fun m => q m.1, if_neg (by simp)]
    exact (congrArg (· <$> _) (funext fun _ => by rw [if_neg (by simp)]; rfl)).trans (id_map _)
  · exact (plain_on keep (c := .decrypt i j _ _) rfl (if_neg q) (Wire.Guard.Inside.map (inside_stream _ _ _ _
      (free_flow _ _ (.inr ⟨_, _, rfl⟩) (.inl q)))) (leaves_keep _) rfl c'.below fun z m => c'.cells.same z m.1).imp fun _ _ _ _ => fin
end Graupel.Adaptive.Keygen.RoundsBack.Guard
