import MoulinHelped.Sealed.OnBytes.ChosenMoves.Secret
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreJoin
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbers
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.More
import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.Light.Proof
import MoulinHelped.Sealed.OnBytes.Proof.Secret
/-! # Keys and shares: the steps that read a guess from the output -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open MoulinMajority
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinHelped.Approvals (pubs)
open Moulin.Proof.Box (Ora X Finds)
variable {G : Setup} {W : Wire G}

def Seats.Keeps (s : Seats W) (i : Party G) (k : KeyInfo) (P : Vals → Prop) : Prop := ¬ s.log.Corrupt i ∧ ∃ y ∈ (s.desk i).records, y.1 = k ∧ P y.2.1
def sighted : Guess G → Seats W → X Bool
  | .key k x, s => .ask (Ora.a k.rho) fun A => .ret (decide ((Stored s.log k ∧ Finds A k.t x) ∧ Budget s.log ∧ Capped s.log))
  | .modP i k x, s => pure (decide (s.Keeps i k (fun v => x = both fun c => (v c).1) ∧ Budget s.log ∧ Capped s.log))
  | .modQ i k x, s => pure (decide (s.Keeps i k (fun v => ∀ c, x c = (v c).2) ∧ Budget s.log ∧ Capped s.log))
def naming (G : Setup) : Pick G (Guess G) := fun same a d l => a.win (d.place same l)
theorem sighted_lost (o : (z : Ora) → z.Ans) (a : Guess G) (s : Seats W) (b : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (sighted a s) true = 0 := by
  cases a <;> exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
/-- A share with the public part k stands at its place. -/
theorem at_place {d : Dict G} {z : GameState G} (t : d.stored = z.2.stored.map (·.2.1)) {i k j} (m : (j, k) ∈ pubs z) (hj : ∀ j' ∈ i, j = j') :
    ∃ y ∈ z.2.stored[d.place true (pubs z) i k]?, y.2.1 = k ∧ ∀ j' ∈ i, y.1 = j' := by
  have st : k ∈ d.stored := by rw [t]; obtain ⟨y, my, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨y, my, congrArg Prod.snd e⟩
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 = d.key true k ∧ ∀ j ∈ i, x.1 = j)) ⟨_, m, decide_eq_true ⟨rfl, hj⟩⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  rw [Dict.place, if_pos st]
  generalize (pubs z).findIdx _ = no at lt ox ⊢
  have lt' : no < z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs z)[no] = (z.2.stored[no].1, z.2.stored[no].2.1) from List.getElem_map _] at ox
  exact ⟨_, List.getElem?_eq_getElem lt', ox⟩
theorem kept_at {w : Core.Both W} {m} (J : w.Inv m) {i k P} (h : w.S.Keeps i k P) : ∃ y ∈ w.z.2.stored[w.d.place true (pubs w.z) (some i) k]?, P y.2.2 := by
  obtain ⟨c, y, my, rfl, p⟩ := h
  have hi : i ∉ G.corrupt := fun u => c (J.static.log ▸ (J.static.bad i).2 u)
  obtain ⟨x, mx⟩ := Core.record_low J hi my
  obtain ⟨z, e, e₁, e₂⟩ := at_place (i := some i) J.static.tidy.stored (List.mem_map.2 ⟨_, mx, rfl⟩) (fun _ u => Option.some.inj u)
  obtain ⟨j, k, v⟩ := z
  cases e₁; cases e₂ i rfl
  exact ⟨_, e, (J.stores.game _ hi y my).2 v (List.mem_of_getElem? e) ▸ p⟩
theorem sighted_ends (o : (z : Ora) → z.Ans) (a : Guess G) (w : Core.Both W) (m) (J : w.Inv m) :
    fixed o (sighted a w.S) true ≤ fixed o (KeyOnly.stock true true (naming G true a w.d (pubs w.z)) w.z.2) true := by
  cases a with
  | key k x =>
    by_cases s : Stored w.S.log k
    swap; · exact (PMF.pure_apply_of_ne _ _ fun u => s (of_decide_eq_true u.symm).1.1).trans_le zero_le
    obtain ⟨j, mj⟩ := Core.stored_low J s
    obtain ⟨⟨_, _, _⟩, e, rfl, -⟩ := at_place (i := none) J.static.tidy.stored mj nofun
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, Option.mem_def.1 e, Option.elim, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le (·.1.2)
  | modP i k x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun u => kept_at J u.1
  | modQ i k x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun u => kept_at J u.1
open Core.Numbers in
theorem sighted_same (d σ d' σ') (h : Core.Numbers.Paired (G := G) d σ d' σ') (a : Guess G) :
    KeyOnly.stock true true (naming G true a d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 =
      KeyOnly.stock true true (naming G false a d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2 := by
  have F := h.ds.fair
  have e : d.place true (σ.1.2.stored.map fun y => (y.1, y.2.1)) = d'.place false (σ'.1.2.stored.map fun y => (y.1, y.2.1)) := by
    funext i k
    rw [Dict.place, Dict.place, h.stored']; split_ifs with m
    · rw [List.findIdx_map, List.findIdx_map]
      exact rel_findIdx h.sr.stored fun a b v => decide_eq_decide.2 (and_congr (F.iff _ _ _ _ v.2.1 (h.key m)).1 (by rw [show a.1 = b.1 from v.1]))
    · rw [List.length_map, List.length_map, h.sr.stored.length_eq]
  rw [naming, naming, e]
  generalize d'.place false _ = pl
  have two (n : ℕ) := rel_get h.sr.stored n
  cases a with
  | key k x =>
    simp only [Guess.win, KeyOnly.stock, adversaryWins]; congr 1
    have := two (pl none k); revert this
    rcases σ.1.2.stored[pl none k]? with _ | ⟨j, l, x⟩ <;> rcases σ'.1.2.stored[pl none k]? with _ | ⟨j', l', x'⟩ <;> rintro ⟨⟩
    · rfl
    rename_i v; obtain ⟨-, e₁, e₂⟩ := F.same _ _ v.2.1
    simp only [Option.elim] at e₁ e₂ ⊢; rw [e₁, e₂]
  | modP i k x =>
    simp only [Guess.win, KeyOnly.stock, adversaryWins]; congr 1
    have := two (pl (some i) k); revert this
    rcases σ.1.2.stored[pl (some i) k]? with _ | y <;> rcases σ'.1.2.stored[pl (some i) k]? with _ | y' <;> rintro ⟨⟩
    · rfl
    rename_i v; simp only [Option.mem_def, Option.some.injEq, exists_eq_left', show y.2.2 = y'.2.2 from v.2.2]
  | modQ i k x =>
    simp only [Guess.win, KeyOnly.stock, adversaryWins]; congr 1
    have := two (pl (some i) k); revert this
    rcases σ.1.2.stored[pl (some i) k]? with _ | y <;> rcases σ'.1.2.stored[pl (some i) k]? with _ | y' <;> rintro ⟨⟩
    · rfl
    rename_i v; simp only [Option.mem_def, Option.some.injEq, exists_eq_left', show y.2.2 = y'.2.2 from v.2.2]
end MoulinHelped.Sealed.OnBytes.ChosenMoves
