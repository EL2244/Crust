import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.LinkKeepField
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
open MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {l : Link G} {x : Cut G} {common private' : Bytes}

theorem bytes_zip (ps) : ∀ (L : List (Party G)) (c : List Bytes), L.Nodup → c.length = L.length →
    L.map (Cut.bytes ⟨(L.map fun j => (Field.nonces, some j)).zip c, ps⟩) = c
  | [], [], _, _ => rfl
  | j :: L, y :: c, n, e => by
    rw [List.map_cons]
    refine congrArg₂ _ (by simp [Cut.bytes, Cut.listed]) ?_
    rw [← bytes_zip ps L c (List.nodup_cons.1 n).2 (by simpa using e)]
    refine List.map_congr_left fun i m => ?_
    have : j ≠ i := fun u => (List.nodup_cons.1 n).1 (u ▸ m)
    rw [bytes_zip ps L c (List.nodup_cons.1 n).2 (by simpa using e)]
    simp [Cut.bytes, Cut.listed, this]
theorem nonces_eq (ok : l.task.Ok) (n : l.n = 0) (c : l.attempts = 0) (h : l.cut common private' = some x) :
    (l.task.partyList ++ l.task.receiverList).map x.bytes = pieces (.replicate (common.length / 64) 64) common := by
  have u := (cut_parts h).1
  rw [(no_tag_first n c).1] at u
  generalize l.task = t at ok u
  have e : ((t.rounds.getD 0 []).flatMap fun f => ((f.senders t).map some ++ [none]).zip (f.common t) |>.map (f, ·)) =
      (t.partyList ++ t.receiverList).map fun j => (Field.nonces, some j, (([] : Form), 64)) := by
    have (L : List (Party G)) : ((L.map some ++ [none]).zip (L.map fun _ => (([] : Form), 64))).map (fun y : Option (Party G) × Form × ℕ => (Field.nonces (G := G), y)) =
        L.map fun j => (Field.nonces, some j, (([] : Form), 64)) := by induction L <;> simp_all
    rcases t with _ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | _ <;> simp only [Task.rounds, List.getD_cons_zero, List.cons_append, List.flatMap_cons, Field.common, Field.senders,
      List.zip_nil_right, List.map_nil, List.flatMap_nil, List.append_nil, this]
  simp only [csOf, e, Option.map_eq_some_iff, List.map_map, Function.comp_def] at u
  obtain ⟨p, hp, e'⟩ := u
  obtain ⟨fl, f₂⟩ := Byte.cut_sound _ _ _ hp
  have len : p.length = (t.partyList ++ t.receiverList).length := by simpa using f₂.length_eq.symm
  have f₃ : List.Forall₂ (fun n (y : Bytes) => y.length = n) (.replicate p.length 64) p := by
    rw [List.forall₂_map_left_iff] at f₂
    generalize t.partyList ++ t.receiverList = L at f₂
    clear len e' hp fl
    induction f₂ with
    | nil => exact .nil
    | cons a _ ih => exact .cons a.1 ih
  have cl : common.length / 64 = p.length := by
    have : ∀ q : List Bytes, List.Forall₂ (fun n (y : Bytes) => y.length = n) (.replicate q.length 64) q → q.flatten.length = 64 * q.length := by
      intro q; induction q with
      | nil => simp
      | cons a q ih => intro u; rw [List.length_cons, List.replicate_succ] at u; cases u with | cons a b => simp [a, ih b]; omega
    rw [← fl, this p f₃]; omega
  rw [cl, ← fl, Byte.pieces_flatten _ _ f₃]
  rcases x with ⟨cs, ps⟩; cases e'
  exact bytes_zip ps _ p (all_nodup ok) len
theorem stored_fields (g : G.Ok) (ok : l.task.Ok) (m : l.party ∈ honest l.task) {n} (u : Stores l.task l.party n) (e : l.n = n + 1) (c : l.attempts = 0) :
    ∃ S, l.fields = [.echo "stored" S S] ∧ l.party ∈ S ∧ S.erase l.party ≠ [] := by
  have big {s : Finset (Party G)} {i} (a : 3 ≤ #s) : (s.sort (· ≤ ·)).erase i ≠ [] := fun z => by
    have := List.length_erase_le (a := i) (l := s.sort (· ≤ ·))
    have := List.le_length_erase (a := i) (l := s.sort (· ≤ ·))
    rw [z] at this; simp at this; omega
  have three {ρ} (a : (G.members ρ).Nonempty) : 3 ≤ #(G.members ρ) := by
    rcases (g.2 ρ).2.2 with v | v
    exacts [(a.ne_empty v).elim, v.1.trans v.2.1]
  rw [Link.fields, if_pos c, e]
  revert ok m u
  cases l.task with
  | keygen ρ =>
    rintro ok m rfl
    exact ⟨_, rfl, mem_olds.2 (by simpa [honest, Task.receivers] using (mem_sdiff.1 m).1), big (three ok.2.1)⟩
  | batch => exact fun _ _ u => u.elim
  | reshare S key ρ =>
    rintro ok m ⟨u, rfl⟩
    exact ⟨_, rfl, mem_news.2 u, big (three ok.2.2.2.2.2)⟩
end MoulinMajority.WithoutKeyFile.Approvals.Wire
