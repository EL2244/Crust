import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Joined.Proof.SignsLeft
/-! # After the first batch the kept part is bound to its attempt -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup Shape
open Shares (Engine)
open Protocol (Local partsOf newOf)
open ExactSeeds.Proof (leaves_then leaves_mono dropAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session}
namespace Run
theorem leaves_both {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun y => P y ∧ P' y) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask c k ih => exact fun b => ih b (h b) (h' b)
theorem sweeps_bound {i : G.H} {b r gives} {y z : Name} (hy : ∀ n, y = (b, n) → gives .low n) (l : List (Protocol.Ask Γ.N noRule))
    (hl : l ⊆ unused i b r gives) (p : Local Γ.N) (e : p.hold .kept z = .bound y) : (l.foldl sweep p).hold .kept z = .bound y := by
  induction l generalizing p with
  | nil => exact e
  | cons c l ih =>
    refine ih (fun _ h => hl (List.mem_cons_of_mem _ h)) _ ?_
    have hc := hl List.mem_cons_self
    simp only [unused, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with (⟨n, ⟨-, no⟩, rfl⟩ | ⟨n, -, rfl⟩) | ⟨_, -, rfl⟩ <;> simp only [sweep] <;> split_ifs with c <;> try exact e
    · have : y ≠ (b, n) := fun d => no (hy n d)
      simp [Local.close, e, this]
    · have : z ≠ (b, n) := fun d => by rw [← d, e] at c; cases c
      simp [dropAt, update_of_ne this, e]
end Run

theorem tied (F : x.Fits C 1) : Leaves (fun r => Tied r.2) (x.prepare.serve (host H C a s streams) (State.start J)) := by
  let P (j : G.H) (p : J.Party) : Prop := ∀ B, p.books = [B] → B.req = batchOf x → j ∉ C → ∀ o ∈ B.out,
    J.gives B.x o.shown .low 0 → p.mind.hold .kept (0, 0) = .bound (0, 0)
  have inv : Leaves (fun r => ∀ j, P j (r.2.party j)) (x.prepare.serve (host H C a s streams) (State.start J)) := by
    refine only_leaves (I := fun st : J.State => ∀ j, P j (st.party j)) (fun c st early h => ?_) only_prepare fun _ _ e => by cases e
    rcases early with late | early
    · refine leaves_mono (host_late late).2 ?_
      rintro r (e | ⟨i, b, B, out, -, hB, e⟩) <;> rw [e]
      · exact h
      refine put_all h fun B' e' q hc o ho g => ?_
      obtain ⟨B₀, e₀⟩ : ∃ B₀, (st.party i).books = [B₀] := List.length_eq_one_iff.1 (by simpa using congrArg List.length e')
      obtain ⟨rfl, rfl⟩ : b = 0 ∧ B = B₀ := by
        rw [e₀] at hB
        cases b with
        | zero => exact ⟨rfl, (Option.some.inj hB).symm⟩
        | succ b => simp at hB
      obtain rfl : { B with out := out } = B' := by simpa [e₀] using e'
      obtain rfl : out = some o := ho
      have q : B.req = batchOf x := q
      simp only [ended, if_pos hc]
      refine Run.sweeps_bound (fun n d => by cases d; exact g) _ (List.Subset.refl _) _ ?_
      have := F.attempts.2.1
      simp [Local.verdict, q, batchOf, partsOf, newOf, F.attempts.1, show 0 < x.y.r.kept by omega]
    rcases c with c | c
    · exact early.elim
    cases c with
    | fix => simp only [host]; split_ifs; exacts [fun _ => h, h]
    | approve i msg => rw [host_approve]; exact put_all h (h i)
    | draw i =>
      simp only [host]
      refine leaves_then fun o => ?_
      cases o
      exacts [h, put_all h (h i)]
    | start i name =>
      refine leaves_mono (host_start name).2 ?_
      rintro r (e | ⟨q, rid, -, e⟩) <;> rw [e]
      · exact h
      refine put_all h fun B e' _ _ o ho => ?_
      have nil : (st.party i).books = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length e')
      obtain rfl : _ = B := by simpa [nil] using e'
      cases ho
    | _ => exact early.elim
  refine leaves_mono (Run.leaves_both inv (prepared F.lays)) fun r ⟨h, p⟩ j B e => ?_
  obtain ⟨name, -, all⟩ := p.one
  refine h j B e ((all j).2 B (by simp [e])).2 (disjoint_left.1 F.honest (by_contra fun c => ?_))
  simp [(all j).1 c] at e
theorem ties : Ties := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ => tied F
end ExactSeeds.Joined.Proof.Carry
