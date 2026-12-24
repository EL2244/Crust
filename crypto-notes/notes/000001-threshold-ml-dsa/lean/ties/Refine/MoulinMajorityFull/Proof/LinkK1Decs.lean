import Refine.MoulinMajorityFull.Proof.LinkK1Exec
import Refine.MoulinMajorityFull.Proof.LinkK1Keys
import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext]

def DecsOk (l : Line) : List Bytes → Prop
  | [] => True
  | c :: cs => (∃ k l', Line.dec X.toTables l c = (some (.dec k), l')) ∧ DecsOk (decStep l c).2 cs

theorem decStep_of {l l' : Line} {c : Bytes} {k : Coins} (h : Line.dec X.toTables l c = (some (.dec k), l')) :
    decStep l c = (k, l') := by
  unfold decStep; rw [h]

theorem endsP_mapM_decs {γ δ : Type} (f : γ → Prg δ) (ct : γ → Bytes) (g : γ → Coins → δ)    : ∀ (xs : List γ), (∀ e ∈ xs, ∀ l k l', Line.dec X.toTables l (ct e) = (some (.dec k), l') →
        EndsP X.toTables (f e) l (.ok (g e k)) l') → ∀ (l : Line), DecsOk l (xs.map ct) →
      EndsP X.toTables (xs.mapM f) l (.ok (List.zipWith g xs (decsFold l (xs.map ct)).1)) (decsFold l (xs.map ct)).2
  | [], _, l, _ => endsP_pure _ _
  | e :: xs, hf, l, ⟨⟨k, l', hd⟩, hok⟩ => by
    have hs := decStep_of hd
    rw [hs] at hok
    rw [List.mapM_cons]
    simp only [List.map_cons, decsFold, hs, List.zipWith_cons_cons]
    exact endsP_bind_ok (hf e List.mem_cons_self l k l' hd) (endsP_bind_ok
      (endsP_mapM_decs f ct g xs (fun e' he' => hf e' (List.mem_cons_of_mem _ he')) l' hok) (endsP_pure _ _))

theorem exec_mapM_decs_stop {γ δ : Type} (f : γ → Prg δ) (ct : γ → Bytes) (g : γ → Coins → δ)    : ∀ (xs : List γ), (∀ e ∈ xs, ∀ l k l', Line.dec X.toTables l (ct e) = (some (.dec k), l') →
        EndsP X.toTables (f e) l (.ok (g e k)) l') →
      (∀ e ∈ xs, ∀ l, (¬ ∃ k l', Line.dec X.toTables l (ct e) = (some (.dec k), l')) →
        exec X.toTables (f e).run l = (.stop, (Line.dec X.toTables l (ct e)).2)) →
      ∀ (l : Line), ¬ DecsOk l (xs.map ct) → ∃ l'', exec X.toTables (xs.mapM f).run l = (.stop, l'') ∧ l''.out = l.out
  | [], _, _, l, h => absurd trivial h
  | e :: xs, hf, hstop, l, h => by
    rw [List.mapM_cons, exec_prg_bind]
    by_cases hd : ∃ k l', Line.dec X.toTables l (ct e) = (some (.dec k), l')
    · obtain ⟨k, l', hd⟩ := hd
      have hok : ¬ DecsOk l' (xs.map ct) := fun hx => h ⟨⟨k, l', hd⟩, by rw [decStep_of hd]; exact hx⟩
      obtain ⟨l'', hex, hout⟩ := exec_mapM_decs_stop f ct g xs (fun e' he' => hf e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hstop e' (List.mem_cons_of_mem _ he')) l' hok
      rw [(hf e List.mem_cons_self l k l' hd).1]
      simp only
      rw [exec_prg_bind, hex]
      refine ⟨l'', rfl, hout.trans ?_⟩
      rw [show l' = (Line.dec X.toTables l (ct e)).2 by rw [hd]]
      exact onHost_out _ _ _
    · rw [hstop e List.mem_cons_self l hd]
      exact ⟨_, rfl, onHost_out _ _ _⟩
end Refine.MoulinMajorityFull
