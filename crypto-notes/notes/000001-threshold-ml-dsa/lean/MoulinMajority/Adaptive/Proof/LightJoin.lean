import MoulinMajority.Adaptive.Proof.LightFall
import MoulinMajority.Adaptive.Proof.LightLaw
import MoulinMajority.Adaptive.Proof.LightMove
/-! # The light simulator has the law of the full simulator -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open Quantum (Same)
open MoulinMajority.IdealSigner (Call)
open MoulinMajority.LightSimulator (leaves_law leaves_mono)
variable {G : Setup} {σ α β : Type} {g : (x : Call) → σ → PMF (x.Reply × σ)} {Λ : PMF (Ghost G)} {k : Kept G}

def Joins (V : α → Stand G × Notes G → σ → PMF β) (V' : α → Kept G → σ → PMF β) : Prop :=
  ∀ y k s Λ, Inv k → Fair (keys k.z.w) k.rows Λ → (Λ.bind fun U => V y (full k U) s) = V' y k s
def thenV {τ : Type} (g : (x : Call) → σ → PMF (x.Reply × σ)) (p : OverIdeal (α × τ)) (s : σ) (V : α → τ → σ → PMF β) : PMF β :=
  (lawWith g p s).bind fun r => V r.1.1 r.1.2 r.2
variable {V : α → Stand G × Notes G → σ → PMF β} {V' : α → Kept G → σ → PMF β}
theorem quiet (H : Joins V V') {K} (f : Fair K k.rows Λ) {p : OverIdeal (α × Kept G)} (l : Leaves (fun r => Stays k K r.2) p) (s) :
    (Λ.bind fun U => thenV g ((fun r => (r.1, full r.2 U)) <$> p) s V) = thenV g p s V' := by
  simp only [thenV, lawWith_map, PMF.bind_map]
  refine (PMF.bind_comm ..).trans (bind_congr_on fun r m => ?_)
  obtain ⟨i, e, u, -⟩ := leaves_law g l s r m
  exact H _ _ _ _ i (by rw [e, u]; exact f)
theorem thenV_sample {γ τ : Type} (ν : PMF γ) (F : γ → OverIdeal (α × τ)) (s) (V : α → τ → σ → PMF β) :
    thenV g (sample ν >>= F) s V = ν.bind fun b => thenV g (F b) s V := PMF.bind_bind ..
theorem thenV_pure {τ : Type} (y : α) (z : τ) (s) (V : α → τ → σ → PMF β) : thenV g (pure (y, z)) s V = V y z s := PMF.pure_bind ..
/-- A reply that shows rows of party j in the sessions l. -/
theorem showing (H : Joins V V') {K rows} (f : Fair K rows Λ) (j : Party G) (l : List (SessionId G)) (hl : ∀ I ∈ l, I ∈ K ∧ j ∈ seats I.1)
    (F : (SessionId G → Table G) → α) (hF : ∀ (U : Ghost G) rows, (∀ I ∈ l, Agrees U rows I j) → F U.tables = F rows.table)
    {k : Kept G} (i : Inv k) (e : keys k.z.w = K) (s) : (Λ.bind fun U => V (F U.tables) (full k U) s) =
      thenV g ((fun r => (F r.table, { k with rows := r })) <$> l.foldlM (draw j) rows) s V' := by
  obtain ⟨D, Λ', law, rfl, h⟩ := f.draws j l hl
  simp only [thenV, lawWith_map, law, PMF.bind_map, PMF.bind_bind]
  refine bind_congr_on fun r m => Eq.trans (bind_congr_on fun U u => ?_) (H (F r.table) { k with rows := r } s (Λ' r) i (e ▸ (h r m).1))
  rw [hF U r fun I x => (h r m).1.agrees u ((h r m).2 I x)]
  rfl
variable (hG : G.Fit) (i : Inv k) (f : Fair (keys k.z.w) k.rows Λ)
include hG i f
theorem step_move (x : Move G) (hx : ∀ c, x ≠ .abort c) (s) {V : x.Reply → Stand G × Notes G → σ → PMF β} {V'} (H : Joins V V') :
    (Λ.bind fun U => thenV g (Sim.answer ∅ (.move x) (full k U)) s V) = thenV g (move x k) s V' := by
  rcases move_cases hG i x hx with ⟨e, l⟩ | ⟨I, n, rest, rest', e, e', u, l⟩
  · simp only [e]; exact quiet H f l s
  simp only [e, e', thenV_sample]
  conv_lhs => enter [2, U]; rw [coin_law (seats I.1), PMF.bind_bind]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun ω => ?_))
  rw [← quiet H (f.new n) (l ω) s, grown, PMF.bind_bind]
  simp only [PMF.bind_map, comp_def, u]
omit hG in
theorem step_abort (c s) {V : Response G → Stand G × Notes G → σ → PMF β} {V'} (H : Joins V V') :
    (Λ.bind fun U => thenV g (Sim.answer ∅ (.move (.abort c)) (full k U)) s V) = thenV g (answer (.move (.abort c)) k) s V' := by
  obtain ⟨k', st, ⟨e, e'⟩ | ⟨I, p, F, m, m', e, e', h, -⟩⟩ := abort_cases i c
  · simp only [e, e', thenV_pure]
    exact H _ _ _ _ st.1 (by rw [st.2.1, st.2.2.1]; exact f)
  · simp only [e, e', thenV_pure]
    have := showing (g := g) H f p [I] (by simpa using ⟨m, m'⟩) F (fun U r x => h U r (x I (.head _))) st.1 st.2.1 s
    rwa [List.foldlM_cons, show (fun r => List.foldlM (draw p) r []) = pure from rfl, bind_pure] at this
theorem step_fall (j s) {V : Option (Shown G) → Stand G × Notes G → σ → PMF β} {V'} (H : Joins V V') :
    (Λ.bind fun U => thenV g (Sim.answer ∅ (.fall j) (full k U)) s V) = thenV g (answer (.fall j) k) s V' := by
  by_cases c : k.z.May j
  swap
  · have e (U : Ghost G) : Sim.answer ∅ (.fall j) (full k U) = pure (none, full k U) := congrArg pure (if_neg c)
    rw [show answer (.fall j) k = pure (none, k) from if_neg c]
    simp only [e, thenV_pure]
    exact H _ _ _ _ i f
  let k' := k.patches k.z.fallen j (List.range k.z.w.committed.length)
  have st : Stays k (keys k.z.w) k' := (patches_full (U := fun _ => ⟨0, 0, 0, 0, 0, 0⟩) hG _ _ i).2
  let l := (k'.z.w.tables.map (·.1)).filter fun I => j ∈ seats I.1
  let F (T : SessionId G → Table G) := some (Stand.history { k'.z with w := fill k.owed T k'.z.w } j)
  have e (U : Ghost G) : Sim.answer ∅ (.fall j) (full k U) = pure (F U.tables, full (k'.fell j k.rows) U) := by
    refine congrArg pure ((if_pos c).trans ?_)
    simp only [notMem_empty, if_false, union_empty]
    rw [show (List.range (full k U).1.w.committed.length).foldl (Stand.patchAt (full k U).1.fallen j) (full k U) = full k' U from
      (patches_full hG _ _ i).1, without_full st.1]
    rfl
  have e' : answer (.fall j) k = (fun r => (F r.table, { k'.fell j k.rows with rows := r })) <$> l.foldlM (draw j) k.rows :=
    (if_pos c).trans (map_eq_pure_bind ..).symm
  have mem {I} : I ∈ l ↔ I ∈ keys k'.z.w ∧ j ∈ seats I.1 := by simp only [l, keys, List.mem_filter, List.map_reverse, List.mem_reverse, decide_eq_true_eq]
  simp only [e, e', thenV_pure]
  exact showing H f j l (fun I m => st.2.1 ▸ mem.1 m) F
    (fun U r h => congrArg some (history_full st.1 fun I a b => h I (mem.2 ⟨a, b⟩))) (fell_inv st.1) st.2.1 s
theorem step (x : Act G) (s) {V : x.Reply → Stand G × Notes G → σ → PMF β} {V'} (H : Joins V V') :
    (Λ.bind fun U => thenV g (Sim.answer ∅ x (full k U)) s V) = thenV g (answer x k) s V' := by
  rcases x with (_ | _ | c | _ | _) | j
  · exact step_move hG i f _ (fun _ h => by cases h) s H
  · exact step_move hG i f _ (fun _ h => by cases h) s H
  · exact step_abort i f c s H
  · exact step_move hG i f _ (fun _ h => by cases h) s H
  · exact step_move hG i f _ (fun _ h => by cases h) s H
  · exact step_fall hG i f j s H
omit i f
theorem served (last : α → Stand G × Notes G → OverIdeal β) (hl : ∀ a k U, last a (full k U) = last a (k.z, k.n)) (p : Prog (Act G) Act.Reply α) :
    Joins (α := Unit) (fun _ z s => lawWith g (p.serve (Sim.answer ∅) z >>= fun r => last r.1 r.2) s)
      fun _ k s => lawWith g (p.serve answer k >>= fun r => last r.1 (r.2.z, r.2.n)) s := by
  intro _ k s Λ i f
  induction p generalizing k s Λ with
  | ret a => exact (congrArg _ (funext fun U => congrArg (lawWith g · s) (hl a k U))).trans (PMF.bind_const ..)
  | draw q κ ih => exact (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ih b k s Λ i f))
  | ask x κ ih =>
    have u {τ : Type} (h : (x : Act G) → τ → OverIdeal (x.Reply × τ)) (L : α × τ → OverIdeal β) (z) :
        lawWith g ((Prog.ask x κ).serve h z >>= L) s = thenV g (h x z) s fun y z s => lawWith g ((κ y).serve h z >>= L) s :=
      (congrArg (lawWith g · s) (LawfulMonad.bind_assoc (h x z) _ _)).trans (lawWith_bind ..)
    simp only [u]
    exact step hG i f x s fun y k s Λ i f => ih y k s Λ i f
theorem boxed_same (last : α → Stand G × Notes G → OverIdeal β) (hl : ∀ a k U, last a (full k U) = last a (k.z, k.n)) (p : Prog (Act G) Act.Reply α) :
    Same (p.serve answer ⟨.init, ⟨[], []⟩, [], ∅⟩ >>= fun r => last r.1 (r.2.z, r.2.n))
      (p.serve (Sim.answer ∅) (.init, ⟨[], []⟩) >>= fun r => last r.1 r.2) := fun _ _ s =>
  (served hG last hl p () ⟨.init, ⟨[], []⟩, [], ∅⟩ s (pure fun _ => ⟨0, 0, 0, 0, 0, 0⟩) ⟨nofun, rfl, rfl, nofun, nofun⟩ (.init _)).symm.trans
    (PMF.pure_bind ..)
end MoulinMajority.Adaptive.Light
