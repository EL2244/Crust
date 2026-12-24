import MoulinMajority.Proof.ManyKeys.Row
import MoulinMajority.Proof.UniformRelay.Leads
import MoulinMajority.WithoutKeyFile.Proof.KeyOnly.RowTop
open MoulinMajority.ManyKeys MoulinMajority.UniformRelay
noncomputable section
namespace MoulinMajority.WithoutKeyFile.UniformRelay
open Classical Finset Shared.Games Moulin.Proof Common
open Common (Layer)
open Common.Hop (tools lasts)
open Common.Hop (Flat)
open Quantum (Same)
open Common (lawWith_bind lawWith_serve lawWith_map)
section
variable {I Q α I' Q' α' I'' Q'' α'' σ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem same_then {p p' : Prog Q R α} {f f' : α → Prog Q R β} (e : Same p p') (e' : ∀ a, Same (f a) (f' a)) :
    Same (p >>= f) (p' >>= f') := fun _ h s =>
  (lawWith_bind p f s).trans ((by rw [e]; exact congrArg _ (funext fun r => e' _ _ h _)) : _ = _) |>.trans (lawWith_bind p' f' s).symm
theorem same_served (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p p' : Prog Q R α} (e : Same p p') (s : σ) :
    Same (p.serve h s) (p'.serve h s) := fun _ g t => by rw [lawWith_serve, lawWith_serve, e]
theorem same_run (L : Layer I R α I' R' α') {B B' : I → Prog Q R α} (e : ∀ i, Same (B i) (B' i)) (j : I') :
    Same (L.run B j) (L.run B' j) := fun τ g t => by
  unfold Layer.run aside
  rw [lawWith_map, lawWith_map]
  refine congrArg _ (same_served _ (same_then (p := L.first j) (fun _ _ _ => rfl) fun y => ?_) _ τ g t)
  exact same_then (same_served L.host (e y.1) y.2) fun _ _ _ _ => rfl
theorem kinds_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} (h : Flat L.ν ∧ ∀ z, L.V z ∈ kinds)
    (h' : Flat L'.ν ∧ ∀ z, L'.V z ∈ kinds) : Flat (L.comp L').ν ∧ ∀ z, (L.comp L').V z ∈ kinds :=
  ⟨fun | .inl z => h.1 z | .inr z => h'.1 z, fun | .inl z => h.2 z | .inr z => h'.2 z⟩
end
theorem none_kind {ν : (z : Empty) → PMF (Nothing z)} : Flat ν ∧ ∀ z : Empty, Nothing z ∈ kinds := ⟨fun z => z.elim, fun z => z.elim⟩
theorem wider {β : Type} (h : β ∈ KeyOnly.kinds) : β ∈ kinds := (List.prefix_append _ [Dig, Stream]).subset h
theorem fun_kind (f : Fun) : f.Ans ∈ kinds := by cases f <;> simp [kinds]
theorem flat_fun : Flat Fun.law ∧ ∀ f : Fun, f.Ans ∈ kinds := ⟨fun f => by cases f <;> exact ⟨_, inferInstance, rfl⟩, fun_kind⟩
theorem flat_even : Flat UniformCell.law ∧ ∀ c : UniformCell, c.Ans ∈ kinds :=
  ⟨fun | .pub f => flat_fun.1 f | .own _ => ⟨_, inferInstance, rfl⟩, fun | .pub f => fun_kind f | .own _ => by simp [kinds]⟩
variable {G : Setup} {k : Kit G}
theorem same_reduced (tw : SameLaw) {α : Type} (A : ByteAdversary G α) (i) : Same (reduced (k := k) A i) ((reducer k α).run A i) := by
  simp only [reduced, reducer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
  exact tw G k α _
theorem behind (tw : SameLaw) (hk : k.Ok) {I' Q' β T : Type} {R' : Q' → Type} {L : Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F}
    {data : L.σ → T} {fits} (h : KeyOnly.Shape L o' F data fits) :
    Shape ((reducer k Win).comp L) o' (fun A => F (reduced (k := k) A))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2)) (fits ·.2) (2 ^ 40 + (2 ^ 30 + 1) * 4522) := by
  obtain ⟨e, m, u, -⟩ := h
  refine ⟨fun A i => ?_, ⟨_, ?_, (Hop.Shaped.comp'' tools lasts le_rfl (leads_twin k hk 1) m).mono (le_of_eq (by norm_num)) fun _ d => d.2⟩,
    kinds_comp (kinds_comp none_kind (kinds_comp none_kind flat_even)) ⟨u.1, fun z => wider (u.2 z)⟩⟩
  · show Same (F _ i) _
    rw [tools.composes, e]; exact same_run L (same_reduced tw A) i
  · rfl
theorem shapes_of (tw : SameLaw) : Shapes := fun G k hk => by
  intro C w
  refine ⟨⟨fun β h => ?_, fun x h => ?_⟩, fun κ all => ⟨?_, ?_⟩, fun κ => ⟨?_, ?_⟩, fun α last hl => ⟨fun A i => ?_, ⟨fun _ => 2, rfl, ?_⟩, ?_⟩⟩
  · simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · cases x <;> first | exact wider (KeyOnly.ans_kind _) | exact fun_kind _ | cases h
  · have := behind tw hk ((KeyOnly.shapes G κ).2.1 all).1; exact this
  · have := behind tw hk ((KeyOnly.shapes G κ).2.1 all).2; exact this
  · have := behind tw hk (KeyOnly.shapes G κ).2.2.1; exact this
  · have := behind tw hk (KeyOnly.shapes G κ).2.2.2; exact this
  · simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; exact fun _ _ _ => rfl
  · obtain ⟨Inv, s1, s2⟩ := ByteMove.above_steps G k α last hk hl
    exact ⟨ansK k last, _, reads_kem k last, ByteMove.steps_mono (w' := 2 ^ 40) (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k last)
      ((safe k false).comp (toMany k)) ByteMove.isOra _ (fun _ => false) (fun _ => 1) Inv (fun _ => True ∧ True) (2 ^ 39) (2 ^ 30) 8
      (safeMany_profile k) s1 s2 (safeMany_steps k)) (by norm_num), fun _ _ => trivial, False.elim⟩
  · exact kinds_comp (kinds_comp none_kind (kinds_comp none_kind ⟨KeyOnly.flat_ora.1, fun z => wider (KeyOnly.ans_kind z)⟩))
      (kinds_comp flat_fun none_kind)
end MoulinMajority.WithoutKeyFile.UniformRelay
