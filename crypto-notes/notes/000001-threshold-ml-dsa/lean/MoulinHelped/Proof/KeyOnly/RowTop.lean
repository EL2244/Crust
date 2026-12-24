import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Model.Solvers
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Proof.TopCallsProfiles
import MoulinHelped.Proof.TopJoinRows
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common
open Shared.Gauss (Key)
open Common (Layer)
open Common.Hop (tools lasts)
open Common.Hop (Flat)
open Moulin.Proof.Box (Ora X Caps)
open Moulin.Proof.Chain (Written)
section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
def Forwards (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) : Prop := ∀ x s, o x → (∃ r, L.host x s = .ret (r, s)) ∨
  ∃ (y : Q' ⊕ L.Z) (e : Two R' L.V y = R x), Sum.elim o' (fun _ => true) y = true ∧ L.host x s = .ask y fun r => .ret (cast e r, s)
theorem Forwards.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''} (h : Forwards L o o')
    (h' : Forwards L' o' o'') : Forwards (L.comp L') o o'' := by
  intro x s hx
  have u : (L.comp L').host x s = (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 := rfl
  rcases h x s.1 hx with ⟨r, e⟩ | ⟨y | z, t, hy, e⟩
  · exact .inl ⟨r, by rw [u, e]; rfl⟩
  · have v : L'.inner L.V (.inl y) s.2 = right (L'.host y s.2) := rfl
    rcases h' y s.2 hy with ⟨r, e'⟩ | ⟨y' | z', t', hy', e'⟩
    · exact .inl ⟨cast t r, by rw [u, e, Prog.serve, v, e']; rfl⟩
    · exact .inr ⟨.inl y', t'.trans t, hy', by rw [u, e, Prog.serve, v, e']; simp only [← cast_cast t' t]; rfl⟩
    · exact .inr ⟨.inr (.inr z'), t'.trans t, rfl, by
        rw [u, e, Prog.serve, v, e']; exact congrArg (Prog.ask _) (funext fun r => congrArg (fun a => Prog.ret (a, s)) (cast_cast t' t r))⟩
  · exact .inr ⟨.inr (.inl z), t, rfl, by rw [u, e]; rfl⟩
theorem kinds_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} (h : Flat L.ν ∧ ∀ z, L.V z ∈ kinds)
    (h' : Flat L'.ν ∧ ∀ z, L'.V z ∈ kinds) : Flat (L.comp L').ν ∧ ∀ z, (L.comp L').V z ∈ kinds :=
  ⟨fun | .inl z => h.1 z | .inr z => h'.1 z, fun | .inl z => h.2 z | .inr z => h'.2 z⟩
end
variable {G : Setup} (C : Caps)
theorem ans_kind (z : Ora) : z.Ans ∈ kinds := by
  cases z; exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
theorem flat_ora : Flat Ora.law ∧ ∀ z : Ora, z.Ans ∈ kinds := ⟨fun z => by cases z <;> exact ⟨_, inferInstance, rfl⟩, ans_kind⟩
theorem passes_sim (_ : ℕ) : Forwards (simulator G) Move.isOra MoulinMajority.IdealSigner.Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem passes_one (κ : ℕ) : Forwards (oneKey C κ) MoulinMajority.IdealSigner.Call.isOra MoulinMajority.IdealSigner.Call.isOra := fun x s h => by
  rcases x with z | _ | _ <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem passes_core : Forwards (keyFree C) MoulinMajority.IdealSigner.Call.isOra Ask.isOra := fun x s h => by
  rcases x with (y | rho | ⟨rid, ω⟩) | _ | _
  · exact .inr ⟨.inl (.hashCall y), rfl, rfl, rfl⟩
  · by_cases e : rho = rhoOf s.2.1
    · exact .inl ⟨s.1, by simp only [keyFree, if_pos e]⟩
    · exact .inr ⟨.inr (.a rho), rfl, rfl, by simp only [keyFree, if_neg e]; rfl⟩
  · exact .inr ⟨.inr (.tie rid ω), rfl, rfl, rfl⟩
  all_goals cases h
theorem passes_sis : Forwards (toSelfTarget C) Ask.isOra fun _ => true := fun x s h => by
  cases x with
  | hashCall y =>
    have u := (MoulinMajority.Reduction.profiles C).2.2.2.2.2.2.1.host s (.hashCall y) rfl
    rw [u]; simp only [reading, Chain.read]
    cases s.set y; exacts [.inr ⟨.inl y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
  | _ => cases h
theorem passes_key : Forwards (toMLWE C) Ask.isOra fun _ => false := fun x s h => by
  cases x with
  | hashCall y =>
    have u := (MoulinMajority.Reduction.profiles C).2.2.2.2.1.host s (.hashCall y) rfl
    rw [u]; simp only [reading, Chain.read]
    cases s.set y; exacts [.inr ⟨.inr y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
  | _ => cases h
theorem leads_for : ShapedAbove (coreFor C) MoulinMajority.IdealSigner.Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) (fun _ => True) (max · 1) 0 1 1 False := by
  obtain ⟨-, -, a, b, -⟩ := MoulinMajority.Reduction.profiles C
  exact ⟨ansCore, fun _ => True, ⟨(reads_core C).host, (reads_core C).weigh⟩, ⟨fun _ _ _ => trivial, a.host, a.last⟩, ⟨fun _ _ _ => trivial, b.host, b.last⟩,
    fun _ _ => trivial, False.elim⟩
theorem made_solver {I I' β : Type} (out : Chain.Claim → Chain.State → β) (f : I' → I) (A : I' → Mat) (t : I' → Vec 6 Fq) :
    Shaped ({ solver C out with first := fun i => pure (f i, .start (A i) (t i)) } :
      Layer I Ask.Reply Chain.Claim I' (fun _ : Bytes => Out) β) Ask.isOra (fun _ => true) (·.set) (Written C) id 18 1 False := by
  obtain ⟨-, -, -, -, -, -, a, b⟩ := MoulinMajority.Reduction.profiles C
  have e : (Sum.elim (fun _ => true) fun _ => true : Bytes ⊕ Empty → Bool) = fun _ => true := funext fun y => by cases y <;> rfl
  refine ⟨fun t x => Chain.upper (reading t x), Chain.Small C, ⟨a.host, a.weigh⟩, ⟨fun i => ?_, fun x s hx hs => ?_, fun _ _ _ => trivial⟩, fun _ => Chain.written, False.elim⟩
  · exact b.first (A i, t i)
  · exact e ▸ b.host x s hx hs
theorem leads_trimmed (all : Bool) (κ : ℕ) :
    ShapedAbove (trimmed G all κ) Move.isOra MoulinMajority.IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨ans, Inv, r, a, b, -⟩ := leads_sim profiles G 1 False
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem run_trimmed (all : Bool) (κ : ℕ) (A : Adversary G Win) : (trimmed G all κ).run A = (simulator G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmed, e, bind_map_left]
  rfl
theorem none_kind {ν : (z : Empty) → PMF (Nothing z)} : Flat ν ∧ ∀ z : Empty, Nothing z ∈ kinds := ⟨fun z => z.elim, fun z => z.elim⟩
theorem joined {I' Q' β : Type} {R' : Q' → Type} {J J' : Type} {L : Layer Unit (Move.Reply (G := G)) Win Unit MoulinMajority.IdealSigner.Call.Reply Box.Output}
    {M : Layer Unit MoulinMajority.IdealSigner.Call.Reply Box.Output J Ask.Reply Chain.Claim} {N : Layer J Ask.Reply Chain.Claim I' R' β} {o' d d' c} (κ : ℕ)
    (a : ShapedAbove L Move.isOra MoulinMajority.IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False)
    (b : ShapedAbove M MoulinMajority.IdealSigner.Call.isOra Ask.isOra d (fun _ : J' => True) (max · 1) 0 1 1 False)
    (e : Shaped N Ask.isOra o' d' (Written G.caps) c 18 1 False) (hc : ∀ k, c k ≤ max k 1) (h1 : c 1 ≤ 1) :
    Shaped (L.comp ((oneKey G.caps κ).comp (M.comp N))) Move.isOra o' (fun s => ((), (), d s.2.2.1, d' s.2.2.2)) (Written G.caps ·.2.2.2)
      (max · 1) 4522 1 False :=
  Chain.widen ((Shaped.comp'' tools lasts le_rfl a (.comp'' tools lasts le_rfl (leads_one False _ κ) (.comp'' tools lasts le_rfl b e))).mono
    (by simp only [id]; omega) fun _ d => d.2.2.2) fun k => by have := hc k; simp only [id]; omega
theorem leads_low : ShapedAbove (keyFree C) MoulinMajority.IdealSigner.Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) (fun _ => True) (max · 1) 0 1 1 False :=
  let ⟨ans, Inv, a, b, c, d, _⟩ := leads_core (j := 2) le_rfl False C
  ⟨ans, Inv, a, b, c, d, False.elim⟩
theorem forger_eq (out) (B : MoulinMajority.IdealSigner.Caller) (i) : (solverFor C out).run ((coreFor C).run B) i =
    sample (given (unif Omega) (rhoOf · = i.1.1)) >>= fun ω => (solver (β := Bytes × Sig) C out).run ((toCoreAt C ω).run B) (i.1.2, i.2) := rfl
theorem shapes : Shapes := fun G κ => by
  have sim := leads_sim profiles G 1 False
  refine ⟨⟨fun β h => ?_, fun x h => ?_⟩, fun all => ⟨⟨fun A => ?_, ?_, ?_, ?_⟩, fun A => ?_, ?_, ?_, ?_⟩, ⟨fun A => ?_, ?_, ?_, ?_⟩, fun A => ?_, ?_, ?_, ?_⟩
  · simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> infer_instance
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact ans_kind z | cases h
  · simp only [forging, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]
    exact funext fun i => (forger_eq ..).symm
  · exact joined κ (leads_trimmed all κ) (leads_for _) (made_solver (I' := (Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (L := trimmed G all κ) (passes_sim κ) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
  · simp only [finding, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]; rfl
  · exact joined κ (leads_trimmed all κ) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (L := trimmed G all κ) (passes_sim κ) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
  · simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; rfl
  · obtain ⟨ans, Inv, a, b, c, -⟩ := made_key (j := 2) le_rfl False lasts G.caps
    exact joined κ sim (leads_low _) ⟨ans, Inv, a, b, c, False.elim⟩ (fun _ => le_max_right ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora ⟨fun _ => ⟨_, inferInstanceAs (Nonempty Out), rfl⟩, fun _ => .head _⟩))
  · exact Forwards.comp (passes_sim κ) (.comp (passes_one _ κ) (.comp (passes_core _) (passes_key _)))
  · simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; rfl
  · obtain ⟨ans, Inv, a, b, c, -⟩ := made_sis (j := 2) le_rfl False lasts G.caps
    exact joined κ sim (leads_low _) ⟨ans, Inv, a, b, c, False.elim⟩ (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (passes_sim κ) (.comp (passes_one _ κ) (.comp (passes_core _) (passes_sis _)))
end MoulinHelped.KeyOnly
