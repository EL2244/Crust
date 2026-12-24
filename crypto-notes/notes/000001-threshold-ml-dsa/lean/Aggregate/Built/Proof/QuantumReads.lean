import Aggregate.Built.Statement.QuantumReads
import Aggregate.Built.Proof.OnRequest
/-! The built scheme against quantum readers. -/
noncomputable section
namespace Aggregate.Built.Proof
open Aggregate.Iop.KeyLists (Addr addr)
open Classical Aggregate.Quantum.Tables

theorem verify_calls (F x π) : ((Outer.system F).verify x π).Calls (fun _ => true) 1692 :=
  have h := calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) (Outer.calls_check F x) fun _ => trivial
  ⟨by simp, fun u => ⟨h.1, fun _ => Outer.calls_via _ (h.2 u)⟩⟩

theorem saltLocal (F b) : (saltReads F b).Local := by
  intro X X' o h
  have := onDemand.1 F b Built.shown X.table X'.table o fun β hβ =>
    h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hβ))
  refine ⟨(this.1 _).trans ?_, this.2⟩
  have e : X.salt (Iop.KeyLists.sName (keys o.list)) = X'.salt (Iop.KeyLists.sName (keys o.list)) :=
    h _ List.mem_cons_self
  exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl

theorem thresholdAt {F₀ sol b S Y lists} (hs : Iop.Mod.Scheme.SolverOk sol) (hl : Y.Local)
    (hm : ∀ T l l' o, l ⊆ l' → (form (Iop.Mod.Scheme.closedForm F₀ sol) b S).admitted T l o →
      (form (Iop.Mod.Scheme.closedForm F₀ sol) b S).admitted T l' o) :
    ThresholdAt (Iop.Mod.Scheme.closedForm F₀ sol) b S Y lists := by
  unfold ThresholdAt
  intro F U W K _ encode whole i _ _ g M C A β a e k ks kc km ha he hM hA N hk h1 h2 Λ h3 R aim
  have h := Silent.unforgeableReaders M C A β hl hm hM hA
  have ext := @Outer.extractsQuantum _ (Outer.closed.2 F₀ sol hs).1 (Outer.closed.2 F₀ sol hs).2 i g a e ha he
  refine (h.2.2.2 k hk).1.trans ((add_comm _ _).trans_le (add_le_add le_rfl ?_))
  exact ((readerBounds _ β (Lazy.streams Addr) _ _ ks kc _ ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, hl, h.1,
    atTables ext, h1, h2⟩ fun X => solves_module km _ _ _ X h3).2 addr fun _ _ => rfl).1
theorem thresholdReads : ThresholdReads := fun _ _ b hs =>
  ⟨thresholdAt hs (shortSalt _ (onDemand.1 _ b Built.onRequest)) fun _ _ _ _ sub h => ⟨h.1.imp (@sub _) (@sub _), h.2⟩,
    thresholdAt hs (saltLocal _ b) fun _ _ _ _ _ h => h⟩

theorem fit_sets {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
    {P : Lazy.Pointwise D} {Y : Layout F} {Λ} [Fintype F.proof.In] [AddCommGroup F.proof.Out] {ext ε c W addr coin}
    (h : Fit P Y Λ ext ε c) (hc : RandomSet.Covers F addr W) (h0 : 0 < RandomSet.rate coin) (h1 : RandomSet.rate coin < 1) :
    Each P Y Λ c fun B β ks kc hides _ => RandomSet.Readers.OnSets P addr coin B β ext ε ks kc hides W :=
  ⟨h.calls, fun _ _ _ _ _ _ B β ks kc k _ hB hs hk hΛ _ => RandomSet.Readers.Proof.bound B β ext ε ks kc _ W
    ⟨h.lawful, h.near, hB, h.extracts, hs, hk⟩ (fun A => h.solves k _ _ _ A hΛ) hc h0 h1⟩
theorem setReads : SetReads := by
  intro F₀ sol b coin a e hs ha he h0 h1 F bound
  refine ⟨fun {i g} => ?_, fun {i g} => ?_⟩ <;>
    have ext := @Outer.extractsQuantum _ (Outer.closed.2 F₀ sol hs).1 (Outer.closed.2 F₀ sol hs).2 i g a e ha he
  · exact fit_sets ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, shortSalt _ (onDemand.1 _ b Built.onRequest),
      solves_module, atTables ext, verify_calls _⟩ (coversFree _ b _) h0 h1
  · exact fit_sets ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, saltLocal _ b,
      solves_module, atTables ext, verify_calls _⟩ (coversFree _ b _) h0 h1
end Aggregate.Built.Proof
