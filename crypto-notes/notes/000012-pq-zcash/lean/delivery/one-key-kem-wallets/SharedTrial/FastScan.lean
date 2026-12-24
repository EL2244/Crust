import LedgerRules.FastScan
/-! The shared trial ("fast scan") over several accounts, for the one-key memo. The entry key k hashes the address word sg (g on the page), not the whole KEM key.
    So the first stage (pre) only decodes (raw) and hashes; addr and enc run once, for the account that sel picks. -/
namespace LedgerRules.ChainCircuits.PD
open List Safe PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (X : PD W)
def pre (n : Nat) (ad : W) (e : List W) (ik : W) : Bool :=
  let d := X.raw (X.sd o ik) ad (X.ct o e)
  X.s.has d.1 && X.s.plc o (X.ks o d.2 ad d.1 [X.s.key o ik 4 d.1] (X.s.ct e)) e < n
/-- pre reads neither addr nor enc -/
theorem pre_free (a c n ad e ik) : pre o { X with addr := a, enc := c } n ad e ik = X.pre o n ad e ik := rfl
def fast (sel : List W → Option W) (b : Body W) : List (W × Got W) := List.eraseDups <| (X.s.parse o b.memo).toList.flatMap (·.2.filterMap fun e =>
  (sel e).bind fun ik => (X.recv o P ik (fun _ u => some u) (X.lab o b.toHd) b.pairs e).map (ik, ·))
def scanF (sel : List W → Option W) (au vr : W) (b : Body W) : List (Got W) := let pk j := (pakV o au vr j).pk o P
  (((X.fast o P sel b).filter fun y => y.1 == X.s.key o vr 0 0 && y.2.nt.pk == pk y.2.j).map (·.2) ++
    (X.s.sent o P vr b).filter (fun y => X.s.inner y.j && y.nt.pk == pk y.j) ++ X.s.change o P au vr b).eraseDups
def Picks (iks : List W) (n : Nat) (ad : W) (sel : List W → Option W) : Prop :=
  ∀ e, ∀ y ∈ iks, X.pre o n ad e y = true → ∃ z ∈ iks, sel e = some z ∧ X.pre o n ad e z = true
theorem picks_first (iks n ad) : X.Picks o iks n ad fun e => iks.find? (X.pre o n ad e) := fun _ y m p =>
  let ⟨z, d⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨y, m, p⟩); ⟨z, mem_of_find?_eq_some d, d, find?_some d⟩
/-- some entry's ciphertext re-encrypts for ik, and both ik and another key pass the first stage on it -/
def Twin (iks : List W) (b : Body W) (ik : W) : Prop := ∃ m ∈ X.s.parse o b.memo, ∃ e ∈ m.2, ∃ y ∈ iks, y ≠ ik ∧
  (X.dec o P ik (X.lab o b.toHd) (X.ct o e)).isSome = true ∧ X.pre o b.pairs.length (X.lab o b.toHd) e ik = true ∧ X.pre o b.pairs.length (X.lab o b.toHd) e y = true
variable {o P X} (on : ∀ c, P.off c = false) {ik ad : W} {pkOf : Nat → W → Option W} {prs : List (W × W)} {e : List W} {g : Got W}
include on
theorem recv_pre (h : X.recv o P ik pkOf ad prs e = some g) : (X.dec o P ik ad (X.ct o e)).isSome = true ∧ X.pre o prs.length ad e ik = true := by
  simp only [recv, fin, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or] at h
  obtain ⟨⟨j, m⟩, d, _, b, x, a, _⟩ := h
  refine ⟨by rw [d]; rfl, ?_⟩
  have r := ((dec_iff on).1 d).1
  simp only [pre, r, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨b, (List.getElem?_eq_some_iff.1 a).1⟩
variable {iks : List W} {b : Body W} {sel} {au vr : W}
omit on in
theorem fast_sub (h : (ik, g) ∈ X.fast o P sel b) : g ∈ X.incoming o P ik (fun _ u => some u) b := by
  simp only [fast, incoming, mem_eraseDups, mem_flatMap, mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h ⊢
  obtain ⟨m, a, e, c, _, _, _, r, rfl, rfl⟩ := h
  exact ⟨m, a, e, c, r⟩
theorem fast_all (s : X.Picks o iks b.pairs.length (X.lab o b.toHd) sel) (u : ik ∈ iks) (h : g ∈ X.incoming o P ik (fun _ u => some u) b) :
    (ik, g) ∈ X.fast o P sel b ∨ X.Twin o P iks b ik := by
  simp only [incoming, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  obtain ⟨m, a, e, c, r⟩ := h
  obtain ⟨v, p⟩ := recv_pre on r
  obtain ⟨z, k, d, q⟩ := s e _ u p
  by_cases t : z = ik
  · exact .inl (mem_eraseDups.2 (mem_flatMap.2 ⟨m, a, mem_filterMap.2 ⟨e, c, by simp [d, t, r]⟩⟩))
  · exact .inr ⟨m, Option.mem_toList.1 a, e, c, z, k, t, v, p, q⟩
/-- With any selector the shared trial finds nothing that full trials do not. With one that picks a passing account (Picks) it finds everything, unless Twin. -/
theorem scanF_eq : X.scanF o P sel au vr b ⊆ X.scan o P au vr b ∧ (X.Picks o iks b.pairs.length (X.lab o b.toHd) sel → X.s.key o vr 0 0 ∈ iks →
    X.scan o P au vr b ⊆ X.scanF o P sel au vr b ∨ X.Twin o P iks b (X.s.key o vr 0 0)) := by
  have v {g} := DefaultFormat.view_iff on (o := o) (V := .inr X) (ik := X.s.key o vr 0 0) (b := b) (g := g) (f := fun j => (pakV o au vr j).pk o P)
  refine ⟨fun g h => ?_, fun s u => (Classical.em _).symm.imp_left fun n g h => ?_⟩ <;>
    simp only [PD.mem_scan, scanF, on, Bool.false_or, mem_eraseDups, mem_append, mem_map, mem_filter, or_assoc, Bool.and_eq_true, beq_iff_eq] at h ⊢ <;> refine h.imp_left fun h => ?_
  · obtain ⟨⟨_, _⟩, ⟨a, rfl, c⟩, rfl⟩ := h; exact v.2 ⟨fast_sub a, c⟩
  · exact ⟨_, ⟨(fast_all on s u (v.1 h).1).resolve_right n, rfl, (v.1 h).2⟩, rfl⟩
end LedgerRules.ChainCircuits.PD
#print axioms LedgerRules.ChainCircuits.PD.scanF_eq
#print axioms LedgerRules.ChainCircuits.PD.pre_free
