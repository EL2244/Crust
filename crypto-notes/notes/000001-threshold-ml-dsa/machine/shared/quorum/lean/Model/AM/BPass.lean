import Model.AM.Guard
import Model.PP.FactsPass
import Model.PE.FactsPass
set_option linter.unusedSectionVars false
namespace E2E.AD.FB
open Lean.Grind MM Fields Classical
open E2E.PE (Inv Le Case step_case mem_hon upd_eq upd_ne' step_le take_prefix Plain)
attribute [local irreducible] Par.send Par.out Par.conv Par.test Par.Form Par.outP Par.outK
variable {R : Par} {ω ω' : Om} {t t' : RunSt}

theorem viewAt_rekey (R : Par) (ω : Om) (t : RunSt) (g : Id → Vec) (j : Id) :
    R.viewAt ω (Par.rekey t g) j = R.viewAt ω t j := by
  unfold Par.viewAt Par.rekey; simp only; cases t.join j <;> rfl
theorem viewAt_join {j : Id} (e : t'.join j = t.join j) (ω : Om) : R.viewAt ω t' j = R.viewAt ω t j := by
  unfold Par.viewAt; rw [e]
theorem D_subS (R : Par) : R.D ⊆ R.S := by
  unfold Par.D; split; exact fun _ x => x; exact (List.take_sublist _ _).subset
theorem hon_mono {l m : List Id} (h : l ⊆ m) : R.hon l ⊆ R.hon m := fun _ x => mem_hon.2 ⟨h (mem_hon.1 x).1, (mem_hon.1 x).2⟩
theorem S_places (R : Par) : R.S ⊆ R.places := fun _ x => List.mem_append_left _ x
theorem N_places (R : Par) : R.N ⊆ R.places := fun _ x => List.mem_append_right _ x
theorem rcvH_places (v : Val) : PE.rcvH R v ⊆ R.hon R.places := by
  cases v
  · exact hon_mono fun _ x => S_places R (D_subS R x)
  · exact hon_mono (S_places R)
def Alike (R : Par) (ω : Om) (t : RunSt) (ω' : Om) (t' : RunSt) (j : Id) : Prop :=
  R.viewAt ω' t' j = R.viewAt ω t j ∧ (t'.tr j).take 5 = (t.tr j).take 5
theorem Alike.symm {j : Id} (a : Alike R ω t ω' t' j) : Alike R ω' t' ω t j := ⟨a.1.symm, a.2.symm⟩
theorem Alike.head {j : Id} (a : Alike R ω t ω' t' j) : (t'.tr j).headD .nil = (t.tr j).headD .nil := by
  rw [← PP.headD_take (t'.tr j) _ (m := 5) (by omega), a.2, PP.headD_take _ _ (by omega)]
theorem Alike.shP {j : Id} (a : Alike R ω t ω' t' j) : PE.shAtP R ω' t' j = PE.shAtP R ω t j := by
  funext v; unfold PE.shAtP; rw [a.1]; cases v <;> simp only [Par.shP, a.head]
theorem Alike.shQ {j : Id} (a : Alike R ω t ω' t' j) : PE.shAtQ R ω' t' j = PE.shAtQ R ω t j := by
  funext v; unfold PE.shAtQ; rw [a.1]; cases v <;> simp only [Par.shQ, a.head]
theorem Alike.atW {j : Id} (a : Alike R ω t ω' t' j) : PP.atW R ω' t' j = PP.atW R ω t j := by
  unfold PP.atW; rw [a.1, ← PP.onW_take R _ j (t'.tr j) (Nat.le_refl 5), a.2, PP.onW_take R _ j _ (Nat.le_refl 5)]
theorem Alike.atQ {j : Id} (a : Alike R ω t ω' t' j) : PP.atQ R ω' t' j = PP.atQ R ω t j := by
  unfold PP.atQ; rw [a.1, ← PP.onQ_take R _ j (t'.tr j) (m := 5) (by omega), a.2, PP.onQ_take R _ j _ (by omega)]
theorem Alike.outAt {j : Id} (a : Alike R ω t ω' t' j) (cs : List Common) : R.outAt ω' t' cs j = R.outAt ω t cs j := by
  by_cases k : R.kind = .batch
  · have e : ∀ w u, R.outAt w u cs j = R.outP cs (PP.atW R w u j) (PP.atQ R w u j) := fun _ _ => by
      unfold Par.outAt PP.atW PP.atQ; simp only [k]
    rw [e, e, a.atW, a.atQ]
  · have : Plain R := ⟨k⟩
    rw [PE.outAt_plain, PE.outAt_plain, a.shP, a.shQ]
theorem Alike.xsh {j : Id} (a : Alike R ω t ω' t' j) : R.xsh ω' t' j = R.xsh ω t j := by
  unfold Par.xsh; split
  · have := a.atW; unfold PP.atW at this; funext v; cases v
    · rfl
    · exact congrFun this _
  · exact a.shP
theorem consAll_congr (a : ∀ j ∈ R.hon R.places, Alike R ω t ω' t' j) (c : ConsAll R ω t) : ConsAll R ω' t' := by
  unfold ConsAll at c ⊢
  split
  · rename_i k; rw [if_pos k] at c
    exact ⟨fun n hn => (c.1 n hn).congr fun j hj => by rw [(a j (hon_mono (N_places R) hj)).shP],
      fun n hn => (c.2 n hn).congr fun j hj => by rw [(a j (hon_mono (N_places R) hj)).shQ]⟩
  · rename_i k; rw [if_neg k] at c
    split
    · rename_i k2; rw [if_pos k2] at c
      exact ⟨fun n hn => (c.1 n hn).congr fun j hj => by rw [(a j (hon_mono (S_places R) hj)).atW],
        fun n hn => (c.2 n hn).congr fun j hj => by rw [(a j (hon_mono (S_places R) hj)).atQ]⟩
    · rename_i k2; rw [if_neg k2] at c
      exact ⟨fun v hv => (c.1 v hv).congr fun j hj => by rw [(a j (rcvH_places v hj)).shP],
        fun v hv => (c.2 v hv).congr fun j hj => by rw [(a j (rcvH_places v hj)).shQ]⟩
theorem alike_rekey (R : Par) (ω : Om) (t : RunSt) (g : Id → Vec) (j : Id) : Alike R ω t ω (Par.rekey t g) j :=
  ⟨viewAt_rekey R ω t g j, rfl⟩
theorem consAll_rekey (g : Id → Vec) : ConsAll R ω (Par.rekey t g) ↔ ConsAll R ω t :=
  ⟨consAll_congr fun j _ => (alike_rekey R ω t g j).symm, consAll_congr fun j _ => alike_rekey R ω t g j⟩
theorem outAt_rekey (g : Id → Vec) (cs : List Common) (j : Id) : R.outAt ω (Par.rekey t g) cs j = R.outAt ω t cs j :=
  (alike_rekey R ω t g j).outAt cs
theorem alike_le (le : Le t t') {j : Id} (hj : (t.join j).isSome) (l : 5 ≤ (t.tr j).length) (ω : Om) : Alike R ω t ω t' j := by
  obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 hj
  exact ⟨viewAt_join (by rw [e, le.join j J e]) ω, take_prefix (le.tr j) l⟩

theorem pass_shapeKB (h : R.Ok) (k : R.kind ≠ .reshare) {x : RunIn} {o cs first} (e : (R.step ω t x).1 = .pass o cs first) :
    ∃ i y J, x = .reply i y ∧ t.join i = some J ∧ (t.tr i).length = R.k + 6 ∧
      (R.step ω t x).2 = { t with tr := upd t.tr i (t.tr i ++ [y]) } ∧ cs = (t.tr i ++ [y]).map (·.com) ∧
      o = (R.outAt ω (R.step ω t x).2 (cs.take (R.k + 6)) i).add (R.priv (R.viewAt ω (R.step ω t x).2 i) i) ∧
      first = R.conv (R.viewAt ω (R.step ω t x).2 i) i (R.outAt ω (R.step ω t x).2 (cs.take (R.k + 6)) i) := by
  by_cases p : R.pk
  · obtain ⟨i, y, J, a1, a2, a3, _, a5, a6, a7, a8⟩ := PP.pass_shape p e
    rw [PP.k_eq p]; exact ⟨i, y, J, a1, a2, a3, a5, a6, a7, by rw [a8, PP.conv_eq p]⟩
  · have : Plain R := .of_ok h p
    exact PE.pass_shape k e
theorem first_passKB (h : R.Ok) (k : R.kind ≠ .reshare) (hi : Inv R ω t) {x : RunIn} {o cs first}
    (e : (R.step ω t x).1 = .pass o cs first) : StructKB R (R.step ω t x).2 (cs.take (R.k + 6)) ∧ Par.actor x ∈ R.hon R.S := by
  unfold StructKB
  by_cases p : R.pk
  · rw [if_pos p, PP.k_eq p]; exact ⟨(PP.first_pass p hi e).1, (PP.first_pass p hi e).2.2⟩
  · have : Plain R := .of_ok h p
    rw [if_neg p]; exact ⟨(PE.first_pass h k hi e).1, (PE.first_pass h k hi e).2.2⟩
theorem coms_le {c0 : List Common} {m : Nat} {l l' : List Reply} (p : l <+: l') (e : (l.map (·.com)).take m = c0)
    (n : c0.length = m) : (l'.map (·.com)).take m = c0 := by
  have : m ≤ l.length := by have := congrArg List.length e; rw [n] at this; simp at this; omega
  rw [← List.map_take, take_prefix p this, List.map_take, e]
theorem _root_.E2E.AD.StructKB.le {c0 : List Common} (s : StructKB R t c0) (le : Le t t') : StructKB R t' c0 := by
  unfold StructKB at s ⊢
  split
  · rename_i p; rw [if_pos p] at s
    exact ⟨s.len, fun j hj => (s.joined j hj).imp fun J e => le.join j J e, fun j hj => coms_le (le.tr j) (s.coms j hj) s.len, s.tests⟩
  · rename_i p; rw [if_neg p] at s
    exact ⟨s.len, fun j hj => (s.joined j hj).imp fun J e => le.join j J e, fun j hj => coms_le (le.tr j) (s.coms j hj) s.len, s.tests⟩
theorem _root_.E2E.AD.StructKB.facts (h : R.Ok) (k : R.kind ≠ .reshare) {c0 : List Common} (s : StructKB R t c0) : c0.length = R.k + 6 ∧
    ∀ j ∈ R.hon R.places, (t.join j).isSome ∧ ((t.tr j).map (·.com)).take (R.k + 6) = c0 ∧ R.k + 6 ≤ (t.tr j).length := by
  unfold StructKB at s
  by_cases p : R.pk
  · rw [if_pos p] at s; rw [PP.k_eq p]
    exact ⟨s.len, fun j hj => ⟨Option.isSome_iff_exists.2 (s.joined j hj), s.coms j hj, s.long hj⟩⟩
  · have : Plain R := .of_ok h p
    rw [if_neg p] at s; rw [PE.places_eq h k]
    exact ⟨s.len, fun j hj => ⟨Option.isSome_iff_exists.2 (s.joined j hj), s.coms j hj, s.long hj⟩⟩
theorem _root_.E2E.AD.StructKB.alike (h : R.Ok) (k : R.kind ≠ .reshare) {c0 : List Common} (s : StructKB R t c0) (le : Le t t') (ω : Om)
    {j : Id} (hj : j ∈ R.hon R.places) : Alike R ω t ω t' j :=
  have f := (s.facts h k).2 j hj
  alike_le le f.1 (by omega) ω

end E2E.AD.FB
