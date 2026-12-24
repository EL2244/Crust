import Model.PH.Fit
import Model.SR.SimR
import Model.SK.All
/-! An entry that the simulator hands on has been said. -/
namespace E2E.SR.Ft
open Classical Skel E2E E2E.RO E2E.SK
variable {K : Kem1} {Q A Q' A' τ α β γ : Type}

theorem assoc (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) : (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q g ih => exact congrArg _ (funext ih)
  | coin d g ih => exact congrArg _ (funext ih)
theorem via_bind (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (T.bind f).via impl t = (T.via impl t).bind fun r => (f r.1).via impl r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, Prog.via, assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => simp only [Prog.bind, Prog.via]; exact congrArg _ (funext fun b => ih b t)
theorem all_fst {p : α → Prop} (impl : τ → Q → Prog Q' A' (A × τ)) {T : Prog Q A α} (h : All p T) (t : τ) :
    All (fun r => p r.1) (T.via impl t) := by
  induction T generalizing t with
  | ret a => exact h
  | ask q k ih => exact All.bind' _ fun r => ih r.1 (h r.1) r.2
  | coin d k ih => exact fun b => ih b (h b) t

def MAll (p : α → Prop) (T : M K α) : Prop := ∀ x, All (fun r => p r.1) (T x)
theorem MAll.ret {p : α → Prop} {a : α} (h : p a) : MAll (K := K) p (.ret a) := fun _ => h
theorem MAll.bind {p : α → Prop} {q : β → Prop} {T : M K α} {k : α → M K β} (h : MAll p T) (hk : ∀ a, p a → MAll q (k a)) :
    MAll q (T.bind k) := fun x => All.bind (h x) fun r hr => hk r.1 hr r.2
theorem MAll.skip {q : β → Prop} (T : M K α) {k : α → M K β} (hk : ∀ a, MAll q (k a)) : MAll q (T.bind k) :=
  fun x => All.bind' (T x) fun r => hk r.1 r.2

def More (σ σ' : Sh K) : Prop := σ'.w = σ.w ∧ σ.said ⊆ σ'.said
theorem More.refl (σ : Sh K) : More σ σ := ⟨rfl, fun _ h => h⟩
theorem all_speak {σ₀ σ : Sh K} (m : More σ₀ σ) (rid i q w) :
    MAll (fun u => More σ₀ u.2 ∧ (rid, i, w, u.1) ∈ u.2.said) (speak σ rid i q w) :=
  MAll.skip _ fun _ => .ret ⟨⟨m.1, fun _ h => List.mem_cons_of_mem _ (m.2 h)⟩, List.mem_cons_self⟩
theorem all_seeds {σ₀ : Sh K} (κ) : ∀ (l : List Id) (σ : Sh K), More σ₀ σ → MAll (More σ₀) (seedsOf κ l σ)
  | [], _, m => .ret m
  | _ :: l, _, m => (all_speak m _ _ _ _).bind fun u h => all_seeds κ l u.2 h.1

/-- The entry e.2.2, if it holds a value, is the last that phase e.2.1 of the living process e.1 has said. -/
def Spoke (σ : Sh K) (e : Nat × Nat × Vec) : Prop := e.2.2.p ≠ [] → ∃ (P : RProc K) (rid : Y) (φ : RPhase) (w : What),
  σ.w.procs[e.1]? = some P ∧ P.dead = false ∧ P.cs ≠ none ∧ P.rid = some rid ∧ P.phases[e.2.1]? = some φ ∧ (rid, P.i, w, e.2.2) ∈ σ.said ∧
  w.share e.2.2 = some (phNo φ.I, φ.r - 1, if φ.r = 2 then e.2.2.p else e.2.2.p.take 1)
def Told (σ : Sh K) (o : List (Nat × Nat × Vec)) : Prop := (o.map (·.1)).Nodup → ∀ e ∈ o, Spoke σ e
def Move (σ : Sh K) (h t : Nat) (r : RAns K × Sh K) : Prop :=
  Spoke r.2 (h, t, r.1.ent) ∧ σ.said ⊆ r.2.said ∧ ∀ h', h' ≠ h → r.2.w.procs[h']? = σ.w.procs[h']?
variable {σ σ' : Sh K} {h t : Nat} {P : RProc K} {rid : Y} {cs : List Common} {φ : RPhase}
theorem Move.still (m : More σ σ') {a : RAns K} (e : a.ent.p = []) : Move σ h t (a, σ') :=
  ⟨fun n => absurd e n, m.2, fun _ _ => by rw [show σ'.w = σ.w from m.1]⟩
def Live (σ : Sh K) (h t : Nat) (P : RProc K) (rid : Y) (cs : List Common) (φ : RPhase) : Prop :=
  σ.w.procs[h]? = some P ∧ P.dead = false ∧ P.rid = some rid ∧ P.cs = some cs ∧ P.phases[t]? = some φ
theorem Move.sent (a : Live σ h t P rid cs φ) {w : What} {v : Vec} (m : More σ σ' ∧ (rid, P.i, w, v) ∈ σ'.said) {ψ : RPhase}
    (sh : w.share v = some (phNo ψ.I, ψ.r - 1, if ψ.r = 2 then v.p else v.p.take 1)) (tg l) :
    Move σ h t (.msg { ent := v } tg l, { σ' with w := σ'.w.put h { P with phases := P.phases.set t ψ } }) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  refine ⟨fun _ => ⟨{ P with phases := P.phases.set t ψ }, rid, ψ, w, ?_, a2, fun e => ?_, a3, ?_, m.2, sh⟩, m.1.2, fun h' ne => ?_⟩
  · exact List.getElem?_set_self (by rw [m.1.1]; exact (List.getElem?_eq_some_iff.1 a1).1)
  · exact nomatch a4.symm.trans e
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 a5).1
  · exact (List.getElem?_set_ne (Ne.symm ne)).trans (by rw [m.1.1])

variable (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool)
theorem all_one (a : Live σ h t P rid cs φ) (k x sum) : MAll (Move σ h t) (sOne cd U E nk cm σ h P rid cs k t φ x sum) := by
  unfold sOne
  refine MAll.skip _ fun ok => ?_
  split
  · exact .ret (.still (.refl σ) rfl)
  refine MAll.skip _ fun tg => (all_speak (.refl σ) _ _ _ _).bind fun u hu => ?_
  split
  · exact .ret (.still hu.1 rfl)
  refine (all_seeds _ _ _ hu.1).bind fun σ₁ m => MAll.skip _ fun o => ?_
  cases o with
  | none => exact .ret (.still m rfl)
  | some L => exact MAll.skip _ fun th => (all_speak m _ _ _ _).bind fun v hv => MAll.skip _ fun tags => .ret (Move.sent a hv rfl _ _)
theorem all_two (a : Live σ h t P rid cs φ) (x lk) : MAll (Move σ h t) (sTwo cd U nk cm σ h P rid cs t φ x lk) := by
  unfold sTwo
  refine MAll.skip _ fun tg => ?_
  split
  · exact .ret (.still (.refl σ) rfl)
  exact (all_speak (.refl σ) _ _ _ _).bind fun v hv => MAll.skip _ fun l => .ret (Move.sent a hv rfl _ _)
theorem all_phase (σ : Sh K) (h t x sum lk) : MAll (Move σ h t) (sstep0 cd U cap E np nk cm named σ (.phase h t x sum lk)) := by
  have q : MAll (K := K) (Move σ h t) (.ret (.quiet, σ)) := .ret (.still (.refl σ) rfl)
  rw [sstep0]
  unfold sPhase
  split
  · next P a1 =>
    split
    · next rid cs k φ a2 a3 a4 _ a5 =>
      split
      · exact q
      dsimp only
      split
      · exact all_one cd U E nk cm ⟨a1, a2, a3, a4, a5⟩ _ _ _
      split
      · exact all_two cd U nk cm ⟨a1, a2, a3, a4, a5⟩ _ _
      · exact q
    · exact q
  · exact q
attribute [local irreducible] sstep0 in
theorem all_replay : ∀ (l : List (Nat × Nat × RReply × Bytes × Nat)) (z : Sh K × SB K),
    All (fun r => r.1.map (·.1) = l.map (·.1) ∧ z.1.said ⊆ r.2.1.said ∧
      (∀ h, h ∉ l.map (·.1) → r.2.1.w.procs[h]? = z.1.w.procs[h]?) ∧ Told r.2.1 r.1) ((replay l).via (sstep cd U cap E np nk cm named) z)
  | [], _ => ⟨rfl, fun _ m => m, fun _ _ => rfl, fun _ _ m => nomatch m⟩
  | y :: l, z => by
    have one : All (fun r => Move z.1 y.1 y.2.1 (r.1, r.2.1))
        (sstep cd U cap E np nk cm named z (.phase y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)) :=
      All.bind (all_phase cd U cap E np nk cm named _ y.1 y.2.1 _ _ _ z.2) fun _ m => m
    refine All.bind one fun u ⟨m1, m2, m3⟩ => ?_
    show All _ (((replay l).bind _).via _ _)
    rw [via_bind]
    refine All.bind (all_replay l u.2) fun r ⟨r1, r2, r3, r4⟩ => ⟨congrArg _ r1, fun _ m => r2 (m2 m), fun h n => ?_, fun n e m => ?_⟩
    · exact (r3 h fun c => n (List.mem_cons_of_mem _ c)).trans (m3 h fun c => n (c ▸ List.mem_cons_self))
    · have n := List.nodup_cons.1 n
      rcases List.mem_cons.1 m with rfl | m
      · intro ne
        obtain ⟨P, rid, φ, w, b1, b2, b3, b4, b5, b6, b7⟩ := m1 ne
        exact ⟨P, rid, φ, w, (r3 _ (r1 ▸ n.1)).trans b1, b2, b3, b4, b5, r2 b6, b7⟩
      · exact r4 n.2 e m
theorem all_told (T : Prog (RCmd K) (RAns K) (List (Nat × Nat × RReply × Bytes × Nat))) (z : Sh K × SB K) :
    All (fun r => Told r.2.1 r.1) ((T.bind replay).via (sstep cd U cap E np nk cm named) z) := by
  rw [via_bind]
  exact All.bind' _ fun r => (all_replay cd U cap E np nk cm named r.1 r.2).mono fun _ h => h.2.2.2

end E2E.SR.Ft
