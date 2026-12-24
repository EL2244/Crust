import Ml87.Nilas.Proof.UHandsOffInvL
-- A copy of `Nilas.Proof.UHandsOffKept` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D, moves off run `u`: what the left host keeps of the state -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {γ : (z : All P I) → All.Ans P I z}

/-- Each run's list holds the key of its party at its place. -/
def Keyed (g : State P I) : Prop := ∀ ℓ r, g.runs ℓ = some r → r.L.key r.i = (g.keys[r.p]?).map (·.1)
/-- The corrupt parties grow only at a corruption. -/
def CorruptBy (x : Move P I) (g g' : State P I) : Prop := ∀ q ∈ g'.corrupt, q ∈ g.corrupt ∨ x = .corrupt q
theorem corruptBy_refl (x : Move P I) (g : State P I) : CorruptBy x g g := fun _ h => .inl h
/-- What a move keeps of the game's state. -/
structure KS (x : Move P I) (g g' : State P I) : Prop where
  keys : g'.keys = g.keys
  corrupt : CorruptBy x g g'
  next : g.next ≤ g'.next
  keyed : Keyed g → Keyed g'
theorem KS.refl (x : Move P I) (g : State P I) : KS x g g := ⟨rfl, corruptBy_refl x g, le_rfl, id⟩
theorem KS.trans {x : Move P I} {g g' g'' : State P I} (h : KS x g g') (h' : KS x g' g'') : KS x g g'' :=
  ⟨h'.keys.trans h.keys, fun q m => (h'.corrupt q m).elim (h.corrupt q) .inr, h.next.trans h'.next, h'.keyed ∘ h.keyed⟩
theorem KS.put (x : Move P I) {g : State P I} {ℓ : ℕ} {r r' : Run I.PK P.b} (e : g.runs ℓ = some r) (l : r.Later r') (log) :
    KS x g { g with runs := update g.runs ℓ (some r'), log := log } := by
  refine ⟨rfl, fun _ h => .inl h, le_rfl, fun k m q hq => ?_⟩
  dsimp only at hq ⊢
  by_cases c : m = ℓ
  · subst c; rw [update_self] at hq; cases hq
    rw [l.L, l.i, l.p]; exact k m r e
  · rw [update_of_ne c] at hq; exact k m q hq
theorem KS.of_shown (x : Move P I) {g g' : State P I} (h : Shown g g') : KS x g g' := by
  have ek : g'.keys = g.keys := by rw [h.same]
  refine ⟨ek, fun q m => .inl (by rw [h.same] at m; exact m), by rw [h.same], fun k m q hq => ?_⟩
  cases e : g.runs m with
  | none => rw [h.none m e] at hq; cases hq
  | some r =>
    obtain ⟨r', e', l, -⟩ := h.old m r e
    cases hq.symm.trans e'
    rw [l.L, l.i, l.p, ek]; exact k m r e
theorem ks_onRun (x : Move P I) {α : Type} (ℓ : ℕ) (g : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ∀ r, Leaves (Keeps P r) (f r)) : Leaves (fun y => KS x g y.2) (onRun P I ℓ g f) :=
  (leaves_onRun ℓ g h).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact .refl x g
    · rw [e']; exact KS.put x e k.1 _
/-- **The box's code of a move.** -/
theorem ks_boxHost (x : Move P I) (s : Held P I) : Leaves (fun y => y.2.1 = s.1 ∧ KS x s.2 y.2.2) (boxHost P I U x s) := by
  have plainK (x : Move P I) (t : Held P I) (h : Leaves (fun y => KS x t.2 y.2) (Nilas.host P I t.1.1 x t.2)) :
      Leaves (fun y => y.2.1 = t.1 ∧ KS x t.2 y.2.2) (Steps.plain P I U x t) :=
    leaves_via (Leaves.map _ (leaves_via (h.mono fun _ k => ⟨rfl, k⟩) _)) _
  have same : s.1 = s.1 ∧ KS x s.2 s.2 := ⟨rfl, .refl x _⟩
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => same) _)
  | offer p L i =>
    simp only [boxHost]
    split
    next k e =>
      refine leaves_ite (fun c => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) fun _ => same
      split
      · refine ⟨rfl, rfl, fun _ h => .inl h, Nat.le_succ _, fun kd m q hq => ?_⟩
        dsimp only at hq ⊢
        by_cases c' : m = s.2.next
        · subst c'; rw [update_self] at hq; cases hq
          dsimp only
          rw [c.2.2.2, e]; rfl
        · rw [update_of_ne c'] at hq; exact kd m q hq
      · exact ⟨rfl, rfl, fun _ h => .inl h, Nat.le_succ _, id⟩
    · exact same
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · rename_i r e
      split_ifs
      · exact same
      · refine Leaves.bind (leaves_via (keeps_open S ds salt sum terms r) _) fun y hy => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ =>
            ⟨rfl, KS.put _ e (by exact ⟨hy.1.p, hy.1.L, hy.1.h, hy.1.i, hy.1.opened, hy.1.key⟩) _⟩)
        · exact ⟨rfl, KS.put _ e hy.1 _⟩
    · exact same
  | commit ℓ =>
    simp only [boxHost]
    split
    · rename_i r e
      by_cases hc : r.p ∈ s.2.corrupt
      · simp only [if_pos hc]; exact same
      · simp only [if_neg hc]
        split
        · by_cases hm : r.made < P.cap
          · simp only [if_pos hm]
            refine leaves_seq _ fun v => ?_
            split
            · exact ⟨rfl, KS.put _ e (by exact ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩) _⟩
            · exact same
          · simp only [if_neg hm]; exact same
        · exact same
    · exact same
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · rename_i r e
      split_ifs
      · exact same
      · refine Leaves.bind (leaves_via (keeps_reveal (a := s.1.1) n salt ds sum ctx M r) _) fun y hy => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ =>
            ⟨rfl, KS.put _ e (by exact ⟨hy.1.p, hy.1.L, hy.1.h, hy.1.i, hy.1.opened, hy.1.key⟩) _⟩)
        · exact ⟨rfl, KS.put _ e hy.1 _⟩
    · exact same
  | finish ℓ ops =>
    refine plainK (.finish ℓ ops) s ?_
    refine Leaves.bind (ks_onRun (.finish ℓ ops) ℓ s.2 fun r => (keeps_finish (a := s.1.1) ops r).mono fun _ h => h.1) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | answer ℓ n ops => exact plainK (.answer ℓ n ops) s (ks_onRun (.answer ℓ n ops) ℓ s.2 (keeps_answer n ops))
  | other p ctx M =>
    refine plainK (.other p ctx M) s ?_
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => .refl _ _) _)) fun _ => .refl _ _
    · exact .refl _ _
  | corrupt p =>
    simp only [boxHost]
    have fold : ∀ (l : List ℕ) (t : Held P I), t.1 = s.1 ∧ KS (.corrupt p) s.2 t.2 →
        Leaves (fun y => y.1 = s.1 ∧ KS (.corrupt p) s.2 y.2) (l.foldlM (showRunBox P I U) t) := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons m l ih =>
        intro t h
        simp only [List.foldlM_cons]
        exact Leaves.bind (shown_showRun t m) fun y hy => ih y ⟨hy.1.trans h.1, h.2.trans (.of_shown _ hy.2)⟩
    refine Leaves.bind (fold _ s same) fun t ht => (plainK (.corrupt p) t ?_).mono fun y hy => ⟨hy.1.trans ht.1, ht.2.trans hy.2⟩
    simp only [Nilas.host]
    split
    · refine ⟨rfl, fun q h => ?_, le_rfl, id⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr rfl
      · exact .inl h
    · exact .refl _ _

/-! ## The layer's host -/
/-- What a move off run `u` keeps of the desk. -/
structure Kept (u : ℕ) (x : Move P I) (d d' : Desk P I U) : Prop where
  held : d'.s.1 = d.s.1
  state : KS x d.s.2 d'.s.2
  runU : d'.s.2.runs u = d.s.2.runs u
  grp : d'.grp = d.grp
  mus : d'.mus u = d.mus u
  clash : d.flag = .fair → d'.flag = .clash → d.grp ≠ none
variable {u : ℕ} {x : Move P I} {d : Desk P I U}
theorem Kept.raise {d' : Desk P I U} (h : Kept u x d d') (c : Prop) {f : Flag} (hc : f = .clash → c → d.grp ≠ none) :
    Kept u x d (d'.raise c f) := by
  unfold Desk.raise
  split_ifs with k
  · exact ⟨h.held, h.state, h.runU, h.grp, h.mus, fun _ e => hc e k.2⟩
  · exact h
theorem Kept.lose {d' : Desk P I U} (h : Kept u x d d') (c : Prop) : Kept u x d (d'.raise c .lost) := h.raise c nofun
theorem kept_after (d0 : Desk P I U) (eg : d0.grp = d.grp) (em : d0.mus = d.mus) (ef : d0.flag = d.flag) {s : Held P I}
    (b : Box P U) (h1 : s.1 = d.s.1) (h2 : KS x d.s.2 s.2) (h3 : s.2.runs u = d.s.2.runs u) : Kept u x d (d0.after s b) :=
  Kept.raise (d' := { d0 with s := s, b := b })
    ⟨h1, h2, h3, eg, congrFun em u, fun f c => by rw [show d0.flag = .clash from c] at ef; rw [← ef] at f; cases f⟩ _ nofun
theorem Kept.record {d' : Desk P I U} (h : Kept u x d d') {c : Prop} (hc : c → d.grp ≠ none) {ℓ : ℕ} (ne : ℓ ≠ u) (n k : ℕ) :
    Kept u x d (d'.record c ℓ n k) := by
  unfold Desk.record
  dsimp only
  refine Kept.raise ?_ _ fun _ k => hc k.1
  exact ⟨h.held, h.state, h.runU, h.grp, (update_of_ne (Ne.symm ne) ..).trans h.mus, h.clash⟩
theorem kept_plain (J : Set (Handle P U)) (hx : HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 x) :
    Leaves (fun y => Kept u x d y.2) (plain P I J x d) :=
  Leaves.map _ ((leaves_boxed (Leaves.and (ks_boxHost (U := U) x d.s) (keepU_boxHost x hx rfl)) J d.b).mono fun y hy =>
    kept_after d rfl rfl rfl y.2 hy.1.1 hy.1.2 hy.2)
/-- **What a move off run `u` keeps**, for a host whose group Offer number `u` sets. -/
theorem kept_host (J : Set (Handle P U)) (start : ℕ) (x : Move P I) (d : Desk P I U) (off : Off u x d) :
    Leaves (fun y => Kept u x d y.2) (host P I J u start x d) := by
  have ing : ∀ ℓ, start ≤ ℓ ∧ d.InGroup ℓ → d.grp ≠ none := fun ℓ c e => by
    obtain ⟨r, -, g⟩ := c.2; rw [e] at g; cases g
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, .refl _ _, rfl, rfl, rfl, fun f c => by rw [f] at c; cases c⟩) _)
  | offer p L i =>
    have hn : d.s.2.next ≠ u := off
    simp only [host, if_neg (show ¬ (d.grp = none ∧ d.s.2.next = u) from fun c => hn c.2)]
    refine Leaves.map _ ((kept_plain (x := .offer p L i) _ hn).mono fun y hy => ?_)
    dsimp only
    split_ifs
    · exact ⟨hy.held, hy.state, hy.runU, rfl, hy.mus, hy.clash⟩
    · exact hy
  | «open» ℓ S ds salt sum terms =>
    have ne : ℓ ≠ u := off
    simp only [host]
    split
    · rename_i r e
      split_ifs
      · unfold openTarget
        refine Leaves.bind (leaves_boxed (leaves_via (keeps_open S ds salt sum terms r) _) _ _) fun y k => ?_
        split
        · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t => leaves_seq _ fun z => leaves_pure ?_
          dsimp only
          refine kept_after (d := d) _ (by rfl) (by rfl) (by rfl) _ (by rfl) ?_ (by exact put_runs_u ne _ _)
          exact KS.put _ e (by exact ⟨k.1.p, k.1.L, k.1.h, k.1.i, k.1.opened, k.1.key⟩) _
        · refine kept_after _ rfl rfl rfl _ rfl ?_ (by exact put_runs_u ne _ _)
          exact KS.put _ e k.1 _
      · exact kept_plain (x := .open ℓ S ds salt sum terms) _ ne
    · exact kept_plain (x := .open ℓ S ds salt sum terms) _ ne
  | commit ℓ => exact kept_plain (x := .commit ℓ) _ off
  | finish ℓ ops => exact Leaves.map _ ((kept_plain (x := .finish ℓ ops) _ off).mono fun y hy => hy.lose _)
  | reveal ℓ n salt ds sum ctx M =>
    have ne : ℓ ≠ u := off
    simp only [host]
    split
    · rename_i r e
      refine Leaves.map _ (Leaves.mono (P := fun y => Kept u (.reveal ℓ n salt ds sum ctx M) d y.2) ?_ fun y hy => ?_)
      · split_ifs
        · unfold revealTarget
          refine Leaves.bind (leaves_boxed (leaves_via (keeps_reveal (a := d.s.1.1) n salt ds sum ctx M r) _) _ _) fun y k => ?_
          split
          · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t => leaves_seq _ fun z => leaves_pure ?_
            dsimp only
            refine Kept.lose (kept_after (d := d) _ (by rfl) (by rfl) (by rfl) _ (by rfl) ?_ (by exact put_runs_u ne _ _)) _
            exact KS.put _ e (by exact ⟨k.1.p, k.1.L, k.1.h, k.1.i, k.1.opened, k.1.key⟩) _
          · refine kept_after _ rfl rfl rfl _ rfl ?_ (by exact put_runs_u ne _ _)
            exact KS.put _ e k.1 _
        · exact kept_plain (x := .reveal ℓ n salt ds sum ctx M) _ ne
      · dsimp only
        split_ifs
        · exact hy.record (ing ℓ) ne _ _
        · exact hy
    · exact kept_plain (x := .reveal ℓ n salt ds sum ctx M) _ ne
  | answer ℓ n ops =>
    simp only [host]
    refine Leaves.bind (kept_plain (x := .answer ℓ n ops) _ off) fun y hy => ?_
    split_ifs
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p =>
    have hx : HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.corrupt p) := by
      intro e
      rcases h : d.s.2.runs u with _ | r
      · rw [h] at e; cases e
      · rw [h] at e; exact off r h (Option.some.inj e)
    exact Leaves.map _ ((kept_plain _ hx).mono fun y hy => hy.lose _)
  | other p ctx M => exact kept_plain (x := .other p ctx M) _ trivial
end Nilas.U.Hands
