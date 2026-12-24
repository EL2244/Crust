import Flurry.Proof.DealCopy
import Flurry.Proof.BaseVia
import Flurry.Proof.LineProof
import Common.Basic
import Common.Prog
import Common.MLDSA
import Common.Oracle
import Common.Laws
/-! # Dealing: each stream is read once, so it is a draw -/
noncomputable section
open Common
namespace Flurry.Deal
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {m : Mem G}

/-! ## Each stream is read once -/
/-- The digest of each stream read so far stands in the list of digests. -/
def Marked (K : Mid G) (l : List (Bytes ⊕ Own G)) : Prop :=
  ∀ z ∈ l, ∃ a b grp i j d, z = .inr (.hidden a b (.deal grp i j d)) ∧ d ∈ K.fresh
structure Single (p : MidAct G α) : Prop where
  run : ∀ s l, Marked s l → Once IsDeal (p.run s) l fun r l' => Marked r.2 l'
theorem Marked.grow {s s' : Mid G} {l} (h : Marked s l) (e : s.fresh <:+ s'.fresh) : Marked s' l := fun z hz =>
  let ⟨a, b, grp, i, j, d, e1, e2⟩ := h z hz; ⟨a, b, grp, i, j, d, e1, e.subset e2⟩
theorem once_imp {Z : Type} {V : Z → Type} {mark : Z → Prop} {p : Prog Z V α} {l} {P P' : α → List Z → Prop}
    (h : Once mark p l P) (i : ∀ a l, P a l → P' a l) : Once mark p l P' := by
  simpa using h.bind (f := fun a => pure a) fun a l ha => show Once mark (.ret a) l P' from i a l ha
theorem single_of {p : MidAct G α} {n} (h : ∀ K0, Holds NoDeal (Grown K0 n) p) : Single p := ⟨fun s l hl =>
  once_imp (Walks.once (mark := IsDeal) ((h s).run s (.refl ..)) l) fun _ _ e => e.1 ▸ hl.grow e.2.1⟩
theorem graded_single : Graded fun _ _ (p : MidAct G _) => Single p := by
  refine ⟨fun _ _ => ⟨fun _ _ h => h⟩, fun _ _ p f _ _ h h' => ⟨fun s l hl => ?_⟩, fun _ _ _ _ h _ => h⟩
  rw [act_run_bind]
  refine (h.run s l hl).bind ?_
  rintro ⟨_ | a, s'⟩ l' h
  · exact h
  · exact (h' a).run s' l' h
/-- Parts that keep the state, each of which reads at most its own point, and these points differ and are new. -/
theorem once_each {n : ℕ} {f : Fin n → MidAct G α} {z : Fin n → Bytes ⊕ Own G} {c : Fin n → Prop} (s : Mid G)
    (hf : ∀ j l, (c j → z j ∉ l) → Once IsDeal ((f j).run s) l fun r l' => r.2 = s ∧ ∀ y ∈ l', y ∈ l ∨ c j ∧ y = z j)
    (inj : Injective z) (l) (hl : ∀ j, c j → z j ∉ l) :
    Once IsDeal ((each n f).run s) l fun r l' => r.2 = s ∧ ∀ y ∈ l', y ∈ l ∨ ∃ j, c j ∧ y = z j := by
  induction n generalizing l with
  | zero => exact ⟨rfl, fun _ h => .inl h⟩
  | succ n ih =>
    rw [each_succ_run, act_run_bind]
    refine (hf 0 l (hl 0)).bind ?_
    rintro ⟨_ | a, _⟩ l1 ⟨rfl, h1⟩
    · exact ⟨rfl, fun y hy => (h1 y hy).imp_right fun h => ⟨0, h⟩⟩
    show Once IsDeal ((each n (fun i => f i.succ) >>= _).run _) l1 _
    rw [act_run_bind]
    refine (ih (fun j => hf j.succ) (inj.comp (Fin.succ_injective _)) l1 fun j hj n => ?_).bind ?_
    · exact (h1 _ n).elim (hl _ hj) fun e => Fin.succ_ne_zero j (inj e.2)
    have k (l2 : List _) (h2 : ∀ y ∈ l2, y ∈ l1 ∨ ∃ j : Fin n, c j.succ ∧ y = z j.succ) :
        ∀ y ∈ l2, y ∈ l ∨ ∃ j, c j ∧ y = z j := fun y hy =>
      (h2 y hy).elim (fun h => (h1 y h).imp_right fun h => ⟨0, h⟩) fun ⟨j, h⟩ => .inr ⟨j.succ, h⟩
    rintro ⟨_ | v, _⟩ l2 ⟨rfl, h2⟩ <;> exact ⟨rfl, k l2 h2⟩
theorem once_streams (grp i d) (F : List Dig) (s : Mid G) (l) (hd : d ∈ s.fresh)
    (hl : ∀ z ∈ l, ∃ a b grp i j d, z = .inr (.hidden a b (.deal grp i j d)) ∧ d ∈ F) (hs : Marked s l) :
    Once IsDeal ((each G.N fun j => if j ∈ G.C ∨ d ∉ F then byPair m i j (.deal grp i j d) else up (sample (unif Share)) :
      MidAct G _).run s) l fun r l' => Marked r.2 l' := by
  refine once_imp (once_each (z := fun j => .inr (.hidden (min i j) (max i j) (.deal grp i j d))) (c := fun _ => d ∉ F) s
    (fun j l hl => ?_) (fun a b e => by simpa using (Own.hidden.inj (Sum.inr.inj e)).2.2) l fun j hj n => ?_) ?_
  · split_ifs with h
    · by_cases hj : j ∈ G.C
      · exact once_imp (Walks.once (mark := IsDeal) ((holds_byPair (J := (· = s)) (.inl hj)).run s rfl) l)
          fun _ _ e => ⟨e.2, fun _ h => .inl (e.1 ▸ h)⟩
      · have hF := h.resolve_left hj
        simp only [byPair, if_neg hj, up_run]
        refine (if_pos ⟨_, _, _, _, _, _, rfl⟩).mpr ⟨hl hF, fun _ => ⟨rfl, fun y hy => ?_⟩⟩
        exact (List.mem_cons.1 hy).elim (fun e => .inr ⟨hF, e⟩) .inl
    · exact fun _ => ⟨rfl, fun _ h => .inl h⟩
  · obtain ⟨_, _, _, _, _, _, e, h⟩ := hl _ n
    cases e; exact hj h
  · rintro ⟨_, _⟩ l' ⟨rfl, h⟩ y hy
    exact (h y hy).elim (hs y) fun ⟨_, _, e⟩ => ⟨_, _, _, _, _, _, e, hd⟩
theorem single_offer (A : Mat) (grp i) : Single ((copying A).offer m grp i) := ⟨fun s l hl => by
  refine fun x sd => (if_neg (walks_h (.commit (.piece grp i) sd)).1).mpr fun o => ?_
  show Once IsDeal ((each G.N _ >>= _ : MidAct G _).run (shutTo m (.piece grp i) x sd o.1 s)) l _
  rw [act_run_bind]
  refine (once_streams grp i o.1 s.fresh _ l List.mem_cons_self hl (hl.grow (List.suffix_cons ..))).bind ?_
  rintro ⟨_ | u, s'⟩ l' h <;> exact h⟩
theorem parts_single (A : Mat) (m : Mem G) : Parts (fun _ _ p => Single p) (copying A) free m :=
  have h K := parts_dealing m K A
  { h := fun x => ⟨single_of (n := 0) fun _ => ⟨fun s hs => (walks_h x).map fun v _ => by
        cases mark x v <;> exact ⟨hs.1, hs.2⟩⟩,
      single_of (n := 0) fun _ => ⟨fun s hs => by rw [act_act_run, Functor.map_map]; exact (walks_h x).map fun _ _ => hs⟩⟩
    f := fun y => ⟨single_of (n := 0) fun _ => ⟨fun s hs => by
        rw [lift_run, Code.callH, Functor.map_map]; exact (walks_f y).map fun _ _ => ⟨hs.1, hs.2⟩⟩,
      single_of (n := 0) fun _ => ⟨fun s hs => by rw [act_act_run, Functor.map_map]; exact (walks_f y).map fun _ _ => hs⟩⟩
    offer := single_offer A
    «open» := fun o k => single_of fun K => (h K).open o k
    keep := fun κ k r v sum => single_of fun K => (h K).keep κ k r v sum
    enter := fun κ k r v sum e => single_of fun K => (h K).enter κ k r v sum e
    commit := fun k => single_of fun K => (h K).commit k
    reveal := fun τ k a ct => single_of fun K => (h K).reveal τ k a ct
    answer := fun τ k a ct w e b => single_of fun K => (h K).answer τ k a ct w e b
    give := fun k j x => single_of fun K => (h K).give k j x
    take := fun k j x tag => single_of fun K => (h K).take k j x tag }
theorem once_game (W) (s0 : Mid G) (𝒜 : Attacker G) :
    Once IsDeal (game (fun A => guard (copying A)) (pure s0) W 𝒜) [] fun _ _ => True := by
  intro A s rho
  show Once IsDeal ((𝒜 rho A).serve (fun x => (step (guard (copying A)) rho A x).run) (.empty, s) >>= fun r =>
    reading (guard (copying A)) A W rho r.1 r.2.2 >>= fun y => pure (y.1 r.2.1 y.2)) [] _
  refine Once.bind (once_serve (fun (s : Mem G × Mid G) l => Marked s.2 l) (fun x s l h => ?_) _ _ []
    fun _ h => by cases h) fun r l _ => Once.bind (P := fun _ _ => True) ?_ fun _ _ _ => trivial
  · rw [show s = (s.1, s.2) from rfl, step_run]
    exact Once.bind ((graded_single.inner ((parts_single A s.1).guard graded_single) rho A x).run s.2 l h) fun _ _ h => h
  · obtain ⟨y1, y3, y2, y4, ok, x, e⟩ := reading_shape (G := G) A rho r.1
    have k {β} (y) (u : Out → StateT (Mid G) (Prog _ (Plain G)) β) (s l) (hu : ∀ o s, Once IsDeal (u o s) l fun _ _ => True) :
        Once IsDeal (((guard (copying A)).callH y >>= u) s) l fun _ _ => True := (if_neg (walks_f y).1).mpr fun o => hu o _
    rw [e]
    exact k _ _ _ _ fun _ _ => k _ _ _ _ fun _ _ => k _ _ _ _ fun _ _ => k _ _ _ _ fun _ _ => k _ _ _ _ fun _ _ =>
      k _ _ _ _ fun _ _ => k _ _ _ _ fun _ _ => trivial
end Flurry.Deal
