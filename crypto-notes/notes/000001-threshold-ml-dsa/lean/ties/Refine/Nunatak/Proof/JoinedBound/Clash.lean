import Refine.Nunatak.Statement.JoinedBound
import Refine.Nunatak.Proof.Keygen.Bind.Names
import Nunatak.Engine.Keygen.Proof.Bind.Rare
/-! # In the model's runs, two equal digests of different values are a collision of the hash -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Whole (leaves_via leaves_map leaves_all)
open _root_.Nunatak.Engine.Keygen.Bind (hostOn draws byFunction Collides hears helloOf)
open Refine.Nunatak.Keygen (kem field expandA roleByte)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)

section Model
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb] (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (X : Rho → Mat) (f : Roles → (Party → Hello κ) → Str64)
/-- Own broadcasts and those under a digest have their lengths, and a digest is the value of f. -/
def Sized (n : Bind.Note κ) : Prop := (∀ i h, n.own i = some h → h.2.length = 2 - i.val) ∧
  ∀ i d, n.digest i = some d → d = f n.roles (n.heard i) ∧ ∀ j : Party, (n.heard i j).2.length = 2 - j.val
omit [Fintype Yb] [Nonempty Yb] in
theorem act_one (cs) {st : PState G κ} (s : st.stage = 1) (i ib) : Leaves (fun y => y.1.isSome →
    ∀ j ≠ st.me, ∃ h, ib j = some (.hello h) ∧ h.2.length = 2 - j.val) (Bind.act c C nm Mac F X cs st i (some ib)) := by
  unfold Bind.act
  refine Nunatak.Whole.leaves_bind (leaves_via (Bind.leaves_post
    (P := fun _ => ∀ j ≠ st.me, ∃ h, ib j = some (.hello h) ∧ h.2.length = 2 - j.val) ?_) _) fun o ho => ?_
  · rw [PState.step, s]
    show Sound.Post _ (st.round₁ ib)
    unfold PState.round₁
    refine .bind fun _ τ a e => ?_
    obtain ⟨_, n, -⟩ := Sound.ok_bind.1 e
    intro j z
    obtain ⟨h, x, l⟩ := Sound.ok_need.1 n j
    replace x := (if_neg z).symm.trans x
    refine ⟨h, ?_, l⟩
    revert x
    rcases ib j with _ | _ | _ | _ <;> intro x <;> cases x
    rfl
  rcases o with _ | o
  · exact nofun
  · exact leaves_map _ (leaves_all (fun _ _ => ho o rfl) _)
theorem sized_host (x) {s : Bind.Runs G κ Yb L} (I : Bind.Inv c s) (h : ∀ r ∈ s, Sized f r.note) :
    Leaves (fun y => ∀ r ∈ y.2, Sized f r.note) (hostOn c C nm Mac F X (byFunction f) (fun _ => draws) x s) := by
  have set {k u} (hu : Sized f u.note) : ∀ r ∈ s.set k u, Sized f r.note := fun r hr =>
    (List.mem_or_eq_of_mem_set hr).elim (h r) fun e => e ▸ hu
  rcases x with z | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => h
  · exact leaves_map _ (leaves_all (fun w r hr => (List.mem_append.1 hr).elim (h r) fun a =>
      List.mem_singleton.1 a ▸ ⟨fun _ _ e => (nomatch e : _), fun _ _ e => (nomatch e : _)⟩) _)
  · simp only [hostOn]
    split
    · exact h
    rename_i r e
    split
    · exact h
    rename_i n
    have hi : i ≠ c := fun a => n (.inl a)
    have hr := h r (List.mem_of_getElem? e)
    have good := ((I r (List.mem_of_getElem? e)).2 i).1
    refine Nunatak.Whole.leaves_bind (Bind.leaves_and (Bind.moves_spec c C nm Mac F X s r i bad peer d src xs)
      (P' := fun y => (r.run.party i).stage = 1 → y.1.isSome → ∀ j ≠ i, ∃ h,
        Wire.pairUp c i bad (peer.map .hello) j = some (.hello h) ∧ h.2.length = 2 - j.val) ?_) fun y ⟨hy, one⟩ => ?_
    · by_cases a : (r.run.party i).stage = 1
      · rw [Bind.moves, if_pos (.inl a), pure_bind, Bind.given, if_pos a]
        have := act_one c C nm Mac F X (r.run.coins i) a i (Wire.pairUp c i bad (peer.map .hello))
        exact Nunatak.Whole.leaves_mono this fun y x _ b j z => x b j (good.me.symm ▸ z)
      · exact leaves_all (fun _ b => absurd b a) _
    rw [Bind.mark_eq, Functor.map_map]
    refine leaves_map _ ?_
    unfold Bind.digestOf Bind.noteAfter
    by_cases a : (r.run.party i).stage = 1
    · have other (g) (hg : ∀ d, g = some d → d = f r.note.roles (hears c i bad peer r.note) ∧
          ∀ j : Party, (hears c i bad peer r.note j).2.length = 2 - j.val) : Sized f { r.note with
          peer := update r.note.peer i peer, heard := update r.note.heard i (hears c i bad peer r.note)
          digest := update r.note.digest i g } := ⟨hr.1, fun j d x => by
        by_cases b : j = i
        · subst b
          simp only [update_self] at x ⊢
          exact hg d x
        · simp only [update_of_ne b] at x ⊢
          exact hr.2 j d x⟩
      simp only [a, if_true, true_and]
      split
      · refine set (other _ fun d x => ⟨(Option.some.inj x).symm, fun j => ?_⟩)
        unfold hears
        by_cases b : j = i
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (good.sent a.ge)
          rw [if_pos b, hw, b]; exact hr.1 i w hw
        obtain ⟨w, x, l⟩ := one a ‹_› j b
        rw [if_neg b]
        unfold Wire.pairUp at x
        split
        · rw [if_pos ‹_›] at x; rw [x]; exact l
        · rw [if_neg ‹_›, if_pos (Bind.peer_of i j c hi ‹_› b)] at x
          rcases peer with _ | p <;> cases x
          exact l
      · exact set (other _ nofun)
    simp only [a, if_false, false_and]
    refine set ?_
    split_ifs with b
    · refine ⟨fun j w x => ?_, hr.2⟩
      by_cases e : j = i
      · subst e
        rw [hy.2.1 b] at x
        simp only [update_self] at x
        obtain rfl := Option.some.inj ((Bind.own_zero hi good.me _).symm.trans x)
        simp only [Bind.hello, List.length_map]
        exact (by decide : ∀ j : Party, ((List.finRange 3).filter (j < ·)).length = 2 - j.val) j
      · exact hr.1 j w ((update_of_ne e _ _).symm.trans x)
    · exact hr
    · exact hr
  iterate 3 exact h
  simp only [hostOn]
  split
  · exact h
  rename_i r e
  split
  · exact h
  exact set (h r (List.mem_of_getElem? e))
end Model

variable {B : Keygen.Hashes} (c : Party) {keys : Identity} (F : Prf B) (g : Keygen.Game.Coded)
theorem clash_of (ks : Keyed keys) {N : List (Bind.Note (kem B))} (f : ∀ n ∈ N, Sized (Keygen.Bound.digest B keys) n) (x : Collides N) :
    Clash keys N := by
  obtain ⟨n, a, n', a', i, i', d, e, e', ne⟩ := x
  obtain ⟨x, l⟩ := (f n a).2 i d e
  obtain ⟨x', l'⟩ := (f n' a').2 i' d e'
  refine ⟨n, a, n', a', i, i', by rw [e]; rfl, by rw [e']; rfl, fun same => ne ?_, x.symm.trans x'⟩
  have small (ρ : Roles) : roleByte ρ < 256 := by have := (ρ 0).isLt; have := (ρ 1).isLt; unfold roleByte; omega
  obtain ⟨b, -, y⟩ := Keygen.names B _ _ _ _ _ _ (small _) (small _) (fun p => ⟨ks.2 p, ks.2 p⟩) (fun p => ⟨l p, l' p⟩) same
  refine Prod.ext (?_ : n.roles = n'.roles) y
  revert b
  generalize n.roles = ρ, n'.roles = σ
  revert ρ σ
  unfold roleByte
  decide
theorem collides_le (ks : Keyed keys) (P : Named B) :
    model c keys F g (fun _ => Collides) P ≤ model c keys F g (fun _ => Clash keys) P := by
  unfold model
  rw [Bind.chance_eq, Bind.chance_eq]
  refine Env.pr_mono_map _ _ fun y hy => clash_of ks fun n a => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 a
  refine (Bind.law_leaves _ (Nunatak.Whole.leaves_serve
    (Inv := fun s => Bind.Inv c s ∧ ∀ r ∈ s, Sized (Keygen.Bound.digest B keys) r.note) (fun x s hs => ?_) P ⟨fun _ e => absurd e List.not_mem_nil, fun _ e => absurd e List.not_mem_nil⟩) y hy).2 r hr
  exact Bind.leaves_and (Nunatak.Whole.leaves_mono (Bind.host_next c _ _ _ F expandA _ (W := fun _ => True)
    (leaves_all (fun _ => trivial) _) x) fun _ u => u.inv hs.1) (sized_host c _ _ _ F expandA _ x hs.1 hs.2)

end Refine.Nunatak.Joined.Bound
