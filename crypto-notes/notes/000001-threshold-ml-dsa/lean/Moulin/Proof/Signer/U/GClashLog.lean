import Moulin.Proof.Signer.U.GClash
import MoulinUnaided.Proof.Signer.G.TopClash
open Common.Hop MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Common.Hop (Apart logger)
open Common.Hop (leaves_bind leaves_true)
open Shared.Gauss.Share (leaves_logger)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

section
variable {Q α : Type} {R : Q → Type}
theorem leaves_and' {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun v => ih v (h v) (h' v)
end

def LoggedB (s : State G × Book) (L : Hop.Seen Ora.Ans) : Prop :=
  Logged s.1 L ∧ ∀ e ∈ s.2, ∃ tr o, tr.length = 64 ∧ (⟨.h (tr ++ e.m), o⟩ : (z : Ora) × z.Ans) ∈ L ∧ e.mu = take 64 o
theorem led_mem {s : State G} {c : ℕ} {u : Run G} {a : Request G} (h : s.led c = some (u, a)) : a ∈ s.requests := by
  simp only [State.led, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, v, -, h⟩ := h
  split_ifs at h
  cases h
  exact List.mem_of_getElem? hb
theorem taken_mem {c : ℕ} {u : Run G} {a : Request G} {ts y} {e : Entry} (h : e ∈ taken c u a ts y) : e.m = a.m ∧ e.mu = a.mu := by
  simp only [taken, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨i, -, t, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩
theorem adds_mem {x : Call G} {y : x.Reply} {s s' : State G} {l : Book} {e : Entry} (h : e ∈ adds x y s s' l) :
    (∃ e' ∈ l, e'.m = e.m ∧ e'.mu = e.mu) ∨ ∃ a ∈ s.requests, a.m = e.m ∧ a.mu = e.mu := by
  unfold adds at h
  split at h
  · split at h
    · rename_i u a hl
      split at h
      · rcases List.mem_append.1 h with h | h
        · exact .inl ⟨e, h, rfl, rfl⟩
        · exact .inr ⟨a, led_mem hl, (taken_mem h).1.symm, (taken_mem h).2.symm⟩
      · exact .inl ⟨e, h, rfl, rfl⟩
    · exact .inl ⟨e, h, rfl, rfl⟩
  · split at h
    · split at h
      · split_ifs at h
        · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
          refine .inl ⟨e', he', ?_⟩
          split_ifs <;> exact ⟨rfl, rfl⟩
        · exact .inl ⟨e, h, rfl, rfl⟩
      · exact .inl ⟨e, h, rfl, rfl⟩
    · exact .inl ⟨e, h, rfl, rfl⟩
  · exact .inl ⟨e, h, rfl, rfl⟩

theorem step_loggedB (x : Call G) (s : State G × Book) (L : Hop.Seen Ora.Ans) (h : LoggedB s L) :
    Leaves (fun r => LoggedB r.1.2 r.2) (((noting answer adds) x s).serve (logger watched) L) := by
  obtain ⟨s, l⟩ := s
  have a := leaves_and' (step_logged x s L h.1) (leaves_logger watched (leaves_true (answer x s)) L)
  show Leaves _ (((fun y => (y.1, y.2, adds x y.1 s y.2 l)) <$> answer x s).serve (logger watched) L)
  rw [map_eq_pure_bind, serve_bind]
  refine leaves_bind a fun r hr => ?_
  refine ⟨hr.1, fun e he => ?_⟩
  rcases adds_mem he with ⟨e', he', m, mu⟩ | ⟨w, hw, m, mu⟩
  · obtain ⟨tr, o, len, mem, eq⟩ := h.2 e' he'
    exact ⟨tr, o, len, m ▸ hr.2.2 mem, mu ▸ eq⟩
  · obtain ⟨tr, o, len, mem, eq⟩ := h.1 w hw
    exact ⟨tr, o, len, m ▸ hr.2.2 mem, mu ▸ eq⟩

theorem hash_log (y : Bytes) (L : Hop.Seen Ora.Ans) :
    Leaves (fun (r : Out × Hop.Seen Ora.Ans) => r.2 = (⟨.h y, r.1⟩ : (z : Ora) × z.Ans) :: L)
      ((MoulinUnaided.Box.hash y).serve (logger watched) L) := fun _ => rfl
theorem digest_log (pk : PK) (m : Bytes) (L : Hop.Seen Ora.Ans) :
    Leaves (fun r => ∃ tr o, r.1 = take 64 o ∧ r.2 = (⟨.h (take 64 tr ++ m), o⟩ : (z : Ora) × z.Ans) :: ⟨.h pk.encode, tr⟩ :: L)
      ((digest MoulinUnaided.Box.hash pk m).serve (logger watched) L) := by
  unfold digest
  simp only [serve_bind]
  exact leaves_bind (hash_log _ L) fun t ht => leaves_bind (hash_log _ t.2) fun u hu => ⟨t.1, u.1, rfl, by rw [hu, ht]⟩
theorem recompute_log (pk : PK) (m : Bytes) (σ : Sig) (L : Hop.Seen Ora.Ans) :
    Leaves (fun r => (∃ tr o, r.1.1 = take 64 o ∧ (⟨.h (take 64 tr ++ m), o⟩ : (z : Ora) × z.Ans) ∈ r.2) ∧ L ⊆ r.2)
      ((recompute MoulinUnaided.Box.hash pk m σ).serve (logger watched) L) := by
  unfold recompute
  simp only [serve_bind]
  refine leaves_bind (digest_log pk m L) fun r hr => leaves_bind (hash_log _ r.2) fun v hv => ?_
  obtain ⟨tr, o, e, hl⟩ := hr
  refine ⟨⟨tr, o, e, ?_⟩, fun z hz => ?_⟩
  · rw [hv, hl]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hv, hl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
theorem point_log (pk : PK) (m : Bytes) (σ : Sig) (L : Hop.Seen Ora.Ans) :
    Leaves (fun r => (∀ p ∈ r.1, ∃ tr o w, p = take 64 o ++ w ∧ (⟨.h (take 64 tr ++ m), o⟩ : (z : Ora) × z.Ans) ∈ r.2) ∧
      L ⊆ r.2) ((Firm.point MoulinUnaided.Box.hash pk m σ).serve (logger watched) L) := by
  unfold Firm.point
  rw [serve_bind]
  refine leaves_bind (leaves_logger watched (leaves_true _) L) fun ok hok => ?_
  rw [serve_bind]
  refine leaves_bind (recompute_log pk m σ ok.2) fun x hx => ?_
  obtain ⟨⟨tr, o, e, mem⟩, sub⟩ := hx
  refine ⟨fun p hp => ?_, fun z hz => sub (hok.2 hz)⟩
  split_ifs at hp
  · cases hp
    exact ⟨tr, o, _, by rw [e], mem⟩
  · cases hp
theorem spots_log (pk : PK) (f : Firm.Two') (L : Hop.Seen Ora.Ans) :
    Leaves (fun r => (∀ z ∈ r.1, ∃ tr o w, z.1 = take 64 o ++ w ∧
      (⟨.h (take 64 tr ++ f.1), o⟩ : (z : Ora) × z.Ans) ∈ r.2) ∧ L ⊆ r.2) ((Firm.spots MoulinUnaided.Box.hash pk f).serve (logger watched) L) := by
  unfold Firm.spots
  rw [serve_bind]
  refine leaves_bind (point_log pk f.1 f.2.1 L) fun a ha => ?_
  rw [serve_bind]
  refine leaves_bind (point_log pk f.1 f.2.2 a.2) fun b hb => ?_
  refine ⟨fun z hz => ?_, fun y hy => hb.2 (ha.2 hy)⟩
  obtain ⟨p, hp, hz⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨p', -, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨tr, o, w, e, mem⟩ := ha.1 p hp
  exact ⟨tr, o, w, e, hb.2 mem⟩
theorem last_loggedB (o : Plea) (s : State G × Book) (L : Hop.Seen Ora.Ans) (h : LoggedB s L) :
    Leaves (fun r => r.1 → ¬ Apart mark r.2) ((clash o s.1 s.2).serve (logger watched) L) := by
  cases o with
  | found no k => exact nofun
  | pair no f =>
    simp only [clash]
    cases s.1.stored[no]? with
    | none => exact nofun
    | some x =>
      simp only [Option.elim, serve_bind]
      refine leaves_bind (leaves_logger watched (leaves_true _) L) fun A hA => leaves_bind (spots_log _ f A.2) fun Y hY e ap => ?_
      have e' : ∃ z ∈ Y.1, ∃ q ∈ s.2.filter (fun e => e.counted ∧ e.of = x.2.of), q.m ≠ f.1 ∧ ∃ w, z.1 = q.mu ++ w := by
        revert e; intro e; simpa using e
      obtain ⟨z, hz, q, hq, qm, w', pz⟩ := e'
      obtain ⟨tr, o, w, ez, mem⟩ := hY.1 z hz
      obtain ⟨tr', o', len, mem', emu⟩ := h.2 q (List.mem_filter.1 hq).1
      have mu : q.mu = take 64 o := by
        rw [ez, emu] at pz
        exact emu.trans (List.append_inj pz ((length_take64 o).trans (length_take64 o').symm)).1.symm
      have := ap ⟨.h (tr' ++ q.m), o'⟩ (hY.2 (hA.2 mem')) ⟨.h (take 64 tr ++ f.1), o⟩ mem (emu.symm.trans mu)
      exact qm (List.append_inj (Ora.h.inj this) (len.trans (length_take64 tr).symm)).2
end Moulin.Proof.FirmUp
