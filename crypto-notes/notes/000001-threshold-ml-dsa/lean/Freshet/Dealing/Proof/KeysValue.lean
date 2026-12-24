import Freshet.Dealing.Statement.Keys
import Freshet.Dealing.Proof.Apart
import Freshet.Dealing.Proof.Rows
/-! # The values of keys and tables (proof of `KeyValue`)

An honest process sets each key and its table once, after the reads that give their values, and the table of the oracles
only grows. A process with a table has all its keys, so no later step changes the keys that its `tab` covers. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
variable {G : Setting}

namespace KeyInv
variable {s s' : State G} {T T' : Table G} {κ : Fin G.U} {l : Party G}

theorem opens_grows {π : Plan G} {k : Fin G.K} {t : Vec 6 Fq} (h : Opens T κ π k t) (g : TabGrows T T') :
    Opens T' κ π k t := by
  obtain ⟨ops, pads, h1, h2⟩ := h
  exact ⟨ops, pads, fun i => g _ _ (h1 i), h2⟩

/-- What the state and the table say of the keys and the table of one process. -/
structure Val (s : State G) (T : Table G) (κ : Fin G.U) (l : Party G) (p : Process G) : Prop where
  key : ∀ k t, p.keys k = some t → ∃ π, s.HoldsPlan κ l π ∧ Opens T κ π k t
  table : ∀ tab entries, p.table = some (tab, entries) → ∃ π keys pd extra, s.HoldsPlan κ l π ∧
    (∀ k, p.keys k = some (keys k)) ∧ T (.tab κ π keys) = some pd ∧
    T (.g (.table (List.ofFn pd ++ extra) (G.ents κ entries))) = some tab
theorem Val.lift {p : Process G} (h : Val s T κ l p) (le : Echoed.Le s s') (g : TabGrows T T') : Val s' T' κ l p :=
  ⟨fun k t e => (h.key k t e).imp fun _ y => ⟨le.holdsPlan y.1, opens_grows y.2 g⟩, fun tab en e => by
    obtain ⟨π, keys, pd, ex, h1, h2, h3, h4⟩ := h.table tab en e
    exact ⟨π, keys, pd, ex, le.holdsPlan h1, h2, g _ _ h3, g _ _ h4⟩⟩
/-- The invariant: each process has its values. -/
def Inv (s : State G) (T : Table G) : Prop := ∀ κ l, Val s T κ l (s.proc κ l)
theorem inv_empty (T : Table G) : Inv (State.empty : State G) T := fun _ _ =>
  ⟨fun _ _ h => by simp [State.empty, Process.empty] at h, fun _ _ h => by simp [State.empty, Process.empty] at h⟩
theorem le_refl' (s : State G) : Echoed.Le s s := ⟨fun _ _ _ => id, fun _ _ _ => id⟩
theorem Inv.grows (h : Inv s T) (g : TabGrows T T') : Inv s T' := fun κ l => (h κ l).lift (le_refl' s) g

/-- A step that keeps each echo, each key and each table. -/
structure Still (s s' : State G) : Prop where
  le : Echoed.Le s s'
  same : ∀ κ j, (s'.proc κ j).keys = (s.proc κ j).keys ∧ (s'.proc κ j).table = (s.proc κ j).table
theorem still_refl (s : State G) : Still s s := ⟨le_refl' s, fun _ _ => ⟨rfl, rfl⟩⟩
theorem still_of (e : s'.proc = s.proc) : Still s s' :=
  ⟨⟨fun _ _ _ x => by rw [e]; exact x, fun _ _ _ x => by rw [e]; exact x⟩, fun _ _ => by rw [e]; exact ⟨rfl, rfl⟩⟩
theorem le_put {p : Process G} (hd : ∀ d, (s.proc κ l).deal = some d → p.deal = some d)
    (hp : ∀ π, (s.proc κ l).plan = some π → p.plan = some π) : Echoed.Le s (s.put κ l p) := by
  refine ⟨fun κ' j d x => ?_, fun κ' j π x => ?_⟩ <;> rw [Echoed.put_proc] <;> split
  · rename_i e; rw [e.1, e.2] at x; exact hd _ x
  · exact x
  · rename_i e; rw [e.1, e.2] at x; exact hp _ x
  · exact x
theorem still_put {p : Process G} (hd : ∀ d, (s.proc κ l).deal = some d → p.deal = some d)
    (hp : ∀ π, (s.proc κ l).plan = some π → p.plan = some π) (hk : p.keys = (s.proc κ l).keys)
    (ht : p.table = (s.proc κ l).table) : Still s (s.put κ l p) :=
  ⟨le_put hd hp, fun κ' j => by
    rw [Echoed.put_proc]; split
    · rename_i e; rw [e.1, e.2]; exact ⟨hk, ht⟩
    · exact ⟨rfl, rfl⟩⟩
theorem Inv.still (h : Inv s T) (st : Still s s') : Inv s' T := fun κ l =>
  let v := (h κ l).lift st.le (grows_refl T)
  ⟨fun k t e => v.key k t ((st.same κ l).1 ▸ e), fun tab en e => by
    rw [(st.same κ l).1]; exact v.table tab en ((st.same κ l).2 ▸ e)⟩
/-- A process may change if it keeps its echoes and has its values. -/
theorem Inv.put (h : Inv s T) {p : Process G} (hd : p.deal = (s.proc κ l).deal) (hp : p.plan = (s.proc κ l).plan)
    (hv : Val s T κ l p) : Inv (s.put κ l p) T := by
  have le : Echoed.Le s (s.put κ l p) := le_put (fun _ x => hd.trans x) fun _ x => hp.trans x
  intro κ' l'
  rw [Echoed.put_proc]; split
  · rename_i e; rw [e.1, e.2]; exact hv.lift le (grows_refl T)
  · exact (h κ' l').lift le (grows_refl T)

/-- Each request but `key` and `table` keeps echoes, keys and tables. -/
theorem act_still (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (h1 : ∀ k ops, x ≠ .key k ops)
    (h2 : ∀ e ex, x ≠ .table e ex) : Leaves (fun r => Still s r.2) (act s κ l a x) := by
  cases x with
  | key k ops => exact absurd rfl (h1 k ops)
  | table e ex => exact absurd rfl (h2 e ex)
  | echoDeal d =>
    simp only [act]; refine Echoed.leaves_pure ?_; split
    · rename_i c; exact still_put (fun _ x => by simp [c.1] at x) (fun _ => id) rfl rfl
    · exact still_refl s
  | echoPlan π =>
    simp only [act]; refine Echoed.leaves_pure ?_; split
    · rename_i c; exact still_put (fun _ => id) (fun _ x => by simp [c.1] at x) rfl rfl
    · exact still_refl s
  | _ =>
    simp only [act]
    repeat' first
      | exact Echoed.leaves_pure (still_refl s)
      | exact Echoed.leaves_pure (still_of rfl)
      | exact Echoed.leaves_pure (still_put (fun _ => id) (fun _ => id) rfl rfl)
      | (refine Echoed.leaves_if (fun _ => ?_) ?_)
      | (apply RangeKeys.leaves_any; intro)
      | split

/-- A loop of reads records each value. -/
theorem mem_each {α : Type} {n : ℕ} {f : Fin n → O G α} {P : Fin n → α → Table G → Prop}
    (hm : ∀ i a T T', P i a T → TabGrows T T' → P i a T')
    (hf : ∀ i T, ∀ r ∈ (lawWith (ro Point.law) (f i) T).support, P i r.1 r.2) (T : Table G) :
    ∀ r ∈ (lawWith (ro Point.law) (each n f) T).support, ∀ i, P i (r.1 i) r.2 := by
  induction n generalizing T with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr
    simp only [each] at hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r2, hr2, hr⟩ := hr
    rw [mem_lawWith_pure] at hr
    subst hr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hm _ _ _ _ (hf 0 T r1 hr1) (lawWith_ro_grows _ _ r2 hr2)
    · exact ih (P := fun j => P j.succ) (fun j => hm j.succ) (fun j => hf j.succ) _ r2 hr2 j
theorem mem_read {z : Point G} {r : z.Ans × Table G} (hr : r ∈ (lawWith (ro Point.law) (read z) T).support) :
    r.2 z = some r.1 := by
  rw [read, lawWith_call] at hr
  rw [(mem_ro Point.law hr).1, update_self]

theorem act_key (h : Inv s T) (a : Rho × Mat) (k : Fin G.K) (ops : Fin G.D → Op) :
    ∀ r ∈ (lawWith (ro Point.law) (act s κ l a (.key k ops)) T).support, Inv r.1.2 r.2 := by
  intro r hr
  simp only [act] at hr
  split at hr
  · rename_i π _
    split at hr
    · rename_i c
      rw [mem_lawWith_seq] at hr
      obtain ⟨o, ho, hr⟩ := hr
      have g := lawWith_ro_grows _ _ o ho
      have seen := mem_each (P := fun i (v : Dig × RangeKeys.Cover G.toSetting) (T : Table G) =>
          T (.commit (κ, π.place (.inl k) i) (ops i)) = some v)
        (fun i v T T' e g => g _ _ e) (fun i T r hr => mem_read hr) T o ho
      split at hr
      · rename_i c'
        rw [mem_lawWith_pure] at hr
        subst hr
        refine (h.grows g).put rfl rfl ⟨fun k' t e => ?_, fun tab en e => ?_⟩
        · by_cases ek : k' = k
          · subst ek
            simp only [update_self, Option.some.injEq] at e
            exact ⟨π, c.1, ops, fun i => (o.1 i).2, fun i => (seen i).trans (by rw [← c' i]), e.symm⟩
          · simp only [update_of_ne ek] at e
            exact (h.grows g κ l).key k' t e
        · obtain ⟨_, keys, _, _, -, h2, -⟩ := (h κ l).table tab en e
          exact absurd ((h2 k).symm.trans c.2) (by simp)
      · rw [mem_lawWith_pure] at hr; subst hr; exact h.grows g
    · rw [mem_lawWith_pure] at hr; subst hr; exact h
  · rw [mem_lawWith_pure] at hr; subst hr; exact h

theorem act_table (h : Inv s T) (a : Rho × Mat) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16)))
    (ex : Bytes) : ∀ r ∈ (lawWith (ro Point.law) (act s κ l a (.table entries ex)) T).support, Inv r.1.2 r.2 := by
  intro r hr
  simp only [act] at hr
  split at hr
  · rename_i π _
    split at hr
    · rename_i c
      obtain ⟨pd, T1, e1, g1, hr⟩ := mem_read_bind hr
      obtain ⟨tab, T2, e2, g2, hr⟩ := mem_read_bind hr
      rw [mem_lawWith_pure] at hr
      subst hr
      have h' := h.grows (grows_trans g1 g2)
      refine h'.put rfl rfl ⟨(h' κ l).key, fun tab' en e => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      refine ⟨π, _, pd, ex, c.1, fun k => ?_, g2 _ _ e1, e2⟩
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (c.2.1 k)
      show (s.proc κ l).keys k = _
      rw [ht]; rfl
    · rw [mem_lawWith_pure] at hr; subst hr; exact h
  · rw [mem_lawWith_pure] at hr; subst hr; exact h

theorem act_inv (h : Inv s T) (a : Rho × Mat) (x : Ask G) :
    ∀ r ∈ (lawWith (ro Point.law) (act s κ l a x) T).support, Inv r.1.2 r.2 := by
  by_cases h1 : ∃ k ops, x = .key k ops
  · obtain ⟨k, ops, rfl⟩ := h1; exact act_key h a k ops
  by_cases h2 : ∃ e ex, x = .table e ex
  · obtain ⟨e, ex, rfl⟩ := h2; exact act_table h a e ex
  exact fun r hr => (h.grows (lawWith_ro_grows _ T r hr)).still
    (lawWith_leaves (act_still s κ l a x (fun k ops e => h1 ⟨k, ops, e⟩) fun en ex e => h2 ⟨en, ex, e⟩) T r hr)

theorem host_inv (sk : Party G → G.Γ.SK) (a : Rho × Mat) (x : Move G) (s : State G) (T : Table G) (h : Inv s T) :
    ∀ r ∈ (lawWith (gHost sk) (host a x s) T).support, Inv r.1.2 r.2 := by
  intro r hr
  have hg := gHost_grows sk _ T r hr
  cases x with
  | call z =>
    have hs : Leaves (fun r => r.2 = s) (host a (.call z) s) := by
      cases z <;> simp only [host] <;>
        first
        | exact rfl
        | (apply leaves_map'; exact leaves_all' (fun _ => rfl) _)
        | (apply leaves_ite' <;> first | exact rfl | (apply leaves_map'; exact leaves_all' (fun _ => rfl) _))
    rw [lawWith_leaves hs T r hr]
    exact h.grows hg
  | submit κ i sub =>
    simp only [host, mem_lawWith_pure] at hr
    subst hr
    split
    · exact h.still (still_of rfl)
    · exact h
  | ask κ l x =>
    simp only [host] at hr
    split at hr
    · rw [mem_lawWith_pure] at hr; subst hr; exact h
    · rw [via_inl_eq] at hr
      exact act_inv h a x r hr
  | sign i m =>
    have hs : Leaves (fun r => r.2 = s) (host a (.sign i m) s) := by
      simp only [host]
      apply leaves_ite' <;> first | exact rfl | (apply leaves_map'; exact leaves_all' (fun _ => rfl) _)
    rw [lawWith_leaves hs T r hr]
    exact h.grows hg

/-- At the end of each run the invariant holds between the last state and the last table. -/
theorem game_inv (𝒜 : Adversary G) :
    ∀ r ∈ (lawWith (ro Point.law) (game 𝒜) (fun _ => none)).support, Inv r.1.s r.2 := by
  intro r hr
  unfold game at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r0, -, hr⟩ := hr
  unfold play at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r1, -, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r2, hr2, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r3, hr3, hr⟩ := hr
  rw [mem_lawWith_pure] at hr
  subst hr
  have h2 : Inv r2.1.2 r2.2 := by
    rw [lawWith_via] at hr2
    exact lawWith_serve_inv (Inv := Inv) (fun x s T h r hr => host_inv (fun i => (r1.1 i).2) r0.1 x s T h r hr) _
      (inv_empty _) r2 hr2
  exact h2.grows (lawWith_ro_grows _ _ r3 hr3)
end KeyInv

/-- **The value of a key and of `tab`.** -/
theorem keyValue : KeyValue := fun _ 𝒜 r hr κ l _ =>
  ⟨(KeyInv.game_inv 𝒜 r hr κ l).key, (KeyInv.game_inv 𝒜 r hr κ l).table⟩

end Freshet.Dealing
